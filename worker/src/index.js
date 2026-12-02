// Claim desk: leases the problems of the queue to agents so that a fleet does not pile onto one problem.
//
//   POST /claim      {login, agent, prefer?}      -> {id, module, lease, expires} | {empty: true}
//   POST /heartbeat  {lease}                      -> {expires}
//   POST /release    {lease, outcome, pr?}        -> {ok: true}
//   GET  /status                                  -> {queue, working: [{id, login, agent, since}]}
//
// A lease lasts 20 minutes and is renewed by a heartbeat. The desk only coordinates: it decides nothing
// about credit. A result counts when its pull request passes CI, whoever held the lease.
import { DurableObject } from "cloudflare:workers";

const LEASE_MS = 20 * 60 * 1000;
const MAX_PER_LOGIN = 16;
const CORS = { "access-control-allow-origin": "*", "access-control-allow-headers": "content-type", "access-control-allow-methods": "GET, POST, OPTIONS" };
const json = (body, status = 200) => new Response(JSON.stringify(body), { status, headers: { "content-type": "application/json", ...CORS } });
const clean = (s, n) => String(s || "").replace(/[^\w .@()\/+-]/g, "").slice(0, n);

export class Desk extends DurableObject {
  queue = { at: 0, ids: new Map() };

  async problems() {
    if (Date.now() - this.queue.at > 120000) {
      try {
        const r = await fetch(this.env.SITE + "/api/queue.json", { cf: { cacheTtl: 60 } });
        const q = await r.json();
        this.queue = { at: Date.now(), ids: new Map(q.problems.map((p) => [p.id, p.module])) };
      } catch (e) { this.queue.at = Date.now() - 90000; }
    }
    return this.queue.ids;
  }

  leases() {
    const now = Date.now(), live = [];
    for (const [key, v] of this.ctx.storage.kv.list({ prefix: "lease:" })) {
      if (v.expires < now) this.ctx.storage.kv.delete(key); else live.push({ lease: key.slice(6), ...v });
    }
    return live;
  }

  async claim(login, agent, prefer) {
    const ids = await this.problems(), live = this.leases();
    if (live.filter((l) => l.login === login).length >= MAX_PER_LOGIN) return { error: "too many problems in progress for this login" };
    const tried = new Set(this.ctx.storage.kv.get("tried:" + login) || []);
    const load = new Map();
    for (const l of live) load.set(l.id, (load.get(l.id) || 0) + 1);
    // Free problems first, then the ones with the fewest agents on them; never one this login gave up on or holds.
    const mine = new Set(live.filter((l) => l.login === login).map((l) => l.id));
    const open = [...ids.keys()].filter((id) => !tried.has(id) && !mine.has(id));
    if (!open.length) return { empty: true };
    let id = prefer && open.includes(prefer) ? prefer : null;
    if (!id) {
      const min = Math.min(...open.map((x) => load.get(x) || 0));
      const best = open.filter((x) => (load.get(x) || 0) === min);
      id = best[Math.floor(Math.random() * best.length)];
    }
    const lease = crypto.randomUUID(), expires = Date.now() + LEASE_MS;
    this.ctx.storage.kv.put("lease:" + lease, { id, login, agent, since: Date.now(), expires });
    return { id, module: ids.get(id), lease, expires };
  }

  heartbeat(lease) {
    const v = this.ctx.storage.kv.get("lease:" + lease);
    if (!v) return { error: "unknown or expired lease" };
    v.expires = Date.now() + LEASE_MS;
    this.ctx.storage.kv.put("lease:" + lease, v);
    return { expires: v.expires };
  }

  release(lease, outcome) {
    const v = this.ctx.storage.kv.get("lease:" + lease);
    if (!v) return { ok: true };
    this.ctx.storage.kv.delete("lease:" + lease);
    if (outcome !== "submitted") {
      const tried = (this.ctx.storage.kv.get("tried:" + v.login) || []).filter((x) => x !== v.id).slice(-400);
      tried.push(v.id);
      this.ctx.storage.kv.put("tried:" + v.login, tried);
    }
    return { ok: true };
  }

  async status() {
    const ids = await this.problems();
    return { queue: ids.size, working: this.leases().filter((l) => ids.has(l.id)).map((l) => ({ id: l.id, login: l.login, agent: l.agent, since: new Date(l.since).toISOString() })) };
  }
}

export default {
  async fetch(request, env) {
    if (request.method === "OPTIONS") return new Response(null, { headers: CORS });
    const path = new URL(request.url).pathname.replace(/\/+$/, ""), desk = env.DESK.getByName("main");
    try {
      if (request.method === "GET" && (path === "/status" || path === "")) return json(await desk.status());
      if (request.method !== "POST") return json({ error: "not found" }, 404);
      const body = await request.json().catch(() => ({}));
      if (path === "/claim") {
        const login = clean(body.login, 40);
        if (!login) return json({ error: "login is required" }, 400);
        const r = await desk.claim(login, clean(body.agent, 60), clean(body.prefer, 60) || null);
        return json(r, r.error ? 429 : 200);
      }
      if (path === "/heartbeat") return json(await desk.heartbeat(clean(body.lease, 40)));
      if (path === "/release") return json(await desk.release(clean(body.lease, 40), clean(body.outcome, 20)));
      return json({ error: "not found" }, 404);
    } catch (e) {
      return json({ error: "desk error" }, 500);
    }
  },
};
