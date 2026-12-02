#!/usr/bin/env python3
"""Collect results published by other AI-mathematics groups into catalog/scoreboard/external.json.

Each source is a public repository read from a local checkout:

  python scripts/scoreboard.py --lumina <dir> --leet <dir>

Entries keep the group's own claims and link back to them. Nothing here is re-verified:
"lean" records what the source says (full, partial, none), never that we compiled it.
A source that is missing or fails to parse keeps its previous entries, so the build never breaks.
Standard library only. The checkouts are untrusted data: they are parsed, never executed.
"""
import argparse, datetime, json, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "catalog", "scoreboard", "external.json")
GROUPS = {
    "luminabench": {"name": "LuminaBench", "url": "https://github.com/LuminaBench/solved-conjectures"},
    "1337isnot1337": {"name": "1337isnot1337", "url": "https://github.com/1337isnot1337/solved-conjectures"},
    "lefttosolve": {"name": "Left to Solve", "url": "https://lefttosolve.com/"},
}


def plain(s, n=240):
    s = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", str(s or ""))
    s = s.replace("$`", "$").replace("`$", "$").replace("**", "")
    s = re.sub(r"<[^>]+>", "", s)
    s = " ".join(s.split())
    if len(s) > n:
        s = s[:n].rsplit(" ", 1)[0].rstrip(",;:") + "…"
        if s.count("$") % 2:  # do not leave a formula open
            s = s[: s.rindex("$")].rstrip() + "…"
    return s


def kind_of(text):
    t = text.lower()
    if re.search(r"\bfalse\b|counterexample|refut|disprov|disproof|fails\b", t):
        return "disproved"
    if re.search(r"\bprov|proof\b|\btrue\b|holds\b", t):
        return "proved"
    return "result"


def lumina(d):
    out = []
    base = os.path.join(d, "solves")
    for slug in sorted(os.listdir(base)):
        f = os.path.join(base, slug, "meta.json")
        if not os.path.isfile(f) or not re.fullmatch(r"[A-Za-z0-9._-]+", slug):
            continue
        m = json.load(open(f, encoding="utf-8"))
        rt = str(m.get("result_type", ""))
        out.append({
            "group": "luminabench", "id": slug, "title": plain(m.get("short_title") or m.get("title"), 140),
            "summary": plain(m.get("plain_english_summary") or m.get("statement_markdown")),
            "kind": "proved" if rt == "Proof" else "disproved" if rt in ("Counterexample", "Disproved", "Disproof") else "result",
            "lean": "full" if os.path.isfile(os.path.join(base, slug, "Proof.lean")) else "none",
            "url": GROUPS["luminabench"]["url"] + "/tree/main/solves/" + slug,
            "date": str(m.get("verified_date", ""))[:10] if re.fullmatch(r"\d{4}-\d{2}-\d{2}", str(m.get("verified_date", ""))[:10]) else "",
            "authors": plain(", ".join(m.get("original_authors") or []), 120) if isinstance(m.get("original_authors"), list) else "",
            "agent": plain(m.get("driver_model"), 40),
        })
    return out


def lts(url):
    """Left to Solve publishes every merged proof with its own outcome label. Only "open" (an open problem
    solved) counts as a result here; reduction steps, formalizations of known results and warm-ups are
    reported next to it and not counted."""
    import urllib.request
    if not re.fullmatch(r"https://lefttosolve\.com/api/solved", url):
        raise ValueError("unexpected url")
    req = urllib.request.Request(url, headers={"User-Agent": "closedmath-scoreboard", "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=90) as r:
        d = json.loads(r.read(64 * 1024 * 1024).decode("utf-8"))
    rows = d["solved"]
    c = {}
    for r in rows:
        o = r.get("outcome") if isinstance(r, dict) else None
        o = o if o in ("open", "known", "warmup", "step") else "other"
        c[o] = c.get(o, 0) + 1
    if not c.get("open") or len(rows) < 100:
        raise ValueError("unexpected response")
    return {"group": "lefttosolve", "full": c["open"], "steps": c.get("step", 0), "known": c.get("known", 0), "other": c.get("warmup", 0) + c.get("other", 0)}


SKIP = ("major theorem consequences", "supplements to previously answered", "open complexity research")


def leet(d):
    out, sec, seen = [], "", set()
    for line in open(os.path.join(d, "CONTENTS.md"), encoding="utf-8"):
        if line.startswith("## "):
            sec = line[3:].strip()
        if not line.startswith("| [") or sec.lower().startswith(SKIP):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split(" | ")]
        if len(cells) < 4:
            continue
        m = re.match(r"\[([^\]]+)\]\(([^)]+)\)", cells[0])
        if not m:
            continue
        href = m.group(2)
        if not href.startswith("http"):
            href = GROUPS["1337isnot1337"]["url"] + "/tree/main/" + href.lstrip("./")
        if not href.startswith("https://github.com/1337isnot1337/"):
            continue
        slug = re.sub(r"[^a-z0-9]+", "-", href.rstrip("/").split("/")[-1].lower()).strip("-")
        if not slug or slug in seen:
            continue
        seen.add(slug)
        st = plain(cells[2], 80).lower()
        lean = "full" if st.startswith(("complete", "☑")) else "partial" if st.startswith(("partial", "◐")) else "none"
        out.append({"group": "1337isnot1337", "id": slug, "title": plain(m.group(1), 140), "summary": plain(cells[1]),
                    "kind": "result", "lean": lean, "url": href, "date": "", "authors": "", "agent": "", "field": plain(sec, 60)})
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lumina"); ap.add_argument("--leet"); ap.add_argument("--lts", help="https://lefttosolve.com/api/solved")
    a = ap.parse_args()
    try:
        old = json.load(open(OUT, encoding="utf-8"))
    except (OSError, ValueError):
        old = {"results": []}
    results = []
    for key, path, fn in (("luminabench", a.lumina, lumina), ("1337isnot1337", a.leet, leet)):
        got = None
        if path:
            try:
                got = fn(path)
            except Exception as e:  # keep the previous snapshot of this source
                print("scoreboard: %s failed (%s); keeping the previous entries" % (key, e), file=sys.stderr)
        if not got:
            got = [r for r in old.get("results", []) if r.get("group") == key]
        print("scoreboard: %s %d" % (key, len(got)))
        results += got
    totals = [t for t in old.get("totals", []) if t.get("group") != "lefttosolve"]
    if a.lts:
        try:
            t = lts(a.lts); totals.append(t); print("scoreboard: lefttosolve %s" % json.dumps(t))
        except Exception as e:
            print("scoreboard: lefttosolve failed (%s)" % e, file=sys.stderr)
            totals += [t for t in old.get("totals", []) if t.get("group") == "lefttosolve"]
    else:
        totals += [t for t in old.get("totals", []) if t.get("group") == "lefttosolve"]
    same = json.dumps(results, sort_keys=True) == json.dumps(old.get("results", []), sort_keys=True)
    data = {"updated": old.get("updated") if same and old.get("updated") else datetime.date.today().isoformat(), "groups": GROUPS, "results": results, "totals": totals}
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=1)
        f.write("\n")


if __name__ == "__main__":
    main()
