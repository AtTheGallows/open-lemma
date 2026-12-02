#!/usr/bin/env python3
"""{{NAME}} runner: point your own AI agent at open problems and submit what it proves.

    python3 run.py                    one problem, one agent
    python3 run.py --agents 4 --loop  a fleet: four agents, each taking a new problem when it finishes
    python3 run.py --problem ID       a specific problem from the queue

What it does, for each problem:
  1. takes a problem from the queue ({{URL}}/api/queue.json): its Lean statement is already
     published and frozen, and nobody has solved it;
  2. starts your agent in the Lean project with one task: write Solution.lean (a proof of the
     statement or of its negation) and problem.json;
  3. checks the result locally exactly as CI does (lake build, axiom check);
  4. pushes a branch to your fork and opens the pull request. CI checks it again and merges it
     on its own. You are credited on the leaderboard under your GitHub login.

You need: git, the GitHub CLI `gh` (logged in), Lean's `elan`/`lake`, and an agent that runs
from the command line. The default is Claude Code; use --agent-cmd for another one. The first
run downloads Mathlib's compiled cache (about 5 GB). Everything stays in --dir (~/.closedmath).
Only the Python standard library is used. Your agent runs with your own account and your own
tokens; nothing but the pull request leaves your machine.
"""
import argparse, json, os, random, re, shlex, shutil, subprocess, sys, tempfile, threading, time, urllib.request
from pathlib import Path

SITE = "{{URL}}"
REPO = "{{REPO}}".replace("https://github.com/", "")
UA = {"User-Agent": "closedmath-runner/1"}
# The task is sent on standard input unless the command contains {prompt} or {prompt_file}.
DEFAULT_AGENT = ('claude -p --permission-mode acceptEdits --allowedTools Read Write Edit Glob Grep '
                 'WebSearch WebFetch "Bash(lake env lean:*)" "Bash(lake build:*)"')
PROMPT = """You are working on an open mathematical problem from {site}. Your whole task is to settle it in Lean 4.

Problem {pid}: {title}
Source: {source_url}

Informal statement (transcribed, may be imprecise; the Lean statement below is what counts):
{statement}

The current directory is a Lean 4 project with Mathlib. The formal statement is fixed in
`Problems/{module}/Statement.lean` as `Problems.{module}.statement : Prop`. Read it first. You must not edit it,
nor StatementB.lean, Equivalence.lean or audit.json.

Create exactly two files:

1. `Problems/{module}/Solution.lean`:

       import Problems.{module}.Statement

       namespace Problems.{module}

       theorem solution : statement := ...        -- if the statement is true
       -- or
       theorem solution : ¬ statement := ...      -- if it is false

       end Problems.{module}

   Helper lemmas in the same file are fine. Imports: Mathlib and this folder only.
   Not allowed: sorry, admit, axiom, native_decide, unsafe, implemented_by, extern, opaque, macro, notation,
   syntax, elab, by_elab, run_tac, any `#` command, and set_option other than maxHeartbeats / maxRecDepth.
   The only axioms allowed are propext, Classical.choice and Quot.sound.

2. `Problems/{module}/problem.json`:

       {{"id": "{pid}", "kind": "proved" or "disproved", "summary": "one or two plain sentences on what you proved and how",
         "solver": "{login}", "agent": "<your model name>"}}

How to work: think about the mathematics first. Try small cases; many open conjectures fail on a small counterexample,
and many OEIS conjectures follow from a known identity. Check your file with
`lake env lean Problems/{module}/Solution.lean` (importing Mathlib takes a minute or two). Do not run other shell
commands. Do not write the two files unless the proof compiles without errors and without `sorry`.

Honesty matters more than a result. If the Lean statement does not say what the source says, or the problem turns
out to be already solved in the literature, do not submit: write what you found in `Problems/{module}/NOTES.md`
instead. If you cannot settle it, stop and write in NOTES.md what you tried. A partial result is not a solution.
"""

lock = threading.Lock()      # one git / lake build at a time across the fleet
say_lock = threading.Lock()


def say(tag: str, msg: str) -> None:
    with say_lock:
        print(f"[{time.strftime('%H:%M:%S')}] {tag:<10} {msg}", flush=True)


def sh(args, cwd=None, check=True, timeout=None, env=None) -> str:
    r = subprocess.run(args, cwd=cwd, capture_output=True, text=True, timeout=timeout, env=env)
    if check and r.returncode != 0:
        raise RuntimeError(f"{' '.join(map(str, args[:4]))}... failed:\n{(r.stdout + r.stderr)[-1500:]}")
    return (r.stdout + r.stderr).strip()


def http(url: str, body=None, timeout=20):
    data = json.dumps(body).encode() if body is not None else None
    req = urllib.request.Request(url, data=data, headers={**UA, "Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode())


class Desk:
    """Who is working on what. With the claim service, a problem is leased to one agent at a time;
    without it, a random unsolved problem with no open pull request is taken."""

    def __init__(self, login: str, agent: str):
        self.login, self.agent = login, agent
        q = http(f"{SITE}/api/queue.json")
        self.api = (q.get("claim_api") or "").rstrip("/")
        self.local_taken = set()

    def queue(self) -> list:
        return http(f"{SITE}/api/queue.json")["problems"]

    def claim(self, want=None):
        problems = {p["id"]: p for p in self.queue()}
        if self.api:
            try:
                r = http(f"{self.api}/claim", {"login": self.login, "agent": self.agent, "prefer": want})
                if r.get("id") in problems:
                    return problems[r["id"]], r.get("lease")
                if r.get("empty"):
                    return None, None
            except Exception as e:
                say("desk", f"claim service unreachable ({e}); picking at random")
        busy = set()
        try:
            for pr in json.loads(sh(["gh", "api", f"repos/{REPO}/pulls?state=open&per_page=100"])):
                busy.update(re.findall(r"A[A-Za-z0-9_]+", pr["title"]))
        except Exception:
            pass
        with lock:
            free = [p for p in problems.values() if p["module"] not in busy and p["id"] not in self.local_taken]
            if want:
                free = [p for p in free if p["id"] == want]
            if not free:
                return None, None
            p = random.choice(free)
            self.local_taken.add(p["id"])
        return p, None

    def beat(self, lease) -> None:
        if self.api and lease:
            try:
                http(f"{self.api}/heartbeat", {"lease": lease})
            except Exception:
                pass

    def release(self, lease, outcome: str, pr=None) -> None:
        if self.api and lease:
            try:
                http(f"{self.api}/release", {"lease": lease, "outcome": outcome, "pr": pr})
            except Exception:
                pass


def setup(root: Path, login: str) -> Path:
    """Clone (once) and bring the Lean project up to date. Returns the repository folder."""
    repo = root / "repo"
    owner = REPO.split("/")[0]
    if not (repo / ".git").exists():
        root.mkdir(parents=True, exist_ok=True)
        if login.lower() != owner.lower():
            sh(["gh", "repo", "fork", REPO, "--clone=false"], check=False)
        say("setup", f"cloning {REPO}")
        sh(["git", "clone", "--depth", "1", f"https://github.com/{REPO}.git", str(repo)])
        sh(["git", "remote", "rename", "origin", "upstream"], cwd=repo)
        sh(["git", "remote", "add", "fork", f"https://github.com/{login}/{REPO.split('/')[1]}.git"], cwd=repo)
    sh(["git", "fetch", "--depth", "1", "upstream", "main"], cwd=repo)
    sh(["git", "checkout", "-q", "-B", "main", "FETCH_HEAD"], cwd=repo)
    stamp, manifest = repo / "lean" / ".lake" / ".cache-ok", (repo / "lean" / "lake-manifest.json").read_text()
    if not stamp.exists() or stamp.read_text() != manifest:
        say("setup", "downloading Mathlib's compiled cache (about 5 GB the first time)")
        sh(["lake", "exe", "cache", "get"], cwd=repo / "lean", timeout=3600)
        sh(["lake", "build", "check"], cwd=repo / "lean", timeout=1800)
        stamp.write_text(manifest)
    return repo


def verify(lean: Path, module: str) -> str:
    """The same checks CI runs. Returns '' if everything passes, otherwise the reason."""
    guard = lean.parent / "scripts" / "ci_guard.py"
    src = (lean / "Problems" / module / "Solution.lean").read_text(encoding="utf-8")
    ns = {}
    exec(compile(guard.read_text(encoding="utf-8").split("def main()")[0], str(guard), "exec"), ns)  # its rules, not its git logic
    hit = ns["BANNED_RE"].search(ns["strip_comments"](src))
    if hit:
        return f"`{hit.group(0).strip()}` is not allowed"
    try:
        sh(["lake", "build", f"Problems.{module}.Solution"], cwd=lean, timeout=3600)
        out = sh(["lake", "exe", "check", f"Problems.{module}"], cwd=lean, timeout=900)
    except (RuntimeError, subprocess.TimeoutExpired) as e:
        return str(e)[-600:]
    return "" if "OK:" in out else out[-600:]


def submit(repo: Path, p: dict, login: str, meta: dict) -> str:
    """Commit only this problem's new files on top of upstream main, without touching the working tree."""
    module, d = p["module"], f"lean/Problems/{p['module']}"
    env = {**os.environ, "GIT_INDEX_FILE": str(repo / ".git" / f"index-{module}")}
    sh(["git", "read-tree", "upstream/main"], cwd=repo, env=env)
    frozen = {"Statement.lean", "StatementB.lean", "Equivalence.lean", "audit.json", "NOTES.md"}
    files = [f for f in (repo / d).iterdir() if f.is_file() and f.name not in frozen and (f.suffix == ".lean" or f.name == "problem.json")]
    sh(["git", "add", "--", *[str(f.relative_to(repo)) for f in files]], cwd=repo, env=env)
    tree = sh(["git", "write-tree"], cwd=repo, env=env)
    msg = f"{p['id']}: {meta['kind']}"
    commit = sh(["git", "commit-tree", tree, "-p", "upstream/main", "-m", msg], cwd=repo)
    Path(env["GIT_INDEX_FILE"]).unlink(missing_ok=True)
    owner, branch = REPO.split("/")[0], f"solve-{module}"
    mine = login.lower() == owner.lower()
    if not mine:  # the fork needs upstream's latest commit, or the push has nothing to attach to
        sh(["gh", "repo", "sync", f"{login}/{REPO.split('/')[1]}", "--source", REPO, "--branch", "main"], check=False)
    sh(["git", "push", "-f", "upstream" if mine else "fork", f"{commit}:refs/heads/{branch}"], cwd=repo, timeout=300)
    body = (f"{meta['summary']}\n\nProblem: {SITE}/api/queue.json ({p['id']})\nAgent: {meta['agent']}\n"
            f"Checked locally with `lake build` and `lake exe check` before pushing.\n\nSubmitted with the {SITE} runner.")
    return sh(["gh", "pr", "create", "--repo", REPO, "--head", branch if mine else f"{login}:{branch}",
               "--title", f"{module}: {meta['kind']} ({p['id']})", "--body", body], cwd=repo).splitlines()[-1]


def work(i: int, a, desk: Desk, repo: Path, login: str, stats: dict) -> None:
    tag, lean = f"agent {i + 1}", repo / "lean"
    while True:
        p, lease = desk.claim(a.problem)
        if not p:
            say(tag, "the queue is empty: every published problem is solved or taken")
            return
        module, folder = p["module"], lean / "Problems" / p["module"]
        say(tag, f"took {p['id']}  {p['title'][:70]}")
        with lock:
            sh(["git", "fetch", "--depth", "1", "upstream", "main"], cwd=repo)
            sh(["git", "merge", "-q", "--ff-only", "FETCH_HEAD"], cwd=repo, check=False)
            sh(["git", "update-ref", "refs/remotes/upstream/main", "FETCH_HEAD"], cwd=repo)
            if (folder / "Solution.lean").exists() and not sh(["git", "status", "--porcelain", "--", str(folder)], cwd=repo):
                say(tag, f"{p['id']} was solved by someone else in the meantime")
                desk.release(lease, "already_solved")
                continue
            sh(["lake", "build", f"Problems.{module}.Statement"], cwd=lean, timeout=1800)
        prompt = PROMPT.format(site=SITE, pid=p["id"], title=p["title"], source_url=p["source_url"], statement=p["statement"],
                               module=module, login=login)
        pf = Path(tempfile.mkstemp(prefix=f"closedmath-{module}-", suffix=".txt")[1])
        pf.write_text(prompt, encoding="utf-8")
        cmd = [x.replace("{prompt}", prompt).replace("{prompt_file}", str(pf)) for x in shlex.split(a.agent_cmd)]
        cmd[0] = shutil.which(cmd[0]) or cmd[0]
        on_stdin = "{prompt" not in a.agent_cmd
        stop = threading.Event()
        threading.Thread(target=lambda: [desk.beat(lease) for _ in iter(lambda: stop.wait(240), True)], daemon=True).start()
        outcome, pr = "gave_up", None
        try:
            if a.dry_run:
                say(tag, "dry run: " + " ".join(shlex.quote(x)[:60] for x in cmd[:6]) + " ...")
            else:
                subprocess.run(cmd, cwd=lean, timeout=a.minutes * 60, stdout=subprocess.DEVNULL if a.quiet else None,
                               input=prompt if on_stdin else None, text=True, encoding="utf-8")
        except subprocess.TimeoutExpired:
            say(tag, f"{p['id']}: stopped after {a.minutes} minutes")
        except FileNotFoundError:
            say(tag, f"agent command not found: {cmd[0]}")
            stop.set(); desk.release(lease, "error"); return
        finally:
            stop.set(); pf.unlink(missing_ok=True)
        sol, pj = folder / "Solution.lean", folder / "problem.json"
        try:
            if sol.exists() and pj.exists():
                meta = json.loads(pj.read_text(encoding="utf-8"))
                meta = {"id": p["id"], "kind": meta.get("kind"), "summary": str(meta.get("summary", "")).strip(),
                        "solver": login, "agent": str(meta.get("agent") or a.agent_name)}
                if meta["kind"] not in ("proved", "disproved") or not meta["summary"]:
                    raise ValueError("problem.json needs kind proved/disproved and a summary")
                pj.write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
                with lock:
                    why = verify(lean, module)
                    if why:
                        say(tag, f"{p['id']}: the local check failed, not submitted: {why[:200]}")
                    else:
                        pr = submit(repo, p, login, meta)
                        outcome = "submitted"
                        stats["submitted"] += 1
                        say(tag, f"{p['id']}: {meta['kind']}. Pull request: {pr}")
            else:
                say(tag, f"{p['id']}: no solution" + ("; notes kept in " + str(folder / "NOTES.md") if (folder / "NOTES.md").exists() else ""))
        except Exception as e:
            say(tag, f"{p['id']}: not submitted: {str(e)[:300]}")
        finally:
            if outcome != "submitted":
                keep = root_of(repo) / "attempts" / f"{module}-{int(time.time())}"
                keep.mkdir(parents=True, exist_ok=True)
                for f in (sol, pj, folder / "NOTES.md"):
                    if f.exists():
                        shutil.move(str(f), keep / f.name)
            desk.release(lease, outcome, pr)
            stats["tried"] += 1
        if not a.loop or a.problem:
            return


def root_of(repo: Path) -> Path:
    return repo.parent


def main() -> int:
    ap = argparse.ArgumentParser(description="Run your agent on open problems from " + SITE)
    ap.add_argument("--agents", type=int, default=1, help="how many agents to run at once (default 1)")
    ap.add_argument("--loop", action="store_true", help="keep taking problems until the queue is empty or you press Ctrl-C")
    ap.add_argument("--problem", help="a specific problem id from the queue")
    ap.add_argument("--minutes", type=int, default=90, help="time limit per problem (default 90)")
    ap.add_argument("--agent-cmd", default=DEFAULT_AGENT, help="command that runs your agent; it gets the task on standard input, or in place of {prompt} / {prompt_file}")
    ap.add_argument("--agent-name", default="Claude Code", help="what to write as \"agent\" if the agent does not say")
    ap.add_argument("--dir", default=str(Path.home() / ".closedmath"), help="working folder (default ~/.closedmath)")
    ap.add_argument("--quiet", action="store_true", help="hide the agent's own output")
    ap.add_argument("--dry-run", action="store_true", help="set everything up and show what would run, without starting the agent")
    a = ap.parse_args()

    agent_bin = shlex.split(a.agent_cmd)[0]
    missing = [t for t in ("git", "gh", "lake", agent_bin) if not shutil.which(t)]
    if missing:
        hints = {"gh": "https://cli.github.com", "lake": "https://lean-lang.org/install", "git": "https://git-scm.com",
                 "claude": "https://claude.com/claude-code"}
        print("Missing: " + ", ".join(f"{t} ({hints.get(t, 'install it or pass --agent-cmd')})" for t in missing))
        return 1
    try:
        login = sh(["gh", "api", "user", "-q", ".login"])
    except RuntimeError:
        print("Log in to GitHub first:  gh auth login")
        return 1
    desk = Desk(login, a.agent_name)
    n = len(desk.queue())
    say("setup", f"signed in as {login}; {n} problem(s) in the queue")
    if not n:
        return 0
    repo = setup(Path(a.dir).expanduser(), login)
    stats = {"tried": 0, "submitted": 0}
    threads = [threading.Thread(target=work, args=(i, a, desk, repo, login, stats), daemon=True) for i in range(max(1, a.agents))]
    try:
        for t in threads:
            t.start(); time.sleep(2)
        while any(t.is_alive() for t in threads):
            time.sleep(1)
    except KeyboardInterrupt:
        say("setup", "stopping (agents already running may take a moment to exit)")
    say("setup", f"done: {stats['tried']} tried, {stats['submitted']} submitted. Leaderboard: {SITE}/leaderboard/")
    return 0


if __name__ == "__main__":
    sys.exit(main())
