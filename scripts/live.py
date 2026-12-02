#!/usr/bin/env python3
"""Publish a live attack to the site's /live/ page.

The page reads one small file, live.json, from the `live` branch of this repository.
Pushing to that branch does not rebuild the site, so it can be updated every few minutes.

  python scripts/live.py start 2607.22297-01
  python scripts/live.py step "Searching for a counterexample with p = 7" --phase search --tried 1200
  python scripts/live.py step "Lean file compiles" --phase lean --lean ok
  python scripts/live.py stop --outcome disproved        # proved | disproved | stopped

Everything written here is public. The script refuses file paths, URLs and anything that looks
like a key, and keeps each step to one short line. Standard library only; needs git.
"""
import argparse, datetime, json, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TREE = os.path.join(ROOT, ".live")
FILE = os.path.join(TREE, "live.json")
PHASES = ["read", "search", "formalize", "lean", "check", "done"]
LEAN = ["none", "compiling", "error", "ok"]
KEEP = 60  # steps kept in the file


def git(*a, cwd=ROOT, check=True):
    r = subprocess.run(["git", *a], cwd=cwd, capture_output=True, text=True)
    if check and r.returncode:
        sys.exit("git %s: %s" % (" ".join(a), (r.stderr or r.stdout).strip()))
    return r.stdout.strip()


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def tree():
    """A second checkout of the repository on the `live` branch, in .live/ (ignored by git)."""
    if os.path.exists(os.path.join(TREE, ".git")):
        git("pull", "-q", "--rebase", "origin", "live", cwd=TREE, check=False)
        return
    git("fetch", "-q", "origin", "live", check=False)
    if git("ls-remote", "--heads", "origin", "live"):
        git("worktree", "add", "-q", "-B", "live", TREE, "origin/live")
    else:
        git("worktree", "add", "-q", "--detach", TREE)
        git("checkout", "-q", "--orphan", "live", cwd=TREE)
        git("rm", "-rfq", ".", cwd=TREE, check=False)


def clean(text):
    t = " ".join(str(text).split())
    if re.search(r"[A-Za-z]:\\|\\\\[A-Za-z]|(?:^|\s)[~.]?/[\w.-]+/|https?://|www\.", t):
        sys.exit("refused: the step looks like it has a file path or a URL in it. Everything here is public.")
    if re.search(r"(?i)\b(?:sk|ghp|gho|github_pat|xox[abp])[-_][A-Za-z0-9_-]{12,}|api[_-]?key|password|token\s*[:=]", t):
        sys.exit("refused: the step looks like it has a credential in it.")
    return t[:220]


def load():
    try:
        with open(FILE, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {"v": 1, "active": False}


def save(d, msg):
    d["updated"] = now()
    with open(FILE, "w", encoding="utf-8") as f:
        json.dump(d, f, ensure_ascii=False, indent=1)
        f.write("\n")
    git("add", "live.json", cwd=TREE)
    if not git("status", "--porcelain", cwd=TREE):
        return
    git("commit", "-qm", msg, cwd=TREE)
    for _ in range(3):
        if subprocess.run(["git", "push", "-q", "origin", "live"], cwd=TREE).returncode == 0:
            return
        git("pull", "-q", "--rebase", "origin", "live", cwd=TREE, check=False)
    sys.exit("could not push the live branch")


def main():
    ap = argparse.ArgumentParser(description="Publish a live attack to the /live/ page.")
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("start"); s.add_argument("problem", help="problem id as shown on the site, e.g. 2607.22297-01")
    s = sub.add_parser("step"); s.add_argument("text"); s.add_argument("--phase", choices=PHASES)
    s.add_argument("--lean", choices=LEAN); s.add_argument("--tried", type=int, help="cases tried so far")
    s = sub.add_parser("stop"); s.add_argument("--outcome", choices=["proved", "disproved", "stopped"], default="stopped")
    sub.add_parser("status")
    a = ap.parse_args()
    tree()
    d = load()
    if a.cmd == "status":
        print(json.dumps(d, ensure_ascii=False, indent=1)); return
    if a.cmd == "start":
        if not re.fullmatch(r"[A-Za-z0-9._-]{3,80}", a.problem):
            sys.exit("that does not look like a problem id")
        d = {"v": 1, "active": True, "problem": a.problem, "started": now(), "phase": "read", "lean": "none", "tried": 0, "outcome": None,
             "steps": [{"t": now(), "phase": "read", "text": "Attack started"}]}
        save(d, "live: start " + a.problem); return
    if not d.get("active"):
        sys.exit("no attack is running; use start first")
    if a.cmd == "step":
        if a.phase: d["phase"] = a.phase
        if a.lean: d["lean"] = a.lean
        if a.tried is not None: d["tried"] = max(0, a.tried)
        d["steps"] = (d.get("steps") or []) + [{"t": now(), "phase": d["phase"], "text": clean(a.text)}]
        d["count"] = d.get("count", len(d["steps"]) - 1) + 1
        d["steps"] = d["steps"][-KEEP:]
        save(d, "live: step"); return
    if a.cmd == "stop":
        d["active"] = False; d["outcome"] = a.outcome; d["ended"] = now(); d["phase"] = "done"
        d["steps"] = (d.get("steps") or [])[-KEEP:] + [{"t": now(), "phase": "done", "text": {"proved": "Proved in Lean", "disproved": "Disproved in Lean", "stopped": "Attack stopped"}[a.outcome]}]
        save(d, "live: stop")


if __name__ == "__main__":
    main()
