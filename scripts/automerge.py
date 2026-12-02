#!/usr/bin/env python3
"""Merges a submission on its own once the Lean workflow has passed.

Runs from the default branch (never from the pull request), started by automerge.yml when a
run of the Lean workflow finishes. It trusts nothing the pull request says about itself and
checks again, through the GitHub API, that

  * the pull request is open, comes from the commit that was checked, and has no conflicts;
  * it only ADDS files, all of them under lean/Problems/<Module>/, and none of them is a
    statement or its audit;
  * every <Module> it touches already has a published statement on the default branch
    (Statement.lean and audit.json) and no solution yet: the first proof that passes wins;
  * "solver" in problem.json is the GitHub login that opened the pull request.

Anything else is left for a maintainer, with a comment that says why.

  GH_TOKEN=... python3 scripts/automerge.py <owner/repo> <head-sha> <head-owner/repo>
"""
import json, re, subprocess, sys

PATH_RE = re.compile(r"^lean/Problems/([A-Za-z0-9_]+)/([A-Za-z0-9_]+\.lean|problem\.json)$")
FROZEN = {"Statement.lean", "StatementB.lean", "Equivalence.lean", "audit.json"}
FOOTER = "\n\n---\n_Automatic check by the Closed Math merge bot._"


def api(*args: str, raw: bool = False):
    r = subprocess.run(["gh", "api", *args], capture_output=True, text=True)
    if r.returncode != 0:
        return None
    return r.stdout if raw else json.loads(r.stdout or "null")


def exists(repo: str, path: str, ref: str) -> bool:
    return api(f"repos/{repo}/contents/{path}?ref={ref}") is not None


def main() -> int:
    repo, sha, head_repo = sys.argv[1:4]
    base = api(f"repos/{repo}")["default_branch"]
    pulls = []
    for page in range(1, 11):
        chunk = api(f"repos/{repo}/pulls?state=open&base={base}&per_page=100&page={page}") or []
        pulls += chunk
        if len(chunk) < 100:
            break
    pr = next((p for p in pulls if p["head"]["sha"] == sha and p["head"]["repo"]
               and p["head"]["repo"]["full_name"].lower() == head_repo.lower()), None)
    if not pr:
        print("no open pull request for this commit; nothing to do")
        return 0
    n, author = pr["number"], pr["user"]["login"]

    def leave(reason: str) -> int:
        print(f"#{n}: left for a maintainer: {reason}")
        api("-X", "POST", f"repos/{repo}/issues/{n}/comments", "-f",
            f"body=Lean accepted this proof. It was not merged automatically: {reason}. A maintainer will look at it.{FOOTER}")
        return 0

    if pr.get("draft"):
        print(f"#{n}: draft, skipped")
        return 0
    files = []
    for page in range(1, 4):
        chunk = api(f"repos/{repo}/pulls/{n}/files?per_page=100&page={page}") or []
        files += chunk
        if len(chunk) < 100:
            break
    if not files or len(files) >= 300:
        return leave("the list of changed files could not be read in full")
    modules = {}
    for f in files:
        m = PATH_RE.match(f["filename"])
        if not m:
            return leave(f"it changes `{f['filename']}`, outside a problem folder")
        if f["status"] != "added":
            return leave(f"it modifies an existing file, `{f['filename']}`")
        if m.group(2) in FROZEN:
            return leave(f"it adds `{f['filename']}`; statements with an automatic merge are published by maintainers")
        modules.setdefault(m.group(1), set()).add(m.group(2))
    for m, names in sorted(modules.items()):
        d = f"lean/Problems/{m}"
        if not {"Solution.lean", "problem.json"} <= names:
            return leave(f"`{d}` needs both Solution.lean and problem.json")
        if not (exists(repo, f"{d}/Statement.lean", base) and exists(repo, f"{d}/audit.json", base)):
            return leave(f"`{m}` has no published statement yet, so its statement has to be cross-checked first")
        if exists(repo, f"{d}/Solution.lean", base) or exists(repo, f"{d}/problem.json", base):
            return leave(f"`{m}` already has a merged solution")
        raw = api("-H", "Accept: application/vnd.github.raw", f"repos/{head_repo}/contents/{d}/problem.json?ref={sha}", raw=True)
        try:
            meta = json.loads(raw or "")
        except json.JSONDecodeError:
            return leave(f"`{d}/problem.json` could not be read")
        if str(meta.get("solver", "")).lower() != author.lower():
            return leave(f"\"solver\" in `{d}/problem.json` is {meta.get('solver')!r}, but the pull request was opened by {author}")
        if meta.get("accepted") or meta.get("authors") or meta.get("tier"):
            return leave(f"`{d}/problem.json` sets fields that only maintainers set")

    fresh = api(f"repos/{repo}/pulls/{n}")
    if not fresh or fresh["state"] != "open" or fresh["head"]["sha"] != sha:
        print(f"#{n}: changed since it was checked; the next run will handle it")
        return 0
    if fresh.get("mergeable") is False:
        return leave("it conflicts with the default branch (someone may have solved the same problem first)")
    title = f"{', '.join(sorted(modules))}: solved by {author} (#{n})"
    done = api("-X", "PUT", f"repos/{repo}/pulls/{n}/merge", "-f", "merge_method=squash", "-f", f"sha={sha}",
               "-f", f"commit_title={title[:240]}")
    if not done or not done.get("merged"):
        return leave("GitHub refused the merge")
    print(f"#{n}: merged ({', '.join(sorted(modules))})")
    api("-X", "POST", f"repos/{repo}/issues/{n}/comments", "-f",
        f"body=Merged. Lean checked the proof against the published statement and its axioms. "
        f"It will show on the site and the leaderboard within a few minutes, credited to @{author}.{FOOTER}")
    # A merge made with the workflow token does not start other workflows, so the site is rebuilt explicitly.
    api("-X", "POST", f"repos/{repo}/actions/workflows/site.yml/dispatches", "-f", f"ref={base}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
