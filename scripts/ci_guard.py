#!/usr/bin/env python3
"""Checks run on every pull request before Lean is built.

  python3 scripts/ci_guard.py <base-sha>

Prints the problem modules touched since <base-sha> (one per line, also written to
$GITHUB_OUTPUT as `modules`) and exits 1 if the change breaks a rule:

  * an existing Statement.lean / StatementB.lean / Equivalence.lean was modified or removed;
  * a problem folder contains a banned keyword (sorry, axiom, native_decide, custom syntax...);
  * problem.json is missing, malformed, or does not match the folder or the catalog;
  * (pull requests from forks) files outside lean/Problems/ were changed.
"""
import json, os, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FROZEN = {"Statement.lean", "StatementB.lean", "Equivalence.lean"}
BANNED = ["sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern", "macro",
          "macro_rules", "notation", "syntax", "elab", "elab_rules", "run_cmd", "run_elab", "run_meta",
          "initialize", "builtin_initialize", "skipKernelTC", "ofReduceBool", "reduceBool"]
BANNED_RE = re.compile(r"(?<![\w.'])(" + "|".join(BANNED) + r")(?![\w'])|#eval")
KINDS = {"proved", "disproved", "partial"}
EXAMPLE = "A0000_00000_00"


def strip_comments(src: str) -> str:
    out, i, depth = [], 0, 0
    while i < len(src):
        if src.startswith("/-", i):
            depth += 1; i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1; i += 2
        elif depth:
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i); i = len(src) if j < 0 else j
        else:
            out.append(src[i]); i += 1
    return "".join(out)


def module_of(pid: str) -> str:
    return "A" + pid.replace(".", "_").replace("-", "_")


def in_catalog(pid: str) -> bool:
    arxiv = pid.rsplit("-", 1)[0]
    f = ROOT / "catalog" / "papers" / arxiv[:4] / f"{arxiv}.json"
    if not f.exists():
        return False
    return any(p["id"] == pid for p in json.loads(f.read_text(encoding="utf-8"))["problems"])


def main() -> int:
    base = sys.argv[1] if len(sys.argv) > 1 else "HEAD~1"
    fork = os.environ.get("IS_FORK", "false") == "true"
    diff = subprocess.run(["git", "diff", "--name-status", "--no-renames", f"{base}...HEAD"], cwd=ROOT,
                          capture_output=True, text=True, check=True).stdout.splitlines()
    errors, modules, outside = [], set(), []
    for line in diff:
        status, path = line.split("\t", 1)
        parts = Path(path).parts
        if len(parts) >= 4 and parts[:2] == ("lean", "Problems"):
            modules.add(parts[2])
            if parts[3] in FROZEN and status != "A":
                errors.append(f"{path}: existing statements are frozen and cannot be changed in a submission")
        else:
            outside.append(path)
    if fork and outside:
        errors.append("a submission may only touch lean/Problems/<Module>/; also changed: " + ", ".join(outside[:8]))

    live = sorted(m for m in modules if (ROOT / "lean" / "Problems" / m).is_dir())
    for m in live:
        d = ROOT / "lean" / "Problems" / m
        for need in ("Statement.lean", "Solution.lean", "problem.json"):
            if not (d / need).exists():
                errors.append(f"lean/Problems/{m}/{need} is missing")
        for f in sorted(d.rglob("*.lean")):
            for hit in BANNED_RE.finditer(strip_comments(f.read_text(encoding="utf-8"))):
                errors.append(f"{f.relative_to(ROOT)}: `{hit.group(0)}` is not allowed")
        pj = d / "problem.json"
        if pj.exists():
            try:
                meta = json.loads(pj.read_text(encoding="utf-8"))
            except json.JSONDecodeError as e:
                errors.append(f"{pj.relative_to(ROOT)}: not valid JSON ({e})"); continue
            for key in ("id", "kind", "summary", "solver", "agent"):
                if not isinstance(meta.get(key), str) or not meta[key].strip():
                    errors.append(f"{pj.relative_to(ROOT)}: \"{key}\" is required")
            if meta.get("kind") not in KINDS:
                errors.append(f"{pj.relative_to(ROOT)}: \"kind\" must be one of {sorted(KINDS)}")
            pid = str(meta.get("id", ""))
            if module_of(pid) != m:
                errors.append(f"{pj.relative_to(ROOT)}: id {pid!r} does not match folder {m} (expected {module_of(pid)})")
            elif m != EXAMPLE and not in_catalog(pid):
                errors.append(f"{pj.relative_to(ROOT)}: problem {pid} is not in the catalog")
            if fork and meta.get("accepted"):
                errors.append(f"{pj.relative_to(ROOT)}: \"accepted\" is set by maintainers, remove it")

    for m in live:
        print(m)
    out = os.environ.get("GITHUB_OUTPUT")
    if out:
        with open(out, "a", encoding="utf-8") as fh:
            fh.write("modules=" + " ".join(live) + "\n")
    for e in errors:
        print(f"::error::{e}")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
