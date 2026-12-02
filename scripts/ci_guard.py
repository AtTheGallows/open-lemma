#!/usr/bin/env python3
"""Checks run on every pull request before Lean is built.

  python3 scripts/ci_guard.py <base-sha>

Prints the problem modules touched since <base-sha> and writes two lists to $GITHUB_OUTPUT:
`modules` (folders with a Solution.lean, to build and check) and `statements` (folders that
only publish a statement, to build and cross-check). Exits 1 if the change breaks a rule:

  * an existing Statement.lean / StatementB.lean / Equivalence.lean / audit.json was modified
    or removed;
  * a problem folder contains a banned keyword (sorry, axiom, native_decide, custom syntax,
    metaprogramming...) or imports anything but Mathlib and its own folder;
  * problem.json or audit.json is missing, malformed, or does not match the folder or the catalog;
  * (pull requests from forks) files outside lean/Problems/ were changed, a statement was
    published without a solution, or the cross-check files of a statement were added.
"""
import json, os, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FROZEN = {"Statement.lean", "StatementB.lean", "Equivalence.lean", "audit.json"}
MAINTAINER_ONLY = {"StatementB.lean", "Equivalence.lean", "audit.json"}
BANNED = ["sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern", "macro",
          "macro_rules", "notation", "syntax", "elab", "elab_rules", "run_cmd", "run_elab", "run_meta",
          "initialize", "builtin_initialize", "skipKernelTC", "ofReduceBool", "reduceBool",
          # metaprogramming: a submission is a proof, it has no reason to run code while it compiles
          "by_elab", "run_tac", "eval_expr", "declare_syntax_cat", "opaque", "csimp", "infix", "infixl",
          "infixr", "prefix", "postfix", "binder_predicate", "term_elab", "command_elab", "tactic_elab"]
BANNED_RE = re.compile(r"(?<![\w.'])(" + "|".join(BANNED) + r")(?![\w'])|^\s*#\w+|\bLean\.(Elab|Meta|Environment|Compiler|Kernel|addDecl)\b|\bopen\s+(Lean|IO|System)\b|\bIO\.|set_option\s+(?!maxHeartbeats\b|maxRecDepth\b|synthInstance\.maxHeartbeats\b|linter\.)", re.M)
IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+(.+)$", re.M)
KINDS = {"proved", "disproved", "partial"}
EXAMPLES = {"A0000_00000_00", "A0000_00000_01"}
MAX_MODULES = 20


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
    key = pid.rsplit("-", 1)[0]
    for f in (ROOT / "catalog").rglob(f"{key}.json"):
        if any(p["id"] == pid for p in json.loads(f.read_text(encoding="utf-8"))["problems"]):
            return True
    return False


def check_lean_files(d: Path, m: str, errors: list) -> None:
    for f in sorted(d.rglob("*.lean")):
        src = strip_comments(f.read_text(encoding="utf-8"))
        rel = f.relative_to(ROOT)
        for hit in BANNED_RE.finditer(src):
            errors.append(f"{rel}: `{hit.group(0).strip()}` is not allowed")
        for line in IMPORT_RE.findall(src):
            for mod in line.split():
                own = mod.startswith(f"Problems.{m}.")
                if f.name in ("Statement.lean", "StatementB.lean"):
                    own = False  # a statement stands on Mathlib alone
                if not (mod == "Mathlib" or mod.startswith("Mathlib.") or own):
                    errors.append(f"{rel}: may only import Mathlib{'' if f.name.startswith('Statement') else ' and files of its own folder'} (imports {mod})")


def check_audit(d: Path, m: str, errors: list) -> None:
    """audit.json: what was done to trust the statement. Written by maintainers."""
    f = d / "audit.json"
    rel = f.relative_to(ROOT)
    try:
        a = json.loads(f.read_text(encoding="utf-8"))
    except json.JSONDecodeError as e:
        errors.append(f"{rel}: not valid JSON ({e})"); return
    pid = str(a.get("id", ""))
    if module_of(pid) != m:
        errors.append(f"{rel}: id {pid!r} does not match folder {m}")
    elif m not in EXAMPLES and not in_catalog(pid):
        errors.append(f"{rel}: problem {pid} is not in the catalog")
    if a.get("formal") not in ("single", "double"):
        errors.append(f"{rel}: \"formal\" must be \"single\" or \"double\"")
    if a.get("novelty") not in ("clear", "unchecked"):
        errors.append(f"{rel}: \"novelty\" must be \"clear\" or \"unchecked\"")
    both = (d / "StatementB.lean").exists() and (d / "Equivalence.lean").exists()
    if a.get("formal") == "double" and not both:
        errors.append(f"{rel}: \"formal\": \"double\" needs StatementB.lean and Equivalence.lean")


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
                errors.append(f"{path}: statements and their audit are frozen and cannot be changed in a submission")
            if fork and parts[3] in MAINTAINER_ONLY:
                errors.append(f"{path}: the cross-check of a statement is written by maintainers, remove it")
        else:
            outside.append(path)
    if fork and outside:
        errors.append("a submission may only touch lean/Problems/<Module>/; also changed: " + ", ".join(outside[:8]))
    if fork and len(modules) > MAX_MODULES:
        errors.append(f"at most {MAX_MODULES} problems per pull request ({len(modules)} here)")

    live = sorted(m for m in modules if (ROOT / "lean" / "Problems" / m).is_dir())
    solved, statements = [], []
    for m in live:
        d = ROOT / "lean" / "Problems" / m
        check_lean_files(d, m, errors)
        if not (d / "Statement.lean").exists():
            errors.append(f"lean/Problems/{m}/Statement.lean is missing")
        if (d / "audit.json").exists():
            check_audit(d, m, errors)
        pj = d / "problem.json"
        if not (d / "Solution.lean").exists() and not pj.exists():
            # A statement published for others to solve.
            statements.append(m)
            if fork:
                errors.append(f"lean/Problems/{m}: a submission needs Solution.lean and problem.json")
            elif not (d / "audit.json").exists():
                errors.append(f"lean/Problems/{m}/audit.json is missing")
            continue
        solved.append(m)
        if (d / "audit.json").exists():
            statements.append(m)
        for need in ("Solution.lean", "problem.json"):
            if not (d / need).exists():
                errors.append(f"lean/Problems/{m}/{need} is missing")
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
            elif m not in EXAMPLES and not in_catalog(pid):
                errors.append(f"{pj.relative_to(ROOT)}: problem {pid} is not in the catalog")
            if fork and (meta.get("accepted") or meta.get("authors") or meta.get("tier")):
                errors.append(f"{pj.relative_to(ROOT)}: \"accepted\", \"authors\" and \"tier\" are set by maintainers, remove them")

    for m in live:
        print(m)
    out = os.environ.get("GITHUB_OUTPUT")
    if out:
        with open(out, "a", encoding="utf-8") as fh:
            fh.write("modules=" + " ".join(solved) + "\n")
            fh.write("statements=" + " ".join(statements) + "\n")
    for e in errors:
        print(f"::error::{e}")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
