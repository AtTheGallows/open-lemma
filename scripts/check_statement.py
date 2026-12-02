#!/usr/bin/env python3
"""Cross-check of a published statement. Run from lean/ after the Mathlib cache is in place.

  python3 ../scripts/check_statement.py <Module> [<Module> ...]

For each lean/Problems/<Module>/ it checks that

  * Statement.lean builds, holds no theorem and defines `Problems.<Module>.statement : Prop`;
  * if audit.json says "formal": "double": StatementB.lean builds and defines
    `Problems.<Module>.B.statement : Prop`, and Equivalence.lean proves
        theorem equivalence : statement ↔ B.statement
    with exactly that type and no axiom beyond propext, Classical.choice and Quot.sound.

The type is checked by Lean itself (an `example` that must typecheck), not by reading the source.
"""
import json, re, subprocess, sys
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(args: list) -> tuple:
    r = subprocess.run(args, cwd=LEAN, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def lean_snippet(name: str, text: str) -> tuple:
    tmp = LEAN / f"_Check_{name}.lean"
    tmp.write_text(text, encoding="utf-8")
    try:
        return run(["lake", "env", "lean", tmp.name])
    finally:
        tmp.unlink(missing_ok=True)


def check(m: str) -> list:
    d = LEAN / "Problems" / m
    errors = []
    audit = json.loads((d / "audit.json").read_text(encoding="utf-8")) if (d / "audit.json").exists() else {}
    files = ["Statement"] + (["StatementB"] if (d / "StatementB.lean").exists() else [])
    for name in files:
        src = (d / f"{name}.lean").read_text(encoding="utf-8")
        if re.search(r"^\s*(theorem|lemma|example|instance)\b", src, re.M):
            errors.append(f"{name}.lean must only hold definitions")
        code, out = run(["lake", "build", f"Problems.{m}.{name}"])
        if code != 0:
            errors.append(f"{name}.lean does not build:\n{out[-1500:]}")
            return errors
    ns = f"Problems.{m}"
    code, out = lean_snippet(m, f"import {ns}.Statement\nexample : Prop := {ns}.statement\n")
    if code != 0 or re.search(r"(^|\s)error:", out):
        errors.append(f"{ns}.statement is not a Prop:\n{out[-800:]}")
    if audit.get("formal") != "double":
        return errors
    code, out = run(["lake", "build", f"{ns}.Equivalence"])
    if code != 0:
        errors.append(f"Equivalence.lean does not build:\n{out[-1500:]}")
        return errors
    code, out = lean_snippet(m, f"import {ns}.Equivalence\n"
                                f"example : {ns}.statement ↔ {ns}.B.statement := {ns}.equivalence\n"
                                f"#print axioms {ns}.equivalence\n")
    if code != 0 or re.search(r"(^|\s)error:", out):
        errors.append(f"`equivalence` is not a proof of `statement ↔ B.statement`:\n{out[-800:]}")
        return errors
    hit = re.search(r"depends on axioms: \[([^\]]*)\]", out)
    axioms = {a.strip() for a in hit.group(1).split(",")} if hit else set()
    if not hit and "does not depend on any axioms" not in out:
        errors.append(f"could not read the axioms of `equivalence`:\n{out[-800:]}")
    elif axioms - ALLOWED:
        errors.append(f"`equivalence` depends on axioms that are not allowed: {sorted(axioms - ALLOWED)}")
    return errors


def main() -> int:
    bad = 0
    for m in sys.argv[1:]:
        errors = check(m)
        for e in errors:
            print(f"::error::lean/Problems/{m}: {e}")
        print(f"{'FAIL' if errors else 'OK'}: {m}")
        bad += bool(errors)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
