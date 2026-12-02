#!/usr/bin/env python3
"""Import open problems from google-deepmind/formal-conjectures (Apache-2.0).

  git clone --depth 1 https://github.com/google-deepmind/formal-conjectures /tmp/fc
  python3 scripts/import_formal_conjectures.py /tmp/fc

Every theorem tagged `@[category research open ...]` without a `formal_proof` becomes one
problem under catalog/formal-conjectures/. The informal text is the theorem's docstring and
the Lean statement is copied verbatim, with a link back to the exact commit.
"""
import json, re, shutil, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "catalog" / "formal-conjectures"
REPO = "https://github.com/google-deepmind/formal-conjectures"

COLLECTIONS = {
    "ErdosProblems": "Erdős Problems", "GreensOpenProblems": "Green's Open Problems", "Wikipedia": "Classic Conjectures",
    "OEIS": "OEIS Conjectures", "Arxiv": "Formalized Papers", "Paper": "Formalized Papers", "Books": "Problems from Books",
    "HilbertProblems": "Classic Conjectures", "Millennium": "Classic Conjectures", "Kourovka": "Kourovka Notebook",
    "Mathoverflow": "MathOverflow", "OpenQuantumProblems": "Open Quantum Problems", "OptimizationConstants": "Optimization Constants",
    "LittProblems": "Classic Conjectures", "Other": "Classic Conjectures", "Subsets": "Classic Conjectures",
    "WrittenOnTheWallII": "Written on the Wall II",
}
WELL_KNOWN = {"Wikipedia", "HilbertProblems", "Millennium"}


def area_of(ams):
    for a in ams:
        if a == 5: return "Combinatorics"
        if a == 11: return "Number Theory"
        if a == 14: return "Algebraic Geometry"
        if a == 3: return "Logic"
        if a in (6, 8, 12, 13, 15, 16, 17, 18, 19, 20, 22): return "Algebra"
        if a in (51, 52, 53, 54, 55, 57, 58): return "Geometry & Topology"
        if a in (60, 62): return "Probability & Statistics"
        if a in (68, 90, 91, 93, 94): return "Computer Science"
        if a in (70, 76, 81, 82, 83, 85): return "Mathematical Physics"
        if 26 <= a <= 49 or a == 65: return "Analysis & Dynamics"
    return "Number Theory"


def clean_doc(d):
    d = re.sub(r"^\s*/--\s*|\s*-/\s*$", "", d)
    d = re.sub(r"\[([^\]]+)\]\((https?://[^)]+)\)", r"\1", d)
    return d.strip()


def main():
    src = Path(sys.argv[1]).resolve()
    commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=src, capture_output=True, text=True, check=True).stdout.strip()
    date = subprocess.run(["git", "log", "-1", "--format=%cs"], cwd=src, capture_output=True, text=True, check=True).stdout.strip()
    shutil.rmtree(OUT, ignore_errors=True)
    n_files = n_probs = 0
    attr = re.compile(r"@\[category research open([^\]]*)\]\s*\n", re.S)
    for f in sorted((src / "FormalConjectures").rglob("*.lean")):
        text = f.read_text(encoding="utf-8")
        rel = f.relative_to(src).as_posix()
        coll = f.relative_to(src / "FormalConjectures").parts[0]
        head = re.search(r"/-!\s*\n?#\s*(.+?)\n(.*?)-/", text, re.S)
        title = re.sub(r"[*`]", "", head.group(1)).strip() if head else f.stem
        refs = re.findall(r"\((https?://[^)\s]+)\)", head.group(2)) if head else []
        problems, ams_all = [], []
        for m in attr.finditer(text):
            if "formal_proof" in m.group(1):
                continue
            rest = text[m.end():]
            dm = re.match(r"\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+(\S+)", rest)
            if not dm:
                continue
            end = re.search(r":=\s*(?:by\s*)?\n?\s*sorry", rest)
            lean = rest[: end.start()].rstrip() if end else rest.split("\n\n")[0]
            before = text[: m.start()]
            before = re.sub(r"(?:set_option[^\n]*\bin\s*\n)+\s*$", "", before)
            doc = re.search(r"/--((?:(?!/--).)*?)-/\s*$", before, re.S)
            ns = re.findall(r"^namespace\s+(\S+)", before, re.M)
            ams = [int(x) for x in re.findall(r"\b(\d+)\b", m.group(1).split("AMS")[-1])] if "AMS" in m.group(1) else []
            ams_all += ams
            line = text.count("\n", 0, m.end()) + 1
            name = dm.group(1)
            problems.append({
                "label": (ns[-1] + "." if ns else "") + name,
                "attribution": None,
                "statement": clean_doc(doc.group(0)) if doc else f"See the Lean statement `{name}`.",
                "source_tex": "",
                "lean": lean.strip(),
                "lean_url": f"{REPO}/blob/{commit}/{rel}#L{line}",
                "self_contained": True,
                "well_known": coll in WELL_KNOWN,
                "status": "open", "formal": "single", "novelty": "unchecked",
            })
        if not problems:
            continue
        key = "fc-" + re.sub(r"[^a-z0-9]+", "-", f.relative_to(src / "FormalConjectures").with_suffix("").as_posix().lower()).strip("-")
        for i, p in enumerate(problems, 1):
            p["id"] = f"{key}-{i:02d}"
            problems[i - 1] = {"id": p.pop("id"), **p}
        entry = {
            "key": key, "source": "formal-conjectures", "title": title, "authors": [], "date": date,
            "category": "AMS " + " ".join(str(a) for a in sorted(set(ams_all))) if ams_all else "",
            "area": area_of(ams_all), "subarea": COLLECTIONS.get(coll, coll), "abstract": "",
            "url": refs[0] if refs else f"{REPO}/blob/{commit}/{rel}",
            "origin": {"name": "formal-conjectures (Google DeepMind)", "license": "Apache-2.0", "url": f"{REPO}/blob/{commit}/{rel}"},
            "problems": problems,
        }
        d = OUT / coll
        d.mkdir(parents=True, exist_ok=True)
        (d / f"{key}.json").write_text(json.dumps(entry, ensure_ascii=False, indent=1), encoding="utf-8")
        n_files += 1; n_probs += len(problems)
    (OUT / "NOTICE.md").write_text(
        f"Problems in this folder are derived from [formal-conjectures]({REPO}) at commit `{commit}`,\n"
        "Copyright 2025 The Formal Conjectures Authors, licensed under the Apache License 2.0\n"
        "(https://www.apache.org/licenses/LICENSE-2.0). Docstrings and Lean statements are copied verbatim;\n"
        "titles, areas and identifiers were added here.\n", encoding="utf-8")
    print(f"{n_probs} open problems from {n_files} files at {commit[:8]}")


if __name__ == "__main__":
    main()
