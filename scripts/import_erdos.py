#!/usr/bin/env python3
"""Add the open Erdős problems that formal-conjectures does not cover yet.

  git clone --depth 1 https://github.com/teorth/erdosproblems /tmp/erdos
  python3 scripts/import_erdos.py /tmp/erdos

Uses only the metadata in data/problems.yaml (number, status, tags, prize), which is
Apache-2.0. The statements themselves live at erdosproblems.com and are linked, not copied.
Run after import_formal_conjectures.py.
"""
import json, re, shutil, subprocess, sys
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "catalog" / "erdos"
REPO = "https://github.com/teorth/erdosproblems"
OPEN = {"open", "falsifiable", "verifiable", "decidable", "not provable", "not disprovable", "independent"}
AREAS = [("Combinatorics", {"graph theory", "ramsey theory", "hypergraphs", "chromatic number", "combinatorics", "additive combinatorics",
                            "sidon sets", "cycles", "turan number", "planar graphs", "discrepancy", "arithmetic progressions"}),
         ("Geometry & Topology", {"geometry", "distances", "convex"}), ("Logic", {"set theory"}),
         ("Analysis & Dynamics", {"analysis", "polynomials", "iterated functions"}), ("Probability & Statistics", {"probability"}),
         ("Algebra", {"group theory", "algebra"})]


def main():
    src = Path(sys.argv[1]).resolve()
    commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=src, capture_output=True, text=True, check=True).stdout.strip()
    date = subprocess.run(["git", "log", "-1", "--format=%cs"], cwd=src, capture_output=True, text=True, check=True).stdout.strip()
    have = {re.sub(r"\D", "", f.stem) for f in (ROOT / "catalog" / "formal-conjectures" / "ErdosProblems").glob("*.json")}
    shutil.rmtree(OUT, ignore_errors=True); OUT.mkdir(parents=True)
    n = 0
    for p in yaml.safe_load((src / "data" / "problems.yaml").read_text(encoding="utf-8")):
        num, state = str(p["number"]), p["status"]["state"]
        if state not in OPEN or num in have:
            continue
        tags = p.get("tags", [])
        area = next((a for t in tags for a, ts in AREAS if t in ts), "Number Theory")
        prize = p.get("prize", "no")
        text = f"Erdős problem #{num}. The statement is at erdosproblems.com/{num}."
        if tags: text += " Topics: " + ", ".join(tags) + "."
        if prize and prize != "no": text += f" Erdős offered {prize} for it."
        if state != "open": text += f" Status there: {state}."
        key = f"erdos-{num}"
        entry = {"key": key, "source": "erdosproblems", "title": f"Erdős Problem {num}", "authors": [], "date": date, "category": ", ".join(tags),
                 "area": area, "subarea": "Erdős Problems", "abstract": "", "url": f"https://www.erdosproblems.com/{num}",
                 "origin": {"name": "the Erdős problems database (T. Bloom, T. Tao and contributors)", "license": "Apache-2.0 metadata", "url": f"{REPO}/blob/{commit}/data/problems.yaml"},
                 "problems": [{"id": f"{key}-01", "label": None, "attribution": "Erdős", "statement": text, "source_tex": "", "self_contained": False,
                               "well_known": False, "status": "open", "formal": "none", "novelty": "unchecked"}]}
        (OUT / f"{key}.json").write_text(json.dumps(entry, ensure_ascii=False, indent=1), encoding="utf-8"); n += 1
    (OUT / "NOTICE.md").write_text(f"Entries here use metadata from [{REPO}]({REPO}) at commit `{commit}` (Apache License 2.0).\nProblem statements are not copied; each entry links to erdosproblems.com.\n", encoding="utf-8")
    print(f"{n} open Erdős problems added at {commit[:8]}")


if __name__ == "__main__":
    main()
