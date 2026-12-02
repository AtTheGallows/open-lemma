#!/usr/bin/env python3
"""Import a bulk export of open problems (OEIS comments, Wikipedia's list of unsolved problems, arXiv papers).

    python3 scripts/import_bulk.py <export.jsonl>

Each input line is one problem: {"id", "src": {"fuente", "titulo", "autores", "fecha", "categoria", "url", ...}, "raw"}.
Only the source metadata and the original text are read. Output:
    catalog/oeis/oeis.jsonl            one line per sequence      (text: CC BY-SA 4.0, OEIS Foundation)
    catalog/wikipedia/wikipedia.jsonl  one line per problem       (text: CC BY-SA 4.0, Wikipedia contributors)
    catalog/papers/<yymm>/<id>.json    one file per new arXiv paper
"""
import collections, json, os, re, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
OEIS_ORIGIN = {"name": "The On-Line Encyclopedia of Integer Sequences (OEIS)", "license": "CC BY-SA 4.0"}
WP_ORIGIN = {"name": "Wikipedia, List of unsolved problems in mathematics", "license": "CC BY-SA 4.0",
             "url": "https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics"}

# First matching rule wins. (area, subfield, pattern over the sequence name)
OEIS_RULES = [
    ("Computer Science", "OEIS: Cellular Automata", r"cellular automat|\brule \d+|celled|turing machine|game of life"),
    ("Geometry & Topology", "OEIS: Tilings & Lattices", r"tiling|coordination sequence|lattice|polyomino|polygon|polyhedr|packing|\bnet\b|tessellat|crystal"),
    ("Combinatorics", "OEIS: Graphs & Trees", r"graph|\btrees?\b|vertices|vertex|edges?\b|clique|chromatic|hamiltonian|matching"),
    ("Combinatorics", "OEIS: Permutations & Words", r"permutation|\bwords?\b|pattern|avoid|lexicographic|string|necklace|derangement"),
    ("Combinatorics", "OEIS: Partitions & Compositions", r"partition|composition|\bparts\b|young tableau|plane partition"),
    ("Number Theory", "OEIS: Primes", r"prime|semiprime|composite|goldbach|twin"),
    ("Number Theory", "OEIS: Divisors & Arithmetic Functions", r"divisor|sigma|\bphi\b|totient|\btau\b|moebius|mobius|\bgcd\b|\blcm\b|squarefree|perfect number|abundant|aliquot"),
    ("Number Theory", "OEIS: Digits & Bases", r"digit|decimal|binary|\bbase\b|palindrom|ternary|reversal|concatenat"),
    ("Number Theory", "OEIS: Diophantine & Representations", r"solution|representation|sum of (two|three|four|\d+) |squares|cubes|x\^2|y\^2|diophant|pythagor|egyptian"),
    ("Combinatorics", "OEIS: Arrays & Triangles", r"triangle|array|read by rows|antidiagonal|matrix|matrices|determinant"),
    ("Analysis & Dynamics", "OEIS: Iterations & Trajectories", r"iterat|trajectory|collatz|3x\+1|\borbit|\bmap\b|starting (at|with|from)"),
    ("Number Theory", "OEIS: Recurrences & Generating Functions", r"g\.f\.|generating function|expansion of|recurrence|fibonacci|lucas|binomial|coefficient|continued fraction|catalan|bernoulli|a\(n\) ?= ?"),
]
OEIS_DEFAULT = ("Number Theory", "OEIS: Other Sequences")

WP_AREA = {
    "Algebra": "Algebra", "Group theory": "Algebra", "Representation theory": "Algebra",
    "Analysis": "Analysis & Dynamics", "Dynamical systems": "Analysis & Dynamics",
    "Combinatorics": "Combinatorics", "Combinatorial games": "Combinatorics", "Ramsey theory": "Combinatorics", "Graph theory": "Combinatorics",
    "Algebraic graph theory": "Combinatorics", "Games on graphs": "Combinatorics", "Graph coloring and labeling": "Combinatorics",
    "Graph drawing and embedding": "Combinatorics", "Restriction of graph parameters": "Combinatorics", "Subgraphs": "Combinatorics",
    "Word-representation of graphs": "Combinatorics", "Miscellaneous graph theory": "Combinatorics",
    "Games with imperfect information": "Computer Science", "Game theory": "Computer Science", "Theoretical computer science": "Computer Science",
    "Algebraic geometry": "Algebraic Geometry",
    "Covering and packing": "Geometry & Topology", "Differential geometry": "Geometry & Topology", "Discrete geometry": "Geometry & Topology",
    "Euclidean geometry": "Geometry & Topology", "Non-Euclidean geometry": "Geometry & Topology", "Topology": "Geometry & Topology", "Geometry": "Geometry & Topology",
    "Model theory and formal languages": "Logic", "Set theory": "Logic", "Probability theory": "Probability & Statistics",
    "General": "Number Theory", "Additive number theory": "Number Theory", "Algebraic number theory": "Number Theory", "Analytic number theory": "Number Theory",
    "Arithmetic geometry": "Number Theory", "Computational number theory": "Number Theory",
    "Diophantine approximation and transcendental number theory": "Number Theory", "Diophantine equations": "Number Theory",
    "Prime numbers": "Number Theory", "Number theory": "Number Theory",
}
WP_SKIP = {"See also", "Notebooks"}
MILLENNIUM = [("birch", "Number Theory"), ("riemann", "Number Theory"), ("hodge", "Algebraic Geometry"), ("navier", "Analysis & Dynamics"),
              ("p versus np", "Computer Science"), ("yang", "Mathematical Physics"), ("poincar", "Geometry & Topology")]

ARXIV_CAT = {
    "math.QA": ("Algebra", "Quantum Algebra"), "math.FA": ("Analysis & Dynamics", "Functional Analysis"), "math.DG": ("Geometry & Topology", "Differential Geometry"),
    "math.CV": ("Analysis & Dynamics", "Complex Variables"), "math-ph": ("Mathematical Physics", "Mathematical Physics"), "math.AP": ("Analysis & Dynamics", "Partial Differential Equations"),
    "cs.AI": ("Computer Science", "Learning Theory"), "cs.LG": ("Computer Science", "Learning Theory"), "math.ST": ("Probability & Statistics", "Statistics"),
    "cs.CC": ("Computer Science", "Complexity"), "math.NA": ("Computer Science", "Numerical Analysis"), "math.DS": ("Analysis & Dynamics", "Dynamical Systems"),
    "math.SP": ("Analysis & Dynamics", "Spectral Theory"), "math.LO": ("Logic", "Logic & Model Theory"), "math.AG": ("Algebraic Geometry", "General Algebraic Geometry"),
    "math.AT": ("Geometry & Topology", "Algebraic Topology"), "math.GT": ("Geometry & Topology", "Geometric Topology"), "math.GR": ("Algebra", "Group Theory"),
    "math.GM": ("Number Theory", "Other Number Theory"), "cs.DS": ("Computer Science", "Algorithms"), "math.RA": ("Algebra", "Rings & Algebras"),
    "math.CA": ("Analysis & Dynamics", "Classical Analysis"), "math.CO": ("Combinatorics", "Other Combinatorics"), "math.AC": ("Algebra", "Commutative Algebra"),
    "math.PR": ("Probability & Statistics", "Probability"), "quant-ph": ("Mathematical Physics", "Quantum Information"), "hep-th": ("Mathematical Physics", "Mathematical Physics"),
    "math.NT": ("Number Theory", "Other Number Theory"), "math.RT": ("Algebra", "Representation Theory"), "math.MG": ("Geometry & Topology", "Metric & Discrete Geometry"),
    "math.OC": ("Computer Science", "Optimization"), "cs.IT": ("Computer Science", "Information & Coding Theory"), "math.IT": ("Computer Science", "Information & Coding Theory"),
}
SIG = re.compile(r"\s*[-–—]\s*_([^_]{2,60})_,?\s*((?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*\.? \d{1,2},? \d{4})?\s*$")


def problem(pid, statement, attribution=None, label=None, source_tex=None, well_known=False):
    return {"id": pid, "label": label, "attribution": attribution, "statement": statement, "source_tex": source_tex,
            "self_contained": False, "well_known": well_known, "status": "open", "formal": "none", "novelty": "unchecked"}


def main(path):
    have = set()
    for d, _, fs in os.walk(os.path.join(ROOT, "catalog", "papers")):  # papers written by an earlier run of this script are rebuilt
        have.update(f[:-5] for f in fs if f.endswith(".json") and not json.load(open(os.path.join(d, f), encoding="utf8")).get("bulk"))
    oeis, wiki, arxiv = collections.OrderedDict(), [], collections.OrderedDict()
    for line in open(path, encoding="utf8"):
        if not line.strip(): continue
        e = json.loads(line); s = e["src"]; raw = (e.get("raw") or "").strip(); src = s.get("fuente")
        if e.get("retirada") or not raw: continue
        if src == "oeis":
            a = s["oeis"]; name = s["titulo"].strip()
            p = oeis.get(a)
            if p is None:
                area, sub = next(((x, y) for x, y, rx in OEIS_RULES if re.search(rx, name, re.I)), OEIS_DEFAULT)
                p = oeis[a] = {"key": "oeis-" + a, "source": "oeis", "title": f"{a}: {name}", "authors": [], "date": s["fecha"], "category": "OEIS",
                               "area": area, "subarea": sub, "abstract": "", "url": s["url"], "origin": dict(OEIS_ORIGIN, url=s["url"]), "problems": []}
            m = SIG.search(raw); who = m.group(1).strip() if m else None
            text = raw[:m.start()].strip() if m else raw
            if re.search(r"(\(Start\)|:|\bdefine|\bholds|,)\s*$", text) or len(text) < 20 or re.match(r"proof\b", text, re.I): continue  # the comment was cut before its content
            if not who:
                m2 = re.search(r"_([A-Z][^_]{2,50})_", text); who = m2.group(1).strip() if m2 else None
            text = re.sub(r"_([A-Z][^_]{2,50})_", r"\1", text)
            p["problems"].append(problem(f"oeis-{a}-{e['id'].rsplit('-', 1)[1]}", f"**{a}.** {name}\n\n{text}", attribution=who, source_tex=raw))
        elif src == "wikipedia":
            cat = s["categoria"]
            if cat in WP_SKIP: continue
            title = s["titulo"].strip(); title = title[0].upper() + title[1:]
            area = WP_AREA.get(cat) or next((a for k, a in MILLENNIUM if k in title.lower()), "Number Theory")
            text = raw if raw.lower() != title.lower() else f"{title}. The statement is in the linked Wikipedia article."
            key = e["id"]
            wiki.append({"key": key, "source": "wikipedia", "title": title, "authors": [], "date": s["fecha"], "category": cat, "area": area,
                         "subarea": "Wikipedia: Unsolved Problems", "abstract": "", "url": s["url"], "origin": WP_ORIGIN,
                         "problems": [problem(key + "-01", text, source_tex=None, well_known=True)]})
        elif src == "arxiv":
            a = s["arxiv"]
            if a in have: continue
            p = arxiv.get(a)
            if p is None:
                cat = s["categoria"]; area, sub = ARXIV_CAT.get(cat, ("Number Theory", "Other Number Theory"))
                p = arxiv[a] = {"arxiv": a, "bulk": True, "version": s.get("version") or "", "title": s["titulo"], "authors": s["autores"], "date": s["fecha"], "category": cat,
                                "area": area, "abstract": "", "subarea": sub, "problems": []}
            label = s.get("etiqueta") or None
            text = re.sub(r"\\label\{[^}]*\}\s*", "", raw).strip()
            p["problems"].append(problem(f"{a}-{e['id'].rsplit('-', 1)[1]}", text, label=label, source_tex=raw))

    def dump(rel, rows, notice):
        d = os.path.join(ROOT, "catalog", rel); os.makedirs(d, exist_ok=True)
        with open(os.path.join(d, rel + ".jsonl"), "w", encoding="utf8") as f:
            for r in rows: f.write(json.dumps(r, ensure_ascii=False) + "\n")
        open(os.path.join(d, "NOTICE.md"), "w", encoding="utf8").write(notice)

    for k in [k for k, v in oeis.items() if not v["problems"]]: del oeis[k]
    dump("oeis", oeis.values(), "# OEIS\n\nThe sequence names and comments in `oeis.jsonl` come from The On-Line Encyclopedia of Integer Sequences, https://oeis.org, "
         "© The OEIS Foundation Inc., and are licensed under CC BY-SA 4.0 (https://creativecommons.org/licenses/by-sa/4.0/). Each entry links to its sequence and keeps the "
         "name of the contributor who signed the comment. Each statement is the sequence name followed by the comment with the signature moved to the `attribution` field; "
         "`source_tex` holds the comment unchanged.\n")
    dump("wikipedia", wiki, "# Wikipedia\n\nThe entries in `wikipedia.jsonl` come from the English Wikipedia article \"List of unsolved problems in mathematics\" and the "
         "articles it links to. Text is by Wikipedia contributors and is licensed under CC BY-SA 4.0 (https://creativecommons.org/licenses/by-sa/4.0/). Each entry links to its article.\n")
    for a, p in arxiv.items():
        d = os.path.join(ROOT, "catalog", "papers", a[:4]); os.makedirs(d, exist_ok=True)
        json.dump(p, open(os.path.join(d, a + ".json"), "w", encoding="utf8"), ensure_ascii=False, indent=1)
    n = lambda rows: sum(len(r["problems"]) for r in rows)
    print(f"oeis: {n(oeis.values())} problems in {len(oeis)} sequences; wikipedia: {len(wiki)}; arxiv: {n(arxiv.values())} problems in {len(arxiv)} new papers")
    print(collections.Counter(p["subarea"] for p in oeis.values() for _ in p["problems"]).most_common())


if __name__ == "__main__":
    main(sys.argv[1])
