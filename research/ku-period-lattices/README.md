# Period lattices for Ku's length-six problem

Ku's Conjecture 5.2 asks whether the ordinary plane can exceed the maximum occupied density on the six-torus. That torus has optimum 11/18. A doubly periodic improvement must have more than **80 sites in every fundamental cell**. This is a finite computational exclusion. The unrestricted plane question remains open.

For each index n from 1 through 80, enumerate every lattice in Hermite normal form, with generators (w,0) and (−s,h), where wh=n and 0≤s<w. There are 5,314 forms before symmetry and 1,561 after reflecting and swapping axes. For the swap, put d=gcd(s,w) and solve −sv≡d mod w. The swapped generators have width wh/d, height d and shift −hv modulo wh/d. The zero-shift case swaps w and h directly. A site (x,y) reduces to (x+floor(y/h)s mod w,y mod h).

A counterexample requires at most floor((7n−1)/18) holes. In each of the four directions a cycle of length r contains at least ceil(r/3) holes by summing its six-cell windows. This rules out 597 lattice types. For each remaining type the program encodes all four directions from every site. The two-hole condition removes each of six occurrences in turn and requires a hole among the five remaining occurrences. This also handles windows that visit a site repeatedly. The cardinality bound uses one-way unary counters on disjoint cycles. The count above the compulsory minimum on each cycle is then summed globally. Every assignment within the bound extends to the exact unary counts.

For (w,h,s)=(12,6,6), the proposed total is at most 27. Every horizontal row has at least four holes, and some row has exactly four. Every six-window in that row must then have exactly two. Comparing adjacent windows makes its mask invariant under translation by six. Translate that row to the bottom and use a horizontal translation and reflection to put its two residues at {0,1}, {0,2} or {0,3}. Reflection preserves the shift of six mod twelve. These three cases suffice.

All 964 remaining lattice types were excluded by CaDiCaL with its internal LRAT checker enabled. The solver and the translation from geometry to clauses sit outside Lean. Each row of results.tsv records width, height, shift, outcome and seconds. Reproduce with Python 3 and the CaDiCaL shipped with the Lean pin. Set CADICAL to the executable path or put it on PATH.

    python enumerate_lattices.py 1 80 --time 140 --jobs 5

A timeout is reported as unknown. The recorded run had none. The exact period-nine and period-eleven cylinder arguments allow arbitrary vertical behaviour and are separate results.

- [Ku's original paper](https://arxiv.org/abs/2606.12880)
- [Six-torus optimum](https://github.com/Javiops/open-lemma/pull/4)
- [Formal plane–torus comparison](https://github.com/Javiops/open-lemma/pull/9)
