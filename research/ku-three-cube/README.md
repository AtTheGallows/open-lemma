# Ku's ordinary three-symbol cubes

Let M(d) be the largest number of occupied sites in [3]^d with at most one occupied site on every ordinary geometric three-line. Such a line consists of distinct endpoints a,c and a middle word b. Each coordinate triple is constant, (0,1,2) or (2,1,0). A maximiser is automatically inclusion-maximal, so M(d)/3^d equals Ku's maximum saturated density.

**Priority.** Kuo-Han Ku's Conjecture 5.6 in arXiv:2606.12880v1 is already false. The October 2026 trureturing proof gave M(3) ≤ 8 and explicitly left the exact maximum open. This note supplies the sharp value M(3)=6 and an all-dimensional bound. It does not claim the first disproof.

- [Original paper, §5.1.2](https://arxiv.org/html/2606.12880v1)
- [October formal refutation, merged PR 23522](https://github.com/the-omega-institute/trureturing/pull/23522)
- [Prior dossier with the open exact-value question](https://www.trureturing.org/research/ku-2026-monochromatic-k-in-a-row-conjecture-5-6/)

## The signed-support description

The support of a word is the set of coordinates at an extreme value (0 or 2). Think of its extreme values as signs. Two different words with the same support are endpoints of a geometric line: put 1 wherever they differ to get their midpoint. If one word agrees with the other wherever the first is extreme, it is a possible midpoint and the second a possible endpoint. Reflect the second endpoint coordinatewise about the first to get the third site. Conversely, each forbidden pair on a line has one of these two forms. This gives the equivalence in KuCube.classification and the upper bound M(d) ≤ 2^d, since occupied words have distinct supports.

## The exact three-cube

Six possible words are the three permutations of (2,1,1) and the three permutations of (0,0,1). An occupied centre precludes every other word. Without the centre there are only seven possible nonempty supports. Attaining seven requires all of them. In particular one must use supports {0}, {1}, {0,1} and {0,1,2}. The words on the latter two supports must disagree with each singleton sign on its coordinate. Consequently the word on {0,1} agrees with the full-support word on both of its extremes. This forbidden midpoint–endpoint pair rules out seven. Thus the exact density is 6/27 = 2/9.

## Sharp asymptotic growth with dimension

For any integer t ≥ 0, use every support A of size between t and 2t, assigning exactly 2t−|A| positive signs and making its other extreme signs negative. Different supports give different words. If the word on A were a restriction of the word on a larger support B, it could have at most as many positive signs as the word on B. The construction gives it strictly more. This proves the finite bounds

    sum_{t ≤ r ≤ min(2t,d)} binom(d,r) ≤ M(d) ≤ 2^d.

Take t=floor(d/3). The sum divided by 2^d is the probability that a Binomial(d,1/2) random variable lies between t and 2t. Its mean is d/2 and its variance d/4. The omitted tails are at distance at least d/6−2 from the mean, so Chebyshev bounds their combined probability by (d/4)/(d/6−2)^2 for d>12. It follows that M(d)/2^d tends to one. The finite upper bound and support-family lower bound are kernel checked. The binomial concentration and limit deduction in this paragraph are a written corollary.

## Reproduction and independent calculation

Use the mathlib and Lean 4.37.0-rc1 pin in the parent repository. Include the current directory in LEAN_PATH. Build Cube.lean, Layers.lean and Exact.lean in that order using lean -o <name>.olean <name>.lean. Run leanchecker on each module and lean Audit.lean for the type and axiom audits.

The separate Python script enumerates all geometric lines directly as ordinary integer progressions, builds the pair-conflict graph and optimises over binary variables with SciPy/HiGHS. It returns 1, 3, 6 and 11 occupied sites in dimensions 1, 2, 3 and 4. The dimension-four optimum here is solver evidence only. None of the Lean theorems calls this numerical solver.

## Formal concentration and the limiting constant

Growth.lean proves that some admissible family S satisfies d(2^d−|S|) ≤ 9·2^d. It uses t=floor((d+1)/3) and the exact second moment of twice the size of a uniformly chosen support. The second-moment identity follows by pairing subsets differing in one coordinate. Limit.lean defines the true maximum over admissible configurations and proves that maximum(d)/2^d tends to one in the real numbers. These modules supersede the written-only limit deduction above. Build Growth and then Limit after Layers, run GrowthAudit.lean, and replay both modules with leanchecker.
