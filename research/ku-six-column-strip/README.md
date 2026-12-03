# An explicit upper bound below 9/14 on the unrestricted six-line board

For Kuo-Han Ku's Conjecture 5.2 at k=6, the following independent finite-state calculation gives D(6,ℤ²) ≤ 485/756. First we derive the weaker bound 1889/2940. The six-torus value is 11/18, so the comparison remains open. The quantitative estimate in this note is computer-assisted. The separate formal development on [PR 9](https://github.com/Javiops/open-lemma/pull/9) proves the six-column strip inequality 15h ≤ 7H+10 and its sharp asymptotic occupied density 9/14.

Take an open strip six columns wide and write e = holes in the new row minus two. The row score is 1−7e. For a viable state s of five consecutive rows define an integer potential P(s). Use the certificate value when listed. Otherwise take 1 plus the number of consecutive final rows having exactly two holes (zero to five). Work on a periodic strip, so every state has a legal successor. It suffices to bound every periodic twelve-column strip: the last five twelve-bit row masks define a finite graph with the hole count as transition weight. Removing cycles leaves a bounded-length path, hence the asymptotic minimum weight per row is a cycle mean. Tiling rectangles by twelve-column strips and taking Ku’s large-board limit transfers the upper bound to the plane.

For every transition s→t, define slack as P(t)−P(s)−(1−7e). It is a nonnegative integer. Starting from a listed state, this is exactly the certificate inequality for positive updated credit; for nonpositive updated credit it follows from P(t)≥1. When s is unlisted, adding a heavy row gives updated credit at most zero. A light row increases the baseline by one unless all five previous rows already were light. In that case the resulting six light rows are a legal seed checked by the certificate, so P(t)≥7. The script checks that every listed value dominates its baseline. These cases prove the inequality for all viable states, including states omitted from the certificate.

A tight transition has zero slack. Once a tight path enters the table, it remains there, since the updated potential equals P(t)≥1. Before it enters the table a tight transition can only add a light row. After six such rows the seed test forces table membership. Thus there are at most six initial unlisted states. The independent checker computes these properties of the graph on listed tight states:

* The only directed cycle is a 42-row period.
* A sequence outside that cycle has at most 29 listed states.
* A path which visits the cycle has at most four listed states before that visit and at most four afterwards. There is no route which leaves the cycle and returns.

Suppose that both halves of an admissible twelve-column strip have 35 consecutive tight transitions. Each half supplies 36 states. Since 6+29<36, both visit the cycle. Each can have at most ten initial states and four final states off the cycle. The same middle 22 states of both halves therefore lie on the cycle. Their last rows form 22 consecutive rows of two juxtaposed periods at some relative phase. For every one of the 42 relative phases the verifier checks horizontal and both diagonal directions of the twelve-column board. At most four consecutive starting rows satisfy all windows starting there. Even ten consecutive rows would contain five consecutive starts with their full windows, a contradiction.

Every window of 35 transitions thus incurs at least one unit of slack across the two halves. Average these inequalities cyclically over all starting rows of any vertical period p. Each transition occurs 35 times, even when p<35. Total slack is at least p/35. Potential changes sum to zero in each half. If H is total holes over the twelve-column period then combined row score is 30p−7H. Therefore 7H ≥ 30p+p/35, and occupied density is at most 1−(30+1/35)/84 = 1889/2940.

## Stronger bound from nine consecutive transitions

The full list of 69,751 states allows a shorter paired check. If two consecutive six-column strips simultaneously have nine tight transitions, then after the first six transitions both states must be listed. There are 27,454 length-three tight paths entirely in the listed graph. The rows in the initial state supply five rows, and each edge supplies one more. Pairing all such paths and checking every horizontal and diagonal segment crossing the seam leaves exactly 1,110 ordered pairs of eight-row strips. Ordinary line tests inside each half are inherited from its admissible seed and subsequent transitions.

For each of these 1,110 pairs the backward checker tries every legal preceding twelve-bit row, six levels deep. Each six-bit half has at least two holes, each newly completed vertical and diagonal has at least two holes, and all seven horizontal windows are tested. It requires exact equality of the global potential difference to the row score for each of the two forward transitions recovered by prepending a row. The row score is charged on the last row of the corresponding forward window. All predecessor tests use the baseline-defined potential even outside the list, allowing arbitrary possible prior histories. None of the suffix pairs can be preceded by six tight transitions. As a cross-check, an eight-edge path exists. A separate direct Python recursion gives the same exclusion for nine edges.

Thus in any nine consecutive transitions the combined integer slack of the strips is at least one. Averaging as above yields **D(6,ℤ²) ≤ 9/14 − 1/(84·9) = 485/756**. The proof applies to arbitrary plane configurations via the twelve-column strip argument above. Equality with 11/18 remains undecided. This stronger bound is local computational evidence; the submission on PR 9 formalises 9/14 in Lean.

Reproduce both bounds from source using the commands below. All paths are relative to this directory. export_pairs.py requires NumPy. The binary pair files contain little-endian unsigned 32-bit integers, and reverse_join.cpp reads them on a little-endian machine.

    g++ -O3 -std=c++17 nonnegative.cpp -o generator
    ./generator 1 7 cert-nonnegative.txt
    python verify_credit.py cert-nonnegative.txt 7 11 > verify-credit.log
    python verify_quantitative.py
    python export_pairs.py
    g++ -O3 -std=c++17 reverse_join.cpp -o reverse_join
    ./reverse_join pairs3.bin
    ./reverse_join pairs2.bin
