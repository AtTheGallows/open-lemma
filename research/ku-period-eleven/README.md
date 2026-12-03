# Ku 5.2, occupancy on a cylinder of circumference eleven

For a placement with horizontal period eleven, require at least two holes in each six consecutive cells horizontally, vertically and along each diagonal. Any admissible band of h rows has 9h ≤ 2H + 6, where H is its total number of holes. Therefore the upper occupied density is at most 13/22. The six cyclic rows 198, 1816, 1121, 398, 1073, 1682, with bits marking holes, attain 13/22. This excludes an improvement on 11/18 for this circumference only.

A row of weight w has score 9−2w. The horizontal windows give w≥4. If an admissible band scored above six, its suffix after the last minimum of the prefix sums would score above six with every nonempty prefix positive. Translate this suffix horizontally to put its first row in minimal cyclic rotation. Its first five rows score at most five. Thereafter the last five masks determine the allowed next rows. The certificate assigns an upper bound on positive prefix score to each extendible stored state. The independent verifier checks every normalised six-row seed, every positive successor at the certified maximum and every unlisted terminal successor. All bounds are at most six. Monotonicity in the current score makes these checks sufficient.

Reproduce from this directory with assertions enabled:

~~~sh
g++ -O3 -std=c++17 exact.cpp -o generator
./generator 1 2
g++ -O3 -std=c++17 verify11.cpp -o verify
./verify
~~~

The generator writes pot.txt. The verifier independently computes all required bits from the coordinates. The C++ upper bound has not been kernel replayed. The attaining configuration was also checked by Lean 4.37.0-rc1 using the project's pinned mathlib and leanchecker. The theorem is KuEleven.attainment and its axiom audit lists propext, Classical.choice and Quot.sound.

For circumference thirteen, cylinders.cpp independently enumerates runs of rows with the minimum five holes. The longest run has eight rows, so nine rows have at least 46 holes and occupied density is at most 71/117. Run the executable with arguments 13 5. This is computational evidence only. Neither circumference settles Ku 5.2 on the unrestricted plane.
