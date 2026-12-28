# Rule 30 shape frequencies

From this directory, run the following commands with a C++17 compiler and Python 3. The first two commands regenerate the included counts. Skip them to rebuild only the report and detailed CSV.

    clang++ -O3 -std=c++17 shapes.cpp -o shapes
    ./shapes > counts.csv
    python3 validate.py

At each generation t we draw new fair binary rows of width 2t+1 with seed 30000000+t. Each trial uses the same row for all three axis policies. Random samples two distinct positions uniformly and labels the left one X. Center uses positions 0 and +1 relative to the middle. Edges uses −t and +t.

For each pair we overwrite the two bits and run Rule 30 to the center for each of 00, 10, 01, 11. The outputs in this order are the low to high bits of the shape index in counts.csv. The four outputs determine a unique bilinear surface. Rotations, reflections and complements are counted separately when their truth tables differ. Import the truth column as text to preserve leading zeros.

The simulation compares selected packed runs with a scalar implementation through t=1000. validate.py checks totals and allowed edge shapes and exhaustively checks the right edge sensitivity formula through t=10. Report intervals are pointwise Wilson intervals. The simulation and the edge calculation have not been verified in Lean.

## Exact small depths

Run `python3 exact.py` with Python 3.10 or newer to enumerate every background through generation 12. Each output row gives the exact collision probability and seven signed biases as rational numbers. Mask bits 1, 2 and 4 select the differences of corners 10, 01 and 11 from 00 respectively. The script checks the sum of squares against independently counted complementary pairs and verifies that the collision probability rises between generations 4 and 5.

The same script compares all seven biases against a second enumeration with the last floor(t/5) inputs fixed to zero. At depth 12 the largest absolute change is 27/524288. The general bound for arbitrary replacements is proved in [RightTail.lean](../../LeanGCT/RightTail.lean).

## Left-side cancellation

Run `python3 cancellation.py` for exact fractions for every mask at depths 3 through 12. The positive and negative columns give the fractions of constant-sign blocks when varying positions 1−t and 2−t. Their difference is the bias and their sum is the surviving fraction. The final column averages the absolute conditional biases after all left inputs vary. The script checks the two bounds and the aggregate lower bound from [LeftCancellation.lean](../../LeanGCT/LeftCancellation.lean).

## Shared-right collisions

From this directory run

    clang++ -std=c++17 -O3 energy.cpp -o /tmp/lean-gct-energy
    /tmp/lean-gct-energy > /tmp/lean-gct-energy.csv
    diff energy.csv /tmp/lean-gct-energy.csv
    python3 verify_energy.py

The C++ program enumerates every background up to depth 17 modulo the common complement. It fixes the leftmost bit since flipping that bit preserves the pair code. The two axes are overwritten, leaving t−1 free bits on each side. For each right side and code, the square of the number of matching left halves counts ordered pairs of left halves with replacement. The collision_numerator and denominator columns give the exact numerator and denominator of the collision probability. The energy column is eight times that probability minus one.

The maximum whole-left bound takes an absolute conditional average for each right side, averages over right sides, then maximizes over masks. The worst conditional bias maximizes over right sides and masks. The Python check independently derives the collision probability from seven squared conditional means at depths 3 through 12.

Columns n0 through n7 count each complementary pair over all backgrounds after fixing the leftmost bit. Their normalized squared frequencies sum to the independent collision probability. The Python check compares this with direct enumeration through depth 12. It also computes exact two-step ratios of the shared collision excess over 1/8 for starting depths 1 through 15. These ratios describe the finite data only.

## Two-step tests

In energy.csv the fixed_num and fixed_den columns count collisions when the two farthest right background inputs are fixed to zero (or all available right background inputs for depths 1 and 2). The zero_right columns fix the entire right background to zero. The axis bits still vary. The independent left sides include the same fixed leftmost bit as in the original enumeration, which has no effect on the pair code.

Reproduce the separate Monte Carlo run with

    clang++ -std=c++17 -O3 two_step_sample.cpp -o /tmp/lean-gct-sample
    /tmp/lean-gct-sample > /tmp/lean-gct-sample.csv
    diff two_step_sample.csv /tmp/lean-gct-sample.csv

At each depth from 16 to 42, the program samples 50,000 right backgrounds and 512 left backgrounds per right background. For a fixed right side, if code k appears c times, it supplies c(c−1) matching ordered pairs of distinct draws. Dividing the total by 512×511 estimates the conditional collision probability without pairing a draw with itself. The energy column estimates eight times the mean collision probability minus one. Standard errors refer to that column, computed across the 50,000 independent groups. Ratios of point estimates have sampling error in both terms and do not certify a contraction factor. The seeded source and the CSV are separate from the Lean audit.
