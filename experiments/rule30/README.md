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
