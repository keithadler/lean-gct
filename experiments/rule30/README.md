# Rule 30 shape frequencies

From this directory, run the following commands with a C++17 compiler and Python 3. The first two commands regenerate the included counts. Skip them to rebuild only the report and detailed CSV.

    clang++ -O3 -std=c++17 shapes.cpp -o shapes
    ./shapes > counts.csv
    python3 validate.py

At each generation t we draw new fair binary rows of width 2t+1 with seed 30000000+t. Each trial uses the same row for all three axis policies. Random samples two distinct positions uniformly and labels the left one X. Center uses positions 0 and +1 relative to the middle. Edges uses −t and +t.

For each pair we overwrite the two bits and run Rule 30 to the center for each of 00, 10, 01, 11. The outputs in this order are the low to high bits of the shape index in counts.csv. The four outputs determine a unique bilinear surface. Rotations, reflections and complements are counted separately when their truth tables differ. Import the truth column as text to preserve leading zeros.

The simulation compares selected packed runs with a scalar implementation through t=1000. validate.py checks totals and allowed edge shapes and exhaustively checks the right edge sensitivity formula through t=10. Report intervals are pointwise Wilson intervals. The simulation and the edge calculation have not been verified in Lean.
