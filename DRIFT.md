# A one-cell turn in Rule 30

[Open the player](https://keithadler.github.io/lean-gct/drift.html) and choose **Align**. Each cylinder shows 16 consecutive rows, with time running down. The second starts 376 generations later. Before alignment, 120 of the 256 bits differ. A one-cell rotation removes every mismatch. Choose **Full period** to compare 96,256 bits, including the back of both rings. **XOR glitches** shows which outputs toggle twice at a clock edge.

## What repeats

Number cells from 0 to 15, with only cell 8 live at generation zero. Indices wrap. Let F update each cell to its left neighbor XOR the OR of itself and its right neighbor. Let R send cell i to i+1. Writing x(t) for the register row, the exact identity is

**x(t + 376) = R x(t) for every t ≥ 58.**

| Generation | Q0 through Q15 |
|---:|:---|
| 58 | `1100110110110000` |
| 434 | `0110011011011000` |
| 810 | `0011001101101100` |
| 6,074 | `1100110110110000` |

Each cell applies the same rule to the same relative positions, so F commutes with R. Applying F repeatedly to the first two rows proves the identity for every later generation. The relation fails at 57. The first 6,074 rows are distinct, and row 6,074 equals row 58. Checking the 16 rotations of row 58 against the cycle gives 376 as the smallest positive return time up to rotation.

There is a second way to see why to expect a twist. Wolfram’s Table 9.1 lists a unique 6,016-cycle at width 16. Rotating that cycle must give a cycle of the same length, so it must land on itself. Rotation therefore acts by a fixed time offset. Row 58 has 16 distinct rotations, so that offset has order 16 modulo 6,016. It must be an odd multiple of 376. The actual rows determine which multiple and direction. Uniqueness alone does not fix them. [Wolfram, 1986, Table 9.1](https://files.wolframcdn.com/pub/www.stephenwolfram.com/pdf/smp-reference-manual.pdf#page=30)

## What the hardware adds

The simulator uses one delay per gate, zero wire delay and four ticks per clock. At a clock edge the registers change first. An XOR can see a new left input before the OR has propagated. It glitches precisely when both the left input and the OR value change. The previous row matters, so the check begins at clock 59. The first row of the register cycle is 58.

The test compares Q, OR and XOR at all 16 sites, every tick, over 6,016 clocks with their counterparts one site and 376 clocks later. All 1,155,072 comparisons agree, including 18,016 glitch starts. The player calculates the glitch mask directly from adjacent rows. The simulator detects short runs in the gate traces. Both give the same count. Uniform gate timing preserves the rotation symmetry. Different physical delays could change the glitches.

## Scope and prior work

Reverse traversal from the 6,016-cycle reaches 32,496 of the 65,536 possible starts (49.585%). This includes the cycle itself. The basin count does not mean all these seeds enter at generation 58.

| Cells | Cycle starts | Earliest return up to rotation | Shift | Exact period |
|---:|---:|---:|:---|---:|
| 7 | 0 | 4 | None | 4 |
| 14 | 0 | 102 | Right 1 | 1,428 |
| 16 | 58 | 376 | Right 1 | 6,016 |
| 19 | 306 | 13 | Left 1 | 247 |
| 24 | 2,023 | 7,710 | Left 11 | 185,040 |

Wolfram illustrates the 16-cell period in [A New Kind of Science](https://files.wolframcdn.com/pub/www.wolframscience.com/nks/nks-ch6-sec4.pdf#page=6). Voorhees and Beauchemin describe identifying configurations under cyclic shifts in [Point Mutations and Transitions Between Cellular Automata Attractor Basins](https://content.wolfram.com/sites/13/2023/02/15-1-2.pdf#page=14). The finite-ring setting matters for [the distinction from the infinite Rule 30 problem](https://writings.stephenwolfram.com/2019/10/announcing-the-rule-30-prizes/).

The calculation demonstrates the phase relation and its appearance in the gate traces. No priority claim is made. It gives neither a period for the infinite single-seed system nor a lower bound for other implementations.

## Reproduce

Run `node scripts/drift.mjs` from the repository root with a recent Node.js. It prints CSV for widths 3–24, using positive shifts modulo the width. It checks every row in each cycle, replays 6,451 rows through the repository’s gate simulator at width 16, compares wire samples and glitch starts, and counts the basin by exhaustive reverse traversal. These are computational checks. The new results have not been formalized in Lean.
