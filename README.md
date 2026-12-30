# lean-gct

**Turn a Boolean circuit into a polynomial you can rotate.** Then see how the geometry of a polynomial can prove a lower bound on the size of a determinant.

**[Try it live ↗](https://keithadler.github.io/lean-gct/)** · [Circuit zoo ↗](https://keithadler.github.io/lean-gct/zoo.html) · [Rule 30 circuit loop ↗](https://keithadler.github.io/lean-gct/loop.html) · [Rule 30 heatmap](https://keithadler.github.io/lean-gct/shapes.html) · [Download for offline use](https://github.com/keithadler/lean-gct/releases/latest/download/Circuit.html) · [Permanent versus determinant ↗](https://keithadler.github.io/lean-gct/hessian.html) · [GCT review](REVIEW.md) · [Open the Lean proof](LeanGCT/Rank.lean) · [Reproduce the check](#reproduce-the-check)

[![Generation 100 with a Boolean initial row, two continuous axes and an XOR surface](docs/Generation100.png)](https://keithadler.github.io/lean-gct/?generation=100)

## Two rings classify all 256 rules

**[Read the paper (PDF)](https://keithadler.github.io/lean-gct/Two-Rings-Suffice.pdf)** · [Compare any two rules](https://keithadler.github.io/lean-gct/classify.html) · [Proof guide](CLASSIFICATION.md) · [CSV](docs/classification.csv)

The [Lean classification](LeanGCT/Classification.lean) proves that two rules have isomorphic state graphs at every positive width exactly when they match at both widths 3 and 4. Even arbitrary state bijections leave **88 classes**. [No single width suffices](LeanGCT/Minimal.lean). A [separate verified algorithm](LeanGCT/WidthCheck.lean) handles matches at an individual width.

## The circuit zoo

**[Open the zoo](https://keithadler.github.io/lean-gct/zoo.html)**

[![The 88 kinds of elementary rule as rings of 16 cells, sorted into statues, walkers, crystals and wild](docs/Zoo.png)](https://keithadler.github.io/lean-gct/zoo.html)

Each circle is a ring of 16 cells that all follow one simple rule. The outer edge is now, and the past sinks toward the middle. The 256 rules come in 88 kinds once mirror images and negatives are merged. Sort them by habitat, loop length, transient or activity, or look for hidden twins.

- Press **3D** to turn every ring into a tube with its past behind it. Open any rule to see [its gates, wires and glitches in 3D](https://keithadler.github.io/lean-gct/zoo.html#3d-110). `node experiments/zoo/ring3d.test.js` checks that all 256 circuits compute their rules.
- 66 of the 88 freeze, blink or repeat a short routine while sliding round the ring.
- 21 have a twin under a slide, a change of coordinates or a matching of whole states. Ten of these relations follow from [local checks](experiments/zoo/properties.py) that cover every ring size of the stated parity. They are not formalized in Lean.
- [Rules 24 and 46](docs/twins.html) have isomorphic state graphs exactly on odd rings for widths ≥ 3. Reflect isolated lights into pairs, then match the remaining parents. [Explore the argument](https://keithadler.github.io/lean-gct/twins.html) or run the [exact checker](experiments/zoo/conjugacy.py) with `python3 experiments/zoo/conjugacy.py --max-width 21`. It checks every transition at odd widths and the fixed-point obstruction at even widths. The [Lean theorem](LeanGCT/Twins.lean) <code>LeanGCT.Twins.match_iff_odd</code> proves the result at every positive width.
- [Rules 105 and 150](https://keithadler.github.io/lean-gct/four.html) match exactly at multiples of four. [Lean checks](LeanGCT/AffineTwins.lean) both the repeating mask and the obstruction at all other widths.
- [One matching works for all opposite rotations](LeanGCT/Twins.lean) of Rules 24 and 46 on odd rings. The [general extension lemma](LeanGCT/Fiber.lean) also applies to other finite systems.

The [exact graph search](experiments/zoo/discover.py) compares all 256 rules at widths 3 through 16. [Download the comparison table](experiments/zoo/matches.csv) or [read the methods and results](TWINS.md).

The 88 classes are well known. See the [literature notes](TWINS.md) for the scope of the comparison. We make no priority claim. Run `python3 experiments/zoo/build.py` to rebuild the page from all states on rings of 3 to 19 cells.

## Watch real circuits over time

**[Open the Rule 30 circuit loop](https://keithadler.github.io/lean-gct/loop.html)**

[![Rule 30 as a ring of gates, with each register trailing its past behind it](docs/Loop.png)](https://keithadler.github.io/lean-gct/loop.html)

The 16 registers and 32 gates of Rule 30, wrapped into a ring. Each block trails the bits it held, and glitches are orange. After 376 steps the pattern returns one cell over, so the animation has no seam. Run `node scripts/loop.mjs` to compare it with the gate simulator.

[Explore the Rule 30 cycle](https://keithadler.github.io/lean-gct/drift.html) · [Read the calculation](DRIFT.md)

On a 16-cell ring, the single-seed pattern shifts one cell every 376 generations after generation 58. Rotate the two histories into alignment, compare XOR glitches, or try widths 3–24. Run `node scripts/drift.mjs` to repeat the checks.

**[Open the 3D circuits](https://keithadler.github.io/lean-gct/circuits.html)**

[![Nine circuits drawn as 3D schematics, each wire trailing its past behind it](docs/Circuits.png)](https://keithadler.github.io/lean-gct/circuits.html)

Each circuit runs one gate delay at a time. The front plane is the circuit now. Behind each gate is a trail of its past: thick where the wire was 1, thin where it was 0, and orange where it glitched. Flip any input bit, select a gate to trace what feeds it, or load your own netlist in the ISCAS `.bench` format. The page saves pictures and videos.

| Try this circuit | What to look for |
|---|---|
| [Conway's Game of Life](https://keithadler.github.io/lean-gct/circuits.html?circuit=life) | 64 cells made of 1,472 gates. A glider crosses the board and leaves a solid staircase behind it. |
| [8 × 8 multiplier](https://keithadler.github.io/lean-gct/circuits.html?circuit=multiplier8) | Wrong answers sweep through the array before the product lands. |
| [16-input sorting network](https://keithadler.github.io/lean-gct/circuits.html?circuit=sorter) | Whatever goes in, the 1s come out on top. |
| [Sierpinski triangle](https://keithadler.github.io/lean-gct/circuits.html?circuit=rule90) | A row of XOR gates draws it in time. Turn the view to the side. |
| [16-bit Kogge–Stone adder](https://keithadler.github.io/lean-gct/circuits.html?circuit=tree) | Carries meet in a tree, so it settles in 10 gate delays. |
| [Rule 30](https://keithadler.github.io/lean-gct/circuits.html?circuit=rule30) | The cellular automaton as clocked hardware. |

There are 14 built-in circuits, including the published benchmarks [s27 and c17](https://github.com/ispras/hdl-benchmarks) and a flip-flop made of six NAND gates.

**What Lean proves.** [Timing.lean](LeanGCT/Timing.lean) models netlists in which every gate takes one unit of time.

| Theorem | Statement |
|---|---|
| `cycle_settled` | If the delay after a clock edge covers the longest path, every wire has settled. |
| `run_period` | Any two clock periods that are long enough give the same results, whatever glitches occurred. |
| `hardware30_correct` | On the infinite line, the Rule 30 circuit holds generation $k$ after $k$ clock cycles. |
| `ringHardware30_correct`, `viewer30_single_seed` | The same holds [on a ring](LeanGCT/Ring30.lean) of any size, where the row repeats. The page's 16-cell ring, started from one cell, matches the infinite line at every cell through generation 7 and at the center through generation 15. |
| `glitch30_iff`, `glitchWindow_count` | A Rule 30 cell glitches exactly when two specific signals both change. This happens for 6 of the 32 settings of the five nearby registers. |
| `lifeChip_correct` | On the infinite board, the [Life chip](LeanGCT/Life.lean) holds generation $k$ after $k$ clock cycles, from any starting board. |
| `ring_never_settles` | Five inverters in a loop have no stable state. |

**What is tested, not proved.** The browser simulator is JavaScript, and Lean does not verify its code. `check.sh` replays its traces using the Lean definitions from the theorems. The 14 circuits and 600 random ones, including loops, agree on every wire at every tick. The board on the page wraps round at 8 × 8 cells, while the Life theorem covers the infinite board. Separate tests check the 8 × 8 multiplier on all 65,536 products, the sorter on all 65,536 bit patterns, and Life against a plain neighbour count. The random circuits cover every gate type with every input combination for up to four inputs.

**What the timing study found.** The [study](experiments/timing/study.mjs) tries every change from one input setting to another.

| Circuit | Input changes | Longest path | Average settling time | Input changes with a glitch | Switching beyond what was needed |
|---|---:|---:|---:|---:|---:|
| c17 | 1,024 | 3 | 1.73 | 12.1% | 12.3% |
| 4-bit adder | 65,536 | 7 | 3.68 | 47.4% | 24.0% |
| 4 × 4 multiplier | 65,536 | 17 | 8.60 | 70.1% | 48.4% |

Times are in gate delays. Some input change reaches the longest path in all three circuits. Glitches in array multipliers are well known, and these numbers apply only to these netlists with equal gate delays and no wire delay. Real chips differ. We make no priority claim.

**Related work.** Time as a third axis is not new. A [microfluidic chip simulator](https://microfluidics.cs.ucr.edu/dmfb_static_simulator/visualization) stacks scheduled operations upward in time, and a [survey of quantum circuit visualizations](https://arxiv.org/abs/2607.24042) covers related designs. Settling within the longest path is standard digital design. A brief search of the web and GitHub in December 2026 found no earlier statement of the Rule 30 glitch condition and no logic simulator that draws each wire's past behind a 3D schematic. That search was not exhaustive.

Run `node experiments/timing/study.mjs` to repeat the study and `node scripts/video.mjs media` to render the videos. The videos need Chrome and ffmpeg.

## Two continuous inputs, up to 10,000 generations

[Try generation 100](https://keithadler.github.io/lean-gct/?generation=100) · [Try generation 1,000](https://keithadler.github.io/lean-gct/?generation=1000) · [Try generation 10,000](https://keithadler.github.io/lean-gct/?generation=10000)

At generation 100 the center depends on **201 initial cells**. Choose two axes, leave the other 199 cells as bits, and the surface needs just four Rule 30 simulations. With the default outer axes and all other cells zero, the result is XOR.

1. Use **Generation** and **Go** to choose any generation from 1 to 10,000. Generations 13 and above use Boolean inputs off the axes.
2. **Random bits** changes the initial row. Click individual bits to flip them. Click the strip or use **Find** to navigate by offset from the center.
3. Enter two different offsets beneath the plot and press **Set axes**. The continuous values follow the axes. Each former axis returns to its stored bit.
4. Drag the two sliders or select a corner. Moving the marker reuses the computed surface.

With all other cells fixed to bits, each corner is 0 or 1. There are only 16 possible two-input truth tables. The viewer names the current function beside its slice equation. More generations can change which row produces which function.

The simulator packs 32 cells per word, updating a shrinking row until only the center remains. Its working storage grows linearly with the generation and the number of word updates grows quadratically. Run `node scripts/boolean-scale.mjs` to time the four corners through generation 100,000. That benchmark excludes rendering. The viewer stops at 10,000 to keep input changes responsive.

## How often does each Rule 30 shape appear?

[Explore the interactive heatmap](https://keithadler.github.io/lean-gct/shapes.html) · [Download all counts and 95% intervals](https://keithadler.github.io/lean-gct/shapes.csv) · [Reproduce the experiment](experiments/rule30)

We sampled **2,355,000 independent fair-bit backgrounds** across 32 depths from 1 to 10,000. Each background was used for three choices of axes, giving 7,065,000 classifications. For each pair we held the other bits fixed and ran the four inputs $00,10,01,11$. The four center outputs identify one of 16 Boolean functions and determine its bilinear surface.

**How often did both axes matter?** A variable matters if changing it can change the output for at least one setting of the other variable. The table reports observed percentages. Random pairs are uniform among distinct positions with X on the left. Center uses positions 0 and +1. Edges uses $-t$ and $+t$.

| Generation | Backgrounds | Random pair | Center + right | Edges |
|---:|---:|---:|---:|---:|
| 1 | 100,000 | 66.677% | 100% | 50.072% |
| 10 | 100,000 | 31.505% | 60.973% | 0.114% |
| 100 | 100,000 | 25.713% | 62.342% | 0% |
| 1,000 | 25,000 | 25.024% | 62.372% | 0% |
| 10,000 | 5,000 | 24.000% | 62.720% | 0% |

At generation 10,000, random pairs gave a constant surface 43.34% of the time, X alone 28.04%, and Y alone 4.62%. For the center pair, all 16 shapes appeared. At generation 100, where the sample was larger, each center-pair frequency was between 6.092% and 6.502%. The heatmap shows individual counts and pointwise Wilson intervals. The smaller samples at greater depths carry more uncertainty.

The edge zeros are sampling results. The exact probability that both outer cells matter is $2^{-t}$ under fair independent bits. The leftmost bit always flips the output. The rightmost bit must pass through a zero at each of $t$ successive OR gates. At step $k$ starting from zero, the blocking cell at position $t-k-1$ is the initial bit at $t-2k-1$ XOR a function of bits to its right through $t-1$. Each test uses a fresh fair bit. The [validation script](experiments/rule30/validate.py) checks this calculation exhaustively through depth 10. The full edge calculation is a mathematical argument outside Lean.

### Center-pair conjecture

Let $F_t(x,y)$ be the center output after $t$ Rule 30 steps with initial cells 0 and 1 set to $x,y$. Draw all other cells independently with equal probabilities for 0 and 1, using the **same background for all four evaluations**. We conjecture that for every two-input Boolean function $f$,

$$
\lim_{t\to\infty}\Pr(F_t=f)=\frac{1}{16}.
$$

**What Lean proves.** For every $t\ge 1$, flipping the initial bit at $-t$ flips all four outputs together. This operation is its own inverse. The theorem [`centerTable_counts`](LeanGCT/Rule30.lean) pairs backgrounds giving $f$ with backgrounds giving its complement, so their exact probabilities agree. A finite random sample can still give unequal counts.

**What remains.** Group the shapes into eight complementary pairs. Write $q_i(t)$ for the probability of pair $i$. By the symmetry above, the conjecture is equivalent to each pair approaching probability $1/8$. There is a single equivalent test. Draw two independent backgrounds and let $C_t$ be the probability their shapes agree up to complementation. Then

$$
C_t-\frac18=\sum_{i=1}^8\left(q_i(t)-\frac18\right)^2.
$$

This follows by expanding the squares and using $C_t=\sum_i q_i(t)^2$. Proving that this excess tends to zero would settle the conjecture. The simulations do not establish that limit. [PairLaw.lean](LeanGCT/PairLaw.lean) checks the identity and both directions of the limit equivalence (`uniform_iff_collision`). It defines the exact distribution on all initial rows of length $2t+1$ and counts collisions of two independent draws, including repeats.

**Seven correlations.** Label the four outputs $A,B,C,D$ in input order $00,10,01,11$. The three differences $(A\oplus B,A\oplus C,A\oplus D)$ label the complementary pair. For each nonempty subset of these differences, take its XOR and define its bias as the probability of zero minus the probability of one. Six biases compare two outputs. The seventh measures the parity of all four. Lean checks the identity

$$
\sum_{m\ne 0} b_m(t)^2 = 8(C_t-1/8)
$$

and proves in `uniform_iff_bias` that the conjecture holds exactly when all seven biases tend to zero. Establishing their decay from the Rule 30 update is the unresolved step.

**A failed approach.** The collision probability can increase. [Exhaustive enumeration](experiments/rule30/exact.py) gives $77/512$ at depth 4 and $679/4096$ at depth 5. These finite values come from Python, outside the Lean audit. They rule out an argument based on monotone decrease from the first generation.

The [Wolfram Rule 30 Prizes](https://www.rule30prize.org/) ask about a single nonzero cell evolving over time. Here we study a distribution over random initial rows at each fixed depth. We make no priority claim.

### What overlaps with existing Lean work?

The [Wolfram Institute Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit/tree/d21a0ec7e678d5018ce13e6acfb89831801dac7b) already covers several ingredients. These links pin the revision reviewed. We claim no priority for the ingredients or the collision question.

| Topic | Existing Lean result | How this project uses it |
|---|---|---|
| Left permutivity | [Column realization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30Realization.lean#L187) and [fixed-right temporal equilibration](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30BiasContraction.lean#L2511) | We give a finite distinct-endpoint proof and explain why four corners with a common left endpoint are different. |
| Western mixed derivatives | [Binomial stencil law](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30ConeWesternInfluence.lean#L454) | Our `mixed_left` is the case $k=1$. We use cancellation across corner evaluations. |
| Eastern influence | [OR of the final two bits and exact individual influences](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30ConeNoiseStability.lean#L963) | We transfer the OR identity to shared-background collisions. A bound for arbitrary edits to a growing suffix has a different quantifier. |
| Walsh analysis | [Walsh inversion and energy conservation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30WalshFourier.lean) | We use the standard transform on the three-bit code for complementary shapes. |
| Bias contraction | [Strict contraction for biased Bernoulli inputs](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30BiasContraction.lean#L1390) | The kit compares output bias with input bias. Our proposed two-step inequality compares the excess collision probabilities at two depths under fair inputs. |

The research question here concerns **two evaluations with independent left halves and a shared right half**, each evaluation using all four axis settings. Neither the single-output bias theorem nor a bijection for one center trace gives a joint law for this sampling scheme. The two-step estimate for arbitrarily large depths is unresolved in this project.

### What does the left-permutive bijection prove?

For fixed center and right neighbors, Rule 30 maps the left bit bijectively to the output. The same fact propagates through a light cone. Toggling the input at $x-t$ flips the output at position $x$ and time $t$. This is the standard leftmost-input property, proved for left-permutive elementary rules in [Chan-López and Martín-Ruiz, Proposition 4](https://arxiv.org/pdf/2604.00165v3#page=13). The repo proves the Rule 30 case in [`step30_left_flip`](LeanGCT/Rule30.lean).

[LeftPermutive.lean](LeanGCT/LeftPermutive.lean) formalizes the [distinct-endpoint argument](https://math.orchardai.ai/uploads/?id=1884371058283150). Fix every initial bit except the distinct positions $x_i-t_i$. The outputs at the specified observations form a permutation of the possible input words. Two different words must give different observations at their rightmost differing endpoint. This is a known argument and we claim no priority.

| Experiment | Left endpoints | Consequence |
|---|---|---|
| Center at times 1 through $t$, with the initial center and right side fixed | $-1,\ldots,-t$ | Each center history occurs exactly once as the left inputs vary. |
| Four corners at time $t$ on the same background | The same $-t$ in all four runs | Flipping this bit complements all four outputs. Their three-bit pair code stays the same. |

Each corner individually gives a permutation of histories. The four permutations act on the **same** input word. The bijection does not give independence across those four evaluations. For a counterexample to that inference, Rule 240 copies its left neighbor. It has the same center-history bijection, yet all four outputs coincide at every positive depth. Lean checks `copy_collision_one`, which gives shared collision probability 1 for that rule. This counterexample concerns the inference from permutivity alone. The Rule 30 conjecture remains open here.

### How much can the far right change a correlation?

[RightTail.lean](LeanGCT/RightTail.lean) proves an exponential bound on the effect of replacing the **last** $d=\lfloor t/5\rfloor$ **bits** of the $2t+1$ initial cells. This is one fifth of the right half. The replacement may depend on the entire random row. Use the same replacement in all four evaluations. Write $b'_m(t)$ for the resulting bias.

For every positive depth and every mask, `bias_tail_bound` gives

$$
|b_m(t)-b'_m(t)|\leq \left(8(41/64)^5\right)^d.
$$

The base is about 0.8632. At generation 1,000, changing the final 200 bits shifts each correlation by less than $1.7\times 10^{-13}$.

**Why the bound holds.** Call a cell sensitive if some change to the chosen suffix could flip it. For one fair random row, write $p_n(i)$ for its probability of sensitivity after $n$ steps at position $i$. Rule 30 gives

$$
p_{n+1}(i)\le p_n(i-1)+p_n(i)+\tfrac12 p_n(i+1).
$$

If only the right neighbor is sensitive, it can affect the update only when the center is zero. Flipping the initial bit at $i-n$ flips that center while leaving the right neighbor's sensitivity unchanged. This pairing justifies the factor of one half without assuming independent neighbors. Bounding the recurrence with spatial weights $8^i$ gives the factor $1/64+1/8+1/2=41/64$ relative to the moving right boundary. A union bound covers all four corners.

**What this proves about the limit.** By `bias_tail_decay`, the difference above tends to zero. By `uniform_iff_trimmed`, it suffices to prove that the seven biases tend to zero with those last bits fixed to zero. That step is still open here. A small change in a correlation does not imply that the correlation itself is small.

### Which left inputs cancel?

[LeftCancellation.lean](LeanGCT/LeftCancellation.lean) studies the signs whose average gives each bias. At any depth $t\ge 3$, hold all background bits fixed except positions $1-t$ and $2-t$, the second and third cells from the left. For each mask, the four assignments give **four identical signs or two of each sign**. A three-to-one split is impossible.

The reason comes from Rule 30 itself. For a single output, XORing the four values obtained by varying those two bits gives the parity of $t$ (`mixed_left`). The left term in the update carries the previous XOR forward and the OR term flips it once per step. Comparing corners cancels this row-independent parity. Thus a balanced block contributes exactly zero to the bias (`bias_cancel`).

Write $S_m(t)$ for the fraction of blocks with four identical signs. Counting those blocks has a provable limitation. Two changes of a three-bit code always share a nonzero orthogonal mask. At every depth, some mask therefore has $S_m(t)\ge 1/7$ (`survivor_obstruction`). The mask may vary with depth. This puts a floor on the counting bound alone. Positive and negative blocks can still cancel.

A stronger bound $L_m(t)$ averages the signs over all $t$ left inputs for each fixed right side, then averages the absolute values of those means. Lean proves

$$
|b_m(t)| \le L_m(t) \le S_m(t).
$$

[Exact enumeration](experiments/rule30/cancellation.py) gives these maxima over the seven masks, rounded to five decimal places. The numerical values are computed in Python.

| Depth | Maximum absolute bias | Whole left bound | Two-bit bound |
|---:|---:|---:|---:|
| 7 | 0.21289 | 0.22461 | 0.40039 |
| 8 | 0.20801 | 0.26953 | 0.42676 |
| 10 | 0.16418 | 0.16583 | 0.39133 |
| 12 | 0.11956 | 0.12139 | 0.39429 |

By `uniform_of_left_decay`, proving that all seven whole-left averages of absolute values tend to zero would settle the conjecture. This sufficient condition remains unproved. The increase at depth 8 rules out monotone decrease from the start.

### Does the whole-left bound vanish?

[LeftEnergy.lean](LeanGCT/LeftEnergy.lean) reduces this question to a single probability. Draw **one shared right half** and two independent left halves. Let $H_t$ be the probability that the resulting two shapes agree up to complementation. The earlier $C_t$ uses two independent right halves as well.

For a fixed right side $r$, write $u_m(r)$ for the average parity sign over all left inputs, so $L_m(t)=\mathbb E_r |u_m(r)|$. Theorems `moment_bounds` and `shared_identity` give

$$
L_m(t)^2 \le \mathbb E_r[u_m(r)^2] \le L_m(t), \qquad
\sum_{m\ne 0}\mathbb E_r[u_m(r)^2] = 8H_t - 1.
$$

Thus **all seven whole-left bounds tend to zero if and only if $H_t$ tends to $1/8$** (`left_decay_iff_shared`). This is a criterion. Proving that the excess $8H_t-1$ vanishes still requires an estimate on the Rule 30 dynamics.

The right-tail argument also applies inside this conditional average. By `left_tail_bound`, replacing the last $\lfloor t/5\rfloor$ bits changes each $L_m(t)$ by at most $[8(41/64)^5]^{\lfloor t/5\rfloor}$. In particular the limit question is unchanged if those bits are fixed to zero. The size of the remaining term is still unknown.

[Exhaustive counts](experiments/rule30/energy.csv) extend through depth 17. In the last column we take the largest absolute conditional mean over **all** right halves and masks, instead of averaging over right halves. Values below are rounded.

| Depth | Shared collision probability | Largest whole-left bound | Worst fixed right side |
|---:|---:|---:|---:|
| 12 | 0.132558 | 0.121390 | 0.574219 |
| 15 | 0.129303 | 0.093166 | 0.503662 |
| 16 | 0.129376 | 0.090053 | 0.519043 |
| 17 | 0.128995 | 0.092112 | 0.502014 |

The collision probability rises from 15 to 16, and the largest whole-left bound rises from 16 to 17. Neither sequence decreases at every step. The [enumerator and cross-check](experiments/rule30/#shared-right-collisions) run outside Lean.

### How much does sharing the right half cost?

[SharedDecay.lean](LeanGCT/SharedDecay.lean) proves the exact identity

$$
8(H_t-C_t)=\sum_{m\ne 0}\operatorname{Var}_r(u_m(r)).
$$

In particular $1/8\le C_t\le H_t$. At depth 17 the independent collision probability is 0.127924. Sharing the right half adds 0.001071, giving 0.128995. Both contributions above 1/8 must vanish for the desired limit.

**A conditional route to convergence.** Write $D_t=H_t-1/8$. If there are a starting depth $N$ and a fixed $0\le q<1$ with $D_{t+2}\le q D_t$ for every $t\ge N$, then Lean proves

$$
0\le D_{N+n}\le (7/8)q^{\lfloor n/2\rfloor}.
$$

The theorem `shared_limit_of_two_step` takes this two-step inequality as a hypothesis. **We have not proved the inequality for all depths.** The [exact check](experiments/rule30/verify_energy.py) covers starting depths 1 through 15. The largest observed ratio is about 0.928420 from depth 15 to 17. Finite checks cannot establish a uniform contraction.

### What can two Rule 30 updates change?

[TwoUpdates.lean](LeanGCT/TwoUpdates.lean) proves an exact local formula. For five consecutive cells $A,B,C,D,E$ at time $t$, the center at $t+2$ is

$$
A\oplus\bigl((B=C)\land(D\lor E)\bigr).
$$

To compare depths on one probability space, sample the enlarged rows at depth $t+2$ and omit two cells from each end for depth $t$. Lean checks that this gives the original distribution at both depths. The theorem `two_step_balance` says $H_t-H_{t+2}$ equals the probability of losing a match minus the probability of gaining one. A match means the two shapes agree up to complementation. A factor $q$ requires the net loss to be at least $(1-q)(H_t-1/8)$.

**A limitation of pointwise arguments.** With the entire right background fixed to zero, the conditional collision probability rises from $16/64$ at depth 3 to $336/1024$ at depth 5. Lean checks the two counts in `zero_side_values`. This example rules out contraction for every right background at every positive depth. It leaves eventual contraction of the average undecided.

**An unconditional bound on the new right inputs.** At depth $n$, replacing the two outermost right inputs changes the shared collision probability by at most

$$
8(2n+1)2^{-n}.
$$

The replacement can depend on the row. The proof bounds the chance of sensitivity to the last two inputs in a single run by $(2n+1)2^{-n}$, then covers four corners in each of two runs. At depth 42 the bound is below $1.55\times10^{-10}$.

Let $F_t$ be the collision probability at depth $t+2$ with just the two newly exposed right inputs set to zero. The old right background stays random. If $F_t-1/8\le q(H_t-1/8)$ eventually for some fixed $q<1$, then `shared_limit_of_fixed_edge` proves convergence by absorbing the error into a decreasing allowance. **This inequality remains a hypothesis.** For contraction of the original sequence itself, `two_step_of_fixed_edge` includes the error bound on the left of the hypothesis.

**Evidence beyond exact enumeration.** Through depth 17 the largest exact fixed-edge ratio was 0.9284304 rounded upward. A separate [Monte Carlo run](experiments/rule30/two_step_sample.csv) estimated the original ratios $D_{t+2}/D_t$ for starting depths 16–40. The point estimates ranged from 0.8572 to 0.9296. The [sampling method](experiments/rule30/#two-step-tests) has uncertainty, and no tested range establishes the eventual bound.

### What is proved after averaging over right backgrounds?

At depths 3 and 5, the direction of change depends on which right backgrounds we use.

| Shared right background | Depth 3 | Depth 5 |
|---|---:|---:|
| All zeros | $1/4$ | $21/64$ |
| Uniform over all backgrounds | $1/4$ | $113/512$ |

[AveragedCheck.lean](LeanGCT/AveragedCheck.lean) proves the counting formula for every depth $n+1$. For each of the $2^n$ right words, count how many of the $2^n$ left words produce each complementary pair. Squaring each count gives the number of ordered left-word pairs that agree in that bin. Sum over bins and right words and divide by $2^{3n}$. The outermost left bit only complements the table, so it can be omitted.

Lean's kernel verifies the first five numerators as 1, 6, 16, 132 and 904. For $D_t=H_t-1/8$, this gives $D_{t+2}\le (49/64)D_t$ for $t=1,2,3$, with equality at $t=3$. **This is a finite check.** The eventual contraction question remains open here.

[EdgeAverage.lean](LeanGCT/EdgeAverage.lean) also proves $4H_{t+2}=F_t+3A_t$ for every $t\ge 1$. Here $A_t$ sets the two new right bits to 11. Their OR is the only information that enters the output, so 01, 10 and 11 contribute identically. Both runs use the same two bits.

## Explore generation 12

[Open the 25-cell viewer](https://keithadler.github.io/lean-gct/?generation=12). The full multilinear polynomial has **26,942,695 nonzero terms**. The viewer computes only the two-variable slice you select.

1. The starting axes are the outermost cells, −12 and +12. With the other 23 cells zero, the slice is XOR, $x+y-2xy$. Click any corner to move the marker there.
2. Pick a cell in the grid and move its slider. The surface and the displayed slice equation update together. **Random bits** changes the cells off the axes.
3. Choose different axes below the plot. For a flat slice, try putting both axes inside the neighborhood and setting the leftmost cell to 0.5. Flipping that cell always flips the output, so the two cases average to 0.5.

Generations 6–12 use this view. Offsets are relative to the center cell at time zero. The surface height is the multilinear extension of the center cell at the selected generation. The 32-generation strip shows a separate single-seed example.

## Try Rule 30

[Open the explorer in your browser](https://keithadler.github.io/lean-gct/) and drag the surface to rotate it. No download or sign-in required. For offline use, download **Circuit.html** above.

In [Lean Studio](https://github.com/keithadler/leanstudio), build the project, open [Studio.lean](Studio.lean), select **Infoview** and put the cursor on the last `#widget` line.

Rule 30 decides the next state of a cell using its left, center and right neighbors. Its entire update rule is `l XOR (c OR r)`. Replace OR with $a+b-ab$ and XOR with $a+b-2ab$ to get

$$P(l,c,r) = l+c+r-cr-2lc-2lr+2lcr.$$

1. Drag the surface or press **Spin**. With the left input at zero, the surface is OR.
2. Move **l** to 0.5. The entire surface becomes a plane at height 0.5. At 1, the surface is the complement of OR.
3. Select a truth-table row to jump to a Boolean vertex. Reading from 111 through 000 gives **00011110**, or 30 in binary.
4. Try `x AND x`. Switch **Gate expansion** to **Multilinear** to see why $x^2$ and $x$ agree at Boolean inputs but differ between them.

The editor accepts up to eight single-letter inputs, 0, 1, parentheses and the gates NOT, AND, XOR and OR. Select any two axes and use the other sliders to take a slice. Very large expansions are limited to keep the interface responsive.

## What changes after five generations?

[Generation 4](https://keithadler.github.io/lean-gct/?generation=4) and [generation 5](https://keithadler.github.io/lean-gct/?generation=5) go straight from the truth table to the multilinear polynomial. Try moving **e** from 0 to 1 in generation 5 with the other sliders at their defaults. The surface changes from OR to XOR. With only c, r and e free, the formula is $c+r-(1+e)cr$.

[Jump to generation 3](https://keithadler.github.io/lean-gct/?generation=3) and switch between **Gate expansion** and **Multilinear**. Both surfaces pass through every Boolean vertex. Between vertices, a shared input can appear with higher powers in the gate expansion. Watch the blue nodes to see how each intermediate cell changes.

| Generation | Initial cells | Boolean neighborhoods | Gate terms | Multilinear terms |
| --- | --- | ---: | ---: | ---: |
| 1 | l c r | 8 | 7 | 7 |
| 2 | b l c r d | 32 | 143 | 25 |
| 3 | a b l c r d e | 128 | 25,087 | 101 |
| 4 | g a b l c r d e h | 512 | skipped | 369 |
| 5 | f g a b l c r d e h i | 2,048 | skipped | 1,757 |

The letters run from left to right with **c** at the center. Each row of the diagram advances one generation. The large surface shows the final center cell. The 32-generation strip below the truth table is a separate example starting from a single live cell.

### How far does this scale?

For Rule 30 generations 1–5 the viewer computes integer coefficients using a subset Möbius transform on the truth table. For $n=2t+1$ input cells this takes $O(n2^n)$ arithmetic operations and $O(2^n)$ storage. Each extra generation quadruples the table size. Once the other inputs are fixed, any two-axis slice has the form $a+bx+cy+dxy$. The viewer evaluates four corners and interpolates the mesh.

For generations 6–12, interpret each fractional input as the probability of an independent initial bit being one. The expected Boolean output is multilinear and agrees at every vertex, so it equals the unique multilinear extension. The viewer weights the possible initial rows, runs Rule 30 using bit operations and interpolates the four slice corners. It uses floating-point arithmetic and no random sampling. It never expands the full polynomial.

Binary inputs off the axes cost no branching. Each fractional input off the axes can double the work. The evaluator uses the leftmost bit symmetry, small lists of weighted partial assignments, and a 128 KiB lookup for the last eight steps of dense cases. A background worker handles large updates where supported. While dragging the same slider, the viewer reuses its two endpoint slices. Changing axes or adjusting a different cell can require a fresh calculation.

Run `node scripts/scale.mjs 12` to count terms without building the gate polynomial or rendering the expressions. This separate benchmark uses an array of signed 32-bit coefficients. At generation 12 it handles 33,554,432 input patterns and counts 26,942,695 nonzero terms. The coefficient array alone occupies 128 MiB. The interactive slice evaluator does not allocate that array.

## What the verification badge means

- [Gate expansion](LeanGCT/Circuit.lean) preserves every Boolean evaluation. Lean also checks the one-step Rule 30 polynomial and truth table.
- [Multilinearization](LeanGCT/Multilinear.lean) replaces positive exponents with one and collects like terms. Lean proves that the result agrees on all bit inputs and is the **unique** integer polynomial of degree at most one in each variable with those values. This allows constants and products of different variables.
- [Iterated Rule 30](LeanGCT/Rule30.lean) defines a circuit for any generation and position on an infinite line. Lean proves that both polynomial modes agree with synchronous cellular automaton updates on bit inputs. The viewer offers both modes for generations 1–3 and multilinear mode for 4–5. Generations 6–12 allow fractional inputs throughout the selected slice. Generations 13–10,000 keep all cells except the axes Boolean.

The uniqueness proof uses a small witness. Suppose two multilinear polynomials differ. Choose a nonzero term of their difference involving the fewest variables. Set those variables to one and all others to zero. Only the chosen term survives, contradicting agreement on all bit inputs.

The badge covers the mathematical translations. The browser executes JavaScript and does not run Lean on edits. The parser, numerical evaluation and rendering are outside the proof. The first five Rule 30 circuits and truth tables are [exported by Lean](scripts/Generations.lean). Run `node scripts/test.mjs` to check every multilinear polynomial against all its bit inputs (2,728 neighborhoods in total) and compare gate expansions for generations 1–3. The tests also compare the slice evaluator with the small polynomials, independently simulate selected neighborhoods through generation 12, and check dense slices under changes of axes. The packed simulator is compared with individual cell updates, including every axis position at generation 100, and a separate big-integer implementation through generation 10,000. The JavaScript evaluators have no Lean certificate. Run `python3 scripts/standalone.py` to regenerate the GitHub Pages and offline versions from [the widget source](widget/Circuit.js).

## How small can a determinant be?

The circuit example shows how logic becomes a polynomial. The second part of this project asks a different question about a particular polynomial, the **permanent**. How small can a matrix of affine forms be if its determinant must equal the permanent exactly?

For every field K of characteristic zero, the permanent of an n × n matrix of independent variables satisfies **dc(permₙ) ≥ ⌈n²/2⌉**. The main theorem has no rank hypotheses.

```lean
theorem dc_bound (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (↑((n * n + 1) / 2) : ℕ∞) ≤ dc (permPoly K n)
```

[See the two Hessians the proof compares ↗](https://keithadler.github.io/lean-gct/hessian.html). The page computes them exactly with integers for n from 2 to 7.

## What Lean checks

| Result | Declaration |
| --- | --- |
| An affine matrix pencil is equivalent to an affine substitution into the generic determinant | [projection_iff](LeanGCT/Complexity.lean) |
| The infimum equals the least positive witness whenever one exists | [dc_eq_find](LeanGCT/Complexity.lean) |
| Flipping the upper-right sign turns a 2 × 2 determinant into the permanent over any commutative ring | [sign_flip](LeanGCT/Small.lean) |
| dc(perm₂) = 2 in characteristic zero | [dc_perm_two](LeanGCT/Small.lean) |
| dc(perm₃) ≤ 7 over every field, by an explicit matrix and two Schur complements | [dc_perm_three_le](LeanGCT/Small.lean) |
| Every size d representation of permₙ for n ≥ 2 satisfies n² ≤ 2d in characteristic zero | [mignon_ressayre](LeanGCT/Rank.lean) |
| The rounded bound for all n, including the trivial cases | [dc_bound](LeanGCT/Complexity.lean) |
| dc(f) is at least the degree of f, and dc(detₙ) = n | [totalDegree_le_dc, dc_det](LeanGCT/Symmetry.lean) |

All polynomial identities use Mathlib's `MvPolynomial`, `Matrix.permanent` and `Matrix.det`. Sizes start at one. The extended natural value ∞ handles an empty family of representations. The lower bound does not require a general existence theorem.

## Proof guide

1. [Counting](LeanGCT/Counting.lean) counts permutations with up to three prescribed images by swapping unused values.
2. [Entries](LeanGCT/Entries.lean) evaluates formal second partial derivatives at the all-ones matrix with one diagonal entry changed to 1 − n. The permanent vanishes there. A Hessian entry vanishes for a repeated row or column. The other entries take two possible values.
3. [Rank](LeanGCT/Rank.lean) groups the coordinates by column and proves the Hessian has trivial kernel. Its rank is n².
4. [Determinant](LeanGCT/Determinant.lean) gives the affine chain rule and the rank bound 2d at a zero of an affine determinant of size d. Comparing ranks proves the claim.

## Orbit closures

[Orbit](LeanGCT/Orbit.lean) defines a GL action by linear substitutions and describes Zariski closure using polynomial equations in the coefficients. For m < d the permanent occupies the leading m × m block and is multiplied by a fresh variable to the power d − m. `Separation` and `GCT` **state conjectures**. No orbit-closure separation is claimed.

[Bridge](LeanGCT/Bridge.lean) connects these conjectures to determinantal complexity.

| Result | Declaration |
| --- | --- |
| Every linear substitution, singular or not, lands in the orbit closure, over any infinite field | `subst_mem_closure` |
| An exact representation of size d puts the padded permanent in the closure of the d × d determinant's orbit | `exact_mem_closure` |
| The `GCT` conjecture implies that dc(permₙ) eventually exceeds nᵏ for every k | `gct_dc` |

The first result follows the line M + t through invertible matrices. Only finitely many t make it singular. The second homogenizes the affine representation with the padding variable and compares values wherever that variable is nonzero.

[Symmetry](LeanGCT/Symmetry.lean) proves that X ↦ AXB multiplies the determinant by det A · det B, and that permuting and scaling rows and columns multiplies the permanent by the scale. Both are fixed by transposition. Adding one row to another fixes the determinant and changes the permanent for every n ≥ 2 (`shear_separates`). All three polynomials in the orbit-closure question are homogeneous of the right degrees.

What these results leave open, and how they relate to published GCT work, is in the [review](REVIEW.md). Border complexity, characterization by symmetry and representation-theoretic obstructions are not formalized here.

## Reproduce the check

With Git and [Elan](https://github.com/leanprover/elan) installed, run

```sh
git clone https://github.com/keithadler/lean-gct.git
cd lean-gct
lake exe cache get
./check.sh
```

The script scans the Lean sources for placeholders and extra axioms, runs `lake build`, then runs `lake env lean Audit.lean`. The audit rejects theorem dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also prints the axiom sets of the main declarations.

## Check record

- Lean 4.36.0 on Apple silicon, Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Local build with pinned Mathlib dependencies. The check also elaborates the Lean Studio widget and compares the generated examples with the committed JSON.
- Passed `./check.sh` on 2026-12-27. Lake completed 4,404 jobs. The audit checked 291 theorem declarations in the LeanGCT namespace. No `sorry` or unexpected axioms were found.

## Provenance and prior work

The determinant lower bound is due to Thierry Mignon and Nicolas Ressayre, *A quadratic bound for the determinant and permanent problem* (2004).

[futurepaul/bitcoinmath](https://github.com/futurepaul/bitcoinmath/tree/bff9a597cc478e9d46c00308589cad66adbd699d/packages/algebraic-rigidity-and-ips/AlgebraicRigidityIPS) supplies the Apache-2.0 determinant-side proof. This project extracts definitions and proofs from `Statements/DeterminantsAndIPS.lean` and `DeterminantsAndIPS.lean`, adjusts imports and namespaces, and adapts the differentiation argument to the unsigned permanent. See the file headers and [license](LICENSE).

The [OpenGoat permanent Hessian task](https://opengoat.com/c/pnp/t/109fc946de7006f148c739d7dada91da0847ac3bd941929b76d3cd8267ae76a1) records a prior accepted certificate. Its [parent task](https://opengoat.com/c/pnp/t/ba43d013541e5d44ce4fc2ad889a146f2a9486d1a889d8031c5f91bc02c9ef28) concerns the full bound. This repository makes no priority claim. [OpenAI's Lean development](https://github.com/openai/math/blob/main/lean/docs/108.md) documents a separate, asymptotically stronger cubic bound for large complex permanents, including border representations.

Licensed under [Apache 2.0](LICENSE).
