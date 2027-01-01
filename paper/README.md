# Two rings suffice

A complete classification of elementary cellular automata by their state graphs.

[Preprint](../docs/Two-Rings-Suffice.pdf) · [LaTeX](Two-Rings-Suffice.tex) · [Interactive comparison](https://keithadler.github.io/lean-gct/classify.html) · [Revision history](HISTORY.md)

From the repository root with Elan, Git and Python 3 installed, run

```sh
lake exe cache get
sh check.sh
python3 experiments/zoo/check_two_widths.py
python3 experiments/zoo/width_pairs.py 15
pip install python-flint
python3 experiments/zoo/all_widths.py
cc -O3 -o four_cells experiments/zoo/four_cells.c && ./four_cells
python3 experiments/zoo/four_cells.py
```

Node.js enables the additional browser trace checks. The Lean proofs use the toolchain pinned in lean-toolchain. Lean checks the supplied certificates without Python. The independent Python program builds full directed graphs and canonicalizes them without reading the certificates.

`width_pairs.py` compares all 88 representatives at widths 1 through 15 and lists the odd/even pairs of widths that fail. Lean proves that these are the only failures at any width, in Widths.lean. `all_widths.py` is a separate computer-assisted proof of the same result. It uses certified root enclosures from Arb, and Lean does not depend on it.

`four_cells.c` shows that the four-cell Rules 7739 and 14125 have isomorphic graphs on every ring of 1 to 24 cells and different graphs on 25. `four_cells.py` compares their full graphs separately at widths 1 through 16. It also checks three pairs of rules showing that no two of the widths 1 through 14 separate every pair of four-cell rules that the fourteen separate together. Both are outside Lean, which proves the statement about Rules 7739 and 14125 separately, in Neighbourhoods.lean. The three other pairs are checked only by the Python program.

`spectra.py` compares the spectra of the Koopman operators, with multiplicities, at widths 1 through 14. They give 77 classes. [SPECTRA.md](../SPECTRA.md) proves that this count is exact over all widths. The proof is formalized in Lean, in Spectrum.lean, Spectra.lean, SpectraCount.lean and SpectralWidths.lean.

To regenerate the permutation witnesses, run `python3 experiments/zoo/small_certificates.py`, then rerun the checks. `python3 experiments/zoo/width_certificates.py` does the same for the certificates in LeanGCT/Widths, in about ten seconds, and `python3 experiments/zoo/ring_certificates.py` for the checks in LeanGCT/Rings. The two figures are drawn from computed graphs by `python3 experiments/zoo/figures.py`. To typeset the paper, run `tectonic -o docs paper/Two-Rings-Suffice.tex`.

## Proof index

All paths below are relative to LeanGCT. The small-ring results belong to the LeanGCT.Classification.Small namespace, and the spectral ones to LeanGCT.Spectrum and LeanGCT.Classification.Spectra.

| Statement | File | Declaration |
|---|---|---|
| Two widths and 88 classes | Classification.lean | two_widths, classification, exactly_88 |
| Odd widths and obstruction at a single width | Twins.lean, Minimal.lean | wolfram_24_46, one_width_never_suffices |
| Necessary parity condition | Parity.lean | both_parities |
| Complete labels at each of the first four widths | SmallRings.lean, SmallCertificates.lean | identifies, width1 through width4 |
| Exact signature and sharp threshold | Threshold.lean | complete, threshold, irredundant |
| 15 joint partitions and four deletion counts | Census.lean | census1 through census1234, deletion0 through deletion3 |
| Every complete set of widths | Widths.lean | complete_widths, odd_even |
| Maps that differ by a shift | Drift.lean | Drift.conjugate |
| Wider neighbourhoods need larger rings | Wide.lean, Neighbourhoods.lean | wider_neighbourhoods, no_finite_set, same_below_25, differ_at_25 |
| Exponential growth of the largest width | Patterns.lean, Cycles.lean | Patterns.every_divisor, Patterns.exponential |
| Spectra and 77 classes | Spectrum.lean, Spectra.lean, SpectraCount.lean | charpoly_iff, spectral_classification, five_cells, exactly_77 |
| Widths 5 and 6 suffice for spectra, and no single width does | SpectralWidths.lean | five_and_six, one_width_never_spectral |
| Representative pairs merged at widths 3 and 4 | PairCounts.lean | mem_ties, pairs3, pairs4 |
