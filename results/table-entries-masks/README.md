> The comparator is Gordon’s v3 Figure 1. Its 71 further cells include a previously tabulated positive parameter. Lean covers the sharp mask peak and finite statements. Other exclusions and orbit counts use exact enumeration. [Independent cross-check](CROSSCHECK.md)

proved in Lean

# A17 — four table entries

## 1. Cyclic almost difference sets

**A 20-of-56 mask is impossible with the requested sidelobes. Its smallest achievable peak sidelobe is eight.** Gordon's (56,20,6,5) cell asks for five off-origin overlaps of six and fifty of seven in the cyclic group. The stronger lower bound and a matching 20-site example are standalone Lean theorems, `A17.mask56_20_peak` and `A17.mask56_20_attains`. [Gordon §IV, Figure 1](https://arxiv.org/html/2408.16721v3#S4.F1)

The short obstruction counts ordered differences modulo four. A hypothetical peak of seven would force a sum of two integer squares equal to twelve. Independently, the extended period-54 search checked 9,703 weight-eight affine classes against 1,086,601 weight-twelve necklaces and found zero compatible even-shift profiles. A chopper designer can use the explicit peak-eight mask or select a different duty cycle if two adjacent sidelobe levels are essential.

**71 Figure 1 dashes decided in this run** (30 witnesses and 41 exclusions), up to complementation. The entries in each column are weights.

| Period | Exists | Excluded |
|---:|---|---|
| 56 | 21, 22 | 20, 23, 24, 25, 26, 27, 28 |
| 57 | 21, 22, 25, 26 | 19, 20, 23, 24 |
| 58 | 18, 20, 21, 24, 25, 26, 27 | 22, 23 |
| 59 | 18, 20, 24, 25 | 19, 21, 22, 23, 26, 27, 28 |
| 60 | 20, 23, 24, 30 | 18, 19, 21, 22, 25, 27, 28 |
| 61 | 19, 20, 23, 27, 29 | 18, 24, 26 |
| 62 | 22, 26, 30 | 20, 21, 24, 25, 31 |
| 63 | 22 | 18, 20, 23, 28, 29, 30 |

Together with the five exclusions in the preceding refereed run, the 17 Machina witnesses and its separate Paley observation at (61,30), these decisions account for **all 94 dashes** in Gordon’s figure. [Earlier referee](../cyclic-masks-and-correlations/CROSSCHECK.md) · [Machina family](https://lean.up.railway.app/)

Each affirmative cell has a list of occupied sites and a per-lag integer check. [Proof and exact search covers](PROOF.md) · [Standalone Lean statements](Check.lean) · [Source audit and control runs](NOTES.md)

## 2. Binary orthogonal matrices

**A344674(13) = 9.** Over the binary field, the thirteen translates of the complement of {0,1,3,9} attain row weight nine. A larger minimum would force thirteen distinct intersecting two-subsets on thirteen points, whose maximum family size is twelve. `A17.matrix_order13` proves attainment and the upper bound with an actual matrix and its transpose. This gives a reversible parity-code benchmark. [OEIS A344674](https://oeis.org/A344674)

## 3. Binary matrices with total support

**A326343(7) = 13,030,586** under independent row and column permutations. Every one-entry must extend to a perfect matching. There are 12,967,244 connected types; the remaining 63,342 are multisets of smaller components. The bicolored graph census recovers all six earlier quotient counts. Weighting each representative by its exact labeled orbit size independently recovers the published 242,195,084,946,431 labeled patterns at seven. These classes are distinct support patterns for matrix-balancing tests. [Quotient sequence](https://oeis.org/A326343/internal) · [Labeled sequence](https://oeis.org/A326342/internal) · [Census log](support.log)

## 4. Optical orthogonal codes

**There are 14,019,989 inequivalent optimal (71,4,2,1) codes, including 1,910,910 perfect codes.** A code has eight four-pulse words. Each word may be shifted independently and all words may be multiplied by a common unit. The source lists lower bounds of 6,116,889 and 744,092. The fixed counts for all codes are 935,257,400 for the identity, 46,141,830 for inversion and zero for the other 68 units. Both published counts at lengths 67 and 73 agree with the same enumeration. A perfect code covers all 70 nonzero directed differences. [Baicheva–Topalova, Definitions 1–2 and Table 1](https://www.moi.math.bas.bg/~tsonka/PubOOCv421.pdf) · [Fixed counts](ooc71.log) · [Counts by omitted colors](holes71.log)

An additional control exposed a one-class omission at length 47. A separate explicit enumeration recovered every archived class and one additional perfect code, giving **12,215 classes, 1,278 perfect**. The five words, their direct Lean check and the archive comparison are included. [Control result](control47.log) · [Comparison algorithm](control47.py) · [Authors’ archive](https://www.moi.math.bas.bg/moiuser/~tsonka/Optical.rar)

## Checking the results

Run these from the repository root. The fast verifier uses the Python standard library and completes in seconds. The full replays compile C++20 search code, one group at a time. Use a fresh scratch directory to regenerate its checkpoints. The support replay needs nauty's `genbg` or `nauty-genbg` in PATH, or its path in `GENBG`. The prime-field replay uses x86 carryless multiplication; its AVX-512 acceleration is selected at compile time.

```sh
d=results/table-entries-masks
s=.scratch/table-entries-masks-replay
lean/capped.sh -m 6G python3 "$d/verify.py"
(cd lean && ./capped.sh -m 12G lake env lean ../results/table-entries-masks/Check.lean)
for group in controls 56 57 58 norm 60 62 63 support ooc; do
    lean/capped.sh -m 6G python3 "$d/replay.py" "$group" "$s" || exit 1
done
lean/capped.sh -m 6G python3 "$d/control47.py"
```

Lean checks the sharp 20-of-56 peak, the order-13 optimum and the listed affirmative masks. The other mask exclusions and the class counts are computer-assisted proofs whose covers are set out in PROOF.md. Independent coordinator review is pending.

**Referee priorities**

1. Recheck the four-class pair identity and compare the strong peak theorem to Gordon's overlap convention.
2. Replay all admissible row splits, translations and prime norm-orbit chunks. Check the binary-matrix theorem against the OEIS field convention.
3. Verify the bicolored graph quotient, strict Hall test, and labeled orbit-mass checksum at order seven.
4. Reimplement the length-71 weighted cover, retaining distinct translation classes with identical support, and compare all four hole subcounts.
