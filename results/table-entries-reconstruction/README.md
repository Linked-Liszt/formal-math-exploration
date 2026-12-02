> The table gives span 73 for an 18-mark ruler. Appending two marks implies 75 for the 20-mark comparison. Independent algorithms reproduce all eight entries. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# Four reconstruction table entries

Exact finite computations settle all four targets. Every published earlier entry was reproduced. The exhaustive conclusions await an independent referee. The standalone Lean file verifies the specific permutation, homometry and ruler witnesses.

## 1. Permutation patterns — s(11) = s(12) = 5

Take all subsequences on k positions, standardize each by relative value rank, and keep every multiplicity. The least positive k for which this multiset distinguishes all labelled permutations is 5 at both lengths. Ma, Zhong and Zhang give the intervals [5,8] and [5,9] in Table 2. The replay recovers their first ten thresholds, **1, 2, 3, 4, 4, 4, 4, 5, 5, 5**. [Journal table](https://www.aimsciences.org/article/doi/10.3934/amc.2025044)

All 39,916,800 and 479,001,600 permutations, respectively, had distinct marked-card keys within inversion slices. Four positions fail. Start with 13026475 and 20315746 in zero-based notation and append the same new maxima in increasing order. Lean checks the resulting four-deck collisions at both target lengths. This gives a sharp information threshold for unlabelled collections of rank measurements.

## 2. Homometric point sets — A401047(30) = 28,467

Take subsets of the integer line of exact diameter n, identify translations and reflections of each set, and count unordered pairs of distinct classes with the same multiset of ordinary positive distances. The source record ends at 29. [OEIS A401047](https://oeis.org/A401047)

| Diameter | Reflection classes visited | Pairs passing product filter | Pairs with identical distance counts |
|---:|---:|---:|---:|
| 30 | 268,451,840 | 28,468 | **28,467** |
| 31 | 536,887,296 | 44,296 | **44,292** |
| 32 | 1,073,774,592 | 60,963 | **60,956** |
| 33 | 2,147,516,416 | 92,469 | **92,461** |

All rows 0–29 matched the published values. At diameter 26 the total is 5,775, the published control that includes a four-class fiber. At diameter 34 the central cardinality slice needs over 9.3 GB for records alone, beyond the 6 GiB cap of this search. Finer partitioning could extend the census. The diameter-30 sets {0,3,17,19,25,30} and {0,3,5,16,22,30} provide two explicit equal-scatterer specimens with identical ideal aperiodic Patterson data.

## 3. Five-Golomb rulers — A395265(20) = 56

Minimize the span of twenty distinct integer marks subject to at most five representations of each positive difference. The earlier optima for one through nineteen marks all replayed. A gap-sum bound excludes diameters through 54. The search at 55 exhausted 15,266,561 recursive calls. At 56 it found the following ruler. [OEIS A395265](https://oeis.org/A395265) · [Gupta–O’Bryant, Table 1](https://arxiv.org/html/2605.14229v2#T1)

```text
0 1 2 3 8 12 14 18 21 26 28 31 35 39 44 47 50 54 55 56
```

Lean checks all positive lags through 56. Larger lags cannot occur between these marks. For a linear array constrained to this maximum baseline repetition, the witness gives the minimum required span in lattice units.

## 4. Width-two nonograms — A383345(23) = 36,348,568,007,040

Count labelled 23-by-2 grids uniquely determined by the ordered lengths of filled runs in every row and column. A four-way decision diagram counts whether each grid admits any distinct grid with those clues. It covers all 70,368,744,177,664 grids and reproduces the published heights 0–22. At width two the row clue only distinguishes weights 0, 1 and 2, so the yesnogram variant gives the same result. [Felgenhauer’s OEIS entry](https://oeis.org/A383345)

## Reproduction

From the repository root run the following sequentially. The first check takes under a second, uses only Python's standard library, and includes negative controls and literal nonogram enumeration through height six. The second rebuilds four C++17 programs, replays every earlier term and prints the target rows. On this machine the permutation search took about 42 seconds and the distance census about 4 minutes 48 seconds. Each inversion slice, cardinality slice, ruler diameter and nonogram height receives an atomic scratch checkpoint keyed by executable digest. Choose a fresh A18_REPLAY value for an independent run or reuse the same value to resume.

```bash
r=results/table-entries-reconstruction
lean/capped.sh -m 6G python3 -B "$r/verify.py"
A18_REPLAY=referee1 lean/capped.sh -m 6G bash "$r/run.sh"
(cd lean && ./capped.sh -m 12G lake env lean ../results/table-entries-reconstruction/Check.lean)
```

The Lean theorem names are `ReconstructionTables.fourCollision11`, `fourCollision12`, `homometric30` and `ruler56` in the same namespace. Each prints only `propext`, `Classical.choice` and `Quot.sound`. The exhaustive exclusions and counts are computer-assisted. See [PROOF.md](PROOF.md) for their coverage arguments and [NOTES.md](NOTES.md) for source checks, controls and search details.

**Independent referee priorities**

1. Recompute permutation injectivity with a different deck invariant and verify the lower witnesses from position subsets.
2. Recount diameter 30 using full lag vectors and an independent reflection convention.
3. Recheck the ruler slack inequalities and run a separate exclusion at diameter 55.
4. Audit the nonogram queue encoding, acceptance condition and language union, then reproduce height 23.
