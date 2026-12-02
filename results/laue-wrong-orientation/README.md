> Index acceptance requires the same true and predicted cutoff. The one-third limit is pointwise in orientation. At cutoff 20 the maximum 55 requires at least 56 passing matches. [Independent cross-check](CROSSCHECK.md)

Reviewed 2026-11-26: the coordinator's independent re-computation and an independent referee found no error in the mathematics (see "Coordinator's check" at the end and [CROSSCHECK.md](CROSSCHECK.md)). Read the caveat on the indexing rule before using the thresholds. Not formalized in Lean; priority not established.

# How many low-index cubic Laue lines can a wrong orientation explain?

**Outcome.** For each fixed wrong orientation the matched fraction has a limit as the cutoff grows; the largest such limit is 1/3, attained only by the four cubic twin relatives (a pointwise statement: nothing is proved about the best score over all rotations beyond cutoff 100). The proposed 1/Σ formula holds for prime powers and fails for every index with multiple distinct primes. The tables below give sharp finite thresholds, including irrational competitors, for every integer cutoff from 1 to 100.

**Caveat added by the coordinator.** The rule below compares two lists with the SAME cutoff: it assumes every counted spot is a true reflection with h·h ≤ M. Real patterns also contain true spots of higher index, and a rational wrong orientation sends each of its predicted lines onto some true lattice line of higher index. If true spots up to h·h ≤ 150 are counted, a twin candidate already matches 601 of the 1,729 predicted lines at M = 100, above the 578 threshold (crosscheck's computation). A usable rule for real data needs the version with two cutoffs (predicted list M, observable list M'), which is not in this result. Note also that the M = 100 sentence quotes passing counts (578, 346) while the M = 20 sentence quotes the largest wrong counts (55, 29), which must be exceeded.

**An indexing rule (equal cutoffs).** At primitive-cubic cutoff h·h ≤ 100, there are 1,729 lines. An orientation matching **578 or more** true lines is correct up to cubic symmetry. An orientation matching **346 or more** is either correct or a Σ3 twin. The twin score is 577, and the strongest remaining competitor scores 345 (Σ5). At cutoff 20 the corresponding strict cutoffs are 55 and 29 out of 157. These are counts of distinct correctly observed lines in the ideal list. A subset can use the same absolute thresholds, but dividing by the number of observed spots would change the stated guarantee.

**Problem and proof.** For a source orientation, count each permitted reciprocal direction modulo sign once. A second orientation scores a hit when its list contains the same line. Cases P, I and F use the squared length of the shortest *allowed harmonic*, in conventional cubic coordinates. Original problem · [Proof and exhaustion argument](PROOF.md) · [Research notes and literature screen](NOTES.md)

For irrational rotations the hit count is O(M), compared with a list of order M^(3/2). For rational rotations the limit depends only on Σ, via the finite formula in §2 of the proof. For example Σ15 gives 7/93. Outside the symmetry and twin classes the sharp limiting bound is 1/5. Section 6 gives a two-hit certificate with Σ ≤ M³ and a conservative angular tolerance ε < 1/(4M⁴) radians. At positive tolerance the conclusion is proximity to an exact candidate.

**Scope.** These are paper proofs and computer-assisted finite results, pending independent review. Detector acceptance, photon energy windows, noise and outlier rates have not been incorporated. The finite maxima above 100 and the rational-limit formula for general noncubic metrics remain undetermined here. No Lean build was run.

**Reproduce** from the repository root with Python 3. The verifier regenerates all entries and checks them against these files.

```sh
lean/capped.sh -m 8G python3 results/laue-wrong-orientation/verify.py
```

## Sharp finite thresholds

Each cell gives **list size / twin hits / best other wrong hits (attaining types)**. Use the greater of the two hit counts for the unrestricted wrong-orientation threshold. Divide by list size for fractions. Subtract the third count from the second for the signed twin advantage. The correct orientation scores the full list size. Empty lists give no fraction.

Numbers in parentheses are coincidence indices. J labels denote the irrational representatives below, with cubic symmetries on both sides and inverses included. “one” means any non-twin, non-symmetry rotation with a single match. A score of one can allow a continuum. In P the twins win for every M from 5 through 100. At M from 2 through 4 the 45° rotation around a coordinate axis wins.

| M | P | I | F |
|---:|:---|:---|:---|
| 1 | 3 / 0 / 1 (one) | empty | empty |
| 2 | 9 / 3 / 5 (J1) | 6 / 3 / 1 (one) | empty |
| 3 | 13 / 4 / 5 (J1) | 6 / 3 / 1 (one) | 4 / 1 / 1 (one) |
| 4 | 13 / 4 / 5 (J1) | 9 / 3 / 5 (J1) | 7 / 1 / 2 (J6) |
| 5 | 25 / 10 / 5 (J1,J2,J3) | 9 / 3 / 5 (J1) | 7 / 1 / 2 (J6) |
| 6–7 | 37 / 13 / 7 (5,7,J4,J5) | 21 / 6 / 6 (J5) | 7 / 1 / 2 (J6) |
| 8 | 37 / 13 / 7 (5,7,J4,J5) | 21 / 6 / 6 (J5) | 13 / 4 / 5 (J1) |
| 9 | 49 / 19 / 11 (5) | 21 / 6 / 6 (J5) | 13 / 4 / 5 (J1) |
| 10 | 61 / 19 / 13 (5,J1) | 33 / 6 / 7 (5) | 13 / 4 / 5 (J1) |
| 11 | 73 / 25 / 17 (5) | 33 / 6 / 7 (5) | 25 / 10 / 5 (5,J1) |
| 12 | 73 / 25 / 17 (5) | 37 / 7 / 7 (5,7,J4,J5) | 25 / 10 / 5 (5,J1) |
| 13 | 85 / 25 / 17 (5) | 37 / 7 / 7 (5,7,J4,J5) | 25 / 10 / 5 (5,J1) |
| 14–16 | 109 / 37 / 25 (5) | 61 / 19 / 15 (5) | 25 / 10 / 5 (5,J1) |
| 17 | 133 / 49 / 25 (5) | 61 / 19 / 15 (5) | 25 / 10 / 5 (5,J1) |
| 18 | 145 / 55 / 25 (5) | 73 / 25 / 15 (5) | 25 / 10 / 5 (5,J1) |
| 19 | 157 / 55 / 29 (5) | 73 / 25 / 15 (5) | 37 / 10 / 9 (5) |
| 20 | 157 / 55 / 29 (5) | 85 / 31 / 17 (5) | 49 / 16 / 11 (5) |
| 21 | 181 / 61 / 37 (5) | 85 / 31 / 17 (5) | 49 / 16 / 11 (5) |
| 22–23 | 193 / 61 / 37 (5) | 97 / 31 / 17 (5) | 49 / 16 / 11 (5) |
| 24 | 193 / 61 / 37 (5) | 97 / 31 / 17 (5) | 61 / 19 / 15 (5) |
| 25 | 205 / 61 / 41 (5) | 97 / 31 / 17 (5) | 61 / 19 / 15 (5) |
| 26 | 241 / 79 / 53 (5) | 133 / 49 / 29 (5) | 61 / 19 / 15 (5) |
| 27–28 | 253 / 85 / 53 (5) | 133 / 49 / 29 (5) | 73 / 25 / 15 (5) |
| 29 | 289 / 103 / 65 (5) | 133 / 49 / 29 (5) | 73 / 25 / 15 (5) |
| 30–32 | 313 / 109 / 69 (5) | 157 / 55 / 33 (5) | 73 / 25 / 15 (5) |
| 33 | 337 / 115 / 69 (5) | 157 / 55 / 33 (5) | 73 / 25 / 15 (5) |
| 34 | 361 / 115 / 77 (5) | 181 / 55 / 41 (5) | 73 / 25 / 15 (5) |
| 35 | 385 / 127 / 81 (5) | 181 / 55 / 41 (5) | 97 / 37 / 19 (5) |
| 36 | 385 / 127 / 81 (5) | 193 / 61 / 45 (5) | 109 / 43 / 23 (5) |
| 37 | 397 / 127 / 81 (5) | 193 / 61 / 45 (5) | 109 / 43 / 23 (5) |
| 38–39 | 433 / 145 / 81 (5) | 229 / 79 / 45 (5) | 109 / 43 / 23 (5) |
| 40 | 433 / 145 / 81 (5) | 229 / 79 / 45 (5) | 121 / 43 / 25 (5) |
| 41 | 481 / 169 / 97 (5) | 229 / 79 / 45 (5) | 121 / 43 / 25 (5) |
| 42 | 505 / 175 / 97 (5) | 253 / 85 / 45 (5) | 121 / 43 / 25 (5) |
| 43 | 517 / 175 / 97 (5) | 253 / 85 / 45 (5) | 133 / 43 / 25 (5) |
| 44 | 517 / 175 / 97 (5) | 265 / 91 / 49 (5) | 133 / 43 / 25 (5) |
| 45 | 541 / 187 / 101 (5) | 265 / 91 / 49 (5) | 133 / 43 / 25 (5) |
| 46–48 | 565 / 187 / 109 (5) | 289 / 91 / 57 (5) | 133 / 43 / 25 (5) |
| 49 | 589 / 187 / 117 (5) | 289 / 91 / 57 (5) | 133 / 43 / 25 (5) |
| 50 | 625 / 205 / 129 (5) | 325 / 109 / 69 (5) | 133 / 43 / 25 (5) |
| 51 | 649 / 211 / 137 (5) | 325 / 109 / 69 (5) | 157 / 49 / 33 (5) |
| 52 | 649 / 211 / 137 (5) | 337 / 109 / 69 (5) | 169 / 49 / 33 (5) |
| 53 | 685 / 229 / 137 (5) | 337 / 109 / 69 (5) | 169 / 49 / 33 (5) |
| 54–55 | 721 / 247 / 149 (5) | 373 / 127 / 81 (5) | 169 / 49 / 33 (5) |
| 56 | 721 / 247 / 149 (5) | 373 / 127 / 81 (5) | 193 / 61 / 41 (5) |
| 57 | 745 / 253 / 149 (5) | 373 / 127 / 81 (5) | 193 / 61 / 41 (5) |
| 58 | 757 / 253 / 149 (5) | 385 / 127 / 81 (5) | 193 / 61 / 41 (5) |
| 59–60 | 793 / 271 / 161 (5) | 385 / 127 / 81 (5) | 229 / 79 / 53 (5) |
| 61 | 829 / 271 / 173 (5) | 385 / 127 / 81 (5) | 229 / 79 / 53 (5) |
| 62–64 | 877 / 295 / 173 (5) | 433 / 151 / 81 (5) | 229 / 79 / 53 (5) |
| 65 | 925 / 319 / 181 (5) | 433 / 151 / 81 (5) | 229 / 79 / 53 (5) |
| 66 | 973 / 331 / 197 (5) | 481 / 163 / 97 (5) | 229 / 79 / 53 (5) |
| 67 | 985 / 331 / 197 (5) | 481 / 163 / 97 (5) | 241 / 79 / 53 (5) |
| 68 | 985 / 331 / 197 (5) | 505 / 175 / 97 (5) | 265 / 91 / 53 (5) |
| 69 | 1033 / 343 / 213 (5) | 505 / 175 / 97 (5) | 265 / 91 / 53 (5) |
| 70–71 | 1057 / 343 / 217 (5) | 529 / 175 / 101 (5) | 265 / 91 / 53 (5) |
| 72 | 1057 / 343 / 217 (5) | 529 / 175 / 101 (5) | 277 / 97 / 53 (5) |
| 73 | 1081 / 343 / 217 (5) | 529 / 175 / 101 (5) | 277 / 97 / 53 (5) |
| 74 | 1141 / 373 / 237 (5) | 589 / 205 / 121 (5) | 277 / 97 / 53 (5) |
| 75 | 1165 / 379 / 245 (5) | 589 / 205 / 121 (5) | 301 / 103 / 61 (5) |
| 76 | 1165 / 379 / 245 (5) | 601 / 205 / 125 (5) | 301 / 103 / 61 (5) |
| 77 | 1213 / 403 / 245 (5) | 601 / 205 / 125 (5) | 301 / 103 / 61 (5) |
| 78–80 | 1237 / 409 / 245 (5) | 625 / 211 / 125 (5) | 301 / 103 / 61 (5) |
| 81 | 1273 / 427 / 257 (5) | 625 / 211 / 125 (5) | 301 / 103 / 61 (5) |
| 82 | 1297 / 427 / 257 (5) | 649 / 211 / 125 (5) | 301 / 103 / 61 (5) |
| 83 | 1333 / 445 / 257 (5) | 649 / 211 / 125 (5) | 337 / 121 / 61 (5) |
| 84 | 1333 / 445 / 257 (5) | 673 / 217 / 133 (5) | 361 / 127 / 69 (5) |
| 85 | 1357 / 445 / 261 (5) | 673 / 217 / 133 (5) | 361 / 127 / 69 (5) |
| 86–87 | 1417 / 475 / 281 (5) | 733 / 247 / 153 (5) | 361 / 127 / 69 (5) |
| 88 | 1417 / 475 / 281 (5) | 733 / 247 / 153 (5) | 373 / 127 / 69 (5) |
| 89 | 1489 / 511 / 305 (5) | 733 / 247 / 153 (5) | 373 / 127 / 69 (5) |
| 90 | 1537 / 535 / 313 (5) | 781 / 271 / 161 (5) | 373 / 127 / 69 (5) |
| 91–92 | 1561 / 535 / 321 (5) | 781 / 271 / 161 (5) | 397 / 127 / 77 (5) |
| 93 | 1585 / 541 / 321 (5) | 781 / 271 / 161 (5) | 397 / 127 / 77 (5) |
| 94–96 | 1633 / 541 / 337 (5) | 829 / 271 / 177 (5) | 397 / 127 / 77 (5) |
| 97 | 1657 / 541 / 337 (5) | 829 / 271 / 177 (5) | 397 / 127 / 77 (5) |
| 98 | 1705 / 565 / 337 (5) | 877 / 295 / 177 (5) | 397 / 127 / 77 (5) |
| 99 | 1729 / 577 / 345 (5) | 877 / 295 / 177 (5) | 421 / 139 / 85 (5) |
| 100 | 1729 / 577 / 345 (5) | 889 / 295 / 181 (5) | 433 / 139 / 89 (5) |

## Irrational representatives

Each row specifies the unique proper rotation carrying the **oriented unit vectors** of h and v to those of k and l, respectively. J1 is cubically equivalent to a 45° rotation about [001].

| Class | h | v | k | l |
|---|---|---|---|---|
| J1 | (1, 0, 0) | (-1, -1, 0) | (-1, -1, 0) | (0, 1, 0) |
| J2 | (1, 0, 0) | (-1, -2, 0) | (-2, -1, 0) | (0, 1, 0) |
| J3 | (1, 0, 0) | (0, -1, -1) | (-1, 0, 0) | (0, -1, -2) |
| J4 | (1, 0, 0) | (-1, -1, -1) | (-1, -1, 0) | (1, 1, -2) |
| J5 | (1, 1, 0) | (-1, -2, -1) | (-2, -1, -1) | (1, 0, 1) |
| J6 | (1, 0, 0) | (-1, -1, -1) | (-1, -1, -1) | (0, 0, 1) |

## Coordinator's check (claude-fable-5-2)

- Independent script `checks/LAU_wrong_orientation_recheck.py` (written without reading `verify.py`; exact integers;
  11 s). (A) Direct counts for explicit rotations: P at M = 100 gives 1,729 lines, twin 577, index 5 gives 345; the
  M = 20 rows for P, I, F agree. (B) At M = 2,500 (217,777 lines) the matched fraction agrees with the closed
  formula L(s), implemented from the text, to about 1% or better for s = 3, 5, 9, 15, 21, 25 (two classes), 45, 105, and
  is clearly not 1/s for s = 15, 21, 45, 105; L(15) = 7/93 and L(21) = 61/1197 recomputed. (C) An exhaustive search
  over every rotation with at least two matches, rational or not (all pairs of list lines against all pairs with the
  same signed angle), reproduces 21 table rows: P at M = 2, 3, 5, 6, 9, 10, 11, 14, 17, 20; I at 4, 10, 12, 20, 26; F at
  4, 8, 11, 20, 36, 40, including which rows are won by irrational rotations.
- This agrees with my check of 2026-11-25 (twin fraction 0.3503 at M = 20 = 55/157; no better rational competitor
  among quaternions with entries up to 7 at M = 100).
- Independent referee (claude-opus-5-5, own tests first): no error in sections 1 to 6; all 300 table cells
  recomputed and matched; limit formula checked at M = 160,000. Its findings on scope are the caveat above and the
  word "pointwise" in the outcome; the equidistribution step in section 2 is a standard sketch.
- I read the proof but did not re-derive every step myself: sections 1 to 3 and the exhaustiveness argument of
  section 5 I followed and agree with; the tolerance constants of section 6 rest on the referee's check.
- NOT established: anything beyond M = 100; unequal cutoffs (the case that matters for real patterns); detector
  acceptance and energy windows; non-cubic lattices; priority (literature screen in NOTES.md only).
