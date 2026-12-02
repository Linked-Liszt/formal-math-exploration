# Research notes

The earlier controlled calculation sampled prime powers. At these indices the local inward and outward changes of primitive length balance exactly to 1/Σ. Treating the cutoff as a separate test at each prime is tempting but undercounts a shortening at one prime that compensates for a lengthening at another. The first mixed index, 15, distinguishes the formulas.

## Numerical cross-checks

The following are exact P counts, all for the same ball. The last column is the analytic limit. The scan includes every sorted nonnegative primitive quaternion of odd squared norm equal to each specified index. Distinct counts at the same index certify inequivalent orientations for the list score; equal counts alone do not imply equivalence. The asymptotic proof covers *every* rational rotation including even quaternion norms and half turns.

```
index quaternion M=800 matches / 39409 limit
3 (1, 1, 1, 0) 13111 1/3
5 (2, 1, 0, 0) 7861 1/5
7 (2, 1, 1, 1) 5659 1/7
9 (2, 2, 1, 0) 4343 1/9
13 (2, 2, 2, 1) 3016 1/13
13 (3, 2, 0, 0) 3029 1/13
15 (3, 2, 1, 1) 2937 7/93
21 (3, 2, 2, 2) 2005 61/1197
21 (4, 2, 1, 0) 2011 61/1197
27 (4, 3, 1, 1) 1448 1/27
27 (5, 1, 1, 0) 1455 1/27
33 (4, 3, 2, 2) 1227 137/4389
33 (4, 4, 1, 0) 1223 137/4389
33 (5, 2, 2, 0) 1223 137/4389
45 (4, 4, 3, 2) 1009 4291/163215
45 (5, 4, 2, 0) 1005 4291/163215
45 (6, 2, 2, 1) 1009 4291/163215
65 (6, 4, 3, 2) 632 191/11895
65 (6, 5, 2, 0) 635 191/11895
65 (7, 4, 0, 0) 629 191/11895
65 (8, 1, 0, 0) 629 191/11895
```

The earlier NumPy verifier was also run via capped uv at M=50,200,800 and for its quaternion box at M=20,50,100. Its rounded values agree in the overlapping cases. It supplies a lower bound in the finite optimization because it restricts quaternion coordinates and only scores rational rotations.

## Exhaustion and checks

A raw bound on Σ from two hits grows as M³. Scanning every quaternion under that bound is unnecessary. A trial using a lower bound on the number of matches with integral image had poor bounds near M=100, where many lengths have odd square divisors. Grouping by the *pair* of primitive squared lengths instead gave a useful pigeonhole bound. At P cutoff 100 there are just 109 ordered compatible shell pairs, compared with a best non-twin score of 345. This leaves a short seed search independent of the unknown denominator. A second bound from the exact size of a plane disposes of irrational rotations except on small lists. The exhaustive signed Gram comparison handles every remaining tie.

The final verifier retests the local tails by direct compressed residue counts at prime powers 3, 5, 7 and 9. It checks all primitive quaternions with coordinates from 0 through 4 for parity, scaling and half-turn recovery, counts the four right cosets, and directly scores a known twin across all 300 list/cutoff combinations. The M=800 loop checks both primitive image length and parity on every direction for every quaternion printed above. The small-list search explicitly examines frame pairs of right angle, either handed choice of oriented normal relative to the target lines, and rotations of irrational entries. These exact finite tests supplement the proofs. The tolerance estimate uses a Gram gap; the verifier also exercises a near-identity rational perturbation that matches the whole list within a tiny angle.

For tetragonal or hexagonal cells, the projective-frame argument still works in a lattice basis through its conclusion that the coordinate map is a scalar times a rational matrix. For a fixed invertible basis the bounded-index ellipsoid lies in a coordinate cube of side O(√M), so rotations outside the similarity group have O(M) hits by the same plane argument. The cubic Smith invariants and parity action would need separate proofs for a different metric. We did not compute noncubic sharp thresholds.

## Literature screen

Searches conducted 2026-11-26, using topic-only queries. This was a brief screen, with no claim of novelty or exhaustive citation tracking.

- “cubic coincidence rotations quaternion denominator multiplicity coincidence index cubic lattices primitive cubic” returned the classical rational parametrization, the index/denominator identity for P/I/F, and counts of coincidence lattices or rotations by index. These results concern a lattice intersection or the distribution of rotations. Here membership uses the shortest allowed representative on each image line and a simultaneous radial cutoff. [Solution of the coincidence problem in dimensions d ≤ 4](https://arxiv.org/abs/math/0605222), [Coincidence-site lattices and complete pattern-shift in cubic crystals](https://journals.iucr.org/paper?buy=yes&cnor=a10612), [Multiple CSLs for the body centered cubic lattice](https://arxiv.org/abs/math/0605521).
- “Laue diffraction indexing reliability fraction matched reflections wrong orientation pseudosymmetry twin exact threshold” returned dictionary matching, symmetry-based filtering and a branch-and-bound indexer with a simulation-selected threshold. None of the screened records gave the all-orientations optimum for the bounded line list. [LaueMatching](https://journals.iucr.org/j/issues/2026/02/00/yr5159/index.html), [Indexing of superimposed Laue diffraction patterns](https://onlinelibrary.wiley.com/doi/full/10.1107/S1600576722006021).
- “EBSD pseudosymmetry indexing confidence index orientation discrimination dictionary indexing twin pseudosymmetry simulation primary study” returned studies of empirical or intensity-based discrimination and orientation-dependent confidence. [Crystal orientation and detector distance effects](https://journals.iucr.org/paper?buy=yes&cnor=yr5068), [Orientation effects on indexing](https://www.sciencedirect.com/science/article/pii/S0304399104002128).

## Reproduction

From the repository root run `lean/capped.sh -m 8G python3 results/laue-wrong-orientation/verify.py`. Only the Python standard library is required. The program reads the two Markdown tables and performs its own enumeration. No solver, random seed, generated cache, or external bibliographic data is required.

The verifier additionally compares complete numerator-matrix enumerations at Σ=3,5,7 with the stated cubic double cosets, checks the 45° class against its axis formula, and tests the two-hit denominator divisor on small finite examples. A full local run takes about 13 seconds and uses about 20 MiB peak resident memory.
