> The tree paper already implies the seven-leaf set threshold. Its Figure 5 prints one five-card vector with two multiplicities exchanged. The nine-deck result is a lower bound. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# Four finite reconstruction tests

Exact computation settles the three first tests. Two independently implemented enumerations agree on each. The ninth-deck calculation gives a lower bound. Coordinator review is pending.

## 1. Fair-deletion trace distance

At each fixed length n, delete each bit independently with probability 1/2, keeping the order and length of the surviving trace. Minimize total variation between the complete one-trace laws of two distinct n-bit inputs. The episode reports testing every length through ten and prints the value at ten. The asymptotic paper defines the objective in its introduction. [Episode, “The numbers in the video”](https://aiprovedwhat.com/episodes/122-trace-reconstruction-bounds/) · [Preprint, one-trace theorem](https://github.com/openai/math/blob/main/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/build/sections/introduction.tex)

| Length | Minimum TV | Unordered pairs attaining it | Orbits under simultaneous reversal and complement |
|---:|---:|---:|---:|
| 1 | 1/2 | 1 | 1 |
| 2 | 1/4 | 1 | 1 |
| 3 | 1/4 | 4 | 1 |
| 4 | 3/16 | 2 | 1 |
| 5 | 3/16 | 8 | 2 |
| 6 | 5/32 | 4 | 2 |
| 7 | 5/32 | 16 | 4 |
| 8 | 35/256 | 2 | 1 |
| 9 | 35/256 | 8 | 2 |
| 10 | 63/512 | 2 | 1 |
| **11** | **63/512** | **8** | **2** |
| **12** | **231/2048** | **2** | **1** |
| **13** | **231/2048** | **8** | **2** |
| **14** | **429/4096** | **2** | **1** |
| **15** | **429/4096** | **8** | **2** |

| Length | One pair from each minimizing orbit |
|---:|---|
| 11 | `00000010000 / 00000100000` and `00000100001 / 00001000001` |
| 12 | `000000100000 / 000001000000` |
| 13 | `0000000100000 / 0000001000000` and `0000001000001 / 0000010000001` |
| 14 | `00000001000000 / 00000010000000` |
| 15 | `000000001000000 / 000000010000000` and `000000010000001 / 000000100000001` |

A central adjacent displacement of a single one attains the minimum throughout lengths 11–15. At odd lengths either choice of an extra endpoint bit on the preceding even pair preserves the distance exactly. The even-length family has TV equal to half the central binomial probability, of order 1/√n. This gives a small-instance benchmark for defect-based lower-bound constructions. The superpolynomial one-trace theorem forces some other construction to beat this family eventually. The crossover and the optimal many-trace testing pairs remain undetermined. [Paper, comparison of defect and multiscale constructions](https://github.com/openai/math/blob/main/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/build/sections/introduction.tex)

## 2. Tanglegram reconstruction at seven leaves

**All 25,595 ordered seven-leaf tanglegrams are distinguished even by the set of six-leaf cards.** Of these, 15,575 have a noncaterpillar tree on both sides. A card deletes one matched pair and suppresses unary vertices. We keep left and right fixed, allow either rooted tree to exchange children, and count multiplicities for the multideck. The source proves an all-size result for caterpillar-sided objects at n ≥ 6 and asks about eventual reconstruction in general. Its public search program already defaults to n=7. This is an independently reproduced finite result, with no claim to priority. [Clifton et al., §§2, 4, 8 and Figure 8](https://arxiv.org/html/2501.13670v2#S8) · [Author’s search program](https://github.com/utkuokur/binary_trees_and_tanglegrams/blob/a3a761a92e0d05488b5d7b408337775d0f6144f9/tangle_exp_time_but_faster.py)

| Leaves | Ordered classes | Distinct multidecks | Unordered colliding pairs | Distinct set decks |
|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 0 | 1 |
| 3 | 2 | 1 | 1 | 1 |
| 4 | 13 | 5 | 13 | 3 |
| 5 | 114 | 111 | 3 | 108 |
| 6 | 1,509 | 1,505 | 4 | 1,505 |
| 7 | 25,595 | 25,595 | 0 | 25,595 |

There is one one-leaf object. The enumeration reproduces the four ambiguous pairs at six and the two diagrams in Figure 8. Section 4's count of 17 four-leaf objects conflicts with the ordered enumeration. The four constituent-shape blocks have sizes 7, 2, 2 and 2. Billey, Konvalinka and Matsen also draw all 13. See NOTES for the side-convention discrepancy. [Published reconstruction article](https://doi.org/10.1016/j.dam.2025.09.022) · [Enumeration, Figure 2](https://arxiv.org/abs/1507.04976)

## 3. Rooted-tree deck thresholds

For unlabelled, unordered full binary trees on a known n leaves, R(n) is the least positive k for which the set of restrictions to k leaves identifies every shape. The root of a restriction is the lowest common ancestor of the retained leaves. Rᵐ uses multiplicities. **R(7)=6 and Rᵐ(7)=4.** The number of balanced four-leaf cards alone identifies each of the 11 shapes. Five-leaf set cards can still coincide. [Clifton et al., §3 and Problem 5.1](https://arxiv.org/html/2311.02255#S3)

| n | 1 | 2 | 3 | 4 | 5 | 6 | **7** | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Shapes | 1 | 1 | 1 | 2 | 3 | 6 | **11** | 23 | 46 | 98 | 207 | 451 | 983 |
| R | 1 | 1 | 1 | 4 | 5 | 5 | **6** | 7 | 8 | 8 | 10 | 10 | 10 |
| Rᵐ | 1 | 1 | 1 | 4 | 4 | 4 | **4** | 5 | 6 | 6 | 6 | 6 | 6 |

Write (A,B) for joining two rooted subtrees. The shapes (((((a,b),c),(d,e)),f),g) and (((((a,b),c),d),(e,f)),g) have identical five-leaf set decks and different six-leaf decks. The letters only specify which occurrences are leaves. Both independent tree counts include all sizes in the table. The source gives bounds at seven, rather than an exact-value table for R.

## 4. Binary nine-decks

For n ≥ 9 compare the 512 multiplicities of length-nine subsequences of different binary n-bit words. S(9) is the least n admitting a collision. The earlier reviewed result excludes lengths 9–72 and gives a length-109 word sharing its deck with its reversal. **The new unrestricted bound is 79 ≤ S(9) ≤ 109.** Padded searches at 73, 75 and 78 excluded every fixed length 9–78, including the six new lengths 73–78. At 78 two independent searches found the same 4,081 candidate signed differences. Both completion solvers excluded every candidate. The first unrestricted undecided length is 79. [Previous review](../eight-deck-collision/CROSSCHECK.md) · [Definition in Dudík and Schulman](https://doi.org/10.1016/S0097-3165(03)00103-1)

## Reproduction and scope

Run from the repository root with a fresh on-disk scratch directory. Each executable uses one 6 GiB scope at a time. Reserve about 63 GiB of disk for the independent parity replay. The two trace programs and the ninth-deck sign search checkpoint by atomic rename.

```bash
d=results/reconstruction-first-tests
s=.scratch/reconstruction-first-tests/fresh
lean/capped.sh -m 6G python3 -B "$d/verify.py"
bash "$d/run_primary.sh" "$s"
lean/capped.sh -m 6G python3 "$d/deck_controls.py" "$s/deck-controls"
(cd lean && ./capped.sh -m 6G lake env lean -j 1 ../results/reconstruction-first-tests/Check.lean)
lean/capped.sh -m 6G python3 "$d/nine.py" "$s/nine78" 78
lean/capped.sh -m 6G python3 "$d/audit_nine.py" "$s/nine78"
lean/capped.sh -m 6G python3 "$d/parity.py" "$s/parity78" "$s/nine78/all.txt"
```

The standalone checker verifies the length-109 nine-deck witness, individual trace distances, the published tanglegram collision, the tree collision and all tree threshold rows. The C++ programs establish the trace minima and every minimizing pair by exhaustive exclusion. The standalone Lean file kernel-checks the trace discrepancies, the Figure 8 collision, the seven-tree census and witness, and the length-109 nine-deck witness. Its theorem names and the independent tanglegram replay are in NOTES. The coverage arguments are in [PROOF.md](PROOF.md).

**First referee checks**

1. Compare all literal minimizing pairs across both trace programs at 11–15, including shared terminal-one examples.
2. Recreate the ordered matching quotient and the published Figure 8 example, then compare set and multiset signatures.
3. Check the five-leaf tree collision and the complete seven-leaf shape cover.
4. Reimplement the padded ninth-deck residue search and common-bit completion independently.
