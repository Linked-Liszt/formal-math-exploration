2026-11-30. The cyclic four-site proof uses uniqueness of the half-period and a chord Gram argument. Both require replacement on product grids. A triple in a Klein four coset already has only four real measurements for five effective complex parameters. A full line and a two-point parallel slice suggest an odd-prime counterexample.

The real four-color residuals in the cyclic proof do not actually require a unique involution in the ambient group. The competing pattern demands an involution on two equal source edges sharing a vertex. Those endpoints would be identical. The signed four-site overcover transfers when its input uses at most one involution label; the other patterns reduce to three concrete model groups.

The first real five-site pair was found in even/odd column-frequency coordinates, not by comparing numerical solutions. Independent rotations of two complex row-frequency sums leave two real equations. One can move a full-pair difference onto its prescribed sum, creating a vacancy in the other pair. The rank-eight complex chart was checked separately in physical variables; the real positive seed alone cannot certify a complex open set.

The full-line filter disproves sufficiency at odd prime p. The stronger punctured-line construction addresses the objection that an occupied subgroup coset is the culprit. The three displaced holes need three independent rotations; an integer seed turns the Jacobians into sine and shifted cosine Vandermonde matrices. The p=7 case has equal numbers of parameters and hole constraints for a fixed support, where parity replaces the local dimension argument.

GAP first stopped on a nonintegral range endpoint while generating invariant factors. The corrected loop generates m as a multiple of n and was replayed from the beginning. It covers every noncyclic two-generator invariant-factor group up to order 36 through four sites, plus all requested named groups through four. The invariant factors of the three-factor product (2,2,3) are (2,6); these two tables are isomorphic experiments. The double presentation is intentional. The nauty prime-grid pass used augmentation instead of materializing all middle-layer subsets. It classified all eligible known-support cells on two additional grids. The thirteen non-exclusions there all have explicit subgroup obstructions, including one needing a plane in the subgroup scan. No floating-point search was used.

The exact reference fallback first used SymPy's algebraic coefficient-field construction directly on specialized polynomials; on one two-site input it encountered a zero-divisor exception. The current lift projects against minimal polynomials instead, retaining the lowest nonzero auxiliary coefficient to cope with null conjugate branches. Re-tested on a complex antipodal pair, a real three-site fibre and an empty real locus. Its large-case runtime has not been benchmarked.

The explicit finite probability bound costs roughly 0.00762 at ten sites on the example 40 by 80 by 40 grid. The use of a finite bound matters because little-o notation alone makes no finite-grid promise. Bibliographic scope and reproduction instructions are in README.md.

The initial through-four result left the exact real support-only counts six and seven undecided. Splitting three length-three rows into their DC sums and Eisenstein coefficients supplies the missing open cross charts. At six, the pair-row and singleton always have real Hermitian product minus half the product of their sums when the hole shares the singleton's column. This eliminates exactly the same measurement on both masks. At seven the full seven coordinates suffice. The positive witnesses and four (including the two 3+2+2) rational regular-pair tests are in verify.py. With the reviewed eight-site pair and asymmetric partial triples this settles failure at every exact count above four. Four larger-table rows are left with a support-only question mark, two of them duplicate CRT presentations. The two-cell distinctions are one real and one physical complex case on the group of order 12.

- Tool cross-check. The analyzer now permutes the axes with the factors before classification and returns witness coordinates in the caller’s order.

- The analyzer normalizes weights before the Gaussian-rational input check.

### Round-three reference intake

The orbit comparator, transformations and CAD entry point normalize residue keys and weights before comparing supports. Labelled-data equivalence uses translations, conjugate reversal and global phase. A change of group coordinates transports lag labels.

Public module functions and public methods declared in the reference library follow. Counts exclude constructors, imports, nested functions and test drivers.

| Module | Before → after | Public API | Helpers made private (previous names) |
|---|---:|---|---|
| `analyze` | 1 → 1 | `weight` | — |
| `exact` | 4 → 2 | `sample`, `exact_twin` | `sign`, `projection` |
| `recovery` | 12 → 9 | `equivalent`, `coset_plan`, `transform`, `analyze`, `Group.plus`, `Group.minus`, `Group.points`, `Group.check`, `Group.cyclic` | `klein_twin`, `pair_exchange`, `row_exchange` |
| `scalars` | 2 → 2 | `scalar`, `integer` | — |
| `tables` | 2 → 1 | `lookup` | `rows` |

For a sum of square roots of pairwise coprime positive nonsquare integers, with rational coefficients of the same sign, the scalar converter takes successive quadratic norms and selects the extremal real root. The seven-radical reviewer case has degree 128.
