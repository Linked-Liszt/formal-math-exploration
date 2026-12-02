2026-11-30. Read the run briefs and the earlier classification. Its range ends at half density and period 12. Extending it requires testing different dihedral supports even when they are affinely equivalent.

Both N=18 cross tests failed in opposite directions on a pair of nine-site supports. Factoring the polynomial into a full coset times a freely reversible partial coset explains both. This shows that Conjecture 4.8 (the support alone) fails. On both supports the diagonal tests pass. The affine grouping must retain all dihedral target classes. For an independent check, use frequency-channel quadratics and solve the length-six three-site partial problem rather than tangent normals.

The first attempt to separate the residual support-only pairs by a single tangent test left several pairs at periods 16 and 18. At 16 the even projection to the eight-site quotient distinguishes the two unrestricted pair-sum images. At 18 three different ways to delete one site from three full cosets survive even the off-diagonal test. An implicit-function calculation at strictly positive occupied weights proves that the vacancy moves. This lowers the first real 4.8 failure to (18,8), distinct from the first separation we found between known- and unknown-support signal recovery at (18,9).

The first point chosen for the independent six-frequency minor check had a zero minor. Evaluating instead at (2,7,11), and in the complex chart (2,7+3i,11+5i), gives all maximal minors nonzero. A failed point never counted as a generic upper bound. At period 22 a sampled complex zero lag vanished modulo 65537. The generator retries the Jacobian specialization. One more real diagonal needed an independent chart. No stochastic fibre count enters a verdict.

The period table suggested passing from N to abstract edge patterns. For four sites, six edges need at least four colors. The real checker leaves only two cross comparisons. In each the same two chord-bisectors force different colors to be the unique diameter. The Hermitian checker initially used integer-lattice tests on the cycle relations to remove unrealizable edge orientations. Repeating with that filter disabled still certifies every case. Removed the lattice dependency from the final program. Together with the full-coset plus two-point filter for k≥6 and the earlier k=5 example, this settles the sharp worst-case atom count, independent of N. It does not establish the prime-order extrapolation.

The order-24 real diagonal {0,1,2,4,5,9,12,13,16,17,21} resisted multiple charts. The specialized normal kernels at three independent points contained a common three-dimensional rational space of changes constant within occupied antipodal pairs, with zero total within each residue modulo four. Computing the span of all polar terms on these directions gives exactly three coordinates, proving nonuniqueness by parity on the corresponding affine slices. The complex rank bound gives generic uniqueness. Detecting the slice is an exact matrix computation, independent of the guesses from modular nullspaces.

The two prime replays agree through period 24 in every main cell. A final check under the source's separate holomorphic definition left six four-site classes at periods eight and nine. At intersections of supports, both projections of a smooth real incidence can already have full complex tangent span. This certifies all six unknown-site failures and five prescribed-site failures. The last prescribed support is an unaliased two-variable parallelogram; generic irreducibility gives the positive answer. The chart probes and the concrete nontrivial pairs need not use the same weights.

2026-11-30 literature check. The source’s incidence argument separates support recovery from weight recovery, and its algebraic-topology definition differs from almost-everywhere complex recovery. Its four-site Macaulay2 examples concern the real autocorrelation equations. The later Notices article gives a related incidence conjecture. The beltway and aperiodic sparse phase retrieval papers treat collision restrictions with different geometries. The full reading record, including the journal access limitation, subsequent citations, priority search terms and authors’ code revision, is in README.md. [Original proofs](https://arxiv.org/html/2002.10081) · [Notices](https://arxiv.org/html/2203.02774) · [Beltway](https://arxiv.org/html/2402.03787) · [Aperiodic result](https://arxiv.org/html/1308.3058)

- Tool cross-check. It now checks the zero orbit directly before enumerating translations and reflections.

- For concrete weighted signals the intrinsic-motion comparison normalizes both vectors before choosing a pivot.

### Round-three reference intake

Cyclic correlations accept indexed complex cubic roots. Divisors, within-block indices, vacancies and site lists use exact integer conversion before choosing a coset or allocating a vector.

Public module functions and public methods declared in the reference library follow. Counts exclude constructors, imports, nested functions and test drivers.

| Module | Before → after | Public API | Helpers made private (previous names) |
|---|---:|---|---|
| `literal` | 5 → 5 | `motions`, `parallelogram`, `singleton_graph`, `certify`, `witness` | — |
| `recovery` | 18 → 13 | `checked`, `table`, `max_period`, `classify_support`, `corr`, `inequivalent`, `coset_reflection`, `reverse_block`, `vacancy_twins`, `example`, `compressed_slice`, `slice_witness`, `analyze` | `canonical`, `subgroup`, `divisors`, `blocks_of`, `polar_kernel` |
| `scalars` | 2 → 2 | `scalar`, `integer` | — |

For a sum of square roots of pairwise coprime positive nonsquare integers, with rational coefficients of the same sign, the scalar converter takes successive quadratic norms and selects the extremal real root. The seven-radical reviewer case has degree 128.
