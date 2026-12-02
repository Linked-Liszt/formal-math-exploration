2026-11-29. Read the queue, leads, source §4.3, and the prior length-five review. Search for the title, conjecture, counterexample and later standard-basis proofs found the generic-basis theorem, which treats a different prior. The local mathlib and AI catalogue search gave no matching result.

The tangent-space test excluded every off-diagonal ordered pair with matching lag sets except five outward tests at (12,6); all five reverse tests passed. Equality of image closures is symmetric. Exact specialized projective tests left six diagonal exceptions, each with a real ambiguity family. A same-support ambiguity at (10,5) was independently checked with the Lean kernel. For supports outside the strict lag condition the real inverse function theorem provides short exact collision certificates when the lag count equals k.

## Source and priority checks

1. **Phase retrieval.** In the preprint, Proposition 3 defines the real and complex symmetries. Conjecture 9 is the combined recovery claim. Conjecture 10 separates inequivalent supports with the same number of distinct folded lags, strictly greater than k. Conjecture 13 allows the rival on the input support. Examples 11–15 report the computation in the real model. The SIAM abstract gives the half-density summary. Edidin–Suresh cite the original result as journal Conjecture 4.7 and prove a generic-*basis* theorem. The SIAM full-text endpoint returned HTTP 403; the table audit below concerns the authors’ accessible preprint. I found no later proof of the fixed-coordinate statement, erratum or prior report of the five-site family in searches on the title, authors, standard basis, support subgroup, counterexample, generic uniqueness and Lean. The finite-alphabet and beltway papers found in the citation search have different hypotheses. The local mathlib and AI results catalogue did not yield a formalization. This is a search record, not a priority certificate. [2020 preprint](https://arxiv.org/html/2002.10081) · [Journal](https://doi.org/10.1137/20M132136X) · [2026 generic-basis paper](https://doi.org/10.1016/j.acha.2026.101888) · [Beltway](https://doi.org/10.1016/j.acha.2024.101723) · [Finite alphabet](https://doi.org/10.1016/j.acha.2023.04.005)
2. **TV.** The authors give the grid program in preprint §1.4, noiseless problem (1.11), the dual-polynomial criterion in §2.1, and numerical separation experiments in §5. The exact eight-site question is the lead’s specialization. A search for the grid size, cutoff and exact separation found the continuum and numerical literature rather than an exact small-grid table. [Primary paper](https://arxiv.org/pdf/1203.5871)
3. **Paving.** AIM Problem 5.5(a) asks for improvement or determination of the order-seven selfadjoint three-paving value. The companion table lists .6872 with a question mark in the Hermitian column. Its linked MATLAB file (name ending in 6852) returned HTTP 404 over HTTPS; the corresponding path at the current author homepage returned HTML. We used a new witness. Search by title, matrix size, file name and reported bound yielded no exact optimum. [Problem](https://aimath.org/WWN/kadisonsinger/Pavingtext.pdf) · [Published small-matrix bounds](https://doi.org/10.7153/oam-04-17) · [Companion numerical table](https://homepages.uc.edu/~schmiddr/PavingTable.htm)

## Audit of the small-case tables

Preprint Tables 1–2 list all eight and ten four-site orbits for N=8 and 9 respectively. Four and seven respectively have five distinct lags. Example 12 reports cross-support incidence dimension three for the eligible pairs. Tables 3–4 report dimension four on every eligible diagonal and degrees in the printed row order of (2,4,4,2) and (2,2,4,2,6,4,4). The independently enumerated signed stabilizer sizes agree except at {0,1,3,6} modulo nine, where the printed 6 should be 2. The special site 1 is the only site outside the complete coset {0,3,6}. A preserving translation fixes 1, and reflection fixing 1 fails to preserve the coset. The identity and global sign are the two possibilities. Setting the coefficients at 1 to zero on both signals leaves two real triples on the equally spaced three-site coset. Their autocorrelations impose just equality of squared norms and equality of squared sums. These incidences can have dimension four even over exceptional signals. The generic-fibre verdict survives; a degree of six for the full incidence need not count generic symmetries. We did not recompute the global Hilbert polynomials. Example 16 already illustrates a related linear ambiguity *outside* the strict lag hypothesis. Table 5 rows run from k=5 through k=12 inclusive (eight random supports at N=100). It gives no exhaustive order-100 classification. [Source tables](https://arxiv.org/html/2002.10081#S4.SS3)

## Computation log

* Direct rational Jacobian and homogeneous polynomial ranks classify 192 eligible classes out of 305 total. The phase lift uses directed lags and rank-one matrix coordinates. For the one complex support with independent phases on two channels, its rank is one lower than the usual dimension. No other support shares its difference multiset. The six real diagonal exceptions needed explicit ambiguity constructions. Section 4.3.1 uses polynomials over K itself. The complex table uses generic real and imaginary parts; the exceptional branch at (6,3) is dense for the source’s literal holomorphic topology. The complex test certifies uniqueness for one of those six and gives five failures. For square data maps outside the hypothesis the local inverse function argument uses a bounded integer search only to obtain **positive** full-rank collision witnesses. The search terminating successfully on every such support is checked.
* On the real grid, the strict same-sign and opposite-sign interpolation checks use exact quadratic-field order comparisons. For comparison at cutoff one, a chord between nonadjacent vertices of the regular N-gon has interior in the polygon except at its endpoints. Positive weights on its two endpoints give an interior barycenter representable by other nonnegative weights with the same DC and first mode. For N=6, cutoff two omits only the alternating mode. The nullspace vector has constant absolute value and any two sites capture less than half its mass; three evens tie three odds. These sanity checks reproduce the neighboring pilot.
* To generate a paving witness I used deterministic random initial Hermitian matrices, the 301 partitions into three nonempty blocks, and successive semidefinite programs. For each current partition I retained a signed extremal eigenvector of its largest-norm block, then maximized the smallest retained Rayleigh quotient subject to −I≤A≤I and a zero diagonal. Start 64 (zero based; NumPy RNG seed 304) approached .6872. I applied a diagonal unitary, scaled and rounded to Gaussian integers. None of the optimization results enter the certificate. All 35 triples pass the strict determinant test, which covers every partition without a choice of block profiles.
* The verifier needs Python 3 alone. Both finite-field and full rational runs passed. The standalone Lean file checks the explicit order-six Hermitian collision, the complete real order-ten polynomial family, a nonzero polynomial certifying generic orbit exclusion, and the strict TV sign-interpolation values. The support enumeration, characteristic-zero generic-rank argument, use of TV duality, and universal lower bound from the paving witness are computer-assisted paper proofs.

## Complete support catalog

For each row the counts are for unordered site pairs beginning at lag zero. An entry groups **all** dihedral representatives with that multiset. Every two representatives on one row form an inequivalent homometric pair, with a negative generic sharing verdict in both fields. The verdicts after each representative are ordered **real / complex** for recovery on that support. “Unique” is generic up to the intrinsic group. “Regular twins” means failure of generic uniqueness proved on a Euclidean open set; no uniform real fibre cardinality is claimed. For the complex entries genericity uses real and imaginary parts. The table is generated by the verifier.

| N | k | Folded multiplicities, starting at 0 | Representatives and same-support verdict |
|---:|---:|---|---|
| 4 | 1 | 1,0,0 | {0} unique / unique |
| 4 | 2 | 2,0,1 | {0,2} unique / positive-dimensional |
| 4 | 2 | 2,1,0 | {0,1} unique / unique |
| 5 | 1 | 1,0,0 | {0} unique / unique |
| 5 | 2 | 2,0,1 | {0,2} unique / unique |
| 5 | 2 | 2,1,0 | {0,1} unique / unique |
| 6 | 1 | 1,0,0,0 | {0} unique / unique |
| 6 | 2 | 2,0,0,1 | {0,3} unique / positive-dimensional |
| 6 | 2 | 2,0,1,0 | {0,2} unique / unique |
| 6 | 2 | 2,1,0,0 | {0,1} unique / unique |
| 6 | 3 | 3,0,3,0 | {0,2,4} positive-dimensional / positive-dimensional |
| 6 | 3 | 3,1,1,1 | {0,1,3} unique / unique |
| 6 | 3 | 3,2,1,0 | {0,1,2} regular twins / regular twins |
| 7 | 1 | 1,0,0,0 | {0} unique / unique |
| 7 | 2 | 2,0,0,1 | {0,3} unique / unique |
| 7 | 2 | 2,0,1,0 | {0,2} unique / unique |
| 7 | 2 | 2,1,0,0 | {0,1} unique / unique |
| 7 | 3 | 3,0,2,1 | {0,2,4} regular twins / regular twins |
| 7 | 3 | 3,1,0,2 | {0,1,4} regular twins / regular twins |
| 7 | 3 | 3,1,1,1 | {0,1,3} unique / unique |
| 7 | 3 | 3,2,1,0 | {0,1,2} regular twins / regular twins |
| 8 | 1 | 1,0,0,0,0 | {0} unique / unique |
| 8 | 2 | 2,0,0,0,1 | {0,4} unique / positive-dimensional |
| 8 | 2 | 2,0,0,1,0 | {0,3} unique / unique |
| 8 | 2 | 2,0,1,0,0 | {0,2} unique / unique |
| 8 | 2 | 2,1,0,0,0 | {0,1} unique / unique |
| 8 | 3 | 3,0,1,2,0 | {0,2,5} regular twins / regular twins |
| 8 | 3 | 3,0,2,0,1 | {0,2,4} regular twins / positive-dimensional |
| 8 | 3 | 3,1,0,1,1 | {0,1,4} unique / unique |
| 8 | 3 | 3,1,1,1,0 | {0,1,3} unique / unique |
| 8 | 3 | 3,2,1,0,0 | {0,1,2} regular twins / regular twins |
| 8 | 4 | 4,0,4,0,2 | {0,2,4,6} positive-dimensional / positive-dimensional |
| 8 | 4 | 4,1,2,2,1 | {0,1,3,5} unique / unique |
| 8 | 4 | 4,1,2,3,0 | {0,1,3,6} regular twins / regular twins |
| 8 | 4 | 4,2,0,2,2 | {0,1,4,5} regular twins / positive-dimensional |
| 8 | 4 | 4,2,1,2,1 | {0,1,2,5} unique / unique · {0,1,3,4} unique / unique |
| 8 | 4 | 4,2,2,1,1 | {0,1,2,4} unique / unique |
| 8 | 4 | 4,3,2,1,0 | {0,1,2,3} regular twins / regular twins |
| 9 | 1 | 1,0,0,0,0 | {0} unique / unique |
| 9 | 2 | 2,0,0,0,1 | {0,4} unique / unique |
| 9 | 2 | 2,0,0,1,0 | {0,3} unique / unique |
| 9 | 2 | 2,0,1,0,0 | {0,2} unique / unique |
| 9 | 2 | 2,1,0,0,0 | {0,1} unique / unique |
| 9 | 3 | 3,0,0,3,0 | {0,3,6} positive-dimensional / positive-dimensional |
| 9 | 3 | 3,0,1,1,1 | {0,2,5} unique / unique |
| 9 | 3 | 3,0,2,0,1 | {0,2,4} regular twins / regular twins |
| 9 | 3 | 3,1,0,0,2 | {0,1,5} regular twins / regular twins |
| 9 | 3 | 3,1,0,1,1 | {0,1,4} unique / unique |
| 9 | 3 | 3,1,1,1,0 | {0,1,3} unique / unique |
| 9 | 3 | 3,2,1,0,0 | {0,1,2} regular twins / regular twins |
| 9 | 4 | 4,0,3,1,2 | {0,2,4,6} regular twins / regular twins |
| 9 | 4 | 4,1,1,2,2 | {0,1,4,6} unique / unique |
| 9 | 4 | 4,1,1,3,1 | {0,1,3,6} unique / unique |
| 9 | 4 | 4,1,2,1,2 | {0,1,3,5} unique / unique |
| 9 | 4 | 4,1,2,2,1 | {0,1,3,7} unique / unique |
| 9 | 4 | 4,2,0,1,3 | {0,1,4,5} regular twins / regular twins |
| 9 | 4 | 4,2,1,1,2 | {0,1,2,5} unique / unique |
| 9 | 4 | 4,2,1,2,1 | {0,1,3,4} unique / unique |
| 9 | 4 | 4,2,2,1,1 | {0,1,2,4} unique / unique |
| 9 | 4 | 4,3,2,1,0 | {0,1,2,3} regular twins / regular twins |
| 10 | 1 | 1,0,0,0,0,0 | {0} unique / unique |
| 10 | 2 | 2,0,0,0,0,1 | {0,5} unique / positive-dimensional |
| 10 | 2 | 2,0,0,0,1,0 | {0,4} unique / unique |
| 10 | 2 | 2,0,0,1,0,0 | {0,3} unique / unique |
| 10 | 2 | 2,0,1,0,0,0 | {0,2} unique / unique |
| 10 | 2 | 2,1,0,0,0,0 | {0,1} unique / unique |
| 10 | 3 | 3,0,0,2,1,0 | {0,3,6} regular twins / regular twins |
| 10 | 3 | 3,0,1,0,2,0 | {0,2,6} regular twins / regular twins |
| 10 | 3 | 3,0,1,1,0,1 | {0,2,5} unique / unique |
| 10 | 3 | 3,0,2,0,1,0 | {0,2,4} regular twins / regular twins |
| 10 | 3 | 3,1,0,0,1,1 | {0,1,5} unique / unique |
| 10 | 3 | 3,1,0,1,1,0 | {0,1,4} unique / unique |
| 10 | 3 | 3,1,1,1,0,0 | {0,1,3} unique / unique |
| 10 | 3 | 3,2,1,0,0,0 | {0,1,2} regular twins / regular twins |
| 10 | 4 | 4,0,2,2,0,2 | {0,2,5,7} regular twins / positive-dimensional |
| 10 | 4 | 4,0,2,2,1,1 | {0,2,4,7} unique / unique |
| 10 | 4 | 4,0,3,0,3,0 | {0,2,4,6} positive-dimensional / positive-dimensional |
| 10 | 4 | 4,1,0,3,2,0 | {0,1,4,7} regular twins / regular twins |
| 10 | 4 | 4,1,1,1,2,1 | {0,1,4,6} unique / unique |
| 10 | 4 | 4,1,1,2,1,1 | {0,1,3,6} unique / unique |
| 10 | 4 | 4,1,1,2,2,0 | {0,1,3,7} unique / unique |
| 10 | 4 | 4,1,2,1,1,1 | {0,1,3,5} unique / unique |
| 10 | 4 | 4,1,2,2,0,1 | {0,1,3,8} unique / unique |
| 10 | 4 | 4,2,0,0,2,2 | {0,1,5,6} regular twins / positive-dimensional |
| 10 | 4 | 4,2,0,1,2,1 | {0,1,4,5} unique / unique |
| 10 | 4 | 4,2,1,0,2,1 | {0,1,2,6} unique / unique |
| 10 | 4 | 4,2,1,1,1,1 | {0,1,2,5} unique / unique |
| 10 | 4 | 4,2,1,2,1,0 | {0,1,3,4} unique / unique |
| 10 | 4 | 4,2,2,1,1,0 | {0,1,2,4} unique / unique |
| 10 | 4 | 4,3,2,1,0,0 | {0,1,2,3} regular twins / regular twins |
| 10 | 5 | 5,0,5,0,5,0 | {0,2,4,6,8} positive-dimensional / positive-dimensional |
| 10 | 5 | 5,1,3,2,3,1 | {0,1,3,5,7} unique / unique |
| 10 | 5 | 5,1,3,3,1,2 | {0,1,3,5,8} unique / unique |
| 10 | 5 | 5,2,1,3,3,1 | {0,1,3,6,7} unique / unique |
| 10 | 5 | 5,2,1,4,3,0 | {0,1,3,4,7} regular twins / regular twins |
| 10 | 5 | 5,2,2,2,2,2 | {0,1,2,5,7} generic twins / generic twins · {0,1,3,5,6} generic twins / generic twins |
| 10 | 5 | 5,2,2,3,2,1 | {0,1,2,4,7} unique / unique · {0,1,3,4,6} unique / unique |
| 10 | 5 | 5,2,3,1,3,1 | {0,1,2,4,6} unique / unique |
| 10 | 5 | 5,2,3,2,3,0 | {0,1,2,4,8} regular twins / regular twins |
| 10 | 5 | 5,3,1,1,3,2 | {0,1,2,5,6} unique / unique |
| 10 | 5 | 5,3,2,2,2,1 | {0,1,2,3,6} unique / unique · {0,1,2,4,5} unique / unique |
| 10 | 5 | 5,3,3,2,1,1 | {0,1,2,3,5} unique / unique |
| 10 | 5 | 5,4,3,2,1,0 | {0,1,2,3,4} regular twins / regular twins |
| 11 | 1 | 1,0,0,0,0,0 | {0} unique / unique |
| 11 | 2 | 2,0,0,0,0,1 | {0,5} unique / unique |
| 11 | 2 | 2,0,0,0,1,0 | {0,4} unique / unique |
| 11 | 2 | 2,0,0,1,0,0 | {0,3} unique / unique |
| 11 | 2 | 2,0,1,0,0,0 | {0,2} unique / unique |
| 11 | 2 | 2,1,0,0,0,0 | {0,1} unique / unique |
| 11 | 3 | 3,0,0,1,2,0 | {0,3,7} regular twins / regular twins |
| 11 | 3 | 3,0,0,2,0,1 | {0,3,6} regular twins / regular twins |
| 11 | 3 | 3,0,1,0,1,1 | {0,2,6} unique / unique |
| 11 | 3 | 3,0,1,1,0,1 | {0,2,5} unique / unique |
| 11 | 3 | 3,0,2,0,1,0 | {0,2,4} regular twins / regular twins |
| 11 | 3 | 3,1,0,0,0,2 | {0,1,6} regular twins / regular twins |
| 11 | 3 | 3,1,0,0,1,1 | {0,1,5} unique / unique |
| 11 | 3 | 3,1,0,1,1,0 | {0,1,4} unique / unique |
| 11 | 3 | 3,1,1,1,0,0 | {0,1,3} unique / unique |
| 11 | 3 | 3,2,1,0,0,0 | {0,1,2} regular twins / regular twins |
| 11 | 4 | 4,0,1,3,0,2 | {0,2,5,8} regular twins / regular twins |
| 11 | 4 | 4,0,2,1,1,2 | {0,2,5,7} unique / unique |
| 11 | 4 | 4,0,2,1,2,1 | {0,2,4,7} unique / unique |
| 11 | 4 | 4,0,3,0,2,1 | {0,2,4,6} regular twins / regular twins |
| 11 | 4 | 4,1,0,2,2,1 | {0,1,4,7} unique / unique |
| 11 | 4 | 4,1,0,2,3,0 | {0,1,4,8} regular twins / regular twins |
| 11 | 4 | 4,1,1,0,2,2 | {0,1,5,7} unique / unique |
| 11 | 4 | 4,1,1,1,1,2 | {0,1,4,6} unique / unique |
| 11 | 4 | 4,1,1,1,2,1 | {0,1,3,7} unique / unique |
| 11 | 4 | 4,1,1,2,0,2 | {0,1,3,6} unique / unique |
| 11 | 4 | 4,1,1,2,1,1 | {0,1,3,8} unique / unique |
| 11 | 4 | 4,1,2,1,1,1 | {0,1,3,5} unique / unique |
| 11 | 4 | 4,1,2,2,0,1 | {0,1,3,9} unique / unique |
| 11 | 4 | 4,2,0,0,1,3 | {0,1,5,6} regular twins / regular twins |
| 11 | 4 | 4,2,0,1,2,1 | {0,1,4,5} unique / unique |
| 11 | 4 | 4,2,1,0,1,2 | {0,1,2,6} unique / unique |
| 11 | 4 | 4,2,1,1,1,1 | {0,1,2,5} unique / unique |
| 11 | 4 | 4,2,1,2,1,0 | {0,1,3,4} unique / unique |
| 11 | 4 | 4,2,2,1,1,0 | {0,1,2,4} unique / unique |
| 11 | 4 | 4,3,2,1,0,0 | {0,1,2,3} regular twins / regular twins |
| 11 | 5 | 5,0,4,1,3,2 | {0,2,4,6,8} regular twins / regular twins |
| 11 | 5 | 5,1,2,2,3,2 | {0,1,4,6,8} unique / unique |
| 11 | 5 | 5,1,2,3,1,3 | {0,1,3,6,8} unique / unique |
| 11 | 5 | 5,1,2,3,2,2 | {0,1,3,5,8} unique / unique |
| 11 | 5 | 5,1,2,4,0,3 | {0,1,3,6,9} regular twins / regular twins |
| 11 | 5 | 5,1,3,1,3,2 | {0,1,3,5,7} unique / unique |
| 11 | 5 | 5,1,3,2,2,2 | {0,1,3,5,9} unique / unique |
| 11 | 5 | 5,2,0,3,4,1 | {0,1,4,5,8} regular twins / regular twins |
| 11 | 5 | 5,2,1,2,2,3 | {0,1,3,6,7} unique / unique |
| 11 | 5 | 5,2,1,2,3,2 | {0,1,3,7,8} unique / unique |
| 11 | 5 | 5,2,1,3,2,2 | {0,1,2,5,8} unique / unique |
| 11 | 5 | 5,2,1,3,3,1 | {0,1,3,4,7} unique / unique |
| 11 | 5 | 5,2,2,1,2,3 | {0,1,2,5,7} unique / unique |
| 11 | 5 | 5,2,2,2,1,3 | {0,1,3,5,6} unique / unique |
| 11 | 5 | 5,2,2,2,2,2 | {0,1,2,4,7} unique / unique |
| 11 | 5 | 5,2,2,2,3,1 | {0,1,2,4,8} unique / unique |
| 11 | 5 | 5,2,2,3,1,2 | {0,1,3,4,6} unique / unique |
| 11 | 5 | 5,2,3,1,2,2 | {0,1,2,4,6} unique / unique |
| 11 | 5 | 5,2,3,2,2,1 | {0,1,2,4,9} unique / unique |
| 11 | 5 | 5,3,1,0,2,4 | {0,1,2,6,7} regular twins / regular twins |
| 11 | 5 | 5,3,1,1,2,3 | {0,1,2,5,6} unique / unique |
| 11 | 5 | 5,3,2,1,2,2 | {0,1,2,3,7} unique / unique |
| 11 | 5 | 5,3,2,2,1,2 | {0,1,2,3,6} unique / unique |
| 11 | 5 | 5,3,2,2,2,1 | {0,1,2,4,5} unique / unique |
| 11 | 5 | 5,3,3,2,1,1 | {0,1,2,3,5} unique / unique |
| 11 | 5 | 5,4,3,2,1,0 | {0,1,2,3,4} regular twins / regular twins |
| 12 | 1 | 1,0,0,0,0,0,0 | {0} unique / unique |
| 12 | 2 | 2,0,0,0,0,0,1 | {0,6} unique / positive-dimensional |
| 12 | 2 | 2,0,0,0,0,1,0 | {0,5} unique / unique |
| 12 | 2 | 2,0,0,0,1,0,0 | {0,4} unique / unique |
| 12 | 2 | 2,0,0,1,0,0,0 | {0,3} unique / unique |
| 12 | 2 | 2,0,1,0,0,0,0 | {0,2} unique / unique |
| 12 | 2 | 2,1,0,0,0,0,0 | {0,1} unique / unique |
| 12 | 3 | 3,0,0,0,3,0,0 | {0,4,8} positive-dimensional / positive-dimensional |
| 12 | 3 | 3,0,0,1,1,1,0 | {0,3,7} unique / unique |
| 12 | 3 | 3,0,0,2,0,0,1 | {0,3,6} regular twins / positive-dimensional |
| 12 | 3 | 3,0,1,0,0,2,0 | {0,2,7} regular twins / regular twins |
| 12 | 3 | 3,0,1,0,1,0,1 | {0,2,6} unique / unique |
| 12 | 3 | 3,0,1,1,0,1,0 | {0,2,5} unique / unique |
| 12 | 3 | 3,0,2,0,1,0,0 | {0,2,4} regular twins / regular twins |
| 12 | 3 | 3,1,0,0,0,1,1 | {0,1,6} unique / unique |
| 12 | 3 | 3,1,0,0,1,1,0 | {0,1,5} unique / unique |
| 12 | 3 | 3,1,0,1,1,0,0 | {0,1,4} unique / unique |
| 12 | 3 | 3,1,1,1,0,0,0 | {0,1,3} unique / unique |
| 12 | 3 | 3,2,1,0,0,0,0 | {0,1,2} regular twins / regular twins |
| 12 | 4 | 4,0,0,4,0,0,2 | {0,3,6,9} positive-dimensional / positive-dimensional |
| 12 | 4 | 4,0,1,2,1,1,1 | {0,2,5,8} unique / unique |
| 12 | 4 | 4,0,1,2,1,2,0 | {0,2,5,9} unique / unique |
| 12 | 4 | 4,0,2,0,2,0,2 | {0,2,6,8} regular twins / positive-dimensional |
| 12 | 4 | 4,0,2,0,3,0,1 | {0,2,4,8} regular twins / positive-dimensional |
| 12 | 4 | 4,0,2,1,0,3,0 | {0,2,5,7} regular twins / regular twins |
| 12 | 4 | 4,0,2,1,1,2,0 | {0,2,4,7} unique / unique |
| 12 | 4 | 4,0,3,0,2,0,1 | {0,2,4,6} regular twins / positive-dimensional |
| 12 | 4 | 4,1,0,1,2,2,0 | {0,1,5,8} unique / unique |
| 12 | 4 | 4,1,0,1,3,1,0 | {0,1,4,8} unique / unique |
| 12 | 4 | 4,1,0,2,1,1,1 | {0,1,4,7} unique / unique |
| 12 | 4 | 4,1,0,2,2,1,0 | {0,1,4,9} unique / unique |
| 12 | 4 | 4,1,1,0,1,2,1 | {0,1,5,7} unique / unique |
| 12 | 4 | 4,1,1,1,1,1,1 | {0,1,3,7} unique / unique · {0,1,4,6} unique / unique |
| 12 | 4 | 4,1,1,1,1,2,0 | {0,1,3,8} unique / unique |
| 12 | 4 | 4,1,1,2,0,1,1 | {0,1,3,6} unique / unique |
| 12 | 4 | 4,1,1,2,1,0,1 | {0,1,3,9} unique / unique |
| 12 | 4 | 4,1,2,1,1,1,0 | {0,1,3,5} unique / unique |
| 12 | 4 | 4,1,2,2,0,1,0 | {0,1,3,10} unique / unique |
| 12 | 4 | 4,2,0,0,0,2,2 | {0,1,6,7} regular twins / positive-dimensional |
| 12 | 4 | 4,2,0,0,1,2,1 | {0,1,5,6} unique / unique |
| 12 | 4 | 4,2,0,1,2,1,0 | {0,1,4,5} unique / unique |
| 12 | 4 | 4,2,1,0,0,2,1 | {0,1,2,7} unique / unique |
| 12 | 4 | 4,2,1,0,1,1,1 | {0,1,2,6} unique / unique |
| 12 | 4 | 4,2,1,1,1,1,0 | {0,1,2,5} unique / unique |
| 12 | 4 | 4,2,1,2,1,0,0 | {0,1,3,4} unique / unique |
| 12 | 4 | 4,2,2,1,1,0,0 | {0,1,2,4} unique / unique |
| 12 | 4 | 4,3,2,1,0,0,0 | {0,1,2,3} regular twins / regular twins |
| 12 | 5 | 5,0,3,2,1,4,0 | {0,2,4,7,9} regular twins / regular twins |
| 12 | 5 | 5,0,3,2,2,2,1 | {0,2,4,6,9} unique / unique |
| 12 | 5 | 5,0,4,0,4,0,2 | {0,2,4,6,8} positive-dimensional / positive-dimensional |
| 12 | 5 | 5,1,1,3,2,2,1 | {0,1,4,6,9} unique / unique |
| 12 | 5 | 5,1,1,4,1,1,2 | {0,1,3,6,9} unique / unique |
| 12 | 5 | 5,1,2,1,3,2,1 | {0,1,4,6,8} unique / unique |
| 12 | 5 | 5,1,2,2,1,3,1 | {0,1,3,6,8} unique / unique |
| 12 | 5 | 5,1,2,2,2,1,2 | {0,1,3,7,9} unique / unique |
| 12 | 5 | 5,1,2,2,2,3,0 | {0,1,3,5,8} unique / unique |
| 12 | 5 | 5,1,2,2,3,1,1 | {0,1,3,5,9} unique / unique |
| 12 | 5 | 5,1,2,3,1,2,1 | {0,1,3,6,10} unique / unique |
| 12 | 5 | 5,1,3,1,2,2,1 | {0,1,3,5,7} unique / unique |
| 12 | 5 | 5,1,3,2,1,3,0 | {0,1,3,5,10} unique / unique |
| 12 | 5 | 5,2,0,2,3,2,1 | {0,1,4,7,8} unique / unique |
| 12 | 5 | 5,2,0,2,4,2,0 | {0,1,4,5,8} regular twins / regular twins |
| 12 | 5 | 5,2,1,1,2,3,1 | {0,1,3,7,8} unique / unique |
| 12 | 5 | 5,2,1,2,1,2,2 | {0,1,3,6,7} unique / unique |
| 12 | 5 | 5,2,1,2,2,2,1 | {0,1,2,5,8} unique / unique · {0,1,3,8,9} unique / unique |
| 12 | 5 | 5,2,1,2,3,2,0 | {0,1,2,5,9} unique / unique · {0,1,3,4,8} unique / unique |
| 12 | 5 | 5,2,1,3,2,1,1 | {0,1,3,4,7} unique / unique |
| 12 | 5 | 5,2,2,0,2,2,2 | {0,1,2,6,8} generic twins / generic twins |
| 12 | 5 | 5,2,2,1,1,3,1 | {0,1,2,5,7} unique / unique |
| 12 | 5 | 5,2,2,1,3,1,1 | {0,1,2,4,8} unique / unique |
| 12 | 5 | 5,2,2,2,1,2,1 | {0,1,2,4,7} unique / unique · {0,1,3,5,6} unique / unique |
| 12 | 5 | 5,2,2,2,2,2,0 | {0,1,2,4,9} unique / unique |
| 12 | 5 | 5,2,2,3,1,1,1 | {0,1,3,4,6} unique / unique |
| 12 | 5 | 5,2,3,1,2,1,1 | {0,1,2,4,6} unique / unique |
| 12 | 5 | 5,2,3,2,2,0,1 | {0,1,2,4,10} unique / unique |
| 12 | 5 | 5,3,1,0,1,3,2 | {0,1,2,6,7} unique / unique |
| 12 | 5 | 5,3,1,1,2,2,1 | {0,1,2,5,6} unique / unique |
| 12 | 5 | 5,3,2,1,1,2,1 | {0,1,2,3,7} unique / unique |
| 12 | 5 | 5,3,2,2,1,1,1 | {0,1,2,3,6} unique / unique |
| 12 | 5 | 5,3,2,2,2,1,0 | {0,1,2,4,5} unique / unique |
| 12 | 5 | 5,3,3,2,1,1,0 | {0,1,2,3,5} unique / unique |
| 12 | 5 | 5,4,3,2,1,0,0 | {0,1,2,3,4} regular twins / regular twins |
| 12 | 6 | 6,0,6,0,6,0,3 | {0,2,4,6,8,10} positive-dimensional / positive-dimensional |
| 12 | 6 | 6,1,4,2,4,2,2 | {0,1,3,5,7,9} unique / unique |
| 12 | 6 | 6,1,4,3,2,4,1 | {0,1,3,5,7,10} unique / unique |
| 12 | 6 | 6,1,4,3,2,5,0 | {0,1,3,5,8,10} regular twins / regular twins |
| 12 | 6 | 6,2,2,3,4,3,1 | {0,1,3,5,8,9} unique / unique |
| 12 | 6 | 6,2,2,4,2,2,3 | {0,1,3,6,7,9} generic twins / positive-dimensional |
| 12 | 6 | 6,2,2,4,2,3,2 | {0,1,3,6,7,10} unique / unique · {0,1,3,6,8,9} unique / unique |
| 12 | 6 | 6,2,2,4,3,2,2 | {0,1,3,4,7,9} unique / unique · {0,1,3,5,6,9} unique / unique |
| 12 | 6 | 6,2,2,5,2,2,2 | {0,1,3,4,6,9} generic twins / generic twins |
| 12 | 6 | 6,2,3,2,3,4,1 | {0,1,2,5,7,9} unique / unique · {0,1,3,5,7,8} unique / unique |
| 12 | 6 | 6,2,3,3,2,4,1 | {0,1,2,4,7,9} unique / unique · {0,1,3,5,6,8} unique / unique |
| 12 | 6 | 6,2,3,3,3,3,1 | {0,1,2,4,6,9} unique / unique · {0,1,3,4,6,8} unique / unique |
| 12 | 6 | 6,2,3,4,2,2,2 | {0,1,2,4,7,10} unique / unique · {0,1,3,4,6,10} unique / unique |
| 12 | 6 | 6,2,4,1,4,2,2 | {0,1,2,4,6,8} generic twins / unique |
| 12 | 6 | 6,2,4,2,4,1,2 | {0,1,2,4,6,10} unique / unique |
| 12 | 6 | 6,3,0,3,6,3,0 | {0,1,4,5,8,9} positive-dimensional / positive-dimensional |
| 12 | 6 | 6,3,1,3,4,3,1 | {0,1,2,5,6,9} unique / unique · {0,1,3,4,7,8} unique / unique |
| 12 | 6 | 6,3,2,2,2,4,2 | {0,1,2,5,7,8} unique / unique |
| 12 | 6 | 6,3,2,2,3,3,2 | {0,1,2,4,7,8} unique / unique · {0,1,2,5,6,8} unique / unique |
| 12 | 6 | 6,3,2,2,4,3,1 | {0,1,2,4,8,9} unique / unique |
| 12 | 6 | 6,3,2,3,4,2,1 | {0,1,2,4,5,8} unique / unique |
| 12 | 6 | 6,3,2,3,4,3,0 | {0,1,2,4,5,9} regular twins / regular twins |
| 12 | 6 | 6,3,2,4,2,2,2 | {0,1,2,3,6,9} unique / unique · {0,1,3,4,6,7} unique / unique |
| 12 | 6 | 6,3,3,2,2,3,2 | {0,1,2,3,6,8} unique / unique · {0,1,2,4,6,7} unique / unique |
| 12 | 6 | 6,3,3,3,2,3,1 | {0,1,2,3,5,8} unique / unique · {0,1,2,4,5,7} unique / unique |
| 12 | 6 | 6,3,3,3,3,2,1 | {0,1,2,3,5,9} unique / unique · {0,1,2,4,5,10} unique / unique |
| 12 | 6 | 6,3,4,2,2,3,1 | {0,1,2,3,5,7} unique / unique |
| 12 | 6 | 6,3,4,3,2,3,0 | {0,1,2,3,5,10} regular twins / regular twins |
| 12 | 6 | 6,4,2,0,2,4,3 | {0,1,2,6,7,8} regular twins / positive-dimensional |
| 12 | 6 | 6,4,2,1,2,4,2 | {0,1,2,3,7,8} unique / unique · {0,1,2,5,6,7} unique / unique |
| 12 | 6 | 6,4,2,2,2,3,2 | {0,1,2,3,6,7} unique / unique |
| 12 | 6 | 6,4,3,2,3,2,1 | {0,1,2,3,4,8} unique / unique · {0,1,2,4,5,6} unique / unique |
| 12 | 6 | 6,4,3,3,2,2,1 | {0,1,2,3,4,7} unique / unique · {0,1,2,3,5,6} unique / unique |
| 12 | 6 | 6,4,4,3,2,1,1 | {0,1,2,3,4,6} unique / unique |
| 12 | 6 | 6,5,4,3,2,1,0 | {0,1,2,3,4,5} regular twins / regular twins |
