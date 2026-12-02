2026-11-30. Located primary arXiv TeX in the preceding survey's scratch cache. The full detector is explicit at the end of the three projection definitions. The displayed DFT in the first paper truncates it. The shell paper defines the equal-degree list as (1,j), despite the lead's description as diagonal. This makes the quadratic star lose rank as early as degree two.

The first independent CT calculation used direct spatial interpolation in a residue field, explicitly summing the Fourier definition of D_p before forming a Kronecker product per depth layer. FLINT reduces the entire stacked detector matrix. This differs from the old Fourier matrix and its Python elimination. Roots and moduli also differ at several sizes. The example n=3 has a separate explicit 27-row left inverse over F₁₁ in Lean.

For n=8..22 tried the row-count number of views with denominator 31. All first trials saturated the bound except n=18 (rank 5506 modulo 8681) and n=22 (rank 10154 modulo 5333). Both happened to have an axis-parallel slope coordinate zero; changing that coordinate to 13/31 gave ranks 5832 and 10648. The failures are lower certificates only for those specializations. No enumeration of angle tuples is needed for the size lower bounds. The later extension reached n=26. Its matrix has 18,207 rows and 17,576 columns. At n=27, storing the full eight-view matrix and its working copy as machine-word entries requires 6.59 GiB before runtime overhead, beyond this run’s 6 GiB cap. Lean direct packed elimination was too memory-intensive at n=6; replaced it for the two largest lead cases by synthesizing a packed right inverse and checking its product row by row in the kernel. Certificate synthesis does not certify its own output.

The empirical higher-band shell checks reported in the lead use a different equal-degree index list. Did not use those checks. Independently tested cubic harmonic products with the Laplacian formula in dimensions three and four, including the larger all-pair system, and checked the monomial covering construction on n=3..7, l=2..8. For SO(3) the algebraic construction even handles l=2 directly, so the numerical orbit-recovery base cases cited by the paper are unnecessary.

Source provenance: cached raw TeX sha256 prefixes born 0edd9db60c1f8e2c, unwrap 26d1837450d4168c, shells e8238bb56420e797, near fb93a190f94e5c08. Shell v2 is dated July 3, 2026. Cross-checked author manuscript theorem numbers and wording; publisher DOI fetch failed for the 2022 paper. Checked matrix assembly in the shell authors' Git tree bc4614312da7070c177fd357c3fa50f818a3aee8. No performance or conditioning conclusions were taken from numerical tables. The local lab catalogue and XrayMath title searches had no matches. No posting, author contact or repository commits.

## Successful direct-detector certificates

The pairs in each row are numerators with common denominator d. Use a primitive pd-th root in the field of order q.

| n | d | Slope numerators | q | Rank |
|---:|---:|---|---:|---:|
| 2 | 2 | [(0, 0), (1, 0)] | 7 | 8 |
| 3 | 2 | [(-1, -1), (-1, 0)] | 11 | 27 |
| 4 | 2 | [(-1, -1), (-1, 1)] | 29 | 64 |
| 5 | 4 | [(-3, -3), (-3, -2)] | 37 | 125 |
| 6 | 4 | [(-1, 1), (-2, 1)] | 89 | 216 |
| 7 | 4 | [(0, 2), (-2, 2), (-1, 1)] | 53 | 343 |
| 8 | 31 | [(-15, -17), (-6, 23), (-5, -18)] | 1861 | 512 |
| 9 | 31 | [(1, -25), (11, -20), (-5, -26)] | 3163 | 729 |
| 10 | 31 | [(8, -8), (-28, -19), (-2, 18)] | 2357 | 1000 |
| 11 | 31 | [(0, -8), (28, -22), (7, 5), (27, 2)] | 1303 | 1331 |
| 12 | 31 | [(1, 22), (-12, -27), (14, -21), (5, 2)] | 1427 | 1728 |
| 13 | 31 | [(-13, -7), (-11, 1), (16, -30), (15, 26)] | 4651 | 2197 |
| 14 | 31 | [(-23, -20), (11, -9), (17, -20), (20, 13)] | 5023 | 2744 |
| 15 | 31 | [(-16, -29), (-30, 17), (5, -30), (19, -5), (-28, -4)] | 7193 | 3375 |
| 16 | 31 | [(-6, -14), (1, 0), (2, -14), (-11, -22), (-3, 30)] | 15377 | 4096 |
| 17 | 31 | [(5, -27), (-3, 19), (24, -20), (-10, -8), (-6, 3)] | 4093 | 4913 |
| 19 | 31 | [(15, -2), (-28, 25), (22, 12), (30, -23), (4, 27), (-22, -24)] | 6883 | 6859 |
| 20 | 31 | [(30, 19), (18, 2), (16, -26), (22, 20), (21, -2), (29, -25)] | 16927 | 8000 |
| 21 | 31 | [(-19, -26), (-2, -26), (16, -11), (12, 8), (-12, 24), (2, -20)] | 2543 | 9261 |
| 18 | 31 | [(-18, -20), (-22, -15), (14, -5), (13, -22), (-8, -2)] | 8681 | 5832 |
| 22 | 31 | [(30, 26), (-21, -5), (-14, -13), (-29, 5), (11, -20), (13, -29)] | 5333 | 10648 |
| 23 | 31 | [(22, -10), (-11, -2), (29, 26), (25, 13), (-25, 7), (-29, -22), (9, 15)] | 2791 | 12167 |
| 24 | 31 | [(17, 20), (-5, 13), (26, -7), (9, -22), (-18, -15), (-16, 10), (-19, -16)] | 11657 | 13824 |
| 25 | 31 | [(-5, -11), (21, 6), (26, 9), (26, 8), (-29, -29), (-16, -8), (28, 2)] | 18229 | 15625 |
| 26 | 31 | [(20, -20), (30, 23), (-17, 7), (14, -13), (-17, 17), (-1, -28), (10, -10)] | 3163 | 17576 |

An all-size subproblem emerged from the row certificate. In single-axis tomography the z slices decouple. Alternating signs and separated magnitudes order the univariate bins in alternating runs, allowing a leading-term proof of optimality. A title/keyword search for discrete Dirichlet Radon transforms, minimum views, angular sampling and Vandermonde found the related algebraically exact [Averbuch et al. transform](https://www.cs.tau.ac.il/~amir1/PS/065030.pdf), but did not establish priority for the threshold in this particular model (2026-11-30).

Final checks (2026-11-30): all n=2..26 detector ranks were computed under the cap in checkpoints. The unmodified side-2..7 designs also passed in the final quick verifier. The standalone Lean check completed with only propext, Classical.choice and Quot.sound among the reported axioms. The final reference test passed, including characteristic-zero n=2,3 ranks, the strict-interior sign pair, all-support axial controls and the single-axis design/leading blocks (n=2..16). For the rational Cartesian cubic specialization, the fixed extra pair (2,2) gives rank seven in dimension three; in dimension four, pairs (2,2) through (2,5) give rank sixteen.

- Tool cross-check. The branch fitter now simplifies trigonometric outer-product identities and the rotated target before solving.

- The fixed-mask fitter normalizes projection and snapshot entries to embedded algebraic scalars.

### Round-three reference intake

The fixed-mask fit accepts the indexed nonreal roots of a cubic. Axis scans, slope-table lookup and shell construction normalize sizes and degrees before arithmetic, indexing or random sampling.

Public module functions and public methods declared in the reference library follow. Counts exclude constructors, imports, nested functions and test drivers.

| Module | Before → after | Public API | Helpers made private (previous names) |
|---|---:|---|---|
| `axis_scan` | 2 → 2 | `axis_scan`, `leading_blocks` | — |
| `branches` | 9 → 3 | `exceptional`, `axial_full_exception`, `lift_branch` | `adjoint`, `zero`, `same_outer`, `constraints`, `branch_test`, `branches` |
| `exact_ct` | 5 → 3 | `designs`, `rank`, `optimal_count` | `centered`, `ceil_div` |
| `scalars` | 2 → 2 | `scalar`, `integer` | — |
| `shells` | 3 → 2 | `bands`, `pairs` | `tuples` |

For a sum of square roots of pairwise coprime positive nonsquare integers, with rational coefficients of the same sign, the scalar converter takes successive quadratic norms and selects the extremal real root. The seven-radical reviewer case has degree 128.
