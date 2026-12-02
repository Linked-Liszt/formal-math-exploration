> The minima count full continuous rotations for direct inversion at every frequency. The pole-figure counts are classical. Numeric conditioning depends on scaling and the general rational-stratum API can miss strata. [Independent cross-check](CROSSCHECK.md)

paper proof (unverified)

# D4. How many directions determine a band-limited angular field?

For an even SAXS shell through degree L≥2, **L+1 distinct eligible beam planes at a spatial frequency are necessary and sufficient**. To achieve this at **every** frequency requires **L+3 ordinary full rotations**, or **L/2+2 full rotations if oblique beam–axis angles are available**. For a quadratic shell, three orthogonal axes each at 60° to the beam give a minimal design with a certified angular condition number at most **8**.

For complete, absolutely normalized Friedel pole figures, the sharp number through L is the largest active crystal-harmonic multiplicity. For cubic 432 this gives **1+⌊L/12⌋**, for hexagonal 622 **1+⌊L/6⌋**. Bunge already gave the measurement count. Here exact arithmetic decides which low-index lists realize it, returns the hidden harmonics of a deficient list, and bounds the conditioning. All-degree arguments are in [PROOF.md](PROOF.md). Independent specialist review is pending.

## A. SAXS tensor tomography

The input is **intensity** on one fixed reciprocal shell, expanded linearly in all even harmonics through L. At each beam direction assume complete offsets and detector azimuth coverage, negligible Ewald curvature, and the unweighted parallel-ray model. Nielsen et al. give this measurement in Eqs. (2)–(5). Liebi et al. used a squared harmonic expansion and a preferred axis for their trabecular-bone reconstruction. Its fitted expansion degree cannot be inserted directly as our intensity band limit. [Nielsen et al., 2023](https://journals.iucr.org/a/issues/2023/06/00/ae5133/) · [Liebi et al., 2018](https://journals.iucr.org/a/issues/2018/01/00/vk5021/index.html)

| Intensity band L | Unknowns at k | Eligible planes needed at k | Ordinary full rotations, all k | Freely oriented oblique full rotations, all k |
|---:|---:|---:|---:|---:|
| 2 | 6 | 3 | 5 | 3 |
| 4 | 15 | 5 | 7 | 4 |
| 6 | 28 | 7 | 9 | 5 |
| 8 | 45 | 9 | 11 | 6 |
| 10 | 66 | 11 | 13 | 7 |
| 12 | 91 | 13 | 15 | 8 |

A beam b contributes at k exactly when k·b=0. If m distinct unoriented beams qualify, the hidden shell polynomials are all multiples of the product of their m plane equations. At m≤L the hidden dimension is (L−m+1)(L−m+2)/2. For instance at L=4, one through five planes have ranks **5, 9, 12, 14, 15**. The pure-degree decomposition has a different rank structure because distinct degrees can cancel in the same measured azimuth. Both rank tables are included. [Cumulative ranks](saxs_ranks.csv) · [Pure-degree examples](saxs_pure.csv) · [Degenerate schedules](saxs_exceptions.csv)

**Schedules.** For the ordinary design take the first L+3 vectors of AXES in schedules.py as specimen rotation axes, with the beam perpendicular to each. For the oblique design take the first L/2+2 vectors w of W as axes, with cos β=1/|w|. All are integer triples. A simpler quadratic design uses axes (100), (010), (001), all at 60°. Its largest condition observed on the 3,073-direction test grid was 4.116, and the interval proof gives κ≤8 over all nonzero frequencies. The norm compares uniform spherical intensity to full detector meridians weighted by the polar sine relative to k. At k=0 a separate finite-sample tensor norm is available in the reference. At L=8 one minimal ordinary design reaches κ≈174,060 already at k=(1,1,−1); the matching oblique design reaches κ≈153 on this grid. A minimum-count design can be a poor inversion design. The interval upper bounds for the higher orders are conservative. [Axes and exact certificates](schedules.py) · [Pointwise spectra](saxs_schedules.csv) · [Grid search and worst tested directions](saxs_grid.csv) · [Uniform bounds through L=8](saxs_global_bounds.csv) · [60° spectral certificate](orthogonal60.py)

**What the stage count means.** No finite list of individual exposures directly samples every continuum frequency. For continuous ordinary rotations, L+1 axes suffice at generic k. At exceptional k pairs of axes contribute the same plane, and in the specimen plane of coplanar axes all their ordinary rotations can contribute just one plane. One fixed axis with finitely many different beam inclinations also fails near the axis. With exactly two specimen axes and multiple openings, the sharp minimum is **L/2+1 settings per axis**, or **L+2 full series**. Use orthogonal axes and the same specimen tilts arcsin(j/(L+2)), j=0,...,L/2, all less than 30° away from ordinary incidence. This is the coaxial geometry of a fixed outer tilt and a varying inner spin: in Nielsen 2024 Eq. (4) the leftmost inverse spin preserves the beam component along the inner axis. Remounting changes that axis in the specimen. At L=8 this design gives κ=10.22 at (1,2,3) but κ≈498,728 near one mount axis at (100,1,0). There is an aperture obstruction even with extra scans: for finitely many inclinations on two orthogonal mount axes and a maximum departure τ from ordinary incidence, the worst angular κ is at least √binom(2L,L)/(2 sin τ)^L. At L=8 and τ=30° this already exceeds 113. The CSV includes a rigorous global upper bound for the specified designs. [Two-mount designs](saxs_two_mounts.csv) · [Nielsen Eq. (4)](https://doi.org/10.1107/S1600577524006702)

With freely chosen axes, one common oblique opening angle can realize the optimal series count (existence proof). The proof gives a finite criticality criterion for general schedules, including tangencies. This count is about direct data; spatial continuity or compact support can determine an exceptional value indirectly.

**Comparison with practice.** Liebi's 44 relatively evenly distributed projections gave smaller full-data prediction error than 120 projections with only three tilts. Schaff's virtual-axis reconstruction reused near-orthogonal views with a tolerance. Nielsen's later missing-wedge analysis used sampling density on reciprocal great circles. These are experimental or numerical criteria with different spatial assumptions. For eight evenly spaced half-circle sectors, through L=6 each individual plane can be recovered exactly in the ideal angular model; at L=8 there are nine coefficients on the cut. The lead's 45° two-axis laminography threshold concerns scalar coverage of each k. At 45° the bisector frequency (1,1,0) for x and y axes is tangent to both circles at the same projective beam. Its quadratic rank is just 3 of 6. Lionheart–Korsunsky's binomial number of axes recovers one scalar contraction per axis; retaining the entire detector azimuth yields the smaller all-frequency ordinary count above. Desai–Lionheart's three ordinary axes recover a quadratic field using cross-frequency regularity at degenerate directions. [Liebi §5.1](https://journals.iucr.org/a/issues/2018/01/00/vk5021/index.html) · [Schaff, Methods](https://doi.org/10.1038/nature16060) · [Nielsen, 2024](https://doi.org/10.1107/S1600577524006702) · [Lionheart–Korsunsky §§5–6](https://eprints.maths.manchester.ac.uk/2828/1/fully3d_LionheartKorsunsky_v2.pdf) · [Desai–Lionheart](https://doi.org/10.1088/0266-5611/32/11/115009)

## B. Pole figures

Each reflection measures an average over all orientations taking its crystal pole to each sample direction, with antipodal averaging. The crystal and sample invariants form the input and output spaces of a coefficient matrix at each degree. With r independent pole evaluation vectors, crystal multiplicity d and sample multiplicity s, the degree contributes **sr measured and s(d−r) hidden coefficients**. Every odd invariant block is hidden if odd degrees are admitted. Positive probability densities can exhibit a bounded even ghost as well: add a sufficiently small multiple of a nonconstant hidden harmonic to the uniform density. [Bunge §4.2.2, Fig. 4.4](https://www.ebsd.info/pdf/Bunge_TextureAnalysis.pdf) · [Hielscher et al., Lemma 2.4 and Theorem 2.7](https://doi.org/10.1088/0266-5611/24/2/025011)

| Crystal group, triclinic sample | Sharp complete pole count through even L | Count at L=22 | Count at L=48 |
|---|---:|---:|---:|
| O (432) | 1+⌊L/12⌋ | 2 | 5 |
| T (23) | 1+⌊L/6⌋ | 4 | 9 |
| D6 (622) | 1+⌊L/6⌋ | 4 | 9 |
| C6 (6) | 1+2⌊L/6⌋ | 7 | 17 |

**Miller designs at L=22.** The cubic pair **(100), (111)** gives κ=5.5964 with certified κ≤7. The conventional cubic triple (200), (220), (111) reduces κ to 3.9692. For hexagonal 622, **(110), (101), (102), (112)** gives κ=13.9620 with certified κ≤17. Hexagonal indices have three components, and the numerical examples use c/a=√(8/3). Recheck an actual lattice metric: with (a/c)²=2/3 the single (101) pole annihilates the entire degree-two crystal harmonic. A count alone cannot detect this zero. These are direction families assumed independently measurable on a common scale, including when an allowed higher reflection order supplies the same pole. Structure factors, extinctions and unresolved equal-d lines can alter the menu. This matters especially when the lattice metric has higher symmetry than the crystal. [Selected designs](texture_designs.csv) · [Exact lower frame bounds](texture_frame_bounds.csv)

**Which low-index sets work?** For every even L from 0 through 48, every subset of the minimum size from the corresponding nine-family menu below passes the exact rank test. This is a finite-menu result at the specified metric. For O, four figures reach L=46 and fail at 48, reproducing Bunge's explicit cutoff. The frequently used three cubic and five to six hexagonal pole figures are conservative counts at L=22 for 432 and 622 under these assumptions. For 432 the three figures are exactly necessary from L=24 through 34. For 622 even six cannot cover L=36. A further pole can improve noise performance despite being unnecessary for rank. [Bunge §4.2.2](https://www.ebsd.info/pdf/Bunge_TextureAnalysis.pdf) · [Experimental example at L=22](https://dokumente.ub.tu-clausthal.de/servlets/MCRFileNodeServlet/clausthal_derivate_00001444/Db114673.pdf)

| Menu (zero-based column indices) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| O | 100 | 110 | 111 | 210 | 211 | 221 | 310 | 311 | 321 |
| D6 | 001 | 100 | 110 | 101 | 102 | 103 | 112 | 211 | 213 |

The CSVs give every qualifying index set, the selected spectrum per degree, and the rank and hidden dimension of each successive menu prefix, including deficient prefixes. The lower-symmetry table gives explicit minimal Miller lists through L=48 without exhaustively enumerating all lists. Numerical condition numbers use equal reflection weight and probability measures on SO(3) and the sphere. They include degree zero as an unknown. [All qualifying sets](texture_sets.csv) · [Degree blocks](texture_blocks.csv) · [Deficient and full prefixes](texture_prefixes.csv) · [T and C6 designs](texture_lower_symmetry.csv)

## Verification and reference use

From the repository root:

```sh
: # Set up the solver tools on PATH before running.
OPENBLAS_NUM_THREADS=1 lean/capped.sh -m 6G python results/tensor-direction-counts/verify.py --full
(cd lean && ./capped.sh -m 12G lake env lean ../results/tensor-direction-counts/Check.lean)
```

The full check took 73 seconds here. The default verifier covers the exact ranks, proofs for the integer designs, all pole design tables, independent ranks, simulations and the sharper 60° certificate. The full option also regenerates and compares the numerical grid and the other global interval certificates. The generators write their CSV beside themselves when run directly; --check compares. SymPy 1.14.0 handles polynomial roots and exact rational linear algebra, python-flint 0.9.0 supplies outward real and complex balls, NumPy 2.5.5 screens candidate designs, and mpmath 1.3.0 recomputes pointwise spectra at 70 decimal digits. Only rank and bound certificates enter injectivity claims. The two standalone Lean theorems D4.two_planes and D4.third_plane prove the quadratic kernel on two coordinate planes and its removal by a third plane through the same frequency line. Both print only propext, Classical.choice and Quot.sound. [Lean](Check.lean) · [Verifier](verify.py) · [Tests](reference/test_counts.py)

With this results folder on the Python path:

```python
from fractions import Fraction
from reference.saxs import saxs, ordinary_worst
from reference.texture import texture, minimum_subsets

shell = saxs(2, (0, 0, 1), beams=[(1, 0, 0), (0, 1, 0)])
# rank 5; multiply shell["factor"] by each listed monomial in "multipliers".
rotations = [(a, Fraction(1, 4)) for a in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
design = saxs(2, (0, 15, -16), cones=rotations)
blocks, kappa = texture([(1, 0, 0), (1, 1, 1)], 22, "O")
# At degree l each null vector gives coefficients in the returned anchor basis,
# one independent copy for each sample harmonic row.
```

## Reading and priority

The full-text basis for the result is the SAXS plane and projection definitions in Schaff's main text and Methods, Liebi's 2015 manuscript and 2018 model and sampling sections, Nielsen's SIGTT derivation, and the harmonic and fibre proofs in Lionheart–Korsunsky §§5–6, Bunge §4.2.2, and Hielscher et al. Lemma 2.4 through Theorem 2.7. I read the operative definitions and proofs in full. I skimmed the separate empirical reconstructions, specimen preparation, iterative algorithms and the portions of Bunge's book outside the relevant sections. I obtained the open paper texts for Liebi (both papers), Schaff, both Nielsen papers, Xu, Kim, Lionheart–Korsunsky, Hielscher et al. and the International Tables chapter. These reading depths apply to the mathematics above, not a cover-to-cover audit of every reference. Matthies' original 1979 publisher PDF redirected to a citation page; the Tables chapter and MTEX document the ghost interpretation. The 2024 Zenodo page returned HTTP 429. I read MUMOTT's public projection tutorial and the MTEX ghost example; I did not run their full reconstruction pipelines. Schaff's additional reconstruction code was available on request. I used the Fourier slicing arguments in both earlier magnetic folders and the ordinary-versus-oblique distinction in the XMLD review. The magnetic-kernel folder has no CROSSCHECK.md. [Detailed search and source log](NOTES.md)

Searches included higher-rank restricted transverse transforms, finite rotation planes, all-frequency SAXS null spaces, Kirillov–Tuy sufficiency, minimum independent pole figures, cubic and hexagonal harmonic resolving power, choice of poles and ghosts, arXiv and Lean/GitHub results, local mathlib and the AI-lab catalogue. The general transverse-transform interpretation, the degree-plus-one directional mechanism in related geometries, and the classical texture resolving-power count all have prior art. Priority for the every-frequency circular-schedule minima, the 60° certificate and these finite-menu tables is **unverified**. Detector blur, spatial interpolation, exposure weights and measured sample-specific noise have not been certified.

**For the referee**

1. Check the direct-frequency quantifier, full azimuths, and the distinction between a beam, an ordinary rotation, an oblique circle and a physical stage axis.
2. Recount projective secant intersections and test the common-opening existence proof, especially transverse roots at closed cap boundaries.
3. Reproduce the integer cap and triple-incidence checks and the 60° interval Gram proof, including duplicate rays and the polar weighting.
4. Verify the normalized SO(3) fibre average, cubic multiplicities, hexagonal reciprocal metric, harmonic null basis and rational frame-bound direction.
5. Try a repeated family, the degree-two nodal (101), an unresolved metric-degenerate family, and a coplanar ordinary schedule before interpreting the tables experimentally.

## Tool fixes after the cross-check

Fixed precision could corrupt the condition estimate for close rational beams. Scaling a normal changed the sampled origin design, and rational frequencies could miss entire tangency strata.
The reference normalizes projective coordinates, adapts singular-value precision to the resolved spectrum, and accepts exact real algebraic frequency coordinates for stratum probes. The caller supplies the frequency.
Regression coverage is in [test_cross_check.py](reference/test_cross_check.py).

The SAXS reference identifies exact real algebraic coordinates by rational values or isolated roots of minimal polynomials before choosing a nonzero projective pivot. Differences, cross products, orthogonality tests, cone coefficients and distinct roots use exact arithmetic. Numerical singular values estimate conditioning after the rank is known.

[Seeded spelling and oracle checks](reference/fuzz_spelling.py).

Real beam components may include cancelling sums of indexed nonreal cubic roots. The rank decision uses the canonical embedded real coordinate. Degree, exponent and Miller-index inputs use exact integer conversion. [Regression tests](reference/test_round3.py).

For a sum of square roots of pairwise coprime positive nonsquare integers, with rational coefficients of the same sign, the scalar converter takes successive quadratic norms and selects the extremal real root. The seven-radical reviewer case has degree 128.
