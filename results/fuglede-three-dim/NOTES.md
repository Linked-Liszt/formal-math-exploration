# E3 research log

Started from the earlier repository proof, notes, README, referee report, projection/cap generators and certificate manifests. The prior archive payload hashes agree with the 1, 21 and 41 manifest entries at 5, 11 and 13. The earlier referee's mathematical verdict on size 26 is an input here. No 26-point exclusion was rerun.

## Source work

Used the cached full primary texts of Fallon–Mayeli–Villano (definitions, plane and line bounds, parallel-plane argument), Malikiosis (prime-three-space reductions, Delsarte and minimal-blocking proof and §6), Ferguson–Sothanaphan (rank question and Proposition 3.1 construction), and Ferguson–Iosevich v1. Read the latter's proofs of the projection identity, curve incidence, triple skeleton, reciprocal three layers, determinant symmetry and central cardinality criterion. Read its original six-triple height script in the source archive. The order-11 paper is an unrefereed preprint as far as this search found. Its proof at 33 relies on large height computations; this run takes a different route at 39 through two perpendicular projections. The 104/117 proof uses its incidence and profile methods and rederives the necessary statements.

For the older prime coverage I checked the statements against Aten et al. and Fallon–Mayeli–Villano, and used the prior referee's coverage of Birklbauer. Skimmed the other size-specific 11 arguments and the construction context. I did not independently audit the entire 11-preprint, its binary appendices, Birklbauer's code appendix, the de Launey original article or the original oval-classification papers in full. The small oval identity used here is proved directly. [Aten et al.](https://arxiv.org/abs/1509.01090) · [Geometry at 5,7](https://arxiv.org/html/1902.02936) · [Blocking sets](https://doi.org/10.1007/s43670-023-00078-2) · [Ferguson–Iosevich](https://arxiv.org/html/2610.30712v1) · [Rank-four control](https://arxiv.org/html/1901.08734)

Priority search included Fuglede with 2p, 13, dimension three, 39, 104, 117, rank-three log-Hadamard, GH(13,3), Lean and the 2025/2026 date range. Checked arXiv-indexed results, related work on binary groups, aiXiv results, the local lab catalogue and local mathlib Fourier sources. Used the cached primary texts rather than refetching them. Results on the opposite implication, binary groups, cyclic groups and Euclidean tiling do not resolve these targets. No claim of exhaustive priority or of verification of AI-lab announcements.

## Size 2p

The old height-four terminal inequality can be replaced by projective incidence and the nonvanishing Fourier transform of a doubleton. For five directions, incidence again forces p parallel pairs. Normalizing the quotient cap to a parabola exposes equal unsigned values with distinct poles. Counting their crossings gives the contradiction for p≥13. The Lean script checks the pencil arithmetic and the one-sign crossing lemma.

I looked for common-mask fixed points before investing in a generic large-prime descent. A cyclic order-five action on F₃₁² yielded the pentagon. Full order-six diagonal symmetry at 31 gave no positive model in the pilot; order three gave a hexagon model. Both examples use a double origin. Since a nonuniform partner family actually forces an injective quotient, I also tested Boolean models. A transformation scaling only the first coordinate preserves the six-slope mask and permits two fixed singleton points. It produced the Boolean witness in PROOF. Reflection-restricted failures and timed-out heptagon experiments are not exclusions. Two small products and two points certify the successful Boolean construction with no solver trust. Generate candidates with `python orbit_search.py 6 --boolean` from the result folder in the capped tools environment.

## From slices to cardinality exclusions

A raw pair search would need to label two subsets of a 2,197-element grid. The reduction fixes an affine triangle exactly where a proof ensures the slice is noncollinear. All literal triangle-compatible masks are small enough to keep. A pilot combining masks into one disjunctive formula gave a needlessly large slow proof. The retained generator handles each mask separately and checks it with two solvers. For projective profile masks, all GL₂ projectivities and a separate GAP orbit computation agree. The eight-point/five-slope and eight-point/seven-slope refutations give the entire 104/117 proof without separately enumerating possible layer arrangements.

At 39 the cubic constant equation first eliminates three layers and large pencils. A nine-point slice and a height-eight Boolean quotient pass the earlier single-pencil test. The quotient is centrally symmetric in suitable coordinates; that alone cannot exclude a non-symmetric lift. The seven-triple argument forces a seven/eight-normal pencil, which reduces the higher-dimensional problem to explicit planar grids. The exploratory catalogue at height nine has normalized counts 24,84,48,0,72 at seven slopes and 0,0,12,0,0 at eight (generator orbit order). There are eight affine classes across the former and one across the latter. These counts include non-Boolean projections. The JSONs in quotients/ are auxiliary, and no classification at seven slopes and height nine is needed for the theorem. Hex strings store byte multiplicities in increasing (x,y) lexicographic order. Rebuild with `python -B census.py OUTPUT_DIRECTORY`.

The decisive smaller census uses height seven for k=7, and blocks the explicit grid's affine orbit at height nine for k=8. The second domain builder starts with bounded samples and uses modular linear elimination. Independent generators use different canonical translations. Each translation orbit has exactly one representative in each parametrization because a nonconstant profile at a prime has no nonidentity translation period. In the table CNF the failed-grid tests are unary leaf clauses; the allowed coefficient children are the substantive part of the encoding. Positive controls include pinned actual profiles from a tiled graph and twelve raw grid models before the orbit block.

The remaining obstruction came from the unique heavy direction, even though it contains two heavy lines. Keeping its normal during the second projection forces perpendicular axes. This fixes enough of the relative coordinate map to derive the allowed row slopes without applying an independent rotation to each row. An integration check caught a coordinate convention: the literal height certificate uses the affine chart (2x+10,2y+10) in the original quartic grid, followed by the shear y−10x. The supplied chart code constructs and checks that convention directly.

At 52 there exist one-pencil cubic configurations at height ten, including models on two nine-slope mask orbits (exploratory command `python -B profiles.py 9 10 --m 4 --all`). At 78 the central affine profile has variance index seven, forcing a small pencil; profiles on an eleven-normal pencil reduce to a triangle or full layers. I have not exhausted the four- or six-layer graph families, or the remaining nonlayered cases. The three-block unitary argument at 39 does not apply with four or six summands. No global UNSAT verdict is claimed at either cardinality.

## Checks and tools

Kissat 4.0.4, CaDiCaL 3.1, drat-trim, PySAT 1.9.dev25, GAP 4.16 and OR-Tools 9.15.6755 were used from the existing tool environment. NumPy 2.5.5 does bounded integer matrix arithmetic for the independent sample-domain audit. CP-SAT supplied positive witnesses only. There are 1,375 geometry-mask refutations, one for the seven-cap orbit, ten for the coefficient trees and one for the final height instance. All have a checked DRAT and a CaDiCaL UNSAT verdict. Positive and negative regression inputs and reproduction commands are in README.

- Tool cross-check. A terminal orbit check requires the two solvers to find a translate of the planted graph.

- The planted control uses the graph’s mask, height, mean, and terminal translation class.

### Round-three reference intake

The public spectral entry point normalizes the dimension, modulus and points before computing projective directions or testing candidates.

Public module functions and public methods declared in the reference library follow. Counts exclude constructors, imports, nested functions and test drivers.

| Module | Before → after | Public API | Helpers made private (previous names) |
|---|---:|---|---|
| `lattice` | 1 → 1 | `integer` | — |
| `spectral` | 9 → 1 | `analyze` | `points_in_grid`, `direction`, `dot`, `differences`, `normals`, `symmetric`, `inspect`, `clique_spectrum` |
