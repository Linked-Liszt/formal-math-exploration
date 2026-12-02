# A7 research log

## Statement and literature check

The primary HTML identifies itself as arXiv:2607.15386v1, 16 July 2026. Definition 1 uses a Lipschitz closed rectifiable parameterization, length ∫‖γ′‖ and normalized integral ∫f(γ)‖γ′‖/L. Consecutive passes over an arc all count. Conjecture 17 in §5 singles out the odd-frequency symmetric moment curve up to isometry and reparameterization. The authors report consistently converging toward it in small odd dimensions when optimizing piecewise geodesics. They give no exhaustive search for S³ there. Their 1024-piece example elsewhere in the paper concerns a 2-design on S². Theorem 4 uses the lowest nonconstant circle eigenvalues; for t=3 the pairs (A,B) at d=3 and 5 are (44,12) and (146,18). The authors also observe that uniformly spaced samples at 4k nodes form a cross-polytope; that gives no equality characterization for arbitrary curves. [King and Mixon](https://arxiv.org/html/2607.15386)

Searched the identifier, author names, “shortest 3-design curves”, “symmetric moment curve”, “shifted correlations”, “sum-free frequencies”, proof/Lean/GitHub and subsequent arXiv work citing the preprint. Checked local mathlib filenames and text and the AI-lab catalogue. No resolution of this exact conjecture or prior copy of these estimates surfaced. This was a targeted check, without a comprehensive citation export. Lindblad constructs asymptotically short curves on S³. Later papers concern asymptotic bounds on manifolds and Fourier designs on flat tori; these are different length problems. [Lindblad](https://arxiv.org/abs/2408.04044) · [Ehler](https://arxiv.org/abs/2611.01895) · [Torus work](https://arxiv.org/abs/2611.03362)

## Derivation and checks

* Integrating the nonnegative local test polynomial (1+z)(z−a)² along the portion of the curve near a basepoint gave numerical lower estimates around 11.84, below the published guarantee.
* The Bessel kernel 4(z+z²) has minimum −1. Its time-shift correlation at π/3 would be −3/2 for the occupancy minimizing the published trace inequality. This gave the one-shift hand bound in PROOF.md. Separating the linear and quadratic spectra improved it. A floating linear program suggested multipliers for the inequalities E(Z−y)²≥0. The optimization used frequencies 0 through 31, cosine lags on a 1/12 grid and y on a 1/8 grid; the proof uses rounded rational multipliers and handles every frequency above the cutoff analytically. Adding cubic-tensor spectral masses and the constraints E[(1±Z)(Z−y)²]≥0 changed the exploratory S³ estimate little.
* The equilateral arc second integral separates into algebraic and angle-dependent terms. The new general length bound and this separation reduced the 600-cell problem to 22 edges. An exploratory integer row-lattice computation on edge moment equations allowed a signed generator of total count two, so simple lattice divisibility did not exclude 22. The decisive computation instead uses nonnegative walks, radial projections and matching half-walks. The packaged checker regenerates the geometry and checks all base vertices; it needs no saved search state.
* Subgroup tests included complete one-parameter orbits, their common-base concatenations, half-period antipodal curves and antipodally paired edge multisets, including quaternion-group invariance. Testing in six ambient coordinates led to the all-k sum-free packing argument. Joining incomplete orbit segments with arbitrary endpoints outside the graph and symmetry families remains unrestricted.
* As a positive control, the checker expands all degree-one, -two and -three monomials in the proposed k=2 and k=3 parametrizations by exact Laurent constant coefficients. The same test rejects frequencies (1,2), whose quadratic moments alone would pass.

## Free polygon optimization and rounding

Independent numerical search using SciPy SLSQP, with unconstrained ambient vertex variables normalized separately on each evaluation. Endpoints define minor great-circle arcs. The objective was total length. Constraints were the nine independent trace-free second entries and all twenty symmetric cubic entries, summed as unnormalized arc integrals. The cubic trace implies the first moment on the sphere. Each edge integral was evaluated in the midpoint/tangent basis of PROOF.md. The Jacobian used centered differences of the two local endpoint contributions with step 10⁻⁶. No equilateral, orbit, antipodal or other symmetry constraints were imposed. Each run checkpointed the terminal vertex array. The cap was 400 iterations with optimizer tolerance 2×10⁻¹⁰.

Seeds were NumPy default_rng(7100+run). For runs 0 and 4, normalize independent standard Gaussian four-vectors. For the other runs, use those vectors with factor 0.1 added to (cos θ,sin θ,cos 3θ,sin 3θ) at equally spaced θ, then normalize. Residuals are the largest absolute unnormalized moment constraint. Lengths and residuals below are floating-point observations.

| Run | Vertices | Iterations | Length | Residual | Termination |
|---|---:|---:|---:|---:|---|
|0|20|400|17.98687|2.3×10⁻³|iteration limit|
|1|24|43|14.18045|1.1×10⁻¹¹|success|
|2|32|70|14.12261|2.9×10⁻¹¹|success|
|3|40|120|14.09616|2.3×10⁻¹²|success|
|4|20|296|17.82582|3.1×10⁻¹¹|success|
|5|24|40|14.18045|1.1×10⁻¹¹|success|
|6|32|80|14.12261|3.7×10⁻¹¹|success|
|7|40|117|14.09616|4.2×10⁻¹¹|success|

For the six perturbed starts, over 1−2.1×10⁻¹¹ of normalized discrete vertex Fourier power lay in the two frequency pairs ±1,±3. Estimated squared first-plane radii were 0.47662419, 0.48698246 and 0.49170733 for 24,32,40 vertices. Rounding the frequency support to the cyclic two-plane orbit cannot give an algebraic geodesic polygon with exact second moments, by PROOF.md §5. Rounding the limiting radii to 1/√2 and interpolating by the smooth orbit recovers the exact upper bound. No run produced a candidate below 2π√5. Eight starts give no coverage guarantee for free polygons.
