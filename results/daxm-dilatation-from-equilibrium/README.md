proved in Lean (discrete core); continuum theorems: paper proof (unverified); error budget and synthetic tests: numerical

# Full strain from white-beam DAXM: the dilatation from equilibrium and a free surface

**Outcome.** The claim of lead EXP-02 is true for cubic and isotropic crystals.
- **Cubic and isotropic.** A 3-D map of deviatoric elastic strain and orientation, plus div σ = 0, determines the
  dilatation up to one constant on each connected mapped region, whatever the grain orientations and grain
  boundaries. One traction-free surface, one energy-scan voxel, or even a single spot energy fixes that constant.
- **Non-cubic.** Stated correctly in PROOF §3. Generically, grain boundaries pin θ with no anchor at all. In a
  synthetic Zn polycrystal this worked; for Ti-like constants it is about 27× weaker.
- **Noise.** On a voxel grid the face-difference least-squares estimate has noise that does not grow with depth.
  It is about 0.6–0.7 × (2μσ_e/K) per voxel, below the noise of the classical pointwise plane-stress formula
  (1.15 × 2μσ_e/K) and comparable to an energy scan. Integrating down a single column grows like √depth and loses
  to an energy scan within a few voxels.
- **Prior art.** The isotropic continuum statement is not new. Wensrich et al. (arXiv:2608.00362, Aug 2026)
  reconstruct an unknown isotropic lattice field (d₀) in neutron residual-stress samples by point-wise equilibrium,
  with Fourier uniqueness proofs. The 2-D photoelastic "shear-difference" method is the classical path-integration
  version. What is new as far as our search found: the crystal and polycrystal statements (cubic, and non-cubic with
  interface pinning), the discrete theory with its Lean core, the error budget, and the application to DAXM.

Lead: EXP-02. Proofs: [PROOF.md](PROOF.md).
Literature and dead ends: [NOTES.md](NOTES.md).

## Statements

Notation: e = measured deviatoric elastic strain, θ = tr ε (the missing dilatation), C(x) = stiffness rotated by
the measured orientation, σ = C:(e + θI/3), A = (C:I)/3. Equilibrium is used only in weak form (div σ = 0 in the
sense of distributions, σn = 0 on a free surface Γ_N). No compatibility is assumed.

| # | statement | status |
|---|---|---|
| 1 | Cubic, any orientation: C:I = 3K I and C maps traceless to traceless, so σ = s + Kθ I with s = C:e known | **Lean** `cubicRotated_one`, `trace_cubicRotated`; exact E1 |
| 2 | Cubic polycrystal, Ω connected: two admissible θ differ by c/K(x) with c constant; c = 0 if Γ_N has positive area. Grain boundaries need no special treatment ([p] = −n·[s]n is known); partial maps have one constant per connected component; one spot energy fixes it | paper (PROOF §1, Thm 1.2); exact E3 on a discrete analogue |
| 3 | Consistency: data are admissible iff ∫ s:∇v = 0 for all divergence-free v vanishing off Γ_N; pointwise: curl div s = 0, tangential traction continuity, (sn)_t = 0 on Γ_N, circulations | paper (PROOF §2); the existence direction quotes Nečas/de Rham |
| 4 | Non-cubic: homogeneous solutions have dimension ≤ 1. A grain-boundary piece pins θ iff its normal is **not** an eigenvector of A₂⁻¹A₁ (three such directions for a generic grain pair). A polycrystal is pinned absolutely as soon as one boundary pins (or a free surface, a cycle with eigenvalue product ≠ 1, or lattice curvature with curl(A⁻¹div A) ≠ 0) | paper (PROOF §3); exact E2; numerical V3 |
| 5 | Discrete face scheme: the solution set is one solution plus functions constant on components; the solution, and the least-squares minimiser, is unique **iff every voxel is face-connected to an anchor** | **Lean** `solvesFaces_iff`, `unique_iff`, `ls_unique_iff`, `cube_unique` |
| 6 | Naive collocated central differences: 4 checkerboard null modes with top anchors (8 parity classes, anchors reach 4) | exact ranks E4; **Lean** 1-D instance `collocated_null` |
| 7 | Periodic grid: ‖p − p̄‖ ≤ √(2/3)‖s − s̄‖ (sharp), so per-voxel noise variance ≤ (2/3)E‖η_s‖² for any stationary noise | **Lean** pointwise symbol bound `symbol_bound`; Parseval on paper; exact E5 |
| 8 | Error budget (units 2μσ_e/K for θ): least squares 0.59 (top) to 0.69 (bulk), flat in depth for wide maps; path integration √(4/3 + (h₃/h)²(n − 3/16)) | exact formula E6; exact variances N1–N2 |

The Lean file is standalone: `Check.lean`, plain mathlib, 10 headline theorems with printed axioms,
`propext, Classical.choice, Quot.sound` only; no `sorry`, no `native_decide`.

## How a reader checks it

```sh
cd lean && ./capped.sh -m 8G lake env lean ../results/daxm-dilatation-from-equilibrium/Check.lean   # < 1 min
cd .. && lean/capped.sh -m 4G python3 results/daxm-dilatation-from-equilibrium/verify.py              # exact, ~1 s
lean/capped.sh -m 8G uv run --with numpy --with scipy --with sympy --with pyamg \
    python results/daxm-dilatation-from-equilibrium/verify.py --numerics                               # ~2 min
```

## Numbers (from `verify.py --numerics`)

Noise model: independent per voxel, isotropic deviatoric, off-diagonal std σ_e. Map anchored on its free top;
h₃ = h unless stated. Standard deviation of p at the map's central column, in units of 2μσ_e (divide by K for θ).

| geometry | depth index 0 | 3 | 10–15 | 30–47 | 100 | 150–198 |
|---|---|---|---|---|---|---|
| periodic bulk, 3-D (symbol integral, Var 0.4728) | | | 0.688 | | | |
| 3-D, 33×33 or 17×17 laterally (last two mapped layers excluded) | 0.586 | 0.687 | 0.688–0.693 | 0.700 | | |
| plane problem (fields independent of y), 2-D; periodic bulk 0.913 | 0.83 | 0.91 | 0.91–0.92 | 0.93 | | |
| 3-D, 9×9 columns | 0.59 | 0.70 | 0.73 | 0.80 | 1.03 | 1.32 |
| 3-D, 5×5 columns | 0.62 | 0.88 | 1.14 | 1.67 | 2.82 | 3.92 |
| 3 adjacent x–z slices (33 wide) | 0.84 | 1.04 (k=5) | 1.08 | 1.30 (k=40) | 1.54 (k=80) | 1.89 |
| 9 adjacent slices (33 wide) | 0.59 | 0.69 (k=5) | 0.70 | 0.71 (k=40) | 0.74 (k=80) | 0.77 |
| pointwise plane stress p = −s₃₃ (noise only; it is also biased at depth) | 1.155 | 1.155 | 1.155 | 1.155 | | |
| vertical path integration from the surface (exact formula; equals the 3×3-column map) | 1.18 | 2.04 | 3.34–3.98 | 5.58 | 10.07 | 12.2–14.1 |

Narrow maps: excess variance per layer ≈ 2/(W − 2)³, so the depth at which noise doubles is about (W − 2)³/1.4
layers.

**Synthetic polycrystal** (Q1 finite elements, 12 Cu-like cubic grains with Zener ratio 3.2, free top; an implanted
swelling layer, a shear eigenstrain blob and a buried misfit inclusion; voxel averages from a 2× refined mesh;
map 18×18×13 voxels):

| test | result |
|---|---|
| noise-free recovery | rms error 7×10⁻⁶ against rms θ 1.2×10⁻⁴ (smooth eigenstrains). With sharp voxel-scale eigenstrain jumps (separate 20×20×14 test) it stays near 10⁻⁴ (1.4, 0.93, 0.82 ×10⁻⁴ for FE refinement 1, 2, 3; rms θ 2.5×10⁻⁴): the method's own local error at sub-voxel stress jumps |
| deviatoric noise 10⁻⁴ | empirical rms error 6.4×10⁻⁵; predicted by exact variances 6.3×10⁻⁵; flat with depth |
| same data, pointwise plane stress / vertical integration | 1.1–1.5×10⁻⁴ / 1.2×10⁻⁴ at the top growing to 3.0×10⁻⁴ at depth 11 |
| swelling map θ_lat − θ_rec | recovers θ* (mean 1.55×10⁻³) with rms deviation 1.6×10⁻⁵ (noise-free), 5.4×10⁻⁵ (noise) |
| consistency statistic R² | 1.00 for model + noise |
| V1 two layers unmapped | buried block gets one free constant; one energy-scan voxel sets it, and the block inherits that voxel's error |
| V2 0.2 GPa normal load on a 6×6 patch, analysed as free | θ error 1.1×10⁻³ under the patch at the surface, 2×10⁻⁴ elsewhere; anchor-row residual map flags the patch (z ≈ −14); the global R² only 1.14 |
| V3 Zn grains analysed as cubic | rms error 4×10⁻⁵ (25 % of θ), **not flagged** by R² (0.01 noise-free; 0.99 with noise) |
| V3 Zn, exact hexagonal model | rms error 1.6×10⁻⁵ noise-free, 1.1×10⁻⁴ with noise |
| V3 Zn, exact model, **no free surface, no anchor** | absolute θ from interface pinning alone: rms error 2.9×10⁻⁵ noise-free; 1.4×10⁻⁴ with noise, mean offset 5×10⁻⁵ |

## What is NOT established

- The bounded-domain stability constant (half-space, box) is not proved. Only the periodic contraction is proved,
  and the box numbers are exact variances computed in floating point. The Nečas/de Rham existence direction is quoted.
- The continuum theorems (rows 2–4) are on paper only. In particular the uniaxial classification and the
  polycrystal pinning theorem are unreviewed.
- Noise is modelled as independent per voxel. Real DAXM depth reconstruction correlates errors along depth. The
  periodic bound (row 7) covers any stationary correlation; the box numbers do not.
- Elastic constants: Zn from Ledbetter (1977). The Cu-like cubic set in the synthetic test, and the Ti, Mg and Zr
  sets in the lead, are from memory and unverified. Only K and the anisotropy ratios matter: a common scale factor
  in C cancels.
- No real DAXM data were used. The synthetic test uses one FE code, one grid size and one polycrystal.
- Novelty is "as far as found" (NOTES §1). The closest prior work, Wensrich et al. 2026, is isotropic and neutron
  scale. Nobody has been asked.

## For a beamline scientist

**What it gives.** Full elastic strain and stress tensors from a white-beam DAXM volume of a cubic material, with no
energy scans except optional anchors. Where an energy scan exists, θ_lat − θ_rec is the local stress-free lattice
change (swelling, solute, d₀ variation). No d₀ is needed for the cubic case.

**The algorithm.**
1. From each voxel's white-beam fit take the deviatoric strain e_v (sample frame) and the orientation R_v.
2. s_v = C(R_v):e_v (cubic: this is traceless and is the deviatoric stress).
3. For every voxel face (v, w = v + e_k) whose four transverse neighbours are mapped:
   g_vw = −(s_kk(w) − s_kk(v)) − Σ_{j≠k} (h_k/4h_j)[s_kj(v+e_j) + s_kj(w+e_j) − s_kj(v−e_j) − s_kj(w−e_j)].
4. Top layer under a free surface: anchor p_v = −s₃₃(v) − (h₃/8)Σ_{j=1,2}[s_3j(v+e_j) − s_3j(v−e_j)]/h_j, and
   take s_k3 = 0 above the surface (ghost value −s_k3 of the top voxel).
5. Optional energy-scan voxels: p_a = K θ_a (one spot energy suffices: θ = 3(ε_nn − n·e n)).
6. Solve min Σ_faces (p_w − p_v − g_vw)²/h_k² + Σ_anchors w_a(p_a − b_a)² (sparse, symmetric positive definite once
   every component is anchored).
7. Report θ = p/K. Discard the outermost lateral ring and the last mapped layer: they are determined only through
   single faces.
8. Check: R² = residual²/(its noise-only value, from the same solve on simulated noise). Map the residual of each
   anchor row and the plaquette circulations.
Never use collocated central differences of p: they have checkerboard null modes.

**Data needed.** A dense 3-D block: a raster in x and y and depth in z, contiguous voxels with no unmapped layers.
Faces join only adjacent mapped voxels, so a gap splits the block and each part then needs its own anchor. At least about 9 voxels in each lateral direction; 3 adjacent slices work but drift slowly with depth
(table). The top layer must reach the free surface, or one energy-scan voxel is needed per disconnected block.
Also needed: the cubic elastic constants and the orientation in every voxel.

**Expected error bar.** σ_θ ≈ 0.7 × (2μ_eff/K) × σ_e per voxel at any depth, with 2μ_eff between C11 − C12 and 2C44
depending on orientation. For σ_e = 10⁻⁴ that is about 0.6–0.7×10⁻⁴ for Cu-like and W-like constants, flat with
depth for maps at least as wide as deep. Compare energy scans: about 10⁻⁴ in strain (Das et al. 2018); Robach et
al. 2011 give Δa/a ±0.4×10⁻⁴ (Ge), i.e. θ to ±1.2×10⁻⁴. Averaging over m voxels reduces the noise by about √m.
Systematic errors: a bias b in e gives an error of order |C:b|/K; errors in elastic-constant ratios propagate
linearly; a common scale error cancels.

**When not to use it.**
- Non-cubic phases analysed with the cubic formula: the bias is pointwise and the residual check does not see it.
- Anisotropic eigenstrains, which contaminate e.
- Loaded or coated "free" surfaces (check the anchor-residual map).
- Maps narrower than about 5 voxels.
- Features sharper than a voxel: errors are local, of order the stress jump.
- A uniform external pressure on the whole sample is invisible by construction.

**One-day validation test.**
- Sample: a cubic sample with a free top surface and known residual-stress gradients, e.g. an indented Ni or Cu
  crystal away from the indent, or a He-implanted W stripe, whose swelling layer is a built-in eigenstrain test.
- Measure a white-beam DAXM block, e.g. 20 × 20 voxels × 30 depths.
- Energy-scan 5–10 voxels at several depths, including two inside and two below any implanted layer.
- Recover θ with the scheme anchored on the surface only, and compare at the energy voxels.

If the method is right: agreement within the combined error, about 1.5×10⁻⁴ in θ, at every depth. R² ≈ 1. A
disagreement only inside the implanted layer, equal to the swelling.
If it is wrong (or the assumptions fail): a disagreement that drifts with depth (path dependence, or a narrow map);
R² ≫ 1 or structured anchor residuals (a loaded surface, non-equilibrium data, wrong constants); disagreement that
tracks grain orientation (a wrong K or anisotropy); a disagreement constant over a whole disconnected block (a
missing anchor).

## Coordinator's check (claude-fable-5-2)

- **The central identity, by hand.** For a cubic (or isotropic) crystal the stiffness applied to the identity is
  3K times the identity whatever the orientation, so sigma = C:e + K theta I, and div sigma = 0 gives
  grad(K theta) = -div(C:e). I derived this independently before the run was launched; the elastic strain is all that
  enters, so plasticity does not matter. The run's distributional treatment of grain boundaries and its non-cubic
  results (PROOF.md Sections 1 to 3) I have read but NOT re-derived.
- **Lean.** `Check.lean` compiles (a copy with a false statement appended is rejected); the ten headline theorems
  report standard axioms only. They cover the discrete uniqueness statements (unique exactly when every voxel is
  connected to an anchor, also for least squares), the cubic tensor identities, the pointwise inequality behind the
  periodic bound, and small instances. They do not cover the continuum theorem or the error figures.
- **The noise figure, independently** (`checks/EXP_daxm_equilibrium_recheck.py`, my code): the periodic-bulk
  variance of the recovered mean stress is 0.4728 (std 0.688) in units of the shear-noise variance, by quadrature of
  my own closed form, and 0.474 by a Monte Carlo that builds the face equations from the stencils as written in
  PROOF.md and never uses the run's symbol formula. A random field that satisfies the face equations exactly is
  recovered to rounding error.
- **Prior art.** I confirmed that arXiv:2608.00362 (Wensrich and co-authors, 1 August 2026) exists and is about
  equilibrium-based recovery of the stress-free lattice spacing in neutron strain measurement, including point-wise
  equilibrium. I read only its abstract. So the principle is published for neutron data and isotropic material; what
  this folder adds, as far as the run's search shows, is the application to deviatoric-only Laue data, the polycrystal
  and non-cubic statements, the discrete theory and the error budget. The search did not cover citation databases.
- **Not checked by me:** the half-space, narrow-map and anchor figures; the finite-element polycrystal tests; the
  zinc example and the 25 % bias when a hexagonal crystal is treated as cubic; `verify.py --numerics`.
- **What to tell a beamline scientist.** With a 3-D white-beam map several voxels wide that reaches a free surface,
  the dilatation of a cubic material follows from equilibrium with a per-voxel error of about 0.7 times the
  deviatoric strain error (times 2 mu / K), at any depth: comparable to an energy scan, at no extra beamtime. One
  energy-scan voxel suffices where no free surface is mapped. The test is cheap: compare with energy scans at a few
  voxels. It should not be used on maps fewer than about five voxels wide, or on non-cubic crystals with the cubic
  formula.
