# NOTES — daxm-dilatation-from-equilibrium (run R6, claude-opus-5-5)

Lead: `lit/leads/EXP-02-daxm-equilibrium-fixes-dilatation.md` (search pass 8a, unverified). Sources:
`lit/sources/EXP.jsonl`, `lit/areas/EXP.md`, `checks/EXP_equilibrium_dilatation.py`. No Lean slot: `Check.lean` is
standalone and was checked with `./capped.sh -m 8G lake env lean ../results/daxm-dilatation-from-equilibrium/Check.lean`.

## 1. Literature check (target T1), all

Method: web searches (standard and extended mode); the arXiv API, 2 batched queries; and plain-HTTP fetches into
`.scratch/daxm-equilibrium/`, read locally. Fetches: arxiv.org HTML ×2 (2608.00362v1, 1603.06370v2);
ar5iv.labs.arxiv.org ×2 (1512.06408, 1905.06854); pmc.ncbi.nlm.nih.gov ×1 (PMC4787029, refused by a bot check, not
retried); srd.nist.gov ×1 (Ledbetter 1977 reprint, for the Zn constants); ir.library.osaka-u.ac.jp ×1 (Ogi et al.
2004 Ti, no room-temperature table usable). The two PDFs were read for one table each and then deleted.
Nothing was posted, and no author was contacted.

### What is already known, by community

**Neutron residual stress: the closest prior art.** It treats the same mathematical problem, an unknown isotropic
scalar field in the lattice strain, fixed by equilibrium.
- Wensrich, Parkes, Luzin, Daly, Salvemini, *An essay on d₀ in neutron-based strain measurement techniques:
  equilibrium-based methods for non-destructive d₀ estimation*, arXiv:2608.00362 (v1 2026-08-01),
  https://arxiv.org/abs/2608.00362 (HTML full text read: §§5–6, Appendices A–B).
  - Setting. A spatially varying stress-free spacing d₀(x) cannot be told apart from a hydrostatic elastic strain.
    They build a hierarchy of fixes: force balance (constant d₀), traction-free boundary conditions (local d₀ at
    boundary points), and point-wise equilibrium.
  - Axisymmetric case: an explicit first-order ODE (their eq. 18), integrated inward from the traction-free radius.
  - Symmetry planes and 2-D: eigenstrain-regularised least squares.
  - Appendix A: uniqueness on a symmetry plane from three orthogonal d-spacing fields plus equilibrium.
  - Appendix B: 3-D uniqueness from four measured d-spacing directions everywhere in the sample.
  - Proof method: linearisation, Fourier transform, and Paley–Wiener analytic continuation. It needs compact
    support, i.e. the whole sample measured and traction-free.
  - Material: **isotropic only**. The conclusion says point-wise equilibrium works "as long as the assumption of
    isotropy is appropriate".
  - Not in the paper: crystals, grains, anisotropy, discretisation stability, error propagation formulas. The
    authors expect numerical instability near the characteristic surfaces of their symbol.
- Hendriks, Jidling, Schön, Wills, Wensrich, Kisi, *Neutron transmission strain tomography for non-constant
  stress-free lattice spacing*, arXiv:1905.06854 (2019), https://arxiv.org/abs/1905.06854 (ar5iv read). Joint
  reconstruction of strain and d₀ from Bragg-edge data. Equilibrium is enforced through a Gaussian process on an Airy
  stress function. 2-D plane stress, isotropic, simulated data.
- Withers, Preuss, Steuwer, Pang, *J. Appl. Cryst.* 40, 891 (2007), DOI 10.1107/S0021889807030269: review of
  methods for d₀, including stress and force balance and surface conditions. Known from search snippets only.
- NIST neutron stress pages (https://www.nist.gov/ncnr/principles-neutron-stress-measurements): d₀ "calculated from
  balance conditions". Snippet only.

**Electron and X-ray microdiffraction: pointwise free-surface conditions.**
- HR-EBSD: Wilkinson, Meaden, Dingley 2006 (*Mater. Sci. Technol.* 22, 1271; *Ultramicroscopy* 106, 307). The
  hydrostatic component is fixed pointwise by σ₃₃ = 0 at the surface. A later analysis by the same group (*J.
  Microsc.*, library record) finds the traction-free assumption robust except close to localised stress sources.
  Known from search snippets; standard practice.
- Laue microdiffraction:
  - Tardif et al. 2016, arXiv:1603.06370 (HTML read). Suspended Ge membranes: the full tensor from deviatoric data
    via σ_zz = 0 on free faces, validated by rainbow-filter energies. Pointwise.
  - Plancher et al. 2019, arXiv:1911.07636 (abstract read; method from snippet). Plane-stress hypothesis to get the
    hydrostatic part near a grain boundary. Pointwise.
  - Petit et al. 2015, *J. Synchrotron Rad.* (Laue-DIC; PMC4787029 blocked). Its supplement (snippet) says that
    deviatoric stress follows from deviatoric strain only for cubic or isotropic stiffness, and the paper uses the
    surface stress-free condition as a check. This is the cubic half of our Lemma 1.1, stated there in words.
  - Ge micropillars (HAL cea-01849439, snippet): stress-free side faces.
- DAXM energy route:
  - Das, Xu, Liu, Hofmann 2018, arXiv:1811.05412: energy and depth resolved, about 10⁻⁴ sensitivity.
  - Hofmann et al. 2014, arXiv:1407.6051.
  - Robach et al. 2011, *J. Appl. Cryst.* 44, 688: hydrostatic Δa/a to ±0.4×10⁻⁴ for Ge and ±1.3×10⁻⁴ for UO₂.
  - One snippet (arXiv:2007.15376, not read) describes 80 eV scanned in 2 eV steps with a DAXM wire scan at each
    energy.

**3D-XRD / HEDM / DCT: full stress available, equilibrium as a constraint.**
- Henningsson & Hendriks, *J. Appl. Cryst.* 54, 1057 (2021), arXiv:2102.11018 (abstract): Gaussian-process
  regression of intragranular strain enforcing linear and angular momentum balance, with a known anisotropic
  compliance.
- Zhou, Lebensohn, Reischig, Ludwig, Bhattacharya 2021, arXiv:2105.01612 (in store): projection of measured stress
  fields onto equilibrated fields.
- Cocke et al. 2026, arXiv:2609.13619 (abstract): physics-aware Rietveld refinement with compatibility and
  equilibrium.
- Dawson & Miller 2021, Cocke et al. 2025 (in store).
- All use full strain data, not deviatoric-only data with a missing scalar.

**Photoelasticity (the classical source of the identity and of path integration).**
- 2-D "shear-difference method": step-by-step integration of an equilibrium equation from a free boundary. It is
  classical (Frocht), with known cumulative error (Srinath and Keshavan's critical analysis; Kuske 1966; Haake,
  Patterson and Wang 1996). From search snippets; this is our §5(i).
- 3-D: integrated photoelasticity and photoelastic tomography (Aben, Ainola, Errapart). Szotten, Lionheart,
  Tomlinson (MIMS EPrint 143, in store): the hydrostatic part follows from the deviatoric part via equilibrium.

**Pressure from gradient data (the numerical analogue).**
- PIV pressure reconstruction by Poisson solve: Pan, Whitehead, Thomson, Truscott 2016, arXiv:1602.00037, and
  follow-ups arXiv:1612.07346 and 1807.03958. Error bounds depending on boundary conditions and domain size; known
  from snippets. Their noise enters the source term; ours is the divergence of noisy data, which is why our
  estimator is of order zero and does not grow with depth.
- MAC staggered-grid stability for Stokes: Nicolaides, *SIAM J. Numer. Anal.* 29, 1579 (1992). Citation only.

**Searched for and not found:** any use of 3-D equilibrium to reconstruct the dilatation (or full stress) from
deviatoric-only data in DAXM, white-beam Laue, HR-EBSD (2-D surface maps cannot do it), DFXM or HEDM; any
treatment of anisotropic, polycrystalline or non-cubic versions of the d₀/hydrostatic problem; the interface-pinning
phenomenon for non-cubic grains; a discrete uniqueness or stability theorem for the reconstruction.
Queries (all 2026-11-29):
- hydrostatic stress from deviatoric strain equilibrium Laue (extended);
- HR-EBSD traction-free σ₃₃; HR-EBSD absolute stress equilibrium;
- shear-difference photoelasticity; integrated photoelasticity hydrostatic;
- d₀ force balance neutron; arXiv 2608.00362;
- 3-D HR-EBSD serial sectioning equilibrium; DAXM deviatoric equilibrium hydrostatic (extended);
- 2005 hydrostatic from deviatoric (extended; nothing matching was found);
- DAXM crystal plasticity hydrostatic; Laue deviatoric equilibrium finite element;
- Henningsson–Hendriks Gaussian process; PIV pressure Poisson error;
- MAC inf-sup (Nicolaides); energy scans;
- hcp elastic-constant tables (three queries); Ledbetter Zn; Kube 2016.
Not covered: Google Scholar "cited by" for Wensrich 2026 and Szotten 2006; the DAXM reviews by Ice and Larson in
full; FIB-serial HR-EBSD papers in full; the lit/labs catalogue beyond the keyword grep done in pass 8a (equilibrium,
hydrostatic: no relevant hit), repeated here with the same result.

### Classification used in README and PROOF

| item | status |
|---|---|
| ∇p = −div s for isotropic solids; path integration from a free boundary | classical (photoelasticity) |
| pointwise σ₃₃ = 0 at a free surface to fix the hydrostatic part | classical (HR-EBSD 2006, Laue 2015–2019) |
| an unknown isotropic lattice field determined by equilibrium + traction-free boundary, isotropic material, whole sample | published 2026 (Wensrich et al., Fourier/Paley–Wiener; axisymmetric ODE) |
| cubic: C : I = 3K I, C keeps traceless tensors traceless, any orientation | classical tensor fact (stated in Petit et al. 2015 suppl.); Lean here |
| cubic polycrystal theorem: one constant per connected mapped component, distributional across grain boundaries, partial maps, one spot energy fixes it | new as far as found (short; the proof is two lines) |
| non-cubic: dimension ≤ 1, interface pinning iff n is not an eigenvector of A₂⁻¹A₁, polycrystal theorem, Zn example | new as far as found |
| discrete face scheme: uniqueness iff anchored components (Lean), collocated null modes, periodic contraction √(2/3) (Lean symbol bound) | graph and MAC facts classical in other fields; this statement and its Lean proof new here |
| DAXM error budget: random walk for path integration, bounded least squares, narrow-map law, anchors | numbers new here |
| application to 3-D DAXM | not found anywhere |

## 2. What the lead said, and what changed

- Lead item 1 (cubic continuum): correct. The proof is the distributional one in PROOF §1. The lead's
  consistency conditions are right but incomplete: add interface tangential tractions, surface/interior agreement
  and circulations (PROOF §2).
- Lead item 2 (stability via Nečas): correct in spirit, not proved here for bounded domains. Replaced by the
  periodic contraction (Lean symbol bound) plus exact numerical variances on boxes.
- Lead item 3 (discrete): (a) proved in Lean; (b) proved on the torus with the sharp constant √(2/3), numerical on
  boxes; (c) confirmed: 4 null modes in 3-D with top anchors (exact ranks).
- Lead item 4 (non-cubic): the interface criterion is correct. Sharpened: degenerate normals are exactly the
  eigenvectors of A₂⁻¹A₁, three directions for a generic grain pair. The lead's "θ determined without any anchor" holds for Zn in the synthetic test: rms 1.44×10⁻⁴ with no anchor
  against 1.12×10⁻⁴ with a surface anchor, mean offset 4.8×10⁻⁵, at σ_e = 10⁻⁴. For weakly anisotropic C:I (Ti-like)
  the pinning is about 27× weaker, below the uncertainty of the elastic constants, so it should not be relied on.
- Lead "known" numerics: Ni identities confirmed exactly for rational orientations (E1). The hexagonal constants in
  `checks/EXP_equilibrium_dilatation.py` were typed from memory. Zn is now from Ledbetter 1977: ratio 1.544 against
  the lead's 1.52. Ti, Mg and Zr are not re-checked against a source; no usable table was found in the pages
  fetched. Lead claims that depend on them (eigenvalue ratios 1.015, 1.019, 1.049; median sines) stay unverified.
- Lead novelty statement ("not found: any use of 3-D equilibrium to reconstruct the dilatation"): must be narrowed.
  Wensrich et al. 2026 do exactly this for isotropic engineering samples in neutron diffraction, with uniqueness
  proofs. What remains unpublished as far as found is the crystal/polycrystal version, the non-cubic pinning, the
  discrete theory and error budget, and the DAXM application.

## 3. What was tried (dead ends recorded)

- *Pruning support voxels in the non-cubic scheme.* Rows were dropped when they referenced θ at a voxel that is not
  a face endpoint. The pruning cascades layer by layer to an empty system. Replaced by identifying each support-only
  voxel with its nearest endpoint, i.e. zero-order extrapolation of θ at the map edge. After the fix, a single grain
  with no anchor has exactly one null mode, as Prop. 3.1 predicts.
- *Continuum heuristic for the per-voxel noise.* The estimate (4/3)(2μσ)² is wrong for the discrete scheme. The
  edge averaging suppresses high wavenumbers (at ξ = (π,π,π), W = diag(u²)/3 annihilates traceless data); the exact
  bulk value is 0.4728.
- *Synthetic test with sharp, voxel-aligned eigenstrains.* The recovery error is about 35 % of rms θ and does not
  fall below about 8×10⁻⁵ with FE refinement (r = 1, 2, 3: 1.39, 0.93, 0.82 ×10⁻⁴). It is the method's own
  voxel-scale error at sharp intragranular stress discontinuities: local, not accumulating. With smooth eigenstrains
  the error is 7–9×10⁻⁶ (6–8 %), and it includes all grain boundaries of a 12-grain Cu-like polycrystal. Real DAXM
  fields with cell walls closer than a voxel will show the first behaviour locally.
- *Symbolic check of div σ for the Maxwell-function test field.* sympy simplification of floating-point exponents
  did not return 0 for one component. Divergence-freeness is an identity of inc Φ. It is confirmed numerically by the
  O(h²) convergence and should be checked with rational exponents if this field is reused.

## 4. Numbers behind the README (all from `verify.py`, seeds fixed)

See the README tables and PROOF §§5–6. `verify.py` (exact, 1 s) and `verify.py --numerics` (109 s on this machine,
0 failures, 2026-11-29) reproduce every number except the r = 3 refinement value, which comes from a development
run with the same configuration (64 s for that one solve).

## 5. Machine use

All runs went through `lean/capped.sh`, one at a time; scratch in `.scratch/daxm-equilibrium/`. One run of the
analytic convergence test at N = 80 exceeded its 6 GB cap and was killed; it is not used. The verify script caps
it at N = 40.
