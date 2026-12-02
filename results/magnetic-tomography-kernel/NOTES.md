# Notes: sources, searches, what was tried

Proving run R5 (claude-opus-5-5), 2026-11-29. Leads: TRF-01 (XMCD kernel and unit length), TRF-04 (dichroic tilt and
polarisation ranks). All web access on 2026-11-29: WebSearch, the arXiv API (export.arxiv.org, ≥ 3 s apart) and
single plain-HTTP fetches converted to text in `.scratch/magtomo/web/` (no PDFs kept). Hosts: arxiv.org 5 fetches,
export.arxiv.org 6, eprints.gla.ac.uk 1.

## T1. What the sources say

### Practitioner papers (X-ray magnetic vector tomography)

- **Donnelly et al., New J. Phys. 20, 083009 (2018)**, full text from https://eprints.gla.ac.uk/167337/1/167337.pdf.
  - *Measured quantity.* §2, Eqs. 1–6. The XMCD part of the scattering factor is proportional to `m·ẑ` (beam
    direction). The two circular polarisations give opposite signs. The projection is a sum of a non-magnetic term and
    `c ∫ (R^† m)·ẑ dz`, with `c` built from the dichroic scattering factor and the magnetic-atom density. So XMCD is the
    component along the beam, and the non-magnetic part is separate and cancels in the helicity difference.
  - *Requirements.* §3 discusses Norton, Prince and Braun–Hauck. It says that to reconstruct the full field
    "including the irrotational component, a different set or type of projections is required, or additional a
    priori information is needed", and proposes the second tilt.
  - *Divergence.* §5.1 reports that dual-axis reconstructions of a simulated pillar recover the 2-D (in-plane)
    divergence with 10–20 % error. It states that the 3-D irrotational component `∇·m` "has only been demonstrated
    using additional types of probes ... or by using additional constraints such as on the absolute value of the
    magnetization [16]". Ref. [16] is Donnelly's ETH thesis, ch. 5 §5.2.2: single-axis, 2-D, magnitude constraint.
  - *Read.* The paper does not state the kernel. By Theorem 1 here, no 2-D or 3-D divergence of the gradient part is
    determined by any number of tilts. The reported 2-D divergence agreement must come from the reconstruction (a
    least-squares gradient descent started at zero tends to the minimum-norm solution, whose gradient part vanishes)
    together with the simulated texture being nearly charge-free. It is not information in the data. This is an
    interpretation and was not tested on their code.
  - No constraint on `|m|` was applied (§4).
- **Setescak et al., arXiv 2611.00528 (31 Oct 2026)**, HTML full text.
  - *Kernel.* Results, paragraph after Eq. 1: "Even a complete dual-axis acquisition does not uniquely determine the
    magnetization: line integrals of m·k̂ determine at most the divergence-free part of the magnetization [25, 26],
    since any internal gradient field that vanishes at the sample boundary integrates to zero along every beam path
    [9]", with "volume and surface charges ... cannot be fully recovered without additional constraints". Refs:
    [25] Braun–Hauck, [26] Prince, [9] Donnelly 2018. **So the kernel statement is already stated by practitioners.**
  - *Unit length.* Methods: Riemannian Adam keeps `|m| = 1` exactly. The paper adds the micromagnetic energy as a
    prior and does not claim that `|m| = 1` alone restores uniqueness.
- **Neethirajan et al., arXiv 2610.31952 (22 Oct 2026)**, HTML full text.
  - Dual-axis soft X-ray ptychographic vector tomography (Appendix B: tilt 1 from −37° to 53°, tilt 2 from −41° to
    44°, gradient-descent algorithm of their ref. [34], 10 iterations).
  - Reports a chain of Bloch and anti-Bloch points (Figs. 3–4).
  - Text search for unique, ambigu*, null, kernel, irrotational, divergen*, gradient, constraint, regulari*: no
    discussion of non-uniqueness.
- **Banerjee et al., arXiv 2401.11523 (J. Synchrotron Rad. 2024)**, abstract via the arXiv API. Two tilts, STXM
  XMCD. Claims to "reconstruct the full 3D magnetic vector field without any prior assumptions or knowledge". Full
  text not read. By Theorem 1, no algorithm recovers the gradient part from these data.
- **Pham et al. (RESIRE-V), arXiv 2310.12513**, PDF text.
  - §"Analysis: conditions for vector tomography reconstruction" gives the correct per-frequency rank-two argument.
  - It then suggests that "a support ... [is] the necessary and complimentary constraint for the completeness of a
    magnetization reconstruction", and adds a Neumann regulariser `∂M/∂n = 0`.
  - Both fail. Gradients of potentials vanishing on `∂D` are supported in `D`. The centred hedgehog and anti-hedgehog
    satisfy the support constraint and `∂M/∂n = 0` exactly, are unit fields, and have identical data.
- **Rana et al., arXiv 2104.12933 (2021)**, abstract: hedgehog and anti-hedgehog counts (Q = ±1) from soft X-ray
  vector ptychography.
- **Hermosa et al., arXiv 2206.02499 (2022)**, abstract: Bloch-point dipoles and a triplet from X-ray magnetic vector
  tomography.
- **Apseros et al. (XL-DOT), arXiv 2504.12978, New J. Phys. 27, 103902 (2025)**, PDF text.
  - Eq. 1: `f = f0 + f_lin (E·o)^2`. Eq. 2: projection `∫ f0 + f_lin (R o · E)^2 dz`, with `E = (cos α, sin α, 0)`.
  - Fig. 1c: tilt about z (beam) by φ, then rotation about y.
  - Table: triple axis −30°, 0°, 30° with LH/LV; dual 0°, 30°; single axis with four polarisations.
  - Fig. 5: CW and CCW helical vortices have identical single-axis projections. Conclusion: "at least three tilt axes
    would be required".
  - All design statements are simulation-based. No per-frequency theory.
  - The forward model used in PROOF §4 matches.

### Dual-axis and laminography

Not read in full (Donnelly et al. 2020 Nature Nanotech. time-resolved laminography; Witte et al. 2020 laminography).
Their geometric content is the set of beam directions. PROOF Theorem 1(b) covers full-rotation dual-axis and
laminography: in the exact model they determine exactly what all directions determine, with the missing cone filled
only by analytic continuation, which is unstable. With limited tilt ranges (as in Neethirajan et al.) the same holds
in the exact model by analyticity, but not stably.

### Mathematics literature

- Sharafutdinov, *Integral Geometry of Tensor Fields* (VSP 1994). The theorem numbers were taken from Jathar, Kar,
  Krishnan and Sharafutdinov, arXiv 2401.00791v3 (PDF text, §1): Thm 2.6.2 (solenoidal/potential decomposition),
  Thm 2.12.2 (the solenoidal part is determined by the ray transform, inversion formula), formula 2.1.15 (Fourier
  slice). The book itself was not read.
- Norton, IEEE Trans. Image Process. 1(3):406–412 (1992), doi 10.1109/83.148612, "Unique tomographic reconstruction
  of vector fields using boundary data". Catalogue record and secondary summaries only: only the solenoidal part
  from line integrals; the irrotational part from boundary values. Not read.
- Schuster, Theis, Louis, cone-beam vector field tomography (https://www.ncbi.nlm.nih.gov/pmc/articles/PMC2635067/):
  search snippet only, "the transform of any compactly supported gradient field vanishes".
- Braun–Hauck 1991, Prince 1994: known through Donnelly 2018 and Setescak 2026.

### Searches for the new parts (none found a prior statement)

WebSearch queries, 2026-11-29:

- longitudinal ray transform vector field kernel potential part solenoidal Sharafutdinov theorem compact support
- Donnelly 2018 dual-axis divergence
- magnetic vector tomography XMCD uniqueness "magnitude constraint" OR "unit length" non-uniqueness irrotational part
- Norton unique tomographic reconstruction boundary data
- vector tomography unit length constraint eikonal ambiguity magnetization Bloch point polarity
- reconstruction of a unit vector field from its longitudinal ray transform known magnitude uniqueness (extended)
- Sharafutdinov theorem 2.12.2
- Schuster 20 years vector field tomography review
- radially magnetized sphere produces no field / invisible electron holography
- magnetic vector tomography hedgehog anti-hedgehog identical projections ambiguity

No source states the hedgehog/anti-hedgehog XMCD witness, any unit-length rigidity theorem, the reflection structure,
or the Bloch-point results. The search model's summary for the radially magnetised sphere asserted that it produces
an external field. That is wrong: `M = ∇(min(|x| − R, 0))` is curl-free on `R^3`, so `B ≡ 0` (PROOF Cor. 1.1).

### Not checked

Donnelly's ETH thesis (magnitude constraint, 2-D); the full texts of Banerjee 2024 and of the laminography papers;
the neutron (Hilger et al. 2018 tensorial neutron tomography) and electron holographic vector tomography literature
beyond one search (Cor. 1.1 explains why B-sensitive probes share the blind spot); Google Scholar forward citations;
MathSciNet. Priority of the new statements is therefore not established.

## T2–T3. What was tried

- **Witness regularity.** The hedgehog needs only a Lipschitz potential equal to one constant on the outer boundary.
  Lean proves the data vanish on every line, with integrability. The off-centre hedgehog pair is distinguishable
  (PROOF Rem. 2.2). This is a caveat the lead missed.
- **Discrete witness.** A first attempt used voxel-constant fields with exact (Siddon) line integrals. It fails:
  voxel-constant gradient fields that vanish outside a box are zero, since tangential continuity forces separable
  potentials. Two models replace it.
  - P0/P1 on the Kuhn-split voxel grid: exact gradient theorem on every line. The cube hedgehog and the Landau–Bloch
    pair are exact.
  - A pure lattice model with central differences: exact for the nine directions `e_i, e_i ± e_j` only. The symbol
    condition was checked by hand; the body diagonal fails, and the Q1 cell gradient fails it as well.
  - The smallest lattice pair found by hand: `G̃δ_0` plus an orthogonal part, lengths 5.
- **Rigidity.**
  - The lead's sketch (monotone potential along flow lines) is right in spirit. Its hypothesis is wrong: shell
    counterexample (Lean for the data). It also misses the requirement that ends lie on the outer boundary and the
    singular-point bookkeeping.
  - Added: the end-graph version, recurrence in place of periodicity, and `|m'| ≤ 1` in place of `= 1`.
  - Corollaries: charge-free textures (Liouville plus Poincaré) and saddle Bloch points (explicit first integral).
- **Converse.**
  - The reflection structure (PROOF Prop. 3.1) turns the question into topology of level sets. Spherical level sets
    force zeros or singularities (hairy ball). Toroidal level sets do not, which gives the smooth torus pair.
  - Bloch-point pair versus defect-free texture:
    - (i) the blow-up argument (Prop. 3.7) forces pure radial profiles;
    - (ii) curl-free and centred-hedgehog backgrounds are rigid among interior modifications (Prop. 3.9, via the
      characteristic lemma for `C^1` eikonal solutions);
    - (iii) the axisymmetric obstruction (Prop. 3.11d).
  - A general non-axisymmetric construction was not found. Necessary structure is recorded in Prop. 3.11.
- **Characteristics exploration** (`verify.py --numerics`, part 6). For `R_γ x̂` with `0 < γ < 90°`, boundary-launched
  characteristics with the flipped branch all return to the sphere, which suggests no such partner. Evidence only.
  The method assumes `C^2` regularity near the sphere and does not exclude partners with shocks.
- **Ideas not pursued.**
  - A numerical search for a Hamilton–Jacobi partner (minimise `∫(|m + ∇φ|^2 − 1)^2` over `φ ∈ H^1_0` with `‖∇φ‖`
    fixed). Its value would be discretisation-sensitive and could not settle the question.
  - Partners of the `γ = 90°` twisted Bloch point, which has mixed (exit / trapped) orbits.

## T4. What was computed

`verify.py` part 3 (exact, Fractions) and `--sympy` part 7 (symbolic):

- ranks for 1–6 tilts and four channel sets (the lead's table is correct);
- the full symbolic 6×6 determinant for H, V with three tilts;
- `det[h1 h2 h3]`;
- the five-mode Fourier structure of the H − V channel in the tilt angle, with its coefficient-map determinant
  `3 ξ3^4 (ξ1^2+ξ2^2)^3/128`;
- the 5-tilt determinant ratio;
- exceptional-frequency ranks;
- the two-tilt kernel tensor.

Lean (`MagTomo.Dichroic`):

- the two-tilt kernel for arbitrary axes, frequency, ray and polarisation;
- the geometry lemmas (contributing rays are parallel to `a × ξ`; H and V are perpendicular to the ray and to each
  other);
- the general three-tilt H/V injectivity theorem with the closed-form determinant.

Not done:

- the nonlinear rank-one question (G2). Is `K(ξ)` transverse to the tangent space of the rank-one variety? Not
  attempted.
- stability constants (G3). Only the vanishing order `ξ3^4` near the sample plane is recorded.

## Compute log

All runs under `lean/capped.sh`, one at a time except one overlap: the `--numerics` run (cap 4G) and a small sympy
computation (cap 4G) ran together for about a minute. The Lean check (`Check.lean`, 680 lines) takes about 5 s wall
clock and 4.8 GB RSS (mostly the Mathlib import). `verify.py` exact part takes 30–33 s; `--numerics` about 30 s more;
`--sympy` a few minutes (not timed).
