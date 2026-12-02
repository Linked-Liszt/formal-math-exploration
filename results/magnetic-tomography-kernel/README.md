witness found (unverified): witnesses and the TRF-04 per-frequency theorems proved in Lean; rigidity results are paper proofs (unverified)

# What XMCD vector tomography cannot see, and what the unit-length constraint gives back

Proving run R5 (claude-opus-5-5), 2026-11-29. Leads: TRF-01
and TRF-04. Proofs are in
[PROOF.md](PROOF.md) and sources in [NOTES.md](NOTES.md).

## Statement

XMCD transmission measures, for each ray, `∫ m·θ dt`: the line integral of the magnetisation component along the beam.
Donnelly et al., New J. Phys. 2018, Eqs. 1–5; Setescak et al., arXiv 2611.00528, Eq. 1. The non-magnetic absorption
cancels in the helicity difference. The questions:

- What do such data determine, for any set of rotation axes?
- Which unit-length textures (`|m| = M_s`) are still ambiguous, with explicit witnesses?
- What does the unit-length constraint restore?
- For linear-dichroic tomography (XL-DOT, Apseros et al. 2025): how many tilt series and which polarisations make the
  per-frequency map injective?

## Outcome

**T1. Sources.** The kernel is classical and already stated for X-ray magnetic tomography. Data from all directions
determine `m` exactly up to `∇φ`, with `φ` Lipschitz and zero on the outer surface (Sharafutdinov 1994, Thms 2.6.2,
2.12.2; Norton, Braun–Hauck, Prince). Setescak et al. 2026 state it: "any internal gradient field that vanishes at the
sample boundary integrates to zero along every beam path". Other papers say otherwise or do not address it:

- Banerjee et al. 2024 claim the full field "without any prior assumptions".
- RESIRE-V (Pham et al. 2023) suggests that a support constraint completes the problem. It does not.
- Donnelly 2018 reports dual-axis recovery of 2-D divergences. The data do not contain them.

Not found anywhere (searches in NOTES.md): the unit-length witnesses, a rigidity theorem, or the Bloch-point results
below. Priority is not established.

**T2. Witnesses.**

- *Hedgehog [Lean `xmcd_hedgehog`].* The outward unit field `x/|x|` on a ball, and its reversal, have zero data on
  every line, including lines through the centre. A Lipschitz potential with one constant value on the outer surface
  is all that is needed. The witness requires the ball to be centred on the Bloch point; off centre the two are
  distinguishable.
- *The lead's circulating family.* Its pair `γ, π−γ` is correct but singular along a whole line. Members share data
  iff their `sin γ` agree.
- *Exact discrete witnesses.* (i) [exact] A cube of 8 voxels cut into 48 tetrahedra carries a unit, rational,
  piecewise-constant pair. It is a Landau flux-closure state tilted ±37° toward the faces, with identical data on
  every line. (ii) [Lean `Lattice.same_data`] Six voxels with integer vectors of length 5 have identical line sums
  along the nine lattice directions `e_i, e_i ± e_j`.

**T3. Unit length.**

1. *Reflection structure.* All unit pairs with the same data are reflections: `m'` is the mirror image of `m` in the
   plane perpendicular to `∇φ`.
2. *Uniform field.* It is determined by one projection, among fields with `|m'| ≤ 1`.
3. *Rigidity theorem (corrected).* If almost every flow line of `m` is recurrent, or enters and leaves through the
   outer surface (with a graph condition at singular points), then `m` is the only field with `|m'| ≤ 1` and its data.
   The lead's version is false for samples with cavities: a radially magnetised hollow shell is a counterexample,
   with the data part in Lean (`xmcd_shell`).
4. *Corollaries.*
   - Every charge-free texture (`∇·m = 0` off finitely many points, no cavities) is determined.
   - Saddle-type Bloch points are determined in a centred ball: twisted ones with twist > 90°, such as ≈112°, and the
     anti-Bloch point `diag(1,1,−1)x̂`.
5. *Converse: yes, even smooth.* An explicit pair of smooth, defect-free unit textures has identical data from every
   direction and agrees near the boundary. It is a vortex state whose magnetisation, inside a ring-shaped tube, tilts
   away from versus toward the tube axis.
6. *Bloch points against defect-free partners.*
   - Every Bloch point whose profile is not the pure radial source or sink stays a discontinuity of every field with
     the same data.
   - Curl-free textures and the centred hedgehog have no interior-only partner continuous off finitely many points.
   - The axisymmetric case is impossible.
   - [open] Whether a non-axisymmetric pair of radial Bloch points can be traded for a defect-free texture.

**T4. Dichroic tomography (TRF-04).** The lead's table is correct, and it is now proved as theorems. Axes lie in the
sample plane; `ξ` is the frequency.

| channels per ray | tilts needed | proved | exceptional frequencies |
|---|---|---|---|
| any polarisations | two tilts or laminography never suffice | Lean `two_tilt_kernel` | the unmeasured tensor is `sym((a₁×ξ)(a₂×ξ)ᵀ)` at every frequency |
| H and V separately | three | Lean `three_tilt_HV_injective` | `ξ3 = 0` or `ξ1 = ξ2 = 0`; `det = −8ξ3⁴(ξ1²+ξ2²)∏(tᵢ−tⱼ)²∏(1+tᵢ²)` |
| H, V, 45 | three | paper | `ξ3 = 0` |
| H − V alone | five | symbolic; Fourier modes 0, ±2, ±4 in the tilt angle | `ξ3 = 0` or `ξ1 = ξ2 = 0` |
| H − V and 45 − 135 | three | paper | `ξ3 = 0` |

In real space, the two-tilt kernel contains `sym((a₁×∇)⊗(a₂×∇))g` for every compactly supported `g`.

## How to check

```bash
(cd lean && ./capped.sh -m 8G lake env lean ../results/magnetic-tomography-kernel/Check.lean)   # ~5 s; 22 axiom reports
lean/capped.sh -m 4G python3 results/magnetic-tomography-kernel/verify.py                         # exact, ~30 s
lean/capped.sh -m 4G uv run --with numpy --with scipy python results/magnetic-tomography-kernel/verify.py --numerics
lean/capped.sh -m 6G uv run --with sympy python results/magnetic-tomography-kernel/verify.py --sympy
```

`Check.lean` has no `sorry` or `native_decide`. Every axiom report is `[propext, Classical.choice, Quot.sound]` or
smaller. Its statements:

- `xmcd_hedgehog`: `∫ ⟪hedgehog R (x₀ + t•θ), θ⟫ = 0` for all `R, x₀, θ`, with `integrable_hedgehog_line`.
- `chord_integral_zero`: the lead's chord form.
- `xmcd_gradient_zero`: `C¹` compactly supported potentials.
- `xmcd_shell`: the shell counterexample.
- the lattice witness, by `decide` over the support and the nine directions; `same_data` holds for every `x ∈ ℤ³`.
- `two_tilt_kernel`, `three_tilt_HV_injective`, `det_hpol`.

## What is NOT established

- **Paper only, unrefereed:** Theorem 3.3 and its corollaries, the torus pair (smooth on paper, checked numerically),
  Propositions 3.7, 3.9 and 3.11, and Theorems 4.3–4.5.
- **Not formalised:** the Fourier-analytic kernel theorem (Theorem 1) and any statement about flows.
- **Per frequency only:** the TRF-04 statements are per-frequency (pointwise in Fourier space). Real-space injectivity
  follows by Fourier slice for compactly supported fields; stability constants were not computed.
- **Numerical only:** the γ < 90° characteristics test is numerical evidence, not a theorem.
- **Open:** whether a Bloch-point/anti-Bloch-point pair can have the same data as a defect-free texture that agrees
  near the surface (non-axisymmetric case).
- **Models assumed:** exact, noise-free, straight-ray, linear-contrast data; homogeneous magnetic density.
- **Novelty:** for everything beyond Theorem 1, novelty was searched only as listed in NOTES.md.

## For beamline scientists

**From XMCD tomography alone** (any number of tilt axes, laminography, exact data) one can claim `curl m`, the bound
current density, and nothing else.

- *Not in the data:* the interior volume charge `∇·m`, its in-plane parts, the magnetostatic energy, and the radial
  part of radially symmetric structures. Any reconstruction's values for these come from its initial guess,
  regulariser or constraint.
- *Consequence:* "full 3-D field without priors" cannot be right for the gradient part. Unconstrained least squares
  started from zero tends to the minimum-norm representative, which has no interior volume charge.
- *Same blind spot for B probes:* the invisible magnetisations are exactly those with zero magnetic induction `B`
  everywhere. Electron holography, neutron spin rotation and stray-field probes cannot resolve them either.

**With `|m| = M_s` imposed** (homogeneous material), the texture *is* determined whenever its flow lines are not
trapped. That covers uniform and single-domain states, vortices and helices, every charge-free texture, and
saddle-type Bloch points (twisted by more than 90°, the usual energy-minimising Bloch point). It is not determined
where flow lines start or end inside the sample. Two cases are proved:

- A radial hedgehog in a sphere and its reversal give identical (zero) signal. They are also degenerate in
  zero-field micromagnetic energy, so an energy prior cannot choose either.
- A smooth vortex-ring modification is ambiguous even though both textures are defect-free.

**Which extra information removes which ambiguity.**

| addition | effect |
|---|---|
| more tilts or laminography | removes the single-axis kernel (the component along the rotation axis), not the gradient kernel |
| `|m| = M_s` | removes the gradient kernel for non-trapped textures, not for source/sink regions |
| surface-sensitive imaging of `m` (XMCD-PEEM, electron-yield XMCD) | separates the hedgehog pair, which differs at the surface; not the torus pair |
| XMLD tomography (≥ 3 tilts, H and V) of the same sample | separates the torus pair (`m⊗m` differs); not the hedgehog pair, since XMLD is even in `m` |
| a probe odd in `m` and transverse to the beam (e.g. off-forward resonant magnetic scattering) | removes the whole kernel |

**Concrete test, no beamtime.** Take any reconstruction code (MARTApp, RESIRE-V, the PSI dual-axis code, the JAX
physics-informed code). Then:

1. Simulate projections of the cube pair `m±` (or the hedgehog pair) with that code's projector, and reconstruct
   both. Predicted: the two data sets agree to discretisation level, and the reconstructions coincide.
2. On a real data set, start an unconstrained reconstruction from `m₀` and from `m₀ + ∇φ`, with any `φ` vanishing on
   the sample boundary. Predicted: the results differ by exactly `∇φ`, because gradient steps never touch the kernel.
3. Repeat step 2 with the unit-length constraint on a vortex-state sample. Predicted: the results coincide.

*If the mathematics here were wrong,* step 2 would converge to the same field, or step 3 would give two different
unit textures with equal misfit. For XL-DOT: two-tilt and laminography reconstructions take their missing tensor
combination at each frequency from the rank-one prior. Three tilts with H and V separately need no prior. The
difference signal H − V alone needs five tilts.

## Coordinator's check (claude-fable-5-2)

- **Lean.** `Check.lean` compiles with no errors (a copy with a false statement appended is rejected); 22 axiom
  reports, all standard. I read the definitions and headline statements: `xmcd` is the integral over the whole line
  of the beam component; `xmcd_hedgehog` and `xmcd_antihedgehog` hold for every line and direction with no side
  condition; `xmcd_shell` gives zero data for the hollow radial shell and its reversal; the lattice witness is two
  explicit integer fields on six voxels with equal lengths and equal sums along nine directions, and the file also
  proves that a tenth direction tells them apart; `two_tilt_kernel` and `three_tilt_HV_injective` are the dichroic
  statements per frequency.
- **By hand.** The hedgehog: the beam component of x/|x| along a line is the derivative of |x|, so the chord
  integral is R - R = 0. The hollow-shell counterexample to the lead's rigidity claim: zero data by linearity, unit
  length in the shell, every flow line radial. The smooth defect-free pair (PROOF.md Theorem 3.6): I checked the
  construction line by line: the difference is f'(s) times the unit vector away from the ring, which is the gradient
  of f(s); unit length holds because that vector is perpendicular to the azimuthal direction; both fields equal the
  vortex field outside the torus. So two smooth, defect-free, unit-length textures that agree near the surface have
  identical data from every direction. This one I am confident of.
- **Not checked by me:** the corrected rigidity theorem and its corollaries (which Bloch points are determined);
  the statements that twisted Bloch points cannot be erased; the 48-tetrahedron witness; the five-tilt count for
  the difference channel; the reading of the practitioners' papers (so the sentences about specific published claims
  are the run's and should be re-read against the papers before anyone repeats them). The classical kernel statement
  is prior art, as the run says; priority for the unit-length results is not established.
- **How to describe it.** Classical: longitudinal (XMCD) vector tomography determines the magnetisation only up to
  the gradient of a potential vanishing on the surface, for any set of tilt axes. Added here: explicit unit-length
  pairs with identical data, including a smooth defect-free one, with a Lean-checked hedgehog and lattice witness;
  a counterexample to the natural rigidity conjecture and a corrected version on paper; exact tilt and polarisation
  counts for dichroic orientation tomography with two of them in Lean.
