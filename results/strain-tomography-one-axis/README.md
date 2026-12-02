proved in Lean (per-frequency algebra, seven theorems in Check.lean); Fourier-slice reduction and real-space witness: paper proof (unverified)

# Strain tomography about one rotation axis: exact per-frequency kernels (run W4-E)

Lead: XTM-12. Sources and their status: NOTES.md.

## Setting

A sample is rotated about one axis `a` (here `e₃`); beams `u` are perpendicular to `a`. Along each ray the
instrument averages a normal strain `κᵀεκ`, with `κ` fixed by the diffraction geometry. Three forward models
(PROOF.md §1):

* **LRT** (Bragg-edge transmission): `κ = u`, data `∫ uᵀ ε u dt`.
* **TRT** (pencil beam, full Debye–Scherrer ring, high-energy limit `θ_B → 0`): `κ ⊥ u` for every azimuth, data
  `∫ P_u ε P_u dt` (three components on `u⊥`).
* **MIX** (the same ring, finite Bragg angle `θ_B`): `κ(η) = cos θ_B n(η) − sin θ_B u`. Per ray: five
  combinations. The odd azimuthal harmonics (`η` against `η+π`) carry `sin 2θ_B · nᵀεu`. **MIXEVEN** is MIX
  with opposite ring sectors averaged, as happens when rings are fitted with centred ellipses.

Equilibrium (EQ): `ε = αS + β tr(S) I` (isotropic, `α=(1+ν)/E`, `β=−ν/E`). `S` is a self-equilibrated stress,
traction-free on the boundary. Extended by zero it is divergence-free on ℝ³, so `Ŝ(k)k = 0` at every frequency.

## Outcome: kernel dimension at a frequency k not parallel to a (one axis)

By the Fourier slice theorem, at `k ∦ a` only one beam of the rotation is eligible: `w = a × k`. Put `v = k × w`.

| model | no constraint | with EQ (β≠0) | EQ, β=0 (ν=0) |
|---|---|---|---|
| LRT | 5 | 2 | – |
| TRT | 3: `wwᵀ, sym(wkᵀ), sym(wvᵀ)` | **1: `S ∝ wvᵀ+vwᵀ`** | 2 |
| MIX (θ_B≠0) | 1 | **0** (unless `sin²θ_B = ν/(1+ν)`) | – |
| MIXEVEN | 3 | 1 (the same shear) | – |

At `k ∥ a`, `k ≠ 0`: TRT is injective with or without EQ; LRT has kernel 3, which EQ reduces to 0.
Two axes `a, b`, TRT+EQ: the kernel at `k` is zero iff `(w·v_b)(v·v_b) ≠ 0`, where `v_b = k × (b × k)`. For
orthogonal axes `e₃, e₁` this factor is `k₁k₂k₃|k|⁴`. So recovery fails exactly on the three coordinate planes of
the two axes, and conditioning degrades near them: the smallest per-frequency singular value is at most
`α|sin 2θ|/√2`, with `sin²2θ = 4k₁²k₂²k₃²|k|²/((k₁²+k₂²)(k₂²+k₃²))²` (PROOF.md §4). LRT+EQ needs three axes per frequency: two leave one dimension
generically (`verify.py`). With `ν = 0` (no trace channel) two generic axes also leave one dimension, as the lead predicted. The one-axis TRT+EQ kernel in real space is a localized **torsion about the rotation
axis**. Example: `S = (w(∂)v(∂)ᵀ + v(∂)w(∂)ᵀ)φ` for any bump `φ`, which has shear stresses
`(τ_xz, τ_yz) = (−∂_y, ∂_x)Δ_⊥φ` (Prandtl form) and in-plane stresses that balance their z-variation (PROOF.md §3).
A related, non-compact example: a `z`-independent axisymmetric shear `τ_θz(r)` gives zero TRT and LRT data on
every ray perpendicular to the axis, because the chord integrand is odd (PROOF.md §3). It is not traction-free at
the end faces of a finite shaft.

**Bearing on the literature.** The abstract of arXiv 2608.12364v1 claims that single-axis TRT data plus
equilibrium determine the strain uniquely for isotropic samples with known constants and `ν ≠ 0`. The compactly
supported torsion witness is an explicit counterexample to that claim as stated: a one-dimensional kernel at every
`k ∦ a`, not only on exceptional planes. v2 withdraws the claim, citing an error in its Eq. 14. We did not read
the body of either version (NOTES.md).

## How to check

* `python3 -I verify.py`: exact rational ranks for every table entry, the degenerate loci for orthogonal and
  non-orthogonal axis pairs, the exceptional Bragg angle, two reflections, and the closed form of
  `sin²2θ`. 0 failures, < 0.1 s.
* From `lean/`: `./capped.sh -m 8G lake env lean ../results/strain-tomography-one-axis/Check.lean`. This proves
  `shear_symbol_invisible` (any k: the symbol is symmetric, trace-free and in equilibrium, has zero TRT data, and is
  nonzero off the axis), **`one_axis_kernel_general`** (any `k` with `k₁²+k₂² ≠ 0`, written `k 0, k 1` in Lean, `α,β ≠ 0`: symmetric `S` with
  `Sk = 0` and the two diagonal TRT data `kᵀεk = vᵀεv = 0` is `c(wvᵀ+vwᵀ)`; proved from the polynomial
  certificate `kernel_poly`), `one_axis_kernel` (the same in the adapted frame `k=(p,0,q)`), `adapted_frame`,
  `second_axis_datum` (the only datum a second axis adds on the
  kernel is `2αc(w·v_b)(v·v_b)`), `orthogonal_axes_factor` (that factor equals `k₁k₂k₃|k|⁴`) and
  `mixed_component_sees_shear` (`vᵀεw = αc|v|²|w|²`). Axioms: propext, Classical.choice, Quot.sound only.
  Runtime about 7 s.

## What is NOT established

* The Fourier-slice reduction, and the passage from per-frequency statements to fields (compact support,
  continuity or analyticity of `Ŝ`), are paper arguments (PROOF.md §1, §4), not Lean.
* The Lean statements are about symbols at one frequency (finite-dimensional linear algebra). The real-space
  witness (`∂_u`-derivative argument, PROOF.md §3) and the two-axis continuum uniqueness are paper arguments.
* Stability: only the upper bound `σ_min ≤ α|sin 2θ|/√2` (instability near the degenerate loci). There is no
  lower bound or conditioning certificate for a sampled scan, and no ring-sector, offset, absorption, anisotropy
  or grain-statistics model. The finite-Bragg-angle claim assumes exact `κ`
  and a known ring centre.
* Real samples are elastically anisotropic. All EQ statements here assume isotropic compliance.
* Priority: as far as the brief search went (NOTES.md), the classical pieces are the LRT potential kernel, TRT
  injectivity with three axes and the 2-D LRT+EQ uniqueness. The explicit one-axis TRT+EQ shear kernel, its torsion
  reading, the `k₁k₂k₃` degeneracy factor and the finite-Bragg-angle remark were not found stated. That is a search
  result, not a novelty proof.

## For the beamline

A one-axis, full-ring, high-energy strain scan with equilibrium imposed can claim every stress component except
one shear combination per frequency. That combination is torsion about the rotation axis: `τ_θz`-type residual
stress, as in a twisted shaft rotated about its own axis. It is not seen at all, and equilibrium plus
traction-free boundaries do not restore it. The cheapest fixes are:

1. Keep the odd ring harmonics, not centred-ellipse fits. Then the finite Bragg angle measures the missing shear
   with weight `sin 2θ_B` (about 0.13 for Fe 211 at 80 keV). This needs no extra beamtime. It does require the
   detector centre to be fixed independently, from a strain-free reference, because a centre offset also makes a
   first harmonic. With equilibrium this closes the kernel per frequency. Without equilibrium, a second
   reflection at a different Bragg angle closes it too (exact check in `verify.py`). That fails if opposite
   sectors are averaged: the kernel is then 2.
2. Add a second rotation axis tilted away from the first. With orthogonal axes the degenerate frequencies are the
   coordinate planes. A non-orthogonal tilt moves them to a plane and a quadric cone. Either way they have measure
   zero, but they need regularisation.

A Bragg-edge (LRT) scan needs three axes even with equilibrium.

## Coordinator's quick look (claude-opus-5-5, 19:26)

`verify.py` re-run: 0 failures. `Check.lean` compiles; seven axiom reports, all standard. The central count I
re-derived by hand: with one axis a the only usable beam at frequency k is w = a x k; transverse data give the stress
components in the plane of k and v = k x w; equilibrium gives S k = 0; for isotropic strain data the measured
eps_kk = 0 forces tr S = 0 and eps_vv = 0 forces S_vv = nu S_ww, so (nu != 0) S_vv = S_ww = 0 and only the shear
S_wv remains: one unmeasured torsion-type component, as claimed (two when nu = 0). Not checked: the finite-Bragg-angle
and second-axis statements, the real-space witness, and the reading of the withdrawn preprint (abstracts only).
Priority not established.

## Priority note (snippets and abstracts only)
Closest work: arXiv 2512.10993 (Wensrich, Holman, Lionheart, Courdurier, Jackson, Dec 2025), on what one or two
measured strain components cannot determine, in an eigenstrain framing; not the torsion kernel or the odd-harmonic
fix. It and the withdrawn arXiv 2608.12364 must be read in full before novelty is claimed.
