# PROOF — strain tomography about one rotation axis (run W4-E)

Notation: `a = e₃` is the rotation axis and beams `u` are unit vectors with `u·a = 0`. `ε` is a symmetric
strain field, in `L¹ ∩ L²` with compact support unless stated otherwise, and `ε̂` is its 3-D Fourier transform.
Under EQ, `ε = αS + β tr(S) I`, where `α = (1+ν)/E` and `β = −ν/E`. `S` is symmetric and compactly supported
with `div S = 0` in the sense of distributions on ℝ³.

## 1. Forward models and the Fourier slice reduction (paper)

A ray is `x = s + t u` with `s ∈ u⊥`. Data:

* LRT: `L ε(u, s) = ∫ uᵀ ε(s+tu) u dt`. This is the Bragg-edge transmission model. Lionheart–Withers and
  Wensrich et al. use it: per ray, the beam-direction strain is averaged.
* Ring data at Bragg angle `θ` and azimuth `η`: `R ε(u, s, η) = ∫ κᵀ ε(s+tu) κ dt` with
  `κ = cos θ n(η) − sin θ u`, where `n(η) = cos η e + sin η f` and `(e, f)` is an orthonormal basis of `u⊥`.
  `κ` is the unit scattering vector (bisector of incident and diffracted directions, at angle `θ` to `u⊥`).
  Expanding gives `κᵀεκ = cos²θ nᵀεn − sin 2θ nᵀεu + sin²θ uᵀεu`. As a trigonometric polynomial in `η`:
  * constant: `cos²θ (ε_ee+ε_ff)/2 + sin²θ ε_uu`
  * `cos 2η, sin 2η`: `cos²θ (ε_ee−ε_ff)/2` and `cos²θ ε_ef`
  * `cos η, sin η`: `−sin 2θ ε_eu` and `−sin 2θ ε_fu`
  
  A full ring therefore gives these five functionals per ray (MIX). Averaging `η` and `η+π` removes the first
  harmonics, leaving three (MIXEVEN). At `θ = 0` the data are the three components of `P_u ε P_u`: the TRT of
  Sharafutdinov, used for strain by Lionheart–Withers and by Desai–Lionheart.
* Fourier slice: for fixed `u`, the 2-D Fourier transform in `s ∈ u⊥` of any of these data equals the
  corresponding functional of `ε̂(ξ)` at `ξ ∈ u⊥` (Fubini). The data for all `u ⊥ a` therefore determine exactly
  the functionals `F_u(ε̂(k))` for all `k` and all eligible `u` (`u ⊥ a`, `u ⊥ k`). Conversely, the data vanish
  for all such `u` iff `F_u(ε̂(k)) = 0` for every eligible pair. For `k ∦ a` the only eligible beam is `±w/|w|`,
  `w = a × k`. For `k ∥ a`, every `u ⊥ a` is eligible.
* EQ: a stress in equilibrium in the body Ω with `Sn = 0` on ∂Ω, extended by zero, satisfies `div S = 0` on ℝ³
  (integrate by parts against test functions; the boundary term is the traction). So `Ŝ(k) k = 0` for every `k`.
  Equivalently `Ŝ(k)` lies in `Sym(k⊥)`, which has dimension 3.

## 2. One axis, `k ∦ a`: the kernels (per frequency, exact)

Orthogonal frame: `w = a × k`, `v = k × w = a|k|² − k(k·a)`, and `k` itself. `|w|² = k₁²+k₂² =: r > 0` and
`|v|² = r|k|²`. `w⊥ = span{k, v}`.

* LRT: one functional `wᵀε̂w`, so the kernel has dimension 5. It contains the potential symbols
  `sym(k ⊗ ζ)` (classical: `wᵀ sym(kζᵀ) w = (w·k)(w·ζ) = 0`).
* TRT: the functionals `kᵀε̂k`, `kᵀε̂v`, `vᵀε̂v`. The kernel is `{ε̂ : P_w ε̂ P_w = 0}`, of dimension 3, spanned by
  `wwᵀ`, `sym(wkᵀ)` and `sym(wvᵀ)`.
* TRT + EQ. Write `S = A ŵŵᵀ + B(ŵv̂ᵀ+v̂ŵᵀ) + C v̂v̂ᵀ` (hats are unit vectors; possible since `Sk=0`), so
  `tr S = A + C`. Then
  * `kᵀεk = β (A+C) |k|²`
  * `kᵀεv = α kᵀSv = 0` automatically
  * `vᵀεv = (αC + β(A+C)) |v|²`

  If `β ≠ 0` and `α ≠ 0`, these force `A = C = 0`, and `B` is free. **The kernel is exactly the line
  `ℝ(wvᵀ+vwᵀ)`.** If `β = 0` (ν = 0), only `C = 0` is forced and the kernel is `{A, B}`, dimension 2.
  Lean: `one_axis_kernel_general` (forward direction, any `k` with `k₁²+k₂² ≠ 0`, explicit polynomial
  coordinates `w = (−k₂, k₁, 0)` and `v = (−k₁k₃, −k₂k₃, k₁²+k₂²)`). Its certificate `kernel_poly` comes from
  the resolution of identity `r|k|² I = Π := r kkᵀ + |k|² wwᵀ + vvᵀ` (`r = |w|²`, `|v|² = r|k|²`).
  With `g = Sk`:
  `(r|k|²)² S = ΠSΠ = r k gᵀΠ + r(|k|²wwᵀ+vvᵀ) g kᵀ + |k|²(r|k|² trS − r k·g − vᵀSv) wwᵀ
  + |k|²(wᵀSv)(wvᵀ+vwᵀ) + (vᵀSv) vvᵀ`.
  The term with `wᵀSw` is eliminated through `r|k|² trS = tr(ΠS)`. So under `g = 0`, `trS = 0` and `vᵀSv = 0`:
  `r²|k|² S = (wᵀSv)(wvᵀ+vwᵀ)`. `one_axis_kernel` is the same statement in the adapted frame `k = (p,0,q)`.
  `shear_symbol_invisible` gives the converse for general `k`.
* LRT + EQ: the one functional `wᵀεw = (α+β)A + βC` on `(A, B, C)` gives a kernel of dimension 2.
* MIX + EQ, θ ≠ 0. Use the frame `(e, f) = (k̂, v̂)` of `w⊥`. The functionals are:
  * `ε_kk − ε_vv = −αC`
  * `ε_kv = 0`
  * `ε_kw = 0`
  * `ε_vw = αB` (weight `sin 2θ`)
  * `cos²θ (ε_kk+ε_vv)/2 + sin²θ ε_ww`. Its coefficient on `A` is `β cos²θ + (α+β) sin²θ = β + α sin²θ`.

  So the kernel is 0 unless `β + α sin²θ = 0`, i.e. `sin²θ = ν/(1+ν)`, which needs `2θ ≈ 57°` at `ν = 0.3`; it
  never occurs at high energy. Lean: `mixed_component_sees_shear` (the mixed datum on the TRT kernel is
  `αc|v|²|w|² ≠ 0`). MIX without EQ: five functionals on six unknowns. The kernel is `ε_kk = ε_vv = sin²θ` and
  `ε_ww = −cos²θ`, off-diagonals zero: dimension 1. MIXEVEN loses `ε_kw` and `ε_vw`: kernel 3 without EQ, and the
  same shear line `B` with EQ. Two reflections at Bragg angles `θ₁ ≠ θ₂` (full rings, odd harmonics kept)
  make the one-axis data injective even without EQ. The two constant terms separate `ε_kk+ε_vv` from `ε_ww`,
  since `det [[cos²θ₁/2, sin²θ₁],[cos²θ₂/2, sin²θ₂]] = sin(θ₂−θ₁) sin(θ₂+θ₁)/2 ≠ 0`, and the other four
  functionals give the rest. `verify.py` checks this exactly. With opposite sectors averaged, two reflections
  still leave the two beam-mixed components `ε_kw`, `ε_vw` (kernel 2).

## 3. The real-space witness (paper)

Let `φ ∈ C_c^∞` be supported in the interior of Ω, and set `S = (w(∂)v(∂)ᵀ + v(∂)w(∂)ᵀ)φ` with
`w(∂) = (−∂₂, ∂₁, 0)` and `v(∂) = (−∂₁∂₃, −∂₂∂₃, ∂₁²+∂₂²)`. Componentwise:

* `S₁₁ = 2∂₁∂₂∂₃φ`
* `S₂₂ = −2∂₁∂₂∂₃φ`
* `S₃₃ = 0`
* `S₁₂ = (∂₂²−∂₁²)∂₃φ`
* `S₁₃ = −∂₂Δ_⊥φ`
* `S₂₃ = ∂₁Δ_⊥φ`

Its symbol is `−i·(wvᵀ+vwᵀ)(k) φ̂(k)`, a polynomial identity checked in Lean for the symbol. Hence:

* `S` is compactly supported in Ω, so traction-free.
* `div S = 0`, since `S(k)k = 0` identically. Direct check of row 1:
  `2∂₁²∂₂∂₃ + (∂₂³−∂₁²∂₂)∂₃ − ∂₂∂₃(∂₁²+∂₂²) = 0`.
* `tr S = 0`, so `ε = αS`.
* All one-axis TRT and LRT data vanish. At `ξ ∦ a` the eligible beam is `w(ξ)`, and `P_w(wvᵀ+vwᵀ)P_w = 0`. At
  `ξ ∥ a`, `w(ξ) = 0`.

A direct real-space proof avoids Fourier analysis. For `u ⊥ a`, `P_u (a × ξ) = (a × u)(u·ξ)`, so
`P_u w(∂) = (a×u) ∂_u`. Every component of `P_u ε P_u` is then `∂_u` of a compactly supported function, and
integrates to zero along the ray. Physically, `(S₁₃, S₂₃) = (−∂₂, ∂₁)Δ_⊥φ` is the Prandtl torsion form, a
localized torsion about the axis `a`. The in-plane part balances its `z`-variation.

A related non-compact example: a `z`-independent axisymmetric shear `τ_θz(r)`. On a ray `s n + t u` (with `n, u`
in-plane and orthonormal), `e_θ·n = ∓t/r` is odd in `t`, and `ε_nn = ε_zz = ε_uu = 0`. So every one-axis TRT and
LRT datum vanishes. The MIX datum `ε_uz ∝ τ s/r` is even in `t` and generally nonzero.

## 4. Two axes (per frequency exact; continuum by continuity)

Second axis `b`, `k ∦ a, b`, with second beam `w_b = b × k` and `v_b = k × w_b`. On the one-axis kernel
`S = c(wvᵀ+vwᵀ)`, the second axis contributes `kᵀεk = 0`, `kᵀεv_b = 0` and
`v_bᵀεv_b = 2αc(w·v_b)(v·v_b)` (Lean `second_axis_datum`). With `one_axis_kernel`, the two-axis TRT+EQ kernel at
`k` is zero iff `(w·v_b)(v·v_b) ≠ 0`, i.e. iff the projections of `a` and `b` onto `k⊥` are neither parallel nor
perpendicular.

* The parallel locus is the plane `k·(a×b) = 0`.
* The perpendicular locus is the cone `(a·b)|k|² = (a·k)(b·k)`.
* For `a = e₃` and `b = e₁` the factor equals `k₁k₂k₃|k|⁴` (Lean `orthogonal_axes_factor`), so the bad set is
  the three coordinate planes.

**Per-frequency stability bound (paper, formula checked exactly in `verify.py`).** Let `θ` be the angle in
`k⊥` between `v̂` and `v̂_b`, so `v̂_b = cos θ v̂ ± sin θ ŵ`. With unit-normalised data functionals
(`k̂ᵀεk̂`, `k̂ᵀεv̂_b`, `v̂_bᵀεv̂_b` for axis `b`; the analogous ones for axis `a`), the unit-Frobenius kernel
direction `(ŵv̂ᵀ+v̂ŵᵀ)/√2` produces only the datum `α sin 2θ/√2`. So the smallest singular value of the two-axis
TRT+EQ map at `k` is at most `α|sin 2θ|/√2`. For `a = e₃`, `b = e₁`:
`sin² 2θ = 4k₁²k₂²k₃²|k|² / ((k₁²+k₂²)(k₂²+k₃²))²`.

For compactly supported `S`, `Ŝ` is continuous (indeed entire), so it is determined from the open dense good
set: two axes give uniqueness in the continuum. No uniform stability holds, because the factor tends to 0 at the
bad set. On a periodic `N³` grid aligned with orthogonal axes, the bad modes are all modes with some `kᵢ = 0`,
about `3N²` of them, each missing one coordinate. They must be regularised or measured otherwise.

LRT + EQ: each axis gives one functional per frequency on `Sym(k⊥) ≅ ℝ³`. Two axes leave a kernel of dimension
at least 1 at every `k`; three orthogonal axes give 0 at the generic `k` tested (`verify.py`).

## 5. What is classical (as far as the brief search shows; see NOTES)

* LRT kernel = potential part, and full-LRT recovery of the solenoidal part: Sharafutdinov (book, 1994).
* The TRT is injective in 3-D with all directions, and explicit inversion from three orthogonal axes:
  Sharafutdinov; Desai–Lionheart (arXiv 1511.05305).
* Compatible strain is invisible to the LRT; elastic strain is recovered from LRT plus equilibrium:
  Lionheart–Withers 2015; Wensrich et al. (2-D Airy-function results; 3-D SIAM 2025).
* The 2026 one-axis TRT+EQ uniqueness preprint was withdrawn (arXiv 2608.12364v2). Our kernel shows the claimed
  uniqueness fails in the full-transverse model with isotropic compliance.

Not found in the search: the explicit one-axis kernel line and its torsion reading, the two-axis factor
`(w·v_b)(v·v_b)` with its `k₁k₂k₃` form for orthogonal axes, and the role of the odd ring harmonic.
