# Proofs: what XMCD vector tomography determines, and what the unit-length constraint adds

Proving run R5, 2026-11-29. Every statement is labelled: **[classical]** (in the literature, recorded in NOTES.md),
**[Lean]** (proved in `Check.lean`, theorem names given), **[paper]** (proved here, not formalized),
**[exact]** (checked in exact rational arithmetic by `verify.py`), **[symbolic]** (sympy computation, `verify.py --sympy`),
**[numerical]** (floating point, `verify.py --numerics`, evidence only), **[open]**.

## 0. Setting and the measured quantity

A magnetisation field is a measurable `m : R^3 -> R^3`, bounded, zero outside a bounded open set `D` (the sample). For
a unit direction `θ` and a point `x ⊥ θ` the longitudinal ray transform is

    (P m)(θ, x) = ∫_R m(x + tθ)·θ dt.

For bounded compactly supported `m` this is defined for every `θ` and almost every `x ∈ θ^⊥` (Fubini), and for every
line when `m` is a bounded Borel function (as for all explicit fields below). "Same data on a direction set Θ" means
`Pm(θ,·) = Pm'(θ,·)` a.e. on `θ^⊥` for every `θ ∈ Θ`.

*Measured quantity.* Donnelly et al. 2018 (Eqs. 1-5): the resonant scattering factor contains a term
`± f_m(1) m·k̂` whose sign flips between the two circular polarisations, and the projection of the dichroic part is
`c ∫ n_mag (R^† m)·ẑ dz`. Setescak et al. 2026 (Eq. 1): the XMCD channel is the difference of the two helicity
channels, `p_i ∝ R_i[m·k̂_i]`. So the dichroic signal (difference of the log-transmissions, or of the phases in
ptychography) is `c·P(n_mag m)`. In the projection model the non-magnetic absorption appears identically in both
helicities and cancels in the difference. Dual-axis and laminography data add beam directions `θ`; they do not change
the measured quantity. Assumptions used throughout: straight rays, linear (weak-contrast) dichroic signal, a constant
product `c·n_mag` on the magnetic material (otherwise the reconstructed field is `n_mag m` and a unit-length
constraint must be applied to `m = (n_mag m)/n_mag` with `n_mag` known). Everything below concerns the exact,
noise-free, continuous model.

Notation: `x̂ = x/|x|`. `U` is the unbounded connected component of `R^3 \ cl(D)`. A potential is *admissible* if it is
Lipschitz on `R^3`, zero on `U`, and constant on every other component of `R^3 \ cl(D)` (a cavity).

## 1. The kernel [classical; this form proved here]

**Theorem 1.** Let `m, m'` be bounded, zero a.e. outside the bounded open set `D`, and `w = m' − m`. The following
are equivalent.

- (a) `Pm = Pm'` for every direction `θ ∈ S^2`.
- (b) `Pm(θ,·) = Pm'(θ,·)` for all `θ` in a set `Θ ⊂ S^2` such that, for every `ξ` in some nonempty open set
  `W ⊂ R^3`, the directions in `Θ ∩ ξ^⊥` span `ξ^⊥`.
- (c) `curl w = 0` in the sense of distributions on `R^3`.
- (d) `w = ∇φ` a.e. for an admissible potential `φ`.

Two full-rotation tilt series about non-parallel axes satisfy (b) (two rays per frequency, spanning `ξ^⊥` off a
plane). So does full-rotation laminography (two rays on the cone for every `ξ` outside the missing cone). In the exact
model these acquisitions therefore determine exactly as much as all directions. A single tilt series does not satisfy
(b): every field `ψ a` along its rotation axis `a` is invisible.

*Proof.* (a)⇒(b) is trivial. Fourier slice: for `θ ∈ S^2` and `η ∈ θ^⊥`, the 2-D Fourier transform of `Pw(θ,·)` at
`η` equals `θ·ŵ(η)` (Fubini). (b)⇒(c): for `ξ ∈ W`, `θ·ŵ(ξ) = 0` for a spanning set of `θ ∈ ξ^⊥`, so `ŵ(ξ) ∈ Cξ`
and `ξ × ŵ(ξ) = 0`. Since `w` is bounded with compact support, `ŵ` is real-analytic (Paley–Wiener), so `ξ × ŵ(ξ)`
vanishes on the open set `W` and hence everywhere. Its inverse transform is `−i curl w`. (c)⇒(d): mollify,
`w_ε = w * ρ_ε`. It is smooth, curl-free and bounded by `‖w‖_∞`. Put `φ_ε(x) = ∫_0^1 w_ε(sx)·x ds`. Then
`∇φ_ε = w_ε` and the `φ_ε` are uniformly `‖w‖_∞`-Lipschitz. After subtracting `φ_ε(x*)` for a fixed `x* ∈ U`,
Arzelà–Ascoli gives a locally uniform limit `φ`. It is Lipschitz, and `∇φ = w` a.e. (distributional limits). On each
component `V` of the open set `R^3 \ cl(D)` we have `∇φ = 0` a.e., so `φ` is constant on `V`. Subtract the constant
on `U`. (d)⇒(a): for each `θ` and a.e. `x ∈ θ^⊥` (Rademacher and Fubini), `t ↦ φ(x + tθ)` is Lipschitz with derivative
`w(x + tθ)·θ` for a.e. `t`, and it equals 0 for large `|t|` (both ends of the line lie in `U`). A cavity, where
`φ` may be a nonzero constant, is crossed in between and does not matter. So the integral vanishes. ∎

Classical sources: Sharafutdinov, *Integral Geometry of Tensor Fields* (1994), Theorems 2.6.2 (decomposition) and
2.12.2 (the solenoidal part is determined, with an inversion formula), formula 2.1.15 (Fourier slice); Norton 1989,
1992; Braun–Hauck 1991; Prince 1994; Schuster et al. (cone beam). In X-ray magnetic tomography the kernel is stated
by Setescak et al. 2026 ("any internal gradient field that vanishes at the sample boundary integrates to zero along
every beam path"). The cavity clause and the analytic-continuation clause (b) are routine but were not found stated.

**Corollary 1.1 (what the data are).** [paper, elementary magnetostatics] XMCD tomography data determine exactly
`curl m`, the bound current density, and nothing else. The invisible magnetisations (`m = ∇φ`, admissible `φ`) are
exactly the magnetisations whose magnetic induction `B` vanishes everywhere. Indeed `curl M = 0` gives vector
potential `A = (μ0/4π) ∫ curl M(y)/|x − y| dy = 0`, so `B = 0`. Conversely, with no free currents `curl H = 0`, so
`B ≡ 0` forces `curl M = curl B/μ0 = 0`. They still produce `H = −∇φ`, volume and surface charges, and magnetostatic
energy. Consequence: probes that couple to `B` or `A` share the blind spot: electron holography (phase ∝ ∫A·dl),
polarised-neutron spin rotation, stray-field imaging. The radially magnetised ball is the textbook case: `B ≡ 0`
inside and outside.

## 2. The witnesses

**Proposition 2.1 (hedgehog).** [Lean: `xmcd_hedgehog`, `xmcd_antihedgehog`, `chord_integral_zero`,
`integral_radial_line`, `integrable_hedgehog_line`, `norm_hedgehog`, `hedgehog_ne_anti`] Let `h_R(x) = x̂` for
`0 < |x| < R` and `0` otherwise. For every line `t ↦ x0 + tθ` (any `x0`, any `θ`, including lines through the centre
and lines missing the ball), `∫ h_R(x0 + tθ)·θ dt = 0`, and the integrand is integrable (so the zero is not a
convention). The same holds for `−h_R`. Both are unit fields on the punctured ball and differ at every point.

*Proof.* `g(t) = min(|x0 + tθ| − R, 0)` is continuous and vanishes for `|t|` large. It is differentiable except at
the at most three parameters where `|x0 + tθ| = R` or `x0 + tθ = 0`, with `g'(t) = h_R(x0 + tθ)·θ` there. Apply the
fundamental theorem of calculus with a countable exceptional set. In Lean the finiteness of
`{t : |x0 + tθ| = R}` comes from the roots of a nonzero quadratic. ∎

*Regularity.* `h_R` is bounded and discontinuous at the centre and on the sphere. Neither matters: the potential
`φ = min(|x| − R, 0)` is Lipschitz and vanishes on the boundary, which is all Theorem 1 needs. What does matter is that
the potential has the same constant value on the whole outer boundary. If it jumped across `∂D`, the line integral
would pick up the jump. More generally [Lean: `xmcd_gradient_zero`]: the gradient of any `C^1` compactly supported
potential has zero data on every line. For Lipschitz potentials this holds on almost every line (Theorem 1).

**Remark 2.2 (the witness is tied to the centred ball).** [paper] The fields `±(x − p)/|x − p|` on `D` have identical
data if and only if `|x − p|` is constant on `∂U` (Theorem 1(d) with `φ = 2(|x − p| − const)`). For a ball this
means the Bloch point is at the centre. For a cube, cylinder or film, a hedgehog and an anti-hedgehog at the same
point are distinguishable. In a ball of radius `R` with `p ≠ 0`, the data of `(x−p)/|x−p|` on a chord from `y1` to
`y2` are `|y2 − p| − |y1 − p|`, which is nonzero for most chords.

**Hollow shell.** [Lean: `xmcd_shell`, `norm_shell`] The unit radial field on `R1 ≤ |x| < R2` and its reversal both
have zero data on every line. This is used in Section 3.

**Proposition 2.3 (the lead's "circulating Bloch point" family).** [paper] Let
`m_γ = cos γ x̂ + sin γ e_ϕ` on the ball (`e_ϕ` the azimuthal unit vector about the z axis). Then `m_γ` and `m_δ`
have the same data if and only if `sin γ = sin δ`. Indeed `m_γ − m_δ = (cos γ − cos δ) x̂ + (sin γ − sin δ) e_ϕ`. The
first term is in the kernel. `e_ϕ` restricted to the ball has nonzero data (for example on the line `y = y0 > 0`,
`z = 0` in direction `e_x` the integrand is `−y0/ρ < 0`). So the lead's pair `γ, π − γ` is correct. But for
`sin γ ≠ 0` these fields are singular on the whole z axis (a line singularity with logarithmically divergent exchange
energy). For the continuous rotated hedgehogs `R x̂` (`R ∈ O(3)`), Lemma 3.8 shows that `R x̂` and `R' x̂` have the same
data on a centred ball only if `R − R' = λI`. Within the family of rotations about one axis that forces
`R = R'`. The sign pair `(x̂, −x̂)` is the only data-equivalent pair of this form.

**Proposition 2.4 (exact piecewise-constant witnesses; the discrete model with an exact gradient theorem).**
[paper; exact] Cut the cube `Q = [−1,1]^3` (8 voxels) into the 48 tetrahedra

    T(s, σ) = { x : s_i x_i ≥ 0 (i = 1,2,3),  |x_σ1| ≥ |x_σ2| ≥ |x_σ3| },   s ∈ {±1}^3, σ a permutation,

that is, the reflected Kuhn simplices. Finer voxel grids are refined the same way. *Discrete model:* fields constant on
each tetrahedron (P0), potentials continuous and affine on each tetrahedron (P1). The data are the exact line
integrals `Σ_T (m_T·θ) |{t : x0 + tθ ∈ T}|`, a finite sum that is rational for rational lines. *Exact gradient
theorem:* if `φ` is P1 and vanishes on `∂Q`, then `∇φ` has zero data on every line, because `t ↦ φ(x0 + tθ)` is
piecewise affine and continuous.

The potential `φ = |x|_∞ − 1` is P1 on the 48 tetrahedra and zero on `∂Q`. Its gradient `H = s_σ1 e_σ1` on
`T(s, σ)` is the *cube hedgehog*: six pyramids magnetised outward along the face normals, unit length. Let `L` be the
flux-closure (Landau) field: `L = s_1 e_2` on tetrahedra with `|x1| ≥ |x2|`, otherwise `L = −s_2 e_1`. It is
horizontal, unit, and perpendicular to `H` on every tetrahedron. Then

    m± = ± (3/5) H + (4/5) L

are unit, rational, piecewise constant, different on every tetrahedron, and `m+ − m− = (6/5)∇φ`. So they have
identical data on every line in every direction. The common data `(4/5) P L` are not zero. In words: a cube in a
Landau flux-closure state with the magnetisation tilted by arcsin(3/5) ≈ 37° toward the faces, versus away from them.
`±H` alone is the unit cube hedgehog / anti-hedgehog pair with zero data. `verify.py` part 1 checks unit length,
orthogonality, the vertex values of `φ`, and data equality on 10 977 lines, all exactly. These comprise 1 500 random
rational lines (287 with nonzero data) and all lines in the 13 lattice directions through a 1/4-grid.

**Proposition 2.5 (lattice witness).** [Lean: `Lattice.same_data`, `equal_lengths`, `different`, `data_nonzero`,
`difference_is_gradient`, `diagonal_distinguishes`, `onLine_iff`] Voxels are points of `Z^3`. The datum of a field on
the lattice line `x + Zd` is `Σ_k f(x + kd)·d`. Let `G̃φ(y) = (φ(y+e_i) − φ(y−e_i))_i` (central differences).

*Discrete gradient theorem* [paper]: for `d ∈ {e_i, e_i ± e_j}` and finitely supported `φ`, every lattice line sum of
`G̃φ` along `d` vanishes. For `d = e_i` the sum telescopes in steps of two. For `d = e_i + σ e_j` (`σ = ±1`) put
`y_k = x + kd`. Then `y_k + e_i = y_{k+1} − σe_j` and `y_k − e_i = y_{k−1} + σ e_j`, and the sum splits into two
telescoping sums. It fails for body diagonals.

*Witness:* let `w = G̃δ_0`, the unit vectors on the six neighbours of the origin pointing at the origin. Let `a` be
unit vectors perpendicular to `w` there. Put `m_in = 4a + 3w`, `m_out = 4a − 3w`. These are integer vectors of length
5 on six voxels, different at every voxel. They have identical sums on every lattice line in the nine directions
(Lean, for every `x ∈ Z^3`). The data are nonzero, `m_in − m_out = 6 G̃δ_0` (Lean), and the body diagonal `(1,1,1)`
separates them. The nine directions are the 0°, 45°, 90°, 135° views of three orthogonal tilt series. A
nearest-voxel lattice projector restricted to these views cannot tell the pair apart.

## 3. What the unit-length constraint restores

**Proposition 3.1 (all unit pairs are reflections).** [paper] Let `|m| = 1` a.e. on `D`. A field `m'` with `|m'| = 1`
a.e. on `D` has the same data as `m` if and only if `m' − m = ∇φ` for an admissible `φ` with

    m·∇φ = −|∇φ|^2/2   a.e. on D,

equivalently `m' = m − 2(m·n)n` with `n = ∇φ/|∇φ|` where `∇φ ≠ 0`: `m'` is the mirror image of `m` in the plane
perpendicular to `∇φ`, and `|∇φ| = −2 m·n ≤ 2`. Equivalently `a := (m + m')/2` is perpendicular to `∇φ` and
`|a|^2 + |∇φ|^2/4 = 1`. Conversely, any admissible `φ` with `|∇φ| ≤ 2` and any `a ⊥ ∇φ` with
`|a|^2 = 1 − |∇φ|^2/4` give the unit pair `a ∓ ∇φ/2`. With `|m'| ≤ 1` in place of `= 1` the condition becomes
`m·∇φ ≤ −|∇φ|^2/2`. *Proof.* `|m'|^2 − |m|^2 = (m' − m)·(m' + m)` and Theorem 1. ∎

So unit partners correspond to potentials whose level sets carry a tangent field of prescribed length
`(1 − |∇φ|^2/4)^{1/2}`. On a level set that is a sphere, the hairy-ball theorem forces a zero (`|∇φ| = 2`, where
`m' = −m`) or a singularity. This is the topological mechanism behind everything below.

**Proposition 3.2 (uniform magnetisation: one projection suffices).** [paper] If `m ≡ θ` on `D`, and `m'` has
`|m'| ≤ 1` a.e., `m' = 0` off `D`, and the same data in the single direction `θ`, then `m' = m` a.e. *Proof.* On a.e.
line `ℓ ∥ θ`, `∫_ℓ m'·θ = |D ∩ ℓ|` while `m'·θ ≤ 1_D`. So `m'·θ = 1`, hence `m' = θ`, a.e. on `D ∩ ℓ`. Fubini. ∎

**Theorem 3.3 (rigidity; corrected statement).** [paper] Let `D` be bounded and open, `F ⊂ D` finite, and
`m : D → S^2` locally Lipschitz on `D \ F`. Let `γ_x : (α_x, ω_x) → D \ F` be the maximal flow line through `x`.
Because `|γ'| = 1`, a finite end has a limit point in `∂D ∪ F`. *End graph:* vertices `F ∪ {∞}`; a flow line
*connects* `u` to `v` if its backward end is `u` and its forward end is `v`, where `∞` stands for an end in `∂U`. There
is an *edge* `u → v` when the set of points on flow lines connecting `u` to `v` has positive measure. Assume

- (H1) for a.e. `x ∈ D`, either `γ_x` is forward recurrent (`ω_x = ∞` and `γ_x(t_n) → x` for some `t_n → ∞`), or
  both ends of `γ_x` are finite and lie in `∂U ∪ F`;
- (H2) every vertex in `F` that meets an edge lies in the strongly connected component of `∞`.

Then every `m'` with `|m'| ≤ 1` a.e. on `D`, `m' = 0` a.e. off `D`, and the same data as `m` (all directions) equals
`m` a.e.

*Proof.* By Theorem 1, `m' − m = ∇φ`, `φ` Lipschitz, `φ = 0` on `U` and on `∂U`. Let `N` be the null set where `φ`
is not differentiable, or `∇φ ≠ m' − m`, or `|m'| > 1`. Off `N`, `|m + ∇φ|^2 ≤ 1 = |m|^2` gives
`m·∇φ ≤ −|∇φ|^2/2 ≤ 0`.

*Step 1 (good orbits).* For fixed `t` the flow map `x ↦ γ_x(t)` is a locally bi-Lipschitz homeomorphism between
open sets, so `{x : γ_x(t) ∈ N}` is null. By Tonelli, for a.e. `x` the set `{t : γ_x(t) ∈ N}` is null; call such `x`
good. Goodness is a property of the whole orbit. For good `x`, `f(t) = φ(γ_x(t))` is locally Lipschitz with
`f'(t) = ∇φ·m ≤ 0` for a.e. `t`, so `f` is non-increasing.

*Step 2 (values at singular points).* If `u → v` is an edge, some good orbit connects `u` to `v`. By continuity `f`
has end values `φ(u)` and `φ(v)` (with `φ(∞) = 0`), so `φ(u) ≥ φ(v)`. Around a directed cycle all values are equal.
On the strong component of `∞` they all equal 0.

*Step 3.* Discard the null set of points whose two-ended orbit connects a pair `(u, v)` that is not an edge. If `x` is
good with a two-ended orbit, `f` is non-increasing between end values 0 and 0 by (H2), so `f ≡ 0`. If `x` is good and
forward recurrent, then for `0 ≤ t ≤ t_n`, `f(0) ≥ f(t) ≥ f(t_n) → f(0)`, so `f` is constant on `[0, ∞)`.

*Step 4.* For a.e. `x` we have: `x` is good, `x ∉ N`, and `f` is constant near `t = 0` (two-sided or one-sided). The
chain rule gives `0 = f'(0) = ∇φ(x)·m(x) ≤ −|∇φ(x)|^2/2`, so `∇φ(x) = 0` and `m'(x) = m(x)`. ∎

*Where the lead's statement fails* [paper; Lean for the data]. The lead asked only that a.e. flow line be periodic or
leave `D` in finite time in both directions.

- That is false for a sample with a cavity. On the shell `1 < |x| < 2` the unit radial field has every flow line
  running from the inner sphere to the outer sphere. Yet it and its reversal have the same (zero) data (`xmcd_shell`).
  The ends must lie on the *outer* boundary `∂U`; on a cavity wall the potential can sit at a nonzero constant.
- Ends at interior singular points need (H2). The centred hedgehog has the single edge `0 → ∞`, and `0` is not in the
  strong component of `∞`.
- "Periodic" can be widened to "recurrent".
- Without the unit constraint nothing is rigid. The theorem needs only `|m'| ≤ 1`, which is weaker than `|m'| = 1`.

**Corollary 3.4 (charge-free textures are determined).** [paper] Let `D` be bounded and open with
`∂D = ∂(R^3 \ cl D)` and `R^3 \ cl D` connected (no cavities; so `∂U = ∂D`). Let `F` be finite and
`m ∈ C^1(D \ F; S^2)` with `∇·m = 0` on `D \ F`. Then `m` is the only field with `|m'| ≤ 1` and the same XMCD data.
*Proof.* The flow preserves volume (Liouville).

- (i) The set of points whose flow line reaches `F` in finite time is null. Let `τ(x)` be the arrival time. Unit speed
  gives `{τ ≤ δ} ⊂ B_δ(F)`, and the set `{τ ∈ (s, s + δ]}` is mapped by the time-`s` flow into `{τ ≤ δ}`. So
  `|{τ ≤ T}| ≤ (T/δ + 1)|F|(4π/3)δ^3 → 0` as `δ → 0`.
- (ii) Let `E+` be the set where `ω_x = ∞` but `α_x > −∞`. For `t ≥ 0` the time-`t` flow maps `E+` into itself,
  preserving measure. `E+` minus its image is `{α_x > −t} ∩ E+`, which increases to `E+` as `t → ∞`. Since
  `|E+| < ∞`, `|E+| = 0`. The same holds for the time-reversed set.
- (iii) The points with complete orbits form an invariant set of finite measure, so a.e. one of them is forward
  recurrent (Poincaré).
- (iv) All other points have two finite ends in `∂D = ∂U`.

So (H1) holds. (H2) is vacuous by (i). ∎

The physical reading: volume charges `−∇·m` are exactly what XMCD data cannot see. With the saturation constraint, a
texture without volume charges (outside finitely many points) is determined anyway. Non-uniqueness needs volume
charge.

**Corollary 3.5 (saddle-type Bloch points are determined).** [paper; numerical support] Let `m = R x̂` on a ball
centred at the Bloch point, with `R = ±R_γ` (`R_γ` the rotation by `γ` about `e_z`) and `cos γ < 0`. Examples: the
twisted Bloch point with `γ ≈ 112°` (degree +1), `R_π`, and the anti-Bloch point `diag(1, 1, −1) = −R_π`
(degree −1). Then `m` is the only field with `|m'| ≤ 1` and the same data.

*Proof.* Write `c = cos γ`, `u = cos ϑ`. For `m = R_γ x̂`:
`ṙ = u^2 + c(1 − u^2)`, `u̇ = (1 − c)u(1 − u^2)/r`, `ϕ̇ = sin γ / r`. One checks that
`K = r |u|^{−c/(1−c)} (1 − u^2)^{1/(2(1−c))}` is constant along flow lines. For `c < 0` both exponents are positive,
`u` is monotone, and `r → ∞` as `|u| → 0` and as `|u| → 1`. So every flow line off the plane `u = 0` and the axis
`|u| = 1` (a null set) enters the ball through the sphere, stays at distance `≥ K·min > 0` from the centre, and leaves
through the sphere. On the compact `u`-interval it occupies, `|u̇|` is bounded below, so the time spent is finite.
For `−R_γ` the flow lines are traversed backwards. (H1) holds with ends in `∂U` only, and (H2) is vacuous. ∎

Numerical check [numerical]: 60 random points for each case all exit both ways (γ = 112°, 180°, `diag(1,1,−1)`), and
`K` is conserved to 1e-10. For `cos γ > 0` every flow line starts at the centre (a source), and for `γ = 90°` the
backward orbits accumulate on circles of the equatorial plane. Those cases are not covered. The hedgehog (`γ = 0`)
has the explicit partner `−x̂`.

**Theorem 3.6 (a smooth, defect-free pair that differs only inside the sample).** [paper; numerical check] Fix
`0 < s0 < R0` and a smooth even `f` with `f(s) = 0` for `|s| ≥ s0`, `sup|f'| < 2`, `f ≢ 0`. Let `C` be the circle
`ρ = R0, z = 0` (cylindrical coordinates `ρ, ϕ, z`). Let `s(x)` be the distance to `C`, `ŝ` the unit vector pointing
away from `C`, `T = {s ≤ s0}` the closed solid torus, and `φ = f(s)`. Put `c(s) = (1 − f'(s)^2/4)^{1/2} ∈ (0, 1]`.
Let `b = cos β(ρ) e_ϕ + sin β(ρ) e_z`, with `β` smooth, `= π/2` for `ρ ≤ ρ1` and `= 0` for `ρ ≥ ρ2`, where
`0 < ρ1 < ρ2 < R0 − s0`. This is a vortex state with out-of-plane core. Define

    m  = c e_ϕ − (f'(s)/2) ŝ,   m' = c e_ϕ + (f'(s)/2) ŝ    in T,      m = m' = b    outside T.

Then:

1. `m` and `m'` are smooth unit fields on `R^3`. At the core circle,
   `f'(s)ŝ = 2g'(s^2)((ρ − R0)e_ρ + z e_z)` with `f(s) = g(s^2)` smooth. `T` avoids the axis, where `e_ϕ` is singular.
   `e_ϕ ⊥ ŝ` gives unit length.
2. `m' − m = ∇φ` with `φ ∈ C_c^∞(int T)`, so the data are identical on every line in every direction, whatever the
   tilt scheme.
3. `m ≠ m'` exactly where `f' ≠ 0`, and `m = m'` outside `T`, in particular near the boundary of any sample `D ⊃ T`
   (a ball, a disk, or the ring `D = int T` itself if `f` vanishes near `s0`, where `b` is not needed).
4. Neither field has a singularity, and their volume charges differ by `Δφ ≠ 0`.

*Consistency with Theorem 3.3.* Inside `T`, the flow lines of `m` spiral away from the core circle (a repelling
periodic orbit) onto the torus `s = s0`. They are neither recurrent nor exiting, as the theorem requires for a
non-rigid texture.

Numerically (`f(s) = 0.25(1 − s^2/s0^2)^4`, `R0 = 1`, `s0 = 0.5`, `max|f'| = 0.95`, tilt up to 28°): unit length to
3e-16, `m' − m = ∇φ` to 1e-9, data equal to 4e-9 on 30 random lines (median `|Pm| ≈ 2`), `max|m − m'| = 0.95`.

**Proposition 3.7 (twisted Bloch points cannot be removed).** [paper] Let `m` be unit and continuous on
`B(p, r) \ {p}` with `m(p + y) = M(y/|y|) + o(1)` as `y → 0`, where `M ∈ C^1(S^2; S^2)` has degree `≠ 0`. If some
bounded `m'` (no length constraint) with the same data is continuous at `p`, then `M(ω) = ω` or `M(ω) = −ω`. So every
Bloch point whose profile is not the pure radial source or sink (any twisted Bloch point, `R_π x̂`, the
anti-Bloch point `diag(1,1,−1)x̂`, …) appears as a discontinuity of every field with the same XMCD data.

*Proof.*

1. By Theorem 1, `m' − m = ∇φ`. The rescalings `φ_ε(y) = (φ(p + εy) − φ(p))/ε` are uniformly Lipschitz, and
   `∇φ_ε(y) → c − M(ŷ)` in `L^1_loc`, where `c = m'(p)`. A locally uniform subsequential limit `φ_0` has
   `∇φ_0 = c − M(ŷ)`.
2. So `h(y) = c·y − φ_0(y)` is `C^2` on `R^3 \ 0`, 1-homogeneous, with `∇h = M(ŷ)`. Hence `DM = D^2 h` is symmetric.
   `|M| = 1` gives `(DM)^T M = 0`, so `DM·M = 0`. 0-homogeneity gives `DM·ŷ = 0`.
3. Where `M(ŷ) ≠ ±ŷ`, the symmetric matrix `DM` kills two independent vectors, so the tangential differential of
   `M : S^2 → S^2` has rank `≤ 1` and its Jacobian `J` vanishes.
4. Let `N = {M(ŷ) ≠ ±ŷ}` (open) and `A± = {M = ±id}` (closed, disjoint). Then `S^2 = cl N ∪ int A+ ∪ int A−`: a point
   outside `cl N` has a connected neighbourhood inside `A+ ∪ A−`, hence inside one of them. `J` is continuous and
   equal to `0, +1, −1` on the three sets. `S^2` is connected, so `J` is constant.
5. If `N ≠ ∅`, then `J ≡ 0` and `deg M = (4π)^{-1}∫J = 0`, a contradiction. So `S^2 = A+ ∪ A−`, which forces
   `M = id` or `M = −id`. ∎

For the pure radial profiles the obstruction disappears locally: `m = x̂` and `m' ≡ c` differ by `∇(c·y − |y|)`.

**Lemma 3.8.** For a constant matrix `M`, `x ↦ Mx/|x|` is curl-free on `R^3 \ 0` only if `M = λI`. (Its Jacobian
`M(I − x̂x̂^T)/|x|` is symmetric for all `x̂`. Averaging over `x̂` gives `M` symmetric. Then `Mx̂ ∥ x̂` for every `x̂`.)

**Proposition 3.9 (curl-free textures and the centred hedgehog admit no interior partner).** [paper] Let `m = ∇U` on
`D \ F0`, with `U ∈ C^1(D \ F0)` and `F0` finite. Examples: the uniform field; the radial field of a point outside
the sample; the centred hedgehog (`U = |x|`, `F0 = {0}`). Let `m'` be unit, continuous on `D \ F` (`F` finite), with
the same data, and equal to `m` outside a compact `K ⊂ D` with `D \ K` connected. Then `m' = m`.

*Lemma (characteristics of `C^1` eikonal solutions).* If `u ∈ C^1(Ω)` and `|∇u| = 1`, then `∇u` is constant on each
maximal segment in `Ω` through `x` in direction `∇u(x)`. *Proof:* on a ball `B ⊂ Ω` around `x`, `u` is 1-Lipschitz.
A Peano solution of `γ' = ∇u(γ)`, `γ(0) = x`, has `u(γ(t)) = u(x) + t` and `|γ(t) − x| ≤ t`. The Lipschitz bound
forces `|γ(t) − x| = t`, so `γ` is the straight segment `x + t∇u(x)` and `∇u(γ(t)) = γ'(t) = ∇u(x)`. Similarly for
`t < 0`. The set of parameters on the line where the gradient equals `∇u(x)` is open and closed in the maximal
segment. ∎

*Proof of 3.9.* `φ` is constant on `D \ K` and vanishes at `∂D`, so `V = U + φ` is `C^1` on
`Ω = D \ (F0 ∪ F)` with `|∇V| = 1` and `V = U` on `D \ K`. For `x ∈ Ω`, let `S` be the maximal segment of `Ω` through
`x` in direction `d = ∇V(x)`. Its ends lie in `F0 ∪ F ∪ ∂D`.

- If both ends are in the finite set `F0 ∪ F`, then `x` lies on one of finitely many segments, a null set.
- Otherwise one end `y` lies on `∂D`. Near `y` the segment is in `D \ K`, where `∇U = ∇V = d`. By the lemma for `U` on
  `Ω`, `∇U ≡ d` on the same maximal segment, so `∇U(x) = d = ∇V(x)`.

Hence `∇φ = 0` a.e., and `φ ≡ 0`. ∎

So the polarity of a centred radial Bloch point cannot be flipped by an interior modification that keeps `m'`
continuous off finitely many points.

**Proposition 3.10 (the partner with a sharp wall).** [paper] For `0 < r1 < R`, let `m' = −x̂` for `|x| < r1` and
`m' = x̂` for `r1 ≤ |x| < R`. Then `m' − x̂ = ∇(2 max(r1 − |x|, 0))`, so `m'` is a unit field with the same data as
the hedgehog that agrees with it near the boundary. It replaces the Bloch point (degree +1) by an anti-Bloch point
(degree −1) inside a spherical head-to-head wall of zero thickness. By Proposition 3.9, the wall cannot be smoothed
while keeping the unit length, the data, and continuity off finitely many points.

**Proposition 3.11 (constraints on hiding a Bloch-point pair).** [paper] Suppose `m` has finitely many Bloch points,
`m'` is a continuous unit field with the same data, and `m' = m` near `∂D`.

- (a) Each Bloch point of `m` is a pure radial source or sink (Proposition 3.7). The total degree is 0, so sources and
  sinks pair up.
- (b) `m` is not curl-free (Proposition 3.9).
- (c) The zero set of `a = (m + m')/2` (where `m' = −m` and `|∇φ| = 2`) meets every small sphere around each Bloch
  point of `m`. Otherwise `m` and `m'` would be homotopic on that sphere (no point where they are antipodal), but
  their degrees there are `±1` and `0`. Near a radial source `p` it is tangent to the ray `p − t m'(p)`, and near a
  sink `q` to the ray `q + t m'(q)` (local model `m' ≈ m'(p)`, `m ≈ ±x̂`).
- (d) In the axisymmetric case (`m`, `m'` equivariant under rotations about an axis that contains the Bloch points)
  it is impossible. On the axis both fields are `±e_z`. `m'` is continuous along the axis chord, so it is `+e_z`
  there, say. The data on the axis (limits of data on nearby parallel lines, by dominated convergence) give
  `∫ m_z = ∫ m'_z = length`, so `m_z = 1` a.e. on the axis. But a radial Bloch point on the axis has `m = −e_z` on one
  side of it.

[open] Whether a non-axisymmetric pair exists: Bloch-point pair versus defect-free texture, agreeing near the
boundary, same data.

[numerical, exploratory] For the twisted Bloch point `R_γ x̂` with `0 < γ < 90°` in a centred ball (not covered by
Corollary 3.5), the characteristics of the Hamilton–Jacobi equation `m·∇φ + |∇φ|^2/2 = 0` were launched from the
sphere with the flipped branch `∇φ = −2(m·n)n`. For `γ = 0` they fill the ball and reach the centre (the partner
`−x̂`). For `γ = 30°, 60°, 80°` every one of 41 launched characteristics returns to the sphere, where `φ > 0` would
contradict `φ = 0`. So there is no partner of this kind that is `C^2` near the sphere. This is evidence, not a proof,
that the hedgehog's ambiguity is special to `γ = 0`.

## 4. Linear-dichroic orientation tomography (TRF-04)

*Forward model* (Apseros et al. 2025, Eq. 2): `P = ∫ f0 + f_lin (E·R o)^2 dz`. With `S = f0 I + f_lin o o^T`
(symmetric) this is `∫ e^T S e` along the ray in the sample frame, with polarisation `e = R^T E ⊥ d = R^T ẑ`.
XL-DOT records LH and LV projections separately at tilts −30°, 0°, 30°.

*Geometry.* Tilt about the beam axis, then full rotation about the vertical axis. In the sample frame, the rotation
axis of tilt series `k` is `a_k ∝ (t_k, 1, 0)` (`t_k = tan` of the tilt). All axes lie in the sample plane.

*Per frequency.* After Fourier slicing, tilt series `k` contributes at frequency `ξ` only the ray `d_k ∥ a_k × ξ`
(Lean `ray_parallel`). Its V polarisation is `a_k`, its H polarisation is `∥ h_k = |a_k|^2 ξ − (a_k·ξ)a_k`
(Lean `hpol_perp`, `hpol_eq`), and 45°/135° are their normalised sums. Each channel gives one linear functional
`S ↦ e^T Ŝ(ξ) e`.

**Theorem 4.1 (two tilts or laminography: never injective).** [Lean: `two_tilt_kernel`, `two_tilt_kernel_ne_zero`;
exact] For any two axes and any `ξ` parallel to neither, `K(ξ) = d1 d2^T + d2 d1^T` (`d_k = a_k × ξ`) is nonzero,
symmetric, and annihilated by every polarisation of every contributing ray of both series, because
`e^T K e = 2(e·d1)(e·d2)`. Laminography has at most two contributing rays per frequency (a plane through the vertex
meets a circular cone in at most two lines), so the same holds. For the dichroic-difference channels `I` is also
unmeasured.

*Real space* [paper]: for every `g ∈ C_c^∞`, the tensor field
`T_g = sym((a1 × ∇) ⊗ (a2 × ∇)) g` is invisible to every channel of both tilt series. For a ray `d ⊥ a1` and
`e ⊥ d`, the integrand is `((e × a1)·∇)((e × a2)·∇)g`, and `e × a1 ∥ d` (both `e` and `a1` are perpendicular to
`d`). So it is a derivative along the ray of a compactly supported function.

**Theorem 4.2 (three tilts, H and V separately).** [Lean: `three_tilt_HV_injective`, `det_hpol`; symbolic; exact]
With axes `(t_k, 1, 0)`,

    det(6×6) = −8 ξ3^4 (ξ1^2 + ξ2^2) Π_{i<j}(t_i − t_j)^2 Π_k (1 + t_k^2).

For distinct tilts the map is injective if and only if `ξ3 ≠ 0` and `(ξ1, ξ2) ≠ 0`. *Proof* (Lean):

1. The V channels vanish at three distinct points of the line `{z = 0}` of the projective plane, so
   `S_xx = S_xy = S_yy = 0`.
2. Then `q(e) = e_z (w·e)` with `w = (2S_xz, 2S_yz, S_zz)`.
3. The H channels give `h_{k,z}(w·h_k) = 0` with `h_{k,z} = (1 + t_k^2)ξ3 ≠ 0`, and
   `det[h1 h2 h3] = ξ3(ξ1^2 + ξ2^2)Π(t_i − t_j)`.

Exceptional kernels: for `ξ3 = 0`, `{sym(e_z w^T) : w ∈ R^3}` (rank 3; with the 45° channel also rank 3). For
`ξ ∥ e_z`, `{sym(e_z w^T) : w ⊥ e_z}` (rank 4).

**Theorem 4.3 (three tilts, H, V and 45°).** [paper; exact] Injective if and only if the planes
`Π_k = span(a_k, ξ) = d_k^⊥` are distinct, which for distinct in-plane axes means `ξ3 ≠ 0`. A quadratic form that
vanishes on three distinct planes through a line is divisible by three independent linear forms, so it is 0. With two
tilts the kernel is exactly `span K(ξ)` (rank 5).

**Theorem 4.4 (dichroic difference H − V only: five tilts needed and sufficient).** [paper + symbolic; exact] For a
unit in-plane axis `â(φ)`, the measured functional multiplied by `|h|^2 > 0` is

    G(φ) = q(ξ) − 2(â·ξ) ξ^T S â + (2(â·ξ)^2 − |ξ|^2) q(â).

As a function of the tilt angle it lies in `span{1, cos 2φ, sin 2φ, cos 4φ, sin 4φ}` [symbolic: exponents
`{0, ±2, ±4}`]. Samples at `k ≤ 5` distinct angles mod π are independent (Vandermonde in `e^{2iφ}`). The map from
traceless `S` to the five Fourier coefficients has determinant `3 ξ3^4 (ξ1^2 + ξ2^2)^3 / 128` [symbolic]. Hence:

- the rank is exactly `min(k, 5)` at every frequency with `ξ3 ≠ 0`, `(ξ1, ξ2) ≠ 0`;
- five distinct tilt axes determine the traceless part;
- fewer never do;
- more add nothing per frequency.

[exact: the 5-tilt determinant is a constant times `ξ3^4(ξ1^2 + ξ2^2)^3` on 40 random frequencies.]

**Theorem 4.5 (H − V and 45 − 135).** [paper; exact] The kernel (in Sym(3)) for three tilts is `span(I)` if and only
if the three planes `Π_k` are distinct (`ξ3 ≠ 0`). If `q|_{Π_k} = λ_k |·|^2` on all three, evaluation at `ξ̂ ∈ ∩Π_k`
makes the `λ_k` equal, and `q − λ|·|^2` vanishes on three planes. For two tilts the kernel is `span(I, K)`.

**XMCD row.** [paper; exact] The tilt series give `d_k·m̂(ξ)` with `d_k ∥ a_k × ξ ⊥ ξ`. The rank is `min(k, 2)` for
distinct rays, and the kernel always contains `ξ` (Theorem 1).

| channels per ray | k=1 | k=2 | k=3 | k=4 | k=5 | exceptional frequencies (k at the injectivity threshold) |
|---|---|---|---|---|---|---|
| H − V only (of 5) | 1 | 2 | 3 | 4 | 5 | `ξ3 = 0` or `ξ1 = ξ2 = 0` |
| (H − V, 45 − 135) (of 5) | 2 | 4 | 5 | 5 | 5 | `ξ3 = 0` |
| H and V separately (of 6) | 2 | 4 | 6 | 6 | 6 | `ξ3 = 0` (rank 3) or `ξ1 = ξ2 = 0` (rank 4) |
| H, V, 45 (of 6) | 3 | 5 | 6 | 6 | 6 | `ξ3 = 0` (rank 3) |
| XMCD (of 3) | 1 | 2 | 2 | 2 | 2 | always ≤ 2 |

These are exactly the lead's numbers. The exceptional sets are measure-zero, but the factor `ξ3^4` says that
frequencies near the sample plane are poorly conditioned in every scheme with tilt axes in the sample plane.
