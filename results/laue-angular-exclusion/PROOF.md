# Angular exclusion for cubic Laue indexing: proofs and certificates

claude-opus-5-5 at xhigh effort, 2026-11-29. Paper proofs are marked **[paper]**, results checked
in Lean are marked **[Lean]** with the theorem name in `Check.lean`, and computer-assisted results
are marked **[computed]**, with the soundness argument of section 5. Numbers marked **[searched]**
are lower bounds found by search, with no completeness claim.

## 0. Setting and notation

*Lines.* A line is a unit vector up to sign. For unit vectors u, v put
χ(u, v) = min(|u − v|, |u + v|), the chord distance of the two lines. If θ ∈ [0, π/2] is the angle
between the lines, χ = 2 sin(θ/2). "Within angle ε" means χ ≤ c_ε := 2 sin(ε/2). Distances to a
finite set are minima.

*Lists.* D_M is the set of primitive integer vectors h, up to sign, with H(h) ≤ M. For the P
list H(h) = h·h. For the F list H(h) = w(h)² h·h, where w = 1 if the entries of h have equal
parity and w = 2 otherwise, so the cutoff applies to the first allowed harmonic. Both lists are
invariant under the 24 proper signed permutations O. If M ≤ M′ then D_M ⊆ D_{M′}. We write p̂ for
p/|p|. For the F list, |h|² ≤ H(h).

*Rotations.* d(R, R′) is the rotation angle of R′ᵀR, in [0, π], so that
trace(R′ᵀR) = 1 + 2 cos d(R, R′). This is a bi-invariant metric on SO(3). Θ = O T O is the set of
the 96 rotations of coincidence index 3 (the twin relatives), with T the 60° rotation about [111]
(quaternion (3, 1, 1, 1)).

*Scores.* R is the relative rotation from candidate to true crystal coordinates. Then

    S_ε(R) = S_ε(R; M, M′) = #{p ∈ D_M : χ(R p̂, D_{M′}) ≤ c_ε},
    B_ε(M, M′, δ) = sup{S_ε(R) : d(R, O) ≥ δ},
    U_ε(M, M′, δ) = sup{S_ε(R) : d(R, O ∪ Θ) ≥ δ}.

*Symmetry.* For g₁, g₂ ∈ O, S_ε(g₁ R g₂) = S_ε(R). Indeed p ↦ g₂p permutes D_M, and g₁ permutes
D_{M′} and preserves χ. The distances d(·, O) and d(·, O ∪ Θ) are invariant under the same action,
because O Θ O = Θ.

*Separation constants* (all computed exactly from the integer lists):
- s(M, M′) = min χ(p, q) over p ∈ D_M and q ∈ D_{M′} with q ≠ p, written 2 sin(σ/2). Since
  |p × q| ≥ 1 for distinct primitive lines, sin σ ≥ 1/√(M M′).
- sep(M′) is the same minimum within D_{M′}.
- gap_X(M, M′) = min χ(X p̂, D_{M′}) over the p ∈ D_M that X does not map onto a line of D_{M′}.

## 1. The certificate theorems

**Observation model.** The observed lines Y are, in the true frame, each either within chord κ of a
line of D_{M′} (κ covers calibration, centroid error and strain) or one of at most b spurious lines
E. A candidate R scores #{p ∈ D_M : χ(R p̂, Y) ≤ c_ε}. We assume that distinct predicted lines are
farther apart than 2c_ε, which holds for all lists here (their minimum chord is about 1/M ≫ 2·10⁻³).

**Theorem 1.** Suppose the candidate's score exceeds k + b, where k is a table value.
(i) If k = B_{ε′}(M, M′, δ) with c_{ε′} = c_ε + κ, the candidate is within angle δ of the true
orientation up to cubic symmetry, that is, d(R, O) < δ.
(ii) If k = U_{ε′}(M, M′, δ), then d(R, O ∪ Θ) < δ: the candidate is within δ of the truth or of a
Σ3 twin relative.
(iii) Companion twin test. Let X ∈ Θ and η ∈ [0, π]. If d(R, X) ≤ η, then every p matched by R
satisfies χ(X p̂, D_{M′}) ≤ c_ε + κ + 2 sin(η/2). Consequently, suppose that for each of the four
twin classes at least b + 1 matched predictions p have χ(X p̂, D_{M′}) > c_ε + κ + 2 sin(δ/2) for
every X in the class. Then the alternative "within δ of a twin" in (ii) is excluded.

*Proof* **[Lean: `certificate`, `certificate_cubic`, `certificate_twin`, `twin_companion`]**.
Split the matched predictions into those matched by a genuine observation and those matched only by
spurious lines. A genuine observation y is within κ of a true line q. If χ(R p̂, y) ≤ c_ε, the
chord triangle inequality gives χ(R p̂, q) ≤ c_ε + κ, so these predictions number at most
S_{ε′}(R) ≤ k when R is far from the excluded set. A spurious line explains at most one prediction,
because two predictions within c_ε of the same line are within 2c_ε of each other. Hence the score
is at most k + b, a contradiction. For (iii), Lemma 2.1 below gives |R p̂ − X p̂| ≤ 2 sin(η/2), and
the triangle inequality concludes. In (iii) the four classes are needed because the set of lines
that a twin X = g₁ T g₂ maps onto true lines depends only on the coset T g₂. ∎

Missing spots only lower the score, so the tests stay valid. Whether they can pass is a separate
question, the attainability question of section 7.

## 2. Covering soundness

**Lemma 2.1 (trace form)** **[Lean: `disp_sq`, `disp_two`, `disp_le_two_sin`]**. For rotations
R, R₀ and every vector x,

    |R x − R₀ x|² ≤ (3 − trace(R₀ᵀ R)) |x|² = 4 sin²(d(R, R₀)/2) |x|².

So a rotation by angle at most r moves every unit vector, and hence every line, by chord at most
2 sin(r/2) ≤ r.

*Proof.* Put Q = R₀ᵀR and t = trace Q. The Cayley–Hamilton theorem in adjugate form,
adj Q = Q² − tQ + trace(adj Q)·1, holds for all 3×3 matrices. For a rotation adj Q = Qᵀ, so
Q² = tQ − t·1 + Qᵀ. The symmetric matrix K = Q + Qᵀ − (t − 1)·1 then satisfies K² = (3 − t)K, so
|Kx|² = (3 − t)(x·Kx). Diagonal entries of an orthogonal matrix are at most 1, so t ≤ 3. Therefore
x·Kx ≥ 0: if x·Kx < 0 then |Kx|² ≤ 0, so Kx = 0 and x·Kx = 0. Finally
(3 − t)|x|² − |Qx − x|² = (1 − t)|x|² + 2x·Qx = x·Kx ≥ 0, and |Rx − R₀x| = |Qx − x|. ∎

**Corollary 2.2 (score covering)** **[Lean: `score_cover`, `score_cover_angle`]**. If
d(R, R₀) ≤ r, then S_ε(R) ≤ #{p ∈ D_M : χ(R₀ p̂, D_{M′}) ≤ c_ε + 2 sin(r/2)}.

**Lemma 2.3 (Rodrigues boxes)** **[paper]**. Write a rotation as R(q) for a unit quaternion q, and
parametrize q by Rodrigues coordinates, q = f(p) = (1, p)/|(1, p)|. For unit quaternions q, q′ and
every vector x, |R(q)x − R(q′)x| ≤ 2 min(|q − q′|, |q + q′|)|x|. For p in the cube of half-width h
about p₀, |f(p) − f(p₀)| ≤ √3 h. Hence every rotation in the box moves every line by chord at most
2√3 h relative to the centre.

*Proof.* With x a pure quaternion, R(q)x = q x q̄ and
q x q̄ − q′ x q̄′ = (q − q′) x q̄ + q′ x (q̄ − q̄′). Norms are multiplicative and |q| = |q′| = 1. The
map f is the radial projection of the affine chart {1} × R³ onto the unit sphere. Its differential
has norm 1/|(1, p)| ≤ 1, so f is 1-Lipschitz on the convex box, and |p − p₀| ≤ √3 h. ∎

In the code, a box is the cube with centre (x, y, z)/den and half-width 5/den in Rodrigues
coordinates. Its displacement bound is 2√3·5/den, and the box's distance to the identity is bounded
through |p| ≤ |p₀| + √3h, because the rotation angle is 2 atan|p|.

## 3. Near a symmetry the score is a cap count

For a set L of lines, a unit axis n and an angle φ, put cap_L(n, φ) = #{p ∈ L : ∠(p, n) ≤ φ}, where
∠ is the line angle. Put C_L(φ) = max_n cap_L(n, φ) and C_M = C_{D_M}. Define φ*(ε, η) ∈ [0, π/2]
by sin φ* = min(1, sin(ε/2)/sin(η/2)).

**Theorem 3.1 (near-symmetry identity)** **[paper]**. Let g ∈ O and let Q be the rotation by angle
η about the unit axis n. If 2 sin(η/2) + c_ε < s(M, M′), then

    S_ε(g Q) = #{p ∈ D_M : sin(η/2) sin∠(p, n) ≤ sin(ε/2)} = cap_{D_M}(n, φ*(ε, η)).

*Proof.* For unit x, |Qx − x| = 2 sin(η/2)|x − (x·n)n| = 2 sin(η/2) sin∠(x, n). This is at most
2 sin(η/2) < √2, so it is also the line chord χ(Qx, x). Suppose p is matched to the true line q,
so χ(gQp̂, q) ≤ c_ε. Then χ(gp̂, q) ≤ χ(Qp̂, p̂) + c_ε < s(M, M′). Here gp ∈ D_M ⊆ D_{M′}, and the
separation constant is O-invariant, so q = gp. The match therefore holds exactly when
χ(Qp̂, p̂) ≤ c_ε. ∎

**Corollary 3.2 (crossover).** (a) If δ ≤ ε, then B_ε(δ) = U_ε(δ) = |D_M|: a rotation by δ about
any axis moves every line by at most c_ε. This needs no separation hypothesis. (b) Put
η₁ = 2 arcsin((s(M, M′) − c_ε)/2). For δ < η₁, the supremum of S_ε over rotations at distance in
[δ, η₁) from O equals C_M(φ*(ε, δ)), because the identity is decreasing in η. Consequently

    B_ε(δ) = max(C_M(φ*(ε, δ)), F^B_ε),    U_ε(δ) = max(C_M(φ*(ε, δ)), F^U_ε)    (δ < η₁),

where F^B_ε is the supremum over d(R, O) ≥ η₁, and F^U_ε the supremum over the rotations outside
the η₁-neighbourhood of O and the η₁ᵀ-neighbourhood of Θ, with η₁ᵀ the analogue of η₁ in Corollary
3.3. For δ ≥ η₁ the same far suprema are upper bounds. The lower bound C_M(φ*) holds for every δ:
the rotation by δ about the best axis is a witness. In words, the δ-dependence of the threshold
enters only through a cap count, and only for δ within a small multiple of ε.

**Corollary 3.3 (near a twin).** Let X ∈ Θ, and let A(X) = {p ∈ D_M : X p̂ ∈ D_{M′}} be its exact
match set. If 2 sin(η/2) + c_ε < min(sep(M′), gap_X), then S_ε(XQ) = cap_{A(X)}(n, φ*(ε, η)). This
is at most C_M(φ*(ε, η)), so near the twins U is never larger than the near-identity cap term. The
proof is that of Theorem 3.1, with Xp̂ in place of gp̂.

**Proposition 3.4 (bound valid for every angle)** **[paper]**. With
N(η, ε) = #{p ∈ D_M : some q ∈ D_{M′}, q ≠ p, has χ(p, q) ≤ 2 sin(η/2) + c_ε},

    S_ε(gQ) ≤ C_M(φ*(ε, η)) + N(η, ε)    for every angle η.

*Proof.* A matched p that lies outside the cap is matched to some q ≠ p, and
χ(p, q) ≤ 2 sin(η/2) + c_ε. ∎

N vanishes below the separation scale σ and grows to |D_M| when η + ε is comparable to the typical
neighbour distance (about |D_{M′}|^(−1/2)). That is why the far region needs computation.

## 4. Cap counts

**Lemma 4.1 (two lines)** **[paper]**. If 0 < φ < π/4 and M sin(2φ) < 1, then C_M(φ) = 1.
*Proof.* Two lines in one cap of radius φ are within angle 2φ of each other. Distinct primitive
lines satisfy sin∠(h, h′) = |h × h′|/(|h||h′|) ≥ 1/M. ∎

So near-identity rotations score 1 once δ exceeds about 2Mε.

**Lemma 4.2 (explicit lattice bound)** **[paper]**. For 0 ≤ φ ≤ π/2, L = √M and t = √3/2,

    C_M(φ) ≤ (2π/3)(L + t)³(1 − cos φ) + π t sin φ (L + t)² + 2π t² L + (2π/3)t³ − 1/2.

*Proof.* A line of D_M within φ of n gives two lattice points ±h in the double cone
K = {x : |x| ≤ L, ∠(x, ±n) ≤ φ}, which also contains 0. The cubes x + [−½, ½]³ are disjoint and
lie in the t-neighbourhood K_t, so 2C + 1 ≤ vol K_t. Write K = K₊ ∪ K₋ for the two nappes; both
t-neighbourhoods contain the ball B_t. A point y within t of K₊ has |y| ≤ L + t, and either
|y| ≤ t or its angle to n is at most φ + arcsin(t/|y|). Integrate over spheres, using
1 − cos(φ + α) ≤ (1 − cos φ) + sin²α + sin φ sin α for φ, α ∈ [0, π/2], with sin α = t/r:
vol (K₊)_t ≤ vol B_t + I, where I is at most the sum of the first three terms above. Then
vol K_t ≤ 2(vol B_t + I) − vol B_t. ∎

The leading term is exact up to the primitivity factor ζ(3) ≈ 1.2: by Davenport's lemma on lattice
points, together with Möbius inversion over d ≤ √M, the number of primitive lines in a cap is
(2π/(3ζ(3))) M^(3/2) (1 − cos φ) + O(M), uniformly in n and φ. With |D_M| obtained at φ = π/2,

    C_M(φ)/|D_M| → 1 − cos φ    uniformly in φ (P lists; for F, apply this to each parity class).

**Corollary 4.3 (asymptotic crossover)** **[paper]**. Fix M and M′ and let ε → 0 with δ = λε,
λ > 1. Then φ* decreases to φ_λ = arcsin(1/λ). The far supremum tends to the exact wrong-orientation
maximum B(M, M′) of the earlier result: for ε < 1/(4K⁴), K = max(M, M′), tolerant matches force an
exact rotation (section 6 of the two-cutoff proof). Hence lim B_ε(λε) = max(C_M(φ_λ), B(M, M′)).
The angular exclusion threshold equals the exact threshold once λ ≥ λ_c = 1/sin φ_c, where
φ_c = sup{φ : C_M(φ) ≤ B(M, M′)}. Because B(M, M′) is at least the twin score, whose fraction tends
to L₃(ρ) = 4/13 + ρ^(3/2)/39 for M′/M → ρ ≤ 9, Proposition 4.2's limit gives

    limsup λ_c ≤ 1/sin(arccos(1 − L₃(ρ)))  (= 3/√5 ≈ 1.342 at ρ = 1, ≈ 1.27 at ρ = 2),

and the twin-excluded analogue, with L₅(ρ) = 6/31 + ρ^(3/2)/155, gives ≤ 5/3 at ρ = 1 and ≈ 1.62 at
ρ = 2. The finite values are in section 6.

## 5. Certified computation of the far suprema

**Domain.** By the O × O invariance, one may assume R is the representative of its right coset
closest to the identity. Its Rodrigues vector then lies in the cube [−5/12, 5/12]³, because
|q_i/q₀| ≤ √2 − 1 < 5/12 (two-cutoff proof, section 5). The left action of O on right cosets is
conjugation, R O ↦ g R g⁻¹ O, which acts on Rodrigues vectors by the proper signed permutation g.
So one may further assume p₁ ≥ p₂ ≥ |p₃|, with p₁, p₂ ≥ 0. The resulting domain has volume 1/24 of
the cube. Coverage was also tested on 3,000 random rotations (all reduced into the domain).

**Exclusion zones.** A box is discarded only if it lies entirely inside the η₁-ball about the
identity (|p₀| + √3h < tan(η₁/2)). For U it may also lie entirely inside the η₁ᵀ-ball about Θ: with
ψ₀ the quaternion angle from the centre to the nearest of the 192 twin quaternions, the test is
ψ₀ + 2 arcsin(√3h/2) < η₁ᵀ/2. Theorem 3.1 and Corollary 3.3 handle these zones.

**Box bound.** For a box with centre rotation R₀ and half-width h, Corollary 2.2 with Lemma 2.3
gives S_ε(R) ≤ #{p : χ(R₀ p̂, D_{M′}) ≤ c_ε + 2√3h + 10⁻⁹} for every R in the box. If this is at most
the target τ, the box is certified. Otherwise it is split into 8 boxes, down to half-width 5/(12·2¹³).

**Arithmetic.** Box centres are rational quaternions (den, x, y, z) with integer entries. The bound
is evaluated in IEEE double precision, with nearest-neighbour distances from a k-d tree, and the
threshold is enlarged by 10⁻⁹. Every quantity involved is a dot product or norm of vectors with
entries of size at most 1, and its rounding error is below 10⁻¹⁴. The margin therefore makes each
test outward (it can only over-count), so the certificate is sound under this floating-point error
bound. It is not an interval-arithmetic proof; see the README for the precise status.

**Lower bounds.** These are exact. The twin (3, 1, 1, 1) and Σ5 (2, 1, 0, 0) scores are recomputed
in integer arithmetic. Near-identity witnesses are an integer axis n together with the rotation by
exactly δ about n; each counted line is checked by the rational inequality
(p·n)² ≥ (1 − s_lo²)|p|²|n|². Here s_lo is a rational lower bound for sin(ε/2)/sin(δ/2), obtained
from the Taylor bounds x − x³/6 ≤ sin x ≤ x − x³/6 + x⁵/120 and π ∈ [3.14159265358979,
3.14159265358980].

**Cap counts.** For each (list, ε, δ), the value C_M(φ*) is certified as follows. (a) An exact
rational witness axis, found at a vertex of the arrangement of cap boundaries and pushed into the
lens of its two defining caps, gives the lower bound. (b) A covering of the sphere of axes by
cube-map squares gives the upper bound: a square of half-width h about n₀ moves the axis by angle at
most 2 arcsin(h/√2), so count the lines within φ_hi + that angle (cosine margin 10⁻⁹), where φ_hi
uses a rational upper bound for the sine ratio. The covering certified the witness value in all 60
cells.

## 6. Spherical results

The far suprema at ε = 10⁻³ were certified equal to the exact values for all 16 (list, cutoff,
mode) combinations. F^B_ε = T, the exact twin score, and F^U_ε = U₅, the exact Σ5 score. Both are
attained by exact rotations at distance at least 5° from O and Θ: the twin is at 60° from O, and Σ5
is at 36.9° from O and more than 5° from Θ. By monotonicity in ε the same holds for every
ε ≤ 10⁻³. Hence, with C = C_M(φ*(ε, δ)):

    B_ε(M, M′, δ) = max(C, T),    U_ε(M, M′, δ) = max(C, U₅),

and C = |D_M| when δ ≤ ε. The tables are in the README. All 120 cells are certified. In every cell
δ < η₁ (where Corollary 3.2 applies), or C = 1, or the far certificate covers it directly.

## 7. Detector version

**Model.** This is the geometry of the two-cutoff result: beam along +x; detector the square
|x|, |y| ≤ 205 mm in the plane z = 510 mm; band 7 to 30 keV; F lattices with a = 3.52, 3.61, 4.05,
5.43 Å; predicted list D_50 (133 lines). The true orientation G_t (crystal to laboratory) is
arbitrary. A true line k is observed when the ray t = e_x − 2v_x v of its laboratory normal
v = G_t k̂ hits the square and some allowed harmonic lies in the band. With E_max/E_min > 2 the
second condition is equivalent to H(k) ≤ M′(v) := (2aE_max|v_x|/12.398)². Every line of D_50 meets
it whenever its ray hits the detector, because M′(v) ≥ 90 there. The candidate G_c scores
#{p ∈ D_50 : some observed laboratory line is within angle ε of G_c p̂}. No requirement is placed on
the candidate's own predicted visibility; this can only raise wrong scores. The relative rotation
is R = G_t⁻¹ G_c. The detector quantities B^det_ε(δ) and U^det_ε(δ) are the suprema over all G_t
and all G_c with d(R, O) ≥ δ, respectively d(R, O ∪ Θ) ≥ δ. So they are worst cases over true
orientations.

**Near the truth.** Theorem 3.1 holds verbatim, with D_{M′} replaced by the envelope list
D_{M′env}, M′env = ⌊(2aE_max/12.398)²(1 + sin α)/2⌋ (199, 209, 263, 474), and with "matched"
restricted to lines visible for the truth. The near-identity term is therefore C^det(φ*), the
largest number of simultaneously visible lines in one cap of radius φ*. The 9-line pose of the
two-cutoff result (quaternion (24576, 7235, 4685, −8625), the same 9 lines for all four lattices)
has its 9 visible lines inside a cap of radius 16.90°. So C^det(φ) = 9 for φ ≥ 16.90°. This is the
maximum, since no pose shows more than 9 lines (re-run of the two-cutoff interval cover). Hence
B^det = U^det = 9 whenever sin(ε/2)/sin(δ/2) ≥ sin 16.90°, that is for δ ≤ 3.44ε. In that regime no
score can certify anything, whatever the threshold.

**Decoupling.** If G_c p̂ is within c_ε of an observed laboratory line y = G_t k̂, then
χ(R p̂, k̂) ≤ c_ε and G_c p̂ is within c_ε of the aperture region W of normals. So

    S^det(G_c; G_t) ≤ fit_{W, c_ε}(A_ε(R)),

where A_ε(R) = {p : χ(R p̂, D_{M′env}) ≤ c_ε}, with each p tagged by the least height h(p) of a true
line within c_ε. Here fit(X) = max over rotations G of #{p ∈ X : G p̂ is within c_ε of the part of
W where M′(v) ≥ h(p)}. The supremum over G_t is absorbed into fit, because G_t = G_c R⁻¹ is
determined by G_c. For R in a box about R₀, A_ε(R) ⊆ A_{c_ε + 2√3h}(R₀), and heights can only
decrease, so the box bound is fit(A_{c_ε+2√3h}(R₀)). This bound is invariant under O × O,
by the same relabelling argument as in section 0.

**Bounds on fit.** These are applied in order. (1) |X|. (2) The largest clique of X in the graph
joining lines with |p̂·p̂′| ≥ cos_min − 2c_ε − 10⁻⁹, where cos_min = 0.79878… is an outward-rounded
lower bound for |v·v′| over pairs of aperture normals (two-cutoff proof, section 5): two lines
visible together are that close. (3) A branch and bound over candidate poses G. It covers SO(3) by
the Rodrigues cube times the 24 cubic rotations, which are applied to X. A pose box of half-width h
moves normals by chord at most 2√3h. The ray moves by at most twice the normal's displacement,
since a composition of two plane reflections rotates by twice the dihedral angle. So a line can be
visible somewhere in the box only if the centre ray satisfies each detector half-space and the
energy constraint t_x ≤ 1 − 12.398² h(p)/(2a²E_max²), each enlarged by
|ℓ|·2(c_ε + 2√3h) + 10⁻⁹. Unresolved pose boxes at the depth cap count as failures.

**Validation of the fit bound.** For the twin's match set, step (3) gives 5, 5, 6 and 7 (Ni, Cu, Al,
Si) at ε = 10⁻⁷ and at ε = 10⁻³. These equal the sharp physical twin maxima of the two-cutoff
result. So on the twin the relaxation loses nothing.

**Near the twins.** Corollary 3.3 holds in the same way. With the envelope list, the near-twin
identity needs 2 sin(η/2) + c_ε < min(sep(M′env), gap_T). The separations are 1.039° (Ni, Cu),
0.802° (Al) and 0.384° (Si). The twin gaps are 0.602°, and for Si the twin maps all 133 lines onto
envelope lines. This gives η₂ = 0.545°, 0.585°, 0.597° for Ni, Cu, Al at ε = 10⁻³, 3·10⁻⁴, 10⁻⁴,
and 0.327°, 0.367°, 0.378° for Si. On [δ, η₂) a near-twin rotation scores at most C^det(φ*(ε, δ)),
which never exceeds the near-identity term.

**Results** **[computed]**, with the soundness argument above.

- *Twins included*, at ε = 10⁻³ outside the near-identity zone: the bounds 5, 5, 6, 7 for Ni, Cu,
  Al, Si are certified (118k to 248k boxes, 14 to 61 s).
- *Twins excluded*:
  - Ni, Cu, Al: 4, certified at ε = 10⁻³ with twin zone 0.5° < η₂.
  - Si: 5, certified at ε = 10⁻³ with twin zone 0.5°, and 4 at ε = 3·10⁻⁴ with twin zone 0.3668°.
- *Witnesses.* Exact physical witnesses attain 5, 5, 6, 7 (the twin poses of the two-cutoff run)
  and 4 (Σ5, quaternion (2, 1, 0, 0), poses in `verify.py`).

Hence, for every grid cell with δ > 3.44ε:
- B^det = 5, 5, 6, 7;
- U^det = 4 for Ni, Cu, Al, and 4 for Si at ε ≤ 3·10⁻⁴;
- U^det for Si at ε = 10⁻³ lies in [4, 5].

The near-identity cap terms in those cells are C^det ≤ C_50(φ*) ≤ 4, so they never decide a value.
The cells with δ ≤ 3.44ε are (10⁻³, 0.05°), (10⁻³, 0.1°) and (3·10⁻⁴, 0.05°); there
B^det = U^det = 9, the maximum possible.

**Companion test on the detector.** A matched spot y rules out the twin T_d as the explanation if
no true line within c_ε + κ + 2 sin(δ/2) of T_d p̂ has height at most M′(y). For Ni at M = 50, the
twin maps only 70 of the 133 predicted lines onto envelope lines, so a correct candidate typically
shows such discriminating spots. For Si the twin maps all 133 lines into the envelope, and only the
direction-dependent energy cutoff M′(y) can discriminate.

## 8. Link to the strain error bar

**Proposition 8.1 (correct indexing)** **[Lean: `matched_index`]**. Suppose d(R, g) ≤ δ for some
g ∈ O, and the prediction p is matched within c_ε + κ to a true line q. If
2 sin(δ/2) + c_ε + κ < s(M, M′), then q is the line of g p.

*Proof.* By Lemma 2.1, |R p̂ − g p̂| ≤ 2 sin(δ/2). By the triangle inequality,
χ(g p̂, q) ≤ 2 sin(δ/2) + c_ε + κ < s(M, M′), so q = gp. ∎

**Combined statement.** Take b = 0 and suppose the candidate's score exceeds B_{ε′}(δ), with
2 sin(δ/2) + c_ε + κ < s(M, M′) (in angles, roughly δ + ε + κ < σ). Then every matched spot is the
reflection with Miller index g p. These are exactly the indexed spots required by the strain error
bar `XrayMath.LaueError.minimum`, which is proved in the repository. Its remaining hypotheses are
the angular caps θ_i of the observed lines about the true deformed lines, which already include κ,
and a certified lower singular value s. The angular caps play the role of κ here.

With b > 0 spurious lines, up to b matched spots may be spurious, and nothing in the score
identifies them. The strain fit then needs either b = 0 or a robust fit.

Values of σ: P (20,20) 4.40°, (20,40) 2.73°, (50,50) 1.33°, (50,100) 1.005°; F (20,20) 13.26°,
(20,40) 6.21°, (50,50) 5.05°, (50,100) 3.00°; detector envelopes (F, M = 50) 1.976° (Ni, Cu), 1.670°
(Al), 1.157° (Si). With ε = 10⁻³ rad and κ = 0, correct indexing is guaranteed for δ up to about
0.9° (P 50/100), 2.9° (F 50/100) and 1.1° (Si detector).

## 9. Lean coverage

`Check.lean` is standalone (`import Mathlib` only). The correspondence with this document is:

- `disp_sq`, `disp_two`, `disp_le_two_sin`: Lemma 2.1 (via `K_sq`: K² = (3 − trace Q)K);
- `score_cover`, `score_cover_angle`: Corollary 2.2;
- `certificate`, `certificate_cubic`, `certificate_twin`: Theorem 1 (i), (ii), with the table value
  as an explicit hypothesis `tab`;
- `twin_companion`: Theorem 1 (iii);
- `matched_index`: Proposition 8.1.

The small fully proved instance is `axes_table`, the list of the three cubic axes with tolerance
chord c, c² < 1/2. Any rotation matching two axes is within trace distance 3c² of a cubic rotation
(`axes_instance`), so B ≤ 1 as soon as 1 + 2 cos δ < 3 − 3c², that is 4 sin²(δ/2) > 3c². The sharp
condition, by Theorem 3.1, is sin(δ/2) > √2 sin(ε/2); the Lean constant 3 instead of 2 comes from a
cruder estimate of the third diagonal entry. The finite signed-permutation facts are checked by
`decide +kernel`.

Not in Lean:
- Lemma 2.3 (Rodrigues boxes);
- Theorem 3.1;
- the domain reduction;
- the detector decoupling;
- the asymptotics;
- every numerical table, cap count, far supremum and detector bound. These rest on `verify.py`
  and on the soundness arguments of sections 5 and 7.
