# Planar lattice covariograms: proofs (claude-opus-5-5 attempt)

This attempt was made by **claude-opus-5-5 at xhigh reasoning effort** on 2026-11-29. It is a paper proof
(unverified) except where a statement is marked as kernel-checked in `CheckOpus.lean` or computed in
`verify_opus.py`. Nothing here has been reviewed by the coordinator.

Contents.

| § | statement | status |
|---|-----------|--------|
| 1 | Setup: Rosenblatt–Seymour factorization, Newton polygons, face lemmas | standard facts, short proofs given |
| 2 | **Theorem 1** (six unbalanced directions). Lattice polygons with at most five edges are determined; hexagonal pairs reduce to two triangles | boundary part as in the earlier census filter; corollary, factor refinement and hexagon reduction new as far as found; paper proof |
| 3 | **Theorem 2** (two-line factor ⇒ constructible) = review of `WIDTH-ONE.md` | earlier draft, checked line by line: correct |
| 4 | **Theorem 3** (lattice width ≤ 4 ⇒ constructible) = review of `WIDTH-FOUR.md` | earlier draft: correct after one added sign step; finite core kernel-checked |
| 5 | **Theorem 4** (mirror lemma for a balanced height-two factor, any partner height) | new; paper proof, tested on data |
| 6 | What is left, precisely | — |

The problem (Averkov–Langfeld 2012, Question 2.4; 2016, Problem 2.5; see `NOTES-opus.md` for the exact
wording at the source): must every nontrivially homometric pair of planar lattice-convex sets be
geometrically constructible, i.e. of the form `A = S ⊕ T`, `B = S ⊕ (−T)` up to translation?

---

## 1. Setup

**Sets and polynomials.** A finite `A ⊂ ℤ²` is *lattice-convex* if `A = conv(A) ∩ ℤ²`. Write `A` also for
its generating Laurent polynomial `Σ_{a∈A} x^{a₁} y^{a₂} ∈ ℤ[x^{±1}, y^{±1}]`, and `F*(x,y) = F(1/x,1/y)`.
The covariogram `g_A(u) = |A ∩ (A+u)|` is the coefficient list of `A·A*`, so `g_A = g_B` iff `AA* = BB*`.
*Trivial* means `B = A + t` or `B = −A + t`; *constructible* means `A = S ⊕ T`, `B = t + S ⊕ (−T)` with
finite `S, T ⊂ ℤ²` (the lead's integral form of the 2016 definition; the earlier README shows the two forms
agree). In polynomial terms: the pair is constructible iff there are 0/1 Laurent polynomials `S, T` with
`A = S·T` and `B = (monomial)·S·T*`; a 0/1 product of 0/1 polynomials is exactly a direct sum.
Collinear lattice-convex sets are full arithmetic progressions, hence centrally symmetric, hence determined
(Averkov 2009, as cited in the 2016 paper); from now on `A, B` are full-dimensional.

**Factorization (Rosenblatt–Seymour, quoted in AL2012 §2).** If `AA* = BB*`, put `G = gcd(A,B)`,
`A = F·G`, `B = F'·G` with `gcd(F,F') = 1`. Then `FF* = F'F'*`, so `F | F'F'*` and `F | F'*`; symmetrically
`F'* | F`, so `F' = ±x^α y^β F*`. Thus every homometric pair has the form
`A = FG`, `B = ±x^α y^β F*G` with `F, G ∈ ℤ[x^{±1},y^{±1}]`. Call `F` the *flipped* and `G` the *common*
factor. Replacing `B` by `−B` (allowed: trivial changes) exchanges the roles: `−B ~ F G*`.

**Newton polygons.** `Newt(FG) = Newt(F) + Newt(G)` and, for every direction `u`, the face polynomial of a
product is the product of the face polynomials (the extreme terms in direction `u` cannot cancel). Write
`P = Newt(F)`, `Q = Newt(G)`. Then `conv(A) = P + Q` and `conv(B) = −P + Q` up to translation. If `P` is
centrally symmetric then `conv(B)` is a translate of `conv(A)`, so `B` (the lattice points of its hull) is a
translate of `A`; if `Q` is centrally symmetric, `B` is a translate of `−A`. **In a nontrivial pair neither
`P` nor `Q` is centrally symmetric** (in particular both are two-dimensional).

For a lattice polygon `R` and a primitive `u ∈ ℤ²` let `r_u` be the lattice length of the face of `R` with
outer normal `u` (0 for a vertex). For `A` write `a_u` for `conv(A)`'s face, so `a_u = p_u + q_u`.

**Lemma 1.1 (faces).** Every face polynomial of a lattice-convex `A` is a monomial times
`k = 1 + t + … + t^{k−1}`, `t` the monomial of the primitive edge vector. Hence every face polynomial
of any factor `F` of `A` is `± (monomial)·∏ Φ_d(t)` with `d ≥ 2`: it is palindromic
(`t^{deg}·h(1/t) = h`) and takes a nonzero value at `t = 1`.

*Proof.* The face of `A` in direction `u` is `conv(A)`'s face intersected with `ℤ²`, a full lattice segment.
`[k] = ∏_{d|k, d>1} Φ_d`, and divisors in the factorial ring `ℤ[t^{±1}]` are products of these up to units.
`Φ_d` is palindromic for `d ≥ 2` and `Φ_d(1) ∈ {1, p}`. □

**Lemma 1.2 (extreme lags).** For lattice-convex `A` and primitive `u`, `g_A` determines the unordered pair
`{a_u, a_{−u}}`.

*Proof.* On the face of `D = A − A` with normal `u`, `g_A` is the cross-correlation of the two opposite
faces of `A`, two full lattice segments in the same direction with `a_u + 1` and `a_{−u} + 1` points. That
cross-correlation is a trapezoid supported on `a_u + a_{−u} + 1` points with maximum `min(a_u,a_{−u}) + 1`. □

**Lemma 1.3 (one factor is balanced in each direction).** Let `A = FG`, `B ~ F*G` be lattice-convex. For
every primitive `u`, either `p_u = p_{−u}` and the two `u`-faces of `F` coincide up to sign and a monomial,
or `q_u = q_{−u}` and the two `u`-faces of `G` coincide up to sign and a monomial.

*Proof.* Faces: `A_{−u} = F_{−u}G_{−u}`, `A_u = F_uG_u`, `B_{−u} ~ (F*)_{−u}G_{−u}`, `B_u ~ (F*)_uG_u`, and
`(F*)_{−u} = (F_u)*` is a unit times `F_u` by Lemma 1.1. By Lemma 1.2 either `|A_{−u}| = |B_{−u}|`, and then
the two intervals `A_{−u}`, `B_{−u}` are equal up to translation, giving `F_{−u}G_{−u} ~ F_uG_{−u}`, so
`F_{−u} ~ F_u`; or `|A_{−u}| = |B_u|` and `|A_u| = |B_{−u}|`, giving `F_{−u}G_{−u} ~ F_{−u}G_u`, so
`G_{−u} ~ G_u`. Equal polynomials have equal degree, i.e. equal lattice length. □

Lemma 1.3 is the polynomial form of an observation in the earlier `WIDTH-FOUR.md` (normal form), stated
there for one direction.

---

## 2. Theorem 1: six unbalanced directions

For lattice-convex `A` call an unoriented primitive direction class `{u, −u}` *unbalanced* if
`a_u ≠ a_{−u}`, and let `D_A` be the set of unbalanced classes. Choose for each class a primitive edge
vector `e` (the face with outer normal `u` runs along `e` counterclockwise, the opposite face along `−e`).
Closure of the boundary of `conv(A)` gives `Σ_{classes} (a_u − a_{−u}) e = 0`, and only classes in `D_A`
contribute.

**Theorem 1.** Let `A, B` be lattice-convex with `g_A = g_B`, and nontrivially homometric. Then:

1. `D_A = D_B` and the lengths in each class agree up to order;
2. the set `X ⊂ D_A` of classes in which `B` has the two lengths of `A` in the opposite order is a proper
   nonempty subset with `Σ_{X} (a_u − a_{−u}) e = 0`; so is its complement;
3. `|X| ≥ 3` and `|D_A \ X| ≥ 3`; in particular `|D_A| ≥ 6` and `conv(A)` has at least six edges.
4. With `A = FG`, `B ~ F*G` as in §1, `X` is exactly the set `D_P` of classes in which `P = Newt(F)` is
   unbalanced (orienting `B` as `F*G`), its complement is `D_Q`, and `D_A = D_P ⊔ D_Q`.

*Proof.* (1) is Lemma 1.2. For (2): in every class of `D_A`, `B`'s two faces have the lengths of `A`'s, in
the same or the opposite order; in balanced classes the order is immaterial. So the edge vectors of
`conv(B)` are those of `conv(A)` with the classes in `X` reversed. Closure of `conv(B)` minus closure of
`conv(A)` gives `2 Σ_X (a_u − a_{−u}) e = 0`. A convex polygon is determined up to translation by the
multiset of its edge vectors (sort by angle); if `X = ∅` then `conv(B)` is a translate of `conv(A)` and
`B` (its lattice points) a translate of `A`; if `X = D_A` then `conv(B)` is a translate of `−conv(A)`.
Both are excluded, so `X` is proper and nonempty; the complement is zero-sum because the full sum is.
(3): a nonempty family of pairwise non-parallel nonzero vectors with nonzero coefficients summing to zero
has at least three members (one vector alone is not zero; two would be parallel). (4): by Lemma 1.3 every
class lies in at most one of `D_P`, `D_Q`, and `a_u − a_{−u} = (p_u − p_{−u}) + (q_u − q_{−u})`; so
`D_A = D_P ⊔ D_Q`. `conv(B) = −P + Q` has `b_u = p_{−u} + q_u`, which reverses exactly the classes of
`D_P`. □

*Credit.* Parts (1)–(3) are the boundary argument that the earlier census used as a pruning filter (its
NOTES, "Large-layer pruning"); (1) is also contained in AL2012 Lemma 3.1. Part (4), the corollary below
and Proposition 2.1 are not in the sources I read (AL2012, AL2016, Bianchi's survey §6).

**Corollary 1.** A lattice-convex set whose convex hull has at most five edges (every lattice triangle,
quadrilateral and pentagon), or more generally fewer than six unbalanced classes, is determined by its
covariogram up to translation and point reflection within lattice-convex sets. A hexagonal hull admits a
nontrivial partner only if it has no two parallel edges and its six edge vectors split into two triples
each summing to zero.

This answers, for these classes, the "uniqueness" side of the question; the brief listed "all lattice
triangles and quadrilaterals" as a target class.

**Remark (area identity).** `|A| = |B|` and Pick's formula (equal boundary counts by (1)) give
`area(P+Q) = area(Q−P)`, i.e. the mixed areas satisfy `V(P,Q) = V(−P,Q)`. This was the "exact area test"
of the earlier census; it is a consequence, not an extra hypothesis.

**Proposition 2.1 (hexagonal hulls).** Let `(A,B)` be nontrivial with `conv(A)` a hexagon, `A = FG`,
`B ~ F*G`. Then

1. `P = Newt(F)` and `Q = Newt(G)` are lattice triangles with no edge of one parallel to an edge of the
   other, `conv(A) = P + Q` and `conv(B) = Q − P` up to translation;
2. after a common sign change, every coefficient of `F` at a lattice point of `∂P` and every coefficient of
   `G` at a lattice point of `∂Q` equals 1;
3. if neither `P` nor `Q` has an interior lattice point, the pair is constructible with
   `T = P ∩ ℤ²`, `S = Q ∩ ℤ²`; if `P` or `Q` has lattice width one, it is constructible (Theorem 2).

*Proof.* By Corollary 1 the six edges are in six classes, one edge each. `P` is a Minkowski summand of
`conv(A)`, so `p_u ≤ a_u` for all `u`. For a class in `D_Q`, `p_u = p_{−u}` and one of `a_u, a_{−u}` is
zero, so `p_u = p_{−u} = 0`; likewise `q = 0` on `D_P`. Hence `P` has edges only in the three classes of
`D_P`, with `p_u = a_u`, and is the triangle formed by those three edge vectors; the same for `Q`; this is
(1). For (2): if `u ∈ D_P` with `a_u > 0`, the face `G_u` is a single vertex term `c·x^w`, and
`A_u = F_u·c x^w` is the full 0/1 edge, so `c = ±1` and all coefficients of `F` on that closed edge equal
`c`. Adjacent edges share vertices, so `F` has one sign `ε` on `∂P`, and `G` likewise one sign `ε'` on
`∂Q`; the coefficient of `A` at a vertex is `εε' = 1`. (3): with no interior points `F = 1_{P∩ℤ²}` and
`G = 1_{Q∩ℤ²}` are 0/1 and their product is 0/1, so the sum is direct, and `B ~ F*G` is its flip. The width
one case is Theorem 2 (§3). □

The hexagon search (`NOTES-opus.md`, `hexagon-opus.tsv`) enumerated **all** pairs of lattice triangles with
`|(P+Q) ∩ ℤ²| ≤ 200`; the only homometric ones have `P` unimodular and `Q` a dilate of a triangle of
normalized area 3: the published family with `k = 1`. So every nontrivial pair with a hexagonal hull and at
most 200 points is constructible and belongs to Averkov–Langfeld's Example 1.2 (a computation, not a proof).

---

## 3. Theorem 2: a two-line factor (review of `WIDTH-ONE.md`)

**Theorem 2** (earlier draft, restated). Let `A = FG`, `B ~ F*G` be lattice-convex and nontrivial. If the
support of `F` (or of `G`) lies on two parallel lattice lines, the pair is constructible, with a dense
two-row tile `T` whose rows have `m` and `n` points.

**Verdict.** I checked every step of `WIDTH-ONE.md` and found it correct. The points a referee should look
at, with my check:

* *Normalization.* `F = p(x) + q(x)y` after a unimodular change of basis and a shear; bottom rows give
  `pc = [m]`, `rev(q)c = [n]`; Lemma 1.1 gives `rev(p) = p`, `rev(q) = q`, so the aligned reciprocal is
  `q + x^{n−m} p y`. The overall sign: write `qc = σ[n]`; if `σ = −1` then `|A| = (m−n)R(1,1)` and
  `|B| = (n−m)R(1,1)`, which cannot both equal the same positive number. The draft's "evaluation at (1,1)"
  is exactly this.
* *Key identity.* `[n]² − x^{n−m}[m]² = [n−m][n+m]` (multiply by `(1−x)²`). Checked.
* *Induction step.* With the previous row `D = x^t(1 + x^M + … + x^{(k−1)M})`, `M = m+n`:
  `[n]I = [m]J + [e][kM]`, all terms nonnegative. The support argument forces `I ⊇ [0, kM−m−1]`; reading the
  top coefficients `1, 2, …` of `[n]I` and `[m]J` from a common right end shows the right end of `I` is
  `kM−m−1` or `kM−1`, and likewise the left end is `0` or `−m`. Subtracting the `k` blocks of `[n]D`
  leaves blocks of length `m` at positions `iM + n` for a contiguous range of `i`, so the next row of
  `R = G/c` is again a 0/1 progression of step `M` (possibly empty). Checked, including the case `D = 0`
  (then `[n]I = [m]J` forces `|I| = m`, `|J| = n`).
* *Two lines at distance `g`.* Split `G` by the residue of the row index mod `g`; each coset satisfies the
  width-one identity in the coordinates `(x, y^g)`, and the ratio `p/q = [m]/[n]` fixes `m, n` for all
  cosets because `m/n = p(1)/q(1)` and `m − n = deg p − deg q`. Checked.

Only interval rows in the chosen direction are used, so Theorem 2 holds for pairs of sets that are
"horizontally convex" in that direction. Combined with AL2012 Theorem 2.5 / Corollary 2.6, a nontrivial pair
whose flipped factor has lattice width one (adjacent lines) lies in the published family.

---

## 4. Theorem 3: lattice width at most four (review of `WIDTH-FOUR.md`)

**Theorem 3** (earlier draft). Every nontrivially homometric pair of planar lattice-convex sets of lattice
width at most four is constructible.

**Reduction.** Heights of `F` and `G` in a direction of minimal width add up. A height-zero factor is a
face of itself, so it is palindromic by Lemma 1.1 and the pair is trivial. A height-one factor is
Theorem 2. Width ≤ 3 always leaves a height ≤ 1 factor; width 4 leaves only the split 2+2.

**The 2+2 split.** Both factors have height 2, so by Lemma 1.3 (after replacing `B` by `−B` if needed)
the flipped factor `F` has its bottom and top rows equal up to sign and a monomial: `F₀ = f`,
`F₂ = σ x^s f`. **Added step:** `σ = +1`. Indeed, with `Φ = F/f = 1 + Hy + σx^s y²` and `Γ = fG`, the
partner normalized to the same bottom row is `Φ'Γ` with `Φ' = 1 + σH'y + σx^s y²`, `H' = x^sH(1/x)`, so
`|A| = (1 + H(1) + σ)Γ(1,1)` and `|B| = σ(1 + H(1) + σ)Γ(1,1)` (using `H'(1) = H(1)`); `|A| = |B| > 0`
forces `σ = 1`. The draft takes `σ = 1` without comment.

With `σ = 1` the draft's normal form `A = (1+Hy+x^s y²)([m]+Qy+x^L[n]y²)`, `B` the same with `H'` is right.
Its steps (equal-length rows 1 and 3, anti-reciprocity of their differences, reciprocity of `Q` with two
exponents, `Q = 0` ⇒ two-line factor ⇒ Theorem 2, `Q ≠ 0` ⇒ `2L = 2s+m−n` ⇒ `B = φ(A)` for the row
reflection `φ(i,j) = (m−1+sj−i, j)`) are all correct; Theorem 4 below is the general form of the last step.

**The five-row mirror test.** Rows of `A`: lengths `(m,a,c,b,n)`, doubled displacements from the mirror
axis `(0,p,q,r,0)`; `m < n` (otherwise the common factor is reciprocal) and `p > 0` after a horizontal
reflection of both sets. For every vertical lag `h` the covariogram identity `g_A(t,h) = g_A(sh−t,h)` reads
`Σ_j sin((d_{j+h}−d_j)θ) sin(l_jθ) sin(l_{j+h}θ) = 0` (I re-derived this from
`Σ_t g_A(t,h)X^t = Σ_j A_{j+h}(X)A_j(1/X)` at `X = e^{2iθ}`). Lag 3 gives
`{r,m,b} = {p,a,n}` and `r > 0`; lag 2 gives `r = p` (excluded by the lag-1 identity, as in the draft) or
`sign q = sign(r−p) ≠ 0` and `{2|q|, 2c, n−m, 2(m+n)} = {2|r−p|, 2a, 2b, m+n}`, through the lemma that a
product `∏(1 − w^{k_i})` with positive integers `k_i` determines the multiset `{k_i}` (lowest nonconstant
term, then cancel).

The draft closes the 2·3!·4! = 288 resulting linear cases with the lag-1 θ³ moment. I recomputed the table
independently (`verify_opus.py`, check 1): 250 cases have a one-dimensional and 38 a two-dimensional
solution space; none of the 38 has a strictly positive point; exactly six cases have a positive ray (four
distinct rays, as in the draft), all with nonzero lag-1 moment. **An alternative, fully linear finish:**
the mirror axis passes through the centres of rows 0 and 4, hence by convexity through the real slice of
`conv(A)` at every height; a row `[l, r]` of a lattice-convex set has `l − 1 < L ≤ axis ≤ R < r + 1`, so its
doubled displacement satisfies `|d_j| ≤ n_j`. With `p ≤ a` and `r ≤ b` every one of the 288 cases is
linearly infeasible (each surviving ray has `p = 4a` or `p = 7a`). This finite core is **kernel-checked**:
`PlanarCovariogramOpus.five_row_core` in `CheckOpus.lean` (288 goals closed by `omega` after an explicit
multiset case split; axioms `propext, Classical.choice, Quot.sound`). A negative control (dropping the two
bounds) leaves exactly six unprovable goals.

**Verdict.** Theorem 3 is correct, with the sign step above added. What is on paper only: the
sine-identity derivation, the product-multiset lemma, the case `r = p`, and the normal form.

---

## 5. Theorem 4: the mirror lemma

Work in coordinates with rows `y = const`. Suppose the flipped factor `F` has height 2 and its two extreme
rows have equal length (by Lemma 1.3 they then agree up to sign and a monomial; equivalently `p_u = p_{−u}`
for the row direction). The common factor `G` may have any height `K`.

**Normal form.** Translate so that `F₀ = f` has minimal exponent 0 and `f(1) > 0`. As in §4, `F₂ = x^s f`
(σ = 1 by evaluation at (1,1)). Put `Φ = F/f = 1 + Hy + x^s y²`, `H ∈ ℚ(x)` with denominator dividing `f`,
`Γ = fG = Σ_{k=0}^{K} Γ_k y^k ∈ ℤ[x^{±1}][y]`, translated so that `Γ₀ = A₀ = [m]`. Then `A = ΦΓ` and
`B = Φ'Γ` with `Φ' = 1 + H'y + x^s y²`, `H' = x^sH(1/x)`. Let `Δ = H − H'`; `Δ ≠ 0` (else `A = B`), and
`Δ(1/x) = −x^{−s}Δ(x)`. Rows (with `Γ_k = 0` outside `0..K`):

`A_j = Γ_j + HΓ_{j−1} + x^sΓ_{j−2}`, `B_j = Γ_j + H'Γ_{j−1} + x^sΓ_{j−2}`, `A_j − B_j = ΔΓ_{j−1}`.

**Theorem 4.** Every nonzero row `Γ_k` is palindromic, `Γ_k(x) = x^{c_k} Γ_k(1/x)`, and along every maximal
run `k₀ ≤ k ≤ k₁` of consecutive nonzero rows of `G` the centres move with constant slope:
`c_k = c_{k₀} + (k − k₀)s`. In particular, **if `G` has no empty row between its bottom and top rows, then
`B = φ(A)` for the lattice reflection `φ(i,j) = (κ + sj − i, j)`, `κ = m − 1`** (and `g_A` is invariant under
the linear reflection `(i,j) ↦ (sj − i, j)`).

*Proof.* `Δ(1) = 0` because `H'(1) = H(1)`, so `|A_j| = |B_j|` for every `j`.

(i) Let `Γ_k ≠ 0` and `j = k+1`. Then `A_j − B_j = ΔΓ_k ≠ 0`, so `A_j ≠ B_j` are nonempty intervals of the
same length, and `B_j = x^{N}A_j(1/x)` where `N` is the unique integer with
`(A_j−B_j)(1/x) = −x^{−N}(A_j−B_j)(x)` (two distinct translates of an interval are mirror images about their
common midpoint; `N` is the left end of one plus the right end of the other). Dividing by `Δ` gives
`Γ_k(1/x) = x^{s−N}Γ_k(x)`: `Γ_k` is palindromic with `c_k = N − s`.

(ii) Insert `A_j` into `B_j = x^{N}A_j(1/x)` with `N = c_{j−1} + s`. The middle term becomes
`x^{N}H(1/x)Γ_{j−1}(1/x) = H'Γ_{j−1}`, and what remains is

`x^{c_{j−1}+s}Γ_j(1/x) + x^{c_{j−1}}Γ_{j−2}(1/x) = Γ_j + x^sΓ_{j−2}`  (valid whenever `Γ_{j−1} ≠ 0`).   (★)

(iii) Run induction. At the start of a run `Γ_{k₀−1} = 0`; (★) with `j = k₀+1` reads
`(x^{c_{k₀}+s−c_{k₀+1}} − 1)Γ_{k₀+1} = 0`, so `c_{k₀+1} = c_{k₀} + s` if `Γ_{k₀+1} ≠ 0`. If `c_k − c_{k−1} = s`
inside the run, the `Γ_{k−1}` terms of (★) at `j = k+1` cancel, leaving `(x^{c_k+s−c_{k+1}} − 1)Γ_{k+1} = 0`.

(iv) With a single run, `Γ` is invariant under `φ` and `φ(Φ) = x^{κ}Φ'`. Since `φ = x^{κ}·ψ` with `ψ` the ring
automorphism `x ↦ 1/x`, `y ↦ x^s y`, `φ(ΦΓ) = x^{−κ}φ(Φ)φ(Γ) = Φ'Γ`, i.e. `B = φ(A)`. □

**Tests.** `verify_opus.py` (check 3) finds 13 (pair, factor, direction) instances in the certified ledger
where the hypotheses hold; in all 13 the partner is a row mirror of `A`. In the 32 control instances
(height-two factor with unequal extreme rows) none is. The Daurat–Gérard–Nivat pair, known to be a mirror
pair, is of this kind with `K = 1`.

**Consequences.**

* For `K = 2` this is the `Q ≠ 0` step of §4; with an empty middle row (`Q = 0`) the common factor lies on two
  lines and Theorem 2 applies.
* For lattice width five with heights 2+3, Lemma 1.3 splits into two cases. **(I)** The height-two factor is
  balanced: then Theorem 4 gives either a six-row mirror pair `B = φ(A)`, or `G` has one empty interior row
  (blocks `{0},{2,3}` or `{0,1},{3}` with possibly different axes), or two (then `G` lies on two lines:
  Theorem 2). **(II)** The height-two factor is unbalanced: then the height-three factor is balanced and is
  the flipped one, and the height-two factor is the common one with unequal end rows `[m] ≠ [n]`.
  Cases (I, mirror), (I, one empty row) and (II) are open.

---

## 6. What remains

* **Width five.** The three open sub-cases above. Case (I, mirror) is a six-row mirror-homometric set; the
  lag-4 identity again gives a three-term multiset, but lag 3 has three sine-product terms, so the §4
  argument does not close by itself. The factorization adds a strong constraint the covariogram identities
  alone do not use: each `Γ_k = (A_{k+1} − B_{k+1})/Δ` must be a Laurent polynomial. Case (II) needs a new
  normal form (the flipped factor has three rows and the differences `A_j − B_j` are no longer between
  intervals of equal length). Computation (not proof): every lattice-convex six-row set with rows of
  length ≤ 28 that is homometric to its row mirror is trivial or constructible (48 nontrivial classes,
  `mirror6_opus.c`); this covers case (I, mirror) in that range.
* **Hexagons.** Proposition 2.1 leaves the interior coefficients of `F` and `G` when both triangles have
  interior lattice points and lattice width at least two. The search found no example up to 200 points.
* **General.** No argument here bounds the heights of both factors from below in all directions, which a
  full answer along these lines would need.
