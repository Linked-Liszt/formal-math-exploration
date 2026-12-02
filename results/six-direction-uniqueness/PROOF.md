# Binary uniqueness for even simple cycles: what is true (run W4-B)

Notation as in Ascolese–Dulio–Pagani, DAM 356 (2024) 293–306 ("2024"), and results/binary-rounding-repair/PROOF.md.
Grid `A = [0,M) × [0,N)`. `S` is a set of distinct primitive directions `(a,b)`, `a ≥ 0`. `h = Σa`, `k = Σ|b|`, and
`F_S = Π f_(a,b)`, with `f = x^a y^b − 1` (`b ≥ 0`) or `x^a − y^{−b}` (`b < 0`). The box is
`E = [0, M−h) × [0, N−k)`, and `S` is valid when `E ≠ ∅`. For a Laurent polynomial `G`, `‖G‖` is the largest absolute
value of a coefficient. For a polynomial `P`, `span(P) = (σ_x, σ_y)` is the pair of exponent ranges (max − min in each
variable).

For an even simple cycle `S = I ⊔ J` (2024, Definition 1), the points of `F_S` are `λ_A = u(A) + (0,q)`. The point
`λ_I = λ_J = λ_δ` has coefficient `2ε`, `ε = ±1`, and the other points are distinct with coefficient `(−1)^{|A|}`
(2024, Proposition 1). Put `D = {±(u(I′) − u(J′)) : I′ ⊆ I, J′ ⊆ J} ∖ {0}`. Condition **C** (2024 Theorem 2, read
with `w ≠ 0`) says that every `w ∈ D` has `|w₁| ≥ M−h` or `|w₂| ≥ N−k`.

Tags: **[paper]** proved here on paper only; **[computed]** exact integer computation in `verify.py`; **[HT]** uses the
Hajdu–Tijdeman kernel theorem (kernel of the line-sum map = integer span of the translates `x^u F_S`, `u ∈ E`), which
is published and not reproved here. Nothing in this file is in Lean.

## 1. The exact characterisation [paper + HT]

**Theorem A.** Let `S` be any set of directions valid for `A`. Then `S` is a set of uniqueness for binary images on
`A` iff no nonzero integer polynomial `P` with all exponents in `E` has `‖P·F_S‖ ≤ 1`. Equivalently, let
`𝒢_S = {P ≠ 0 : ‖P F_S‖ ≤ 1}`. Then `S` is a set of uniqueness for `A` iff every `P ∈ 𝒢_S` has `σ_x(P) ≥ M−h` or
`σ_y(P) ≥ N−k`.

*Proof.* Two binary images with equal line sums differ by a `{−1,0,1}`-valued kernel element. By [HT] that element is
`Σ_{u∈E} a_u x^u F_S = P F_S`, and real coefficients are automatically integers by the triangular argument below.
Conversely, if `P F_S` has exponents in `A` and `‖P F_S‖ ≤ 1`, its positive and negative parts are two different
binary images with equal line sums. A translate of `P` fits in `E` iff `σ_x(P) < M−h` and `σ_y(P) < N−k`. ∎

**Finite form.** The set `U(S) = {(M−h, N−k) : S is a set of uniqueness}` is a down-set in `ℕ²_{>0}` (enlarging `E`
keeps every ghost). By Dickson's lemma its complement has finitely many minimal elements `Min(S)`. So there is a
finite list of boxes such that `S` is a set of uniqueness for `A` iff no `(p, q) ∈ Min(S)` has `p ≤ M−h` and
`q ≤ N−k`. The 2024 Theorem 2 asserts that `Min(S)` consists of the minimal elements of
`{(|w₁|+1, |w₂|+1) : w ∈ D}`. That is false in general (Section 3). Whether `Min(S)` can be computed from `S` alone is
not settled here.

**Exact decision procedure [paper; implemented as `find_ghost`].** Order `E` lexicographically. Let `λ` be the
lexicographically least point of `F_S`; then `F_S(λ) = ±1`. At the pixel `λ + u`, no translate `x^v F_S` with `v > u`
has support (`results/binary-rounding-repair/PROOF.md`, Lemma 2). So the value there is `F_S(λ) a_u + (terms in a_v,
v < u)`, and it lies in `{−1,0,1}`: given the earlier coefficients, `a_u` takes one of three integer values. A
depth-first search over these choices, which rejects a branch as soon as a pixel whose last covering translate has
been set leaves `{−1,0,1}`, is complete. It needs no a-priori coefficient bound, and its worst case is `3^|E|` nodes.

## 2. Corrected Lemma 1 [paper; computed check]

The 2024 Lemma 1 claims that `‖(x^w − 1)F_S‖ ≤ 1` iff `w = ±(u(I′) − u(J′))` with `|I′| ≡ |J′|`, and that
`‖(x^w + 1)F_S‖ ≤ 1` iff the same holds with `|I′| ≢ |J′|`. Its proof looks only at the two points where a ±2 can
arise from the double points. It misses ±2 arising from two simple points of opposite (for `−`) or equal (for `+`)
sign that meet after the shift.

**Lemma 1′.** Let `w ≠ 0` and `σ ∈ {+1, −1}`. Then `‖(x^w + σ)F_S‖ ≤ 1` iff both of the following hold:
(i) `F_S(λ_δ + w) = F_S(λ_δ − w) = −σε`;
(ii) no simple points `z`, `z − w` (both `≠ λ_δ`) have `F_S(z − w) = σ F_S(z) ≠ 0`.
In terms of directions, (i) says `w = ±(u(I′) − u(J′))`, with `|I′| + |J′|` even when `σ = −1` and odd when `σ = +1`.
That is the paper's parity condition. Condition (ii) says there are no `A, B ∉ {I, J}` with `u(B) − u(A) = w` and
`|A| + |B| + |I′| + |J′|` odd. Such a coincidence is a relation `u(B) + u(J′) = u(A) + u(I′)` between two
multisets of directions. Simplicity of `S` rules out relations with coefficients in `{−1,0,1}` only. It does not rule
out these, because a direction may occur twice.

*Proof.* The coefficient of `(x^w + σ)F_S` at `z` is `F_S(z − w) + σF_S(z)`. Every value of `F_S` is in
`{0, ±1, ±2ε}`, and `±2ε` occurs only at `λ_δ`. At `z = λ_δ + w` the coefficient is `2ε + σF_S(λ_δ + w)`. It lies in
`[−1,1]` iff `F_S(λ_δ + w) = −σε`, because `λ_δ + w ≠ λ_δ` forces `F_S(λ_δ + w) ∈ {0, ±1}`. The point `z = λ_δ` is
symmetric. At every other `z`, both terms are in `{0, ±1}`, and the sum is `±2` iff `F_S(z − w) = σF_S(z) ≠ 0`. ∎

Let `W_S` be the set of `w ≠ 0` for which `(x^w + 1)F_S` or `(x^w − 1)F_S` has norm `≤ 1`. By (i), `W_S ⊆ D`.
[computed] Lemma 1′ agrees with direct computation on 1,248 shifts for the two named sets of Section 3.

## 3. The 2024 Theorem 2 and Theorem 1: what fails, what survives

**Proposition 1 (sandwich) [paper + HT].** For an even simple cycle valid for `A`: C ⟹ unique ⟹ C′. Here **C′** is
condition C with `D` replaced by `W_S`.
*Proof.* C ⟹ unique is Theorem 6 of results/binary-rounding-repair/PROOF.md: C says the double pixels are private,
which gives a two-pixel certificate, and the decoder then recovers every binary image from its line sums [HT]. Now
suppose unique, and suppose some `w ∈ W_S` has `|w₁| < M−h` and `|w₂| < N−k`. Then `x^v(x^w ± 1)F_S`, with `v` chosen
so that `v, v + w ∈ E`, is a binary ghost in `A`, a contradiction. So unique ⟹ C′. ∎

**Theorem 2′ (the 2024 Theorem 2 holds when Lemma 1 holds for S) [paper + HT].** Suppose `S` satisfies
`W_S = D`, i.e. condition (ii) of Lemma 1′ holds for every `w ∈ D` with its parity. Then `S` is a set of uniqueness for
`A` iff C.
*Proof.* "If" is Proposition 1. For "only if": if C fails at `w ∈ D = W_S`, the two-term ghost fits. ∎
[computed] `W_S = D` held for all 150 sampled four-direction cycles, and on them C matched exact uniqueness on all
5,700 grids. Theorem 3 below proves it for every four-direction cycle.

**Lemma 4 (condition (i) is automatic).** For `w ∈ D`, `λ_δ + w` and `λ_δ − w` are points `λ_X`, `λ_{X′}` with
`|X| + |X′| = d`. So `F_S(λ_δ + w) = F_S(λ_δ − w)`, and (i) of Lemma 1′ holds for exactly one sign `σ`, namely
`σ = −(−1)^{|X|+|I|}`. Hence `W_S = {w ∈ D : (ii) holds for that σ}`.
*Proof.* Write `w = λ_X − λ_δ = u(X ∩ J) − u(I ∖ X)`, with `J′ = X ∩ J` and `I′ = I ∖ X`. Using `u(I) = u(J)`,
`−w = u(J ∖ J′) − u(I ∖ I′) = λ_{X′} − λ_δ` with `X′ ∩ J = J ∖ J′` and `X′ ∩ I = I′`. So
`|X| + |X′| = |J′| + |I| − |I′| + |J| − |J′| + |I′| = d`, which is even. The sign of `λ_A` is `(−1)^{|A|}`, and
`ε = (−1)^{|I|}`. ∎

**Theorem 3 (parity criterion; the 2024 Theorem 2 is TRUE for four directions) [paper + HT; computed check].**
Let `S` be an even simple cycle valid for `A`, and suppose its directions use at most two of the three nonzero classes
of `(ℤ/2)²`. Then `W_S = D`, and `S` is a set of uniqueness for `A` iff condition C holds. Every four-direction even
simple cycle satisfies the hypothesis.
*Proof.* Pick a linear form `φ : (ℤ/2)² → ℤ/2` that equals 1 on the classes used. If they lie among `{a, b}` with
`a ≠ b`, take `φ` with kernel `{0, a + b}`; if only `a` is used, take any `φ` with `φ(a) = 1`. Then every integer relation `Σ v_j u_j = 0` gives `Σ v_j = Σ v_j φ(u_j mod 2) = φ(Σ v_j u_j mod 2) = 0`
(mod 2). A bad pair in (ii) for `w = λ_X − λ_δ` means simple points `λ_A`, `λ_B` with `λ_B − λ_A = w` and
`F_S(λ_A) = σF_S(λ_B)`. That is, `v = 1_B + 1_I − 1_A − 1_X` is an integer relation and, by Lemma 4,
`(−1)^{|A|} = −(−1)^{|X|+|I|+|B|}`, i.e. `Σ v_j` is odd. This is impossible, so (ii) always holds and `W_S = D` by
Lemma 4. Theorem 2′ then gives the equivalence. For `d = 4`, the cycle relation `Σ c_j u_j = 0` with all `c_j = ±1`
gives `Σ_j (u_j mod 2) = 0`. Four nonzero vectors of `(ℤ/2)²` with zero sum are either all equal or two equal pairs,
since three distinct nonzero classes sum to 0 and would force the fourth to be 0. So at most two classes are used. ∎
[computed] In the seeded sample, every cycle meeting the hypothesis has `W_S = D`: all 150 four-direction cycles,
and 46 + 47 six-direction ones. The criterion is sufficient, not necessary: 10 six-direction cycles use all three
classes and still have `W_S = D`. In `S₁` the directions use all three classes: `(0,1)` and `(2,1)` are in class (0,1),
`(1,3)` and `(3,−1)` in (1,1), and `(1,0)` and `(1,−6)` in (1,0). Its bad relation
`(1,3) + (1,0) − (2,1) − 2·(0,1) = 0` has odd coefficient sum −1.
This settles the question the earlier run left open: for four directions condition C is necessary as well as
sufficient. That agrees with the 2013 four-direction theorem, which we have not read, and with the 2019 class
through Proposition 5 of the earlier PROOF.md.

**Both inclusions in Proposition 1 are strict for six directions [computed, exact].**
- *Unique but C fails* (the published "only if" is false): `S₁ = (0,1),(2,1),(1,3),(1,0),(3,−1),(1,−6)` on 9 × 14.
  This was already known; here it is re-checked by exact rank (kernel = 2 translates) and by the exhaustive search.
  645 more grid/cycle pairs of this kind turned up in the seeded sample of `verify.py`, and about 3,100 in the
  scratch runs (NOTES.md).
- *C′ holds but not unique* (the two-term repair is not enough): `S₁` on 9 × 15, where the kernel is 3 translates
  (exact rank). Here `(1 + y + y²)F_S₁` has norm 1 and fits, while no `w ∈ W_S₁` fits: the smallest `w ∈ W_S₁` with
  `w₁ = 0` is `(0, ±6)`. A second example: `S₂ = (3,1),(1,2),(1,−1),(2,−3),(3,2),(8,3)` on 20 × 15, with ghost
  `(y² − x + xy)F_S₂`. That ghost is neither two-term nor a dilation, and `S₂` is unique on 20 × 14. The seeded
  sample has 342 such pairs.

**The finite form on the two named sets [computed, exact; window shown].** Each entry is `C C′ exact` for
`(M−h, N−k)`. `U` means the condition holds, or, in the last place, that the set is unique; `.` means not.

`S₁` (rows `M−h = 1..2`, columns `N−k = 1..7`; rows 2 to 7 are all `...` for every `N−k ≤ 9`, and row 1 stays `.U.` up to `N−k = 6`):

```text
1  UUU .UU .U. .U. .U. .U. ...
2  ... ... ... ... ... ... ...
```

`Min(S₁) = {(2,1), (1,3)}`. Condition C predicts `{(2,1), (1,2)}`, and C′ predicts `{(2,1), (1,7)}`.

`S₂` (rows `M−h = 1..6`, columns `N−k = 1..9`):

```text
1  UUU UUU UUU .UU .UU .UU .UU .UU .UU
2  UUU .UU .U. .U. .U. .U. .U. .U. .U.
3  .UU .UU ... ... ... ... ... ... ...
4  .UU .UU ... ... ... ... ... ... ...
5  .UU ... ... ... ... ... ... ... ...
6  .UU ... ... ... ... ... ... ... ...
```

Within this window, `Min(S₂) ⊇ {(2,3), (5,2)}`, and `(1, N−k)` is unique for every `N−k ≤ 9`. Condition C is right
only on the corner `{(1,≤3), (2,1)}`, while C′ also accepts `(2, ≥3)`.

**Proposition 2 (the 2024 Theorem 1 is false) [paper; computed instance].** Theorem 1 of 2024 claims that every
nonzero `g` with zero line sums and `‖g‖ ≤ 1` has `G_g = Σ_t (δ_t x^{u_t} + μ_t x^{v_t}) F_S` with `δ_t, μ_t = ±1`.
Then `G_g = P F_S` with `P = Σ_t (δ_t x^{u_t} + μ_t x^{v_t})`, and `P` is unique because `F_S ≠ 0` and the Laurent
ring is a domain. So `P(1,1) = Σ_t (δ_t + μ_t)` is even. But `g = (1 + y + y²)F_S₁` has `P(1,1) = 3`, and
`(y² − x + xy)F_S₂` has `P(1,1) = 1`. ∎
[computed] Among the ghosts the search found for six directions, 620 of 6,174 have odd `P(1,1)`; for four
directions, 0 of 3,850. The paper's proof of the "if" half of Theorem 2 rests on Theorem 1, so that proof has a gap.
The statement "C ⟹ unique" is nevertheless true, by Proposition 1, whose proof does not use Theorem 1.

**Proposition 3 (dilation ghosts) [paper; computed instance].** Let `S` be an even simple cycle, `u_i = (a_i, b_i) ∈ S`
and `m ≥ 2`. Suppose `m u_i` is not of the form `Σ_{j≠i} c_j u_j` with `c ∈ {−1,0,1}^{d−1}`; this holds whenever
`m‖u_i‖₁ > Σ_{j≠i} ‖u_j‖₁`. Let `S′` be `S` with `u_i` replaced by `m u_i`. Then `F_{S′} = P_i F_S`, where `P_i` is
the quotient of the two binomials. Its exponent spans are `((m−1)a_i, (m−1)|b_i|)`, and all `2^d` coefficients of
`F_{S′}` are `±1`. Hence `S` is not a set of uniqueness for any `A` with `(m−1)a_i < M−h` and `(m−1)|b_i| < N−k`.
*Proof.* Consider a `{−1,0,1}`-relation of `S′`. If its coefficient at `m u_i` is 0, it is a relation of `S` without
full support, hence zero by simplicity. Otherwise it expresses `m u_i` as `±Σ_{j≠i} c_j u_j`, which the hypothesis
excludes. So all subset sums of `S′` are distinct, and each of the `2^d` points has coefficient `±1`. The binomial for
`m u_i` is divisible by the binomial for `u_i`, and the quotient has the stated exponent ranges. ∎
The conclusion holds more generally whenever `‖F_{S′}‖ ≤ 1`, which can also happen through cancellation: two
coinciding subset sums of opposite parity cancel. For `S₁` and `u = (0,1)`, `m = 2` fails because
`(1,3) + (1,0) − (2,1) = (0,2)` creates a coefficient 2. At `m = 3` the hypothesis also fails, since
`(0,3) = (1,3) − (1,0)`. But that coincidence has odd total size and cancels, and `F_{S′}` is binary with 48 nonzero
coefficients [computed]. This gives the 9 × 15 ghost and shows that `S₁` is not unique on `9 × N` for any `N ≥ 15`.
[computed] For this `u`, `F_{S′}` is binary for `m = 3` and `m = 6` but not for `m = 2, 4, 5, 7`. The hypothesis of
the proposition first holds at `m = 8`.

## 4. Consequences for the rounding repair

- The "if" half (C ⟹ unique), the two-pixel certificate under C, and the decoder theorems are unaffected. They never
  used the 2024 Lemma 1 or Theorem 1. The decoder argument is now the only proof of the "if" half that we know to be
  valid, because the paper's own proof goes through the false Theorem 1.
- **Proposition 4 (the two-pixel decoder applies iff C) [paper; computed check].** A two-pixel triangular certificate
  for the translates `g_u = x^u F_S`, `u ∈ E`, in some order and with some choice of pixels, exists iff C holds.
  *Proof.* "If" is Lemma 2 and Proposition 4 of results/binary-rounding-repair/PROOF.md. For "only if", suppose C
  fails at `w ∈ D` with `|w₁| < M−h` and `|w₂| < N−k`, and pick `u, v ∈ E` with `u − v = w`. Prop. 4 there shows
  `{λ_t − λ_δ : λ_t ≠ λ_δ} = D`. Since `D = −D`, both `λ_δ + w` and `λ_δ − w` are points of `F_S` (coefficient
  ±1). Hence `q_u = λ_δ + u = (λ_δ + w) + v ∈ supp g_v` and `q_v = (λ_δ − w) + u ∈ supp g_u`. The only entry ±2 of
  `g_u` is at `q_u`, and likewise for `v`. Whichever of `u, v` comes first in the order, its only ±2 pixel lies in a
  later translate, so no certificate exists. By Remark (iii) of the earlier PROOF.md, that step cannot be decoded
  triangularly at all. ∎ [computed] On every grid of the seeded sample where C fails, such a mutually blocking pair
  was found.
  So in the cases "unique but C fails", no two-pixel triangular decoder exists in any order. Exact recovery there
  needs the bit search (exponential in the worst case) or a decoder of another kind. The decoder's hypotheses are
  therefore unaffected in their own domain, and that domain is exactly C.
