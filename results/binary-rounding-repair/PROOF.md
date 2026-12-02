# Two-pixel triangular decoding: proofs

Notation follows Dulio–Pagani, DAM 268 (2019) 54–69 ("2019") and Ascolese–Dulio–Pagani, DAM 356 (2024) 293–306
("2024"). Grid `A = [0,M) × [0,N)`; directions `(a,b)`, `a ≥ 0`, lines `aη − bξ = t`; `h = Σa`, `k = Σ|b|`; ghost
`F_S = Π f_(a,b)` with `f = x^a y^b − 1` (`b ≥ 0`) or `x^a − y^(−b)` (`b < 0`); enlarging region
`E = [0, M−h) × [0, N−k)`; translates `g_u = x^u F_S`, `u ∈ E`. For an even simple cycle `S = I ⊔ J` (2024,
Definition 1) the points of `F_S` are `λ_A = u(A) + (0, q)`, `A ⊆ S`, `q = Σ_{b<0}|b|`, with coefficient
`(−1)^{|S|−|A|}`; `λ_I = λ_J = λ_δ` is the double point (coefficient `±2`), all other `2^d − 2` points are distinct with
coefficient `±1` (2024, Proposition 1; re-checked on every grid used here).

Tags: **[Lean]** = proved in `lean/XrayMath/Rounding/` (theorem named); **[paper]** = proved here only;
**[computed]** = exact computation in `verify.py`.

## 1. The abstract decoding theorem [Lean]

Setting: any index set `ι` of pixels; integer vectors `g_0, …, g_{n−1} : ι → ℤ` in a fixed order; `y = x + Σ_i a_i g_i`
with `x : ι → {0,1}` and real `a_i`.

**Certificate (`TwoPixel g p q`).** For each `i`: `g_i(p_i) = s_i ∈ {±1}`, `g_i(q_i) = m_i ∈ {±2}`, and
`g_j(p_i) = g_j(q_i) = 0` for every `j > i` (the two pixels are outside the supports of all LATER vectors).

**Decoder.** For `i = 0, 1, …`, with `c_j` (`j < i`) already computed:
`P_i = y(p_i) − Σ_{j<i} c_j g_j(p_i)`, `Q_i = y(q_i) − Σ_{j<i} c_j g_j(q_i)`, `Z_i = round(Q_i − m_i s_i P_i)`,
`b_i = Z_i mod 2`, `c_i = (Q_i − b_i)/m_i`. Image: `x̂(z) = round(y(z) − Σ_i c_i g_i(z))`.

**Theorem 1.** Under `TwoPixel`, `c = a` and `x̂ = x`, for every real `a` (no bound on the coefficients).
(`decodeCoeffs_exact`, `decodeImage_exact`, generic over ordered fields with a floor; `DecodeTarget` for `ℝ`.)

*Proof.* Induction on `i`; assume `c_j = a_j` for `j < i`. Since no `g_j`, `j > i`, touches `p_i` or `q_i`,
`P_i = x(p_i) + a_i s_i` and `Q_i = x(q_i) + a_i m_i`. With `s_i² = 1`,
`Q_i − m_i s_i P_i = x(q_i) − m_i s_i x(p_i)`, an integer, so `Z_i` equals it. As `m_i s_i = ±2` is even and
`x(q_i) ∈ {0,1}`, `Z_i mod 2 = x(q_i)`. Hence `c_i = (a_i m_i)/m_i = a_i`. Finally `y − Σ a_i g_i = x` is integer-valued
and rounds to itself. ∎

**Corollary (uniqueness).** Two decompositions `x + Σ a_i g_i = x' + Σ a'_i g_i` with binary `x, x'` have `a = a'`,
`x = x'` (`unique_decomposition`, `UniqueTarget`): both sides decode to the same output.

Remarks. (i) The rule in the task message (coefficient `s_i(P_i − x(p_i))`) is equivalent in exact arithmetic; the
version above takes the coefficient from the double pixel, which halves its error under noise (Section 4).
(ii) Only triangularity is used, for both pixels: the double pixel need not be private. (iii) More generally, a step is
decodable iff the pixels of `g_i` outside all later supports carry two different absolute weights: if every such
weight is `±w`, the shift `a_i ↦ a_i + 1/w` together with flipping those bits is invisible there.

## 2. The certificate exists for the tomography ghosts [paper; checked per grid in Lean]

**Lemma 2 (single pixels, always).** Order `E` lexicographically and let `λ_min` be the lexicographically least point of
`F_S`. Then `p_u = λ_min + u` has `g_u(p_u) = ±1` and lies in no `g_v` with `v > u`.
*Proof.* Lexicographic order on exponents is a monomial order, so the least monomial of a product is the product of
the least monomials; each binomial `x^a y^b − 1`, `x^a − y^{−b}` has least monomial with coefficient `−1`, so the
coefficient at `λ_min` is `(−1)^d`. Every point of `g_v` is `≥ λ_min + v > λ_min + u` when `v > u`. ∎
No uniqueness hypothesis is needed. (Lean: `cert55`, `cert79`, `cert12` check this by `decide +kernel`.)

**Lemma 3 (single pixels are private for `b ≥ 0`).** If all `b ≥ 0` and the condition C below holds, `λ_0 + u`
(`λ_0 = (0,0) = λ_min`) lies in no other translate. *Proof.* `λ_A − λ_0 = u(A)` dominates componentwise every
`u_i ∈ A`, and each `u_i` is in `D` (as `u({u_i}) − u(∅)` or its negative), so `u_i` has a component at least the
corresponding side of `E`; so does `u(A)`, hence `u(A) ∉ E − E`. ∎ With negative `b` this can fail (the 2019 erratum
says Lemma 10 fails for `λ_0` in general); `verify.py` section D shows the smallest case found,
`S = (0,1),(3,−1),(1,−1),(2,1)` on 8 × 5, where triangularity is still enough for exact decoding.

**Condition C (2024, Theorem 2, with `w = 0` excluded):** every nonzero `w ∈ D = {±(u(I′) − u(J′)) : I′ ⊆ I, J′ ⊆ J}`
has `|w₁| ≥ M − h` or `|w₂| ≥ N − k`.

**Proposition 4 (C ⟺ the double pixels are private).** For a valid even simple cycle, `λ_δ + u ∉ supp g_v` for all
`u ≠ v` in `E` iff C holds. *Proof.* `λ_δ + u ∈ supp g_v` iff `λ_δ + u = λ_t + v` for a point `λ_t ≠ λ_δ`
(`t = δ` would force `u = v`), i.e. iff `w = λ_t − λ_δ ∈ E − E`, i.e. `|w₁| < M − h` and `|w₂| < N − k`. The set
`{λ_t − λ_δ : λ_t ≠ λ_δ}` equals `D ∖ {0}`: `λ_A − λ_δ = u(A ∩ J) − u(I ∖ A) ∈ D`; conversely
`u(J′) − u(I′) = λ_{J′ ∪ (I∖I′)} − λ_δ` and `−(u(J′) − u(I′)) = u(J∖J′) − u(I∖I′)` (because `u(I) = u(J)`); and
`λ_A = λ_δ` only for `A ∈ {I, J}` (simplicity), which gives `w = 0`. ∎
So the erratum's corrected Lemma 10 is exactly condition C, and it holds under both papers' hypotheses.

**Proposition 5 (four directions: the 2019 conditions (5)–(8) ⟺ C).** For `S = {u1,u2,u3,u4 = u1+u2±u3}`, the 2019
`D` equals `D ∖ {0}` of 2024 (both are `±{u1,u2,u3,u4, u1+u2, u1−u4, u2−u4}`), and (5)–(8) say exactly that every
element has `|w₁| ≥ M−h` or `|w₂| ≥ N−k`: if `min = M−h`, an element of `A` (`|w₁| ≥ |w₂|`) meets C iff `|w₁| ≥ M−h`
(since `|w₂| ≥ N−k ≥ M−h` would give `|w₁| ≥ M−h` anyway), which is (5); elements of `B` are handled by (7) (or by (6)
when `M−h = N−k`); symmetrically when `min = N−k`. ∎ ([computed]: agreement on every sampled four-direction grid.)

**Theorem 6 (grids).** Let `S` be a valid even simple cycle satisfying C (in particular any `S ∈ S(A)` of 2019). If
the kernel of the line-sum map on `A` is spanned by the translates `g_u`, `u ∈ E` (Hajdu–Tijdeman 2001, Theorem 1 and
Corollary 1, as quoted in 2019 Theorem 9; NOT reproved here), then for every binary `x` and EVERY real `y` with the
same line sums, the decoder with `p_u = λ_min + u`, `q_u = λ_δ + u` returns `x`.
*Proof.* `y − x` is in the kernel, so `y = x + Σ a_u g_u`; Lemma 2, Proposition 4 and Theorem 1. ∎
[Lean] for the 5 × 5 and 7 × 9 grids unconditionally (`grid55`, `grid79`: the kernel statement is proved by a peeling
certificate, `kernelSpanned_of_peel`), and for Example 12 with the kernel statement as a named hypothesis (`example12`;
the kernel statement for 51 × 51 is [computed]: rank `2586 = 2601 − 15` over GF(2)).
Theorem 1 also re-proves the "if" half of the papers' Theorem 2 (C ⟹ uniqueness), given the kernel statement.

## 3. The "only if" half of 2024 Theorem 2 is false [Lean]

`S = (0,1), (2,1), (1,3), (1,0), (3,−1), (1,−6)`, `I = {(1,0),(3,−1)}`, `u(I) = u(J) = (4,−1)`, grid 9 × 14
(`h = 8`, `k = 12`, `E = 1 × 2`). `S` is an even simple cycle (only `∅/∅`, `I/J`, `J/I` have equal sums), valid, and
`w = (0,1) = u({(0,1)}) − u(∅) ∈ D` violates C. Yet every binary image on the grid is determined by its line sums.
(`necessity_counterexample`: simplicity by enumerating all `3^6` markings; the kernel by a peeling certificate; no
nonzero `{−1,0,1}` combination of the two translates, by the eight candidate combinations fixed by the values at the
triangular pixels `(0,7)`, `(0,8)`.)

Where the 2024 proof breaks: Lemma 1 claims that for `w ∈ D` one of `(x^w ∓ 1)F_S` has all coefficients in
`{−1,0,1}`. For `w = (0,1)` neither does (`g_(0,0) + g_(0,1)` has an entry 2, the difference an entry 3). The proof
matches coincidences `w + u(A) = u(B)` with set differences, which ignores relations in which a direction occurs twice;
here `(1,3) + (1,0) = (2,1) + 2·(0,1)`. Simplicity excludes only relations with coefficients in `{−1,0,1}`.
[computed] Among 28,534 random six-direction grids (`|E| ≤ 10`) in one run of `verify.py`, 2,563 are uniquely determined
although C fails; for four directions C matched uniqueness in all 57,000 sampled grids (no counterexample to the 2013
four-direction theorem, which we did not read).

In these cases the double pixel is not private (Proposition 4), and for the 9 × 14 example no ordering of the two
translates admits a two-pixel certificate. A general exact rule [paper]: with the triangular single pixels of Lemma 2,
the coefficients are determined by the bits `b_u = x(p_u)` through `a_u = s_u(P_u − b_u)`; the binary images consistent
with `y` correspond to the bit vectors for which `y − Σ a_u(b) g_u` is `{0,1}`-valued, and under uniqueness exactly one
survives. A depth-first search over the bits in lexicographic order, pruning at pixels whose last covering translate
is decided, finds it (`binary_ghosts`/`decode` in `verify.py` use the same recursion); its worst case is `2^|E|`. No
polynomial bound is claimed for these cases.

## 4. Noise [Lean for the bounds; paper for sharpness]

Let `y = x + Σ a_i g_i + e` with `|e(z)| ≤ ε`, `TwoPixel`, and private double pixels. Put
`c_i = Σ_{j<i} |g_j(p_i)|` and `cov(z) = Σ_i |g_i(z)|`.

**Theorem 7.** If `(6 + 2c_i)ε < 1` for all `i`, then `|ĉ_i − a_i| ≤ ε/2` for all `i`, and `x̂(z) = x(z)` at every
`z` with `(2 + cov(z))ε < 1` (`decodeCoeffs_noisy`, `decodeImage_noisy`, `RobustTarget`).
*Proof.* Induction. `Q_i = x(q_i) + a_i m_i + e(q_i)` exactly (privacy). `P_i = x(p_i) + a_i s_i + e(p_i) − E_i` with
`|E_i| ≤ (ε/2) c_i`. The error of `Q_i − m_i s_i P_i` is at most `ε + 2(ε + εc_i/2) = (3 + c_i)ε < 1/2`, so the
rounding is exact, the bit is right, and `ĉ_i − a_i = e(q_i)/m_i`. For the image, the error at `z` is
`e(z) − Σ(ĉ_i − a_i)g_i(z)`, at most `ε(1 + cov(z)/2) < 1/2`. ∎

**Sharpness of the decoder's threshold [paper].** The pixels `q_i`, `p_i` and `q_j` (`j < i`, `p_i ∈ supp g_j`) are
distinct, so all error terms can be aligned; choosing the two bits so that the true `Z_i` is pushed towards a neighbour
in its four-value range makes the rounding fail as soon as `(3 + c_i)ε > 1/2`. Likewise for the image step.

**Theorem 8 (no decoder beats 1/6).** If some `g_i` has one entry `±2` at `q` and all other entries in `{−1,0,1}`, the
binary images `0` and `1_q` have data within `1/6` of the same vector: take `c = −2/(3m)`, `D = 1_q + c g_i`
(`|D| ≤ 1/3` everywhere) and `y = D/2` (`sharp_limit`, `SharpTarget`). So `ε < 1/6` is optimal, and Theorem 7 attains it
whenever all `c_i = 0` and `cov ≤ 4` [computed: true on all five grids tested; Lean: `grid55_noise`, `grid79_noise`,
`example12_noise` (the last conditional on the kernel statement)].

With the task message's rule (coefficient `s_i(P_i − x(p_i))`) the coefficient errors propagate through the
triangular system `T δ = e_p`, `T_{ij} = g_j(p_i)`; its threshold is `1/(2 + 4 max_i ‖row_i T^{−1}‖₁)` for the bit
step, which can be much smaller when single pixels are shared. Taking the coefficient from the private double pixel
removes the propagation.

## 5. Minimum-norm coefficients [computed; formula paper]

`α*_u = −⟨d_u, x⟩` where `d_u = Σ_v (G^{−1})_{uv} g_v` is the dual vector (`G` the Gram matrix). Each `g_v` sums to 0
(`F_S(1,1) = 0`), so `Σ_z d_u(z) = 0` and `sup_x |α*_u| = ‖d_u‖₁ / 2`, attained by the image marking the negative
entries of `d_u`. Values: 4/9 with one translate; 40/77 for Example 12 (agreeing with the coordinator); 35961/48316 ≈
0.744 on the 2024 paper's Example 2 grid (its bound (8) is 32/66); and on the four-direction set
`(1,3), (1,5), (1,0), (3,8)` on 7 × 43 (both papers' uniqueness conditions hold, `E = 1 × 27`) a 107-pixel image has
`α*_(0,13) = 4610224485804/4591906665979 > 1`, so the minimum-norm value at the private single pixel `(0,13)` exceeds 1
where the image is 0. Along `7 × N` this family tends to about 1.0213 (floating point); the largest value seen in a
floating-point search over four-direction uniqueness sets with `|E| ≤ 450` is about 1.059. Whether the supremum over
all four-direction uniqueness sets is finite is open.
