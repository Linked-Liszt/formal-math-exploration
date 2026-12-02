VERDICT: NO ERROR FOUND in formula (1), its multiplicities, (2), or the chain of argument in §§1–4. I checked each step by hand and compared exact brute-force spectra in 27 cases (18 whole spaces C[G/U], 9 single Levi-isotypic pieces); all matched.
GAP FOUND (presentation, but it decides whether the Statement is true as written): the Statement fixes Green's labels only through the trivial representation. That does not fix the labels for cuspidals of rank ≥ 2, and (1) is false under the transposed labelling (example: GL_4(F_2), composition (2,2)).
Minor gaps, all closable: the bijection sketch in §1 and the reliance on Joyal–Street for braid relations; the citation in §3 (the basis theorem is Howlett–Lehrer's); the comparison with Proposition 7.9 of the posing paper, which I could not read.

Referee report on `results/radon-spectrum/PROOF.md` (2026-11-26). Line numbers refer to PROOF.md as of that date.
Following the instructions, I formed my view and wrote my own tests before reading `verify.py`, `NOTES.md` or
`checks/ABS_radon_spectrum_recheck.py`. Afterwards I skimmed NOTES.md and the function list of verify.py, only to
compare tested ranges. My code (in `.scratch/radon-review/`) shares nothing with theirs.

## Summary of findings

| # | location | kind | finding |
|---|---|---|---|
| 1 | Statement, line 7; §2, line 44 | presentation, affects truth | The labelling convention is under-specified, and (1) depends on it. It is correct exactly when, for **every** cuspidal ρ, the row (2) on ρ labels the constituent of ρ*ρ of smaller degree. Equivalently dim π_α = ψ_a(q) ∏_ρ q_ρ^{n(α_ρ)} / H̃_{α_ρ}(q_ρ), with n(λ)=Σ(i−1)λ_i (Macdonald's labels transposed). "A single row on the trivial G_1 character labels the trivial representation" pins this down only for rank-1 cuspidals, and even then only if the labels are compatible with twisting by linear characters χ∘det. On each R(ρ) ≅ Sym the involution ω is a free choice. Line 44 presents the degree ratio as a consequence of the hook formula; in fact it *is* this convention. With the opposite labelling for the cuspidal K of GL_2(F_2), (1) predicts multiplicities {q^2: 251, q^6: 164} for GL_4(F_2), (2,2). Brute force gives {q^2: 272, q^6: 143}, which matches the uniform convention. Fix: state the degree formula, or say that (m) on ρ is the constituent of ρ^{*m} on which the Hecke algebra End(ρ^{*m}) acts by its index representation. |
| 2 | §1, line 38 | minor gap, closable | The claim that "the terms of Δ are precisely the splittings" is argued through a "cross the last factor with the whole product" step, which already uses the hexagon identity. A self-contained argument is given below; it works for every reduced word. I checked the claim exactly in small cases. |
| 3 | §3, line 56 | citation | The fact needed, that End_G(ρ_1*…*ρ_ℓ) has a basis indexed by the colour-preserving permutations, is the Howlett–Lehrer basis theorem for End(R_L^G σ). I cannot confirm that Joyal–Street (1995) contains "a presentation of the endomorphisms of a cuspidal word". The direct proof that follows (lines 58–64) is correct, so nothing depends on the citation. |
| 4 | §§1, 3 and 4 | external input, used correctly | The braid relations, the hexagon identity and naturality of the complement braiding are taken from Joyal–Street. I verified the braid relations, and that the positive lift of the longest permutation is independent of the reduced word, exactly on regular representations in small cases (§1 below). By naturality, regular representations suffice. The input is not a weak point, but it is not proved in the document. |
| 5 | "Normalization checks", line 100 | unverified by me | The algebra is right: (1) for two trivial blocks gives exponent 2k(n−k) − j(n−j+1). My brute-force Grassmannian pieces agree (e.g. exponents 8, 4, 2 for GL_4(F_2), (2,2), trivial ⊗ trivial). I could not read §7 of the posing paper (the HTML fetch was truncated before §7), so the comparison with Proposition 7.9 as printed is not checked. |
| 6 | lines 24, 102 | fine | The nonnegativity argument (an eigenvalue that is a rational number and an algebraic integer must be an integer) and the bound 2s (the matrix is nonnegative with constant column sums q^{2s}) are correct. The top exponent 2s is attained by the constant function. Check.lean contains only two elementary algebra lemmas, as the document itself says. |

Nothing in §§1–4 is false. Below, "✓" means I re-derived the step by hand. "Exact" means an exact integer computation; I also ran floating-point eigenvalue routines, which were only used to read off multiplicities and were then confirmed exactly.

## §1. Incidence step, braiding, adjoint, full twist

Checked by hand:

* **Model.** Basis elements of X*Y for regular X, Y are triples (A, frame of A, frame of E/A). The stabilizer of the standard triple is exactly U_{(a,b)}. ✓
* **One-way map.** Write g = [g_1 | g_2]. For a complement H of A = span(g_1), the lift of the quotient frame to H is g_2 + g_1 u for a unique u. The output is (H framed by g_2+g_1u, E/H framed by g_1), which is the coset g u V. So the braiding sends [gU] to Σ_u [g u V] with coefficient one. ✓
* **Normalisation.** The posing paper's operator is ℛ = right multiplication by |U|^2 e_U e_V e_U on C[G]e_U. Because e_U e_U = e_U and |U| = |V|, it sends g e_U to Σ_{u,v} g u v e_U. That is the operator of the task. (I read §§2–3 of the paper through a machine summary of its HTML page; see "not checked".)
* **Adjoint.** <Φ[gU],[hV]> and <[gU],Φ'[hV]> both equal #{(u,v) : u v^{-1} = g^{-1}h} ∈ {0,1}, because U∩V = 1. So R = Φ'Φ = Φ^TΦ is symmetric positive semidefinite. In the general model, the (H,A) entry of B_{Y,X} is the inverse of the unitary (A,H) entry of B_{X,Y}. So B_{Y,X} = B_{X,Y}^* for invariant metrics and orthogonal sums. ✓
* **Several blocks.** U acts simply transitively on the splittings of the standard flag. The stabilizer is U∩L = 1, and there are q^{a_1a_2}·q^{(a_1+a_2)a_3}⋯ = q^s splittings. Here is a self-contained proof that every positive reduced word Δ gives Σ_u [g u V], which closes finding 2:
  1. Every elementary crossing sends basis vectors to sums of basis vectors with coefficient one. So Δ[eU] has nonnegative integer coefficients summing to q^s, one per path.
  2. Δ is G-equivariant, so Δ[eU] is U-invariant.
  3. The coordinate path ends at [eV] with standard frames.
  4. The U-orbit of [eV] has q^s elements, because U∩V = 1. So Δ[eU] = Σ_u [uV].

  This proves that the outward and return reversals do not depend on the reduced word, for regular representations, without the hexagon identity. It extends to all representations by naturality.
* **Left and right conventions.** R commutes with the left G-action and with the right action of the Levi L, because L normalises U and V. So C[G/U] = ⊕_α Ind(π_α) ⊗ π_α^*, with R acting on the first factor. ✓

Checked by exact computation (`sec1.py`). Crossings are written in the coset model as [gU_a] ↦ Σ_x [g u_x w_k U_{a'}], with u_x the elementary block unipotent and w_k the block swap. The outputs:

* Composites along σ1σ2σ1 and σ2σ1σ2 equal Φ_{w0}: [gU] ↦ Σ_u [g u w0 U_rev] exactly. Cases: GL_3(F_3) with (1,1,1); GL_4(F_2) with (1,1,2) and (2,1,1).
* For GL_4(F_2) with (1,1,1,1), three reduced words for w0 in S_4 all equal Φ_{w0}.
* Outward reversal followed by return reversal equals R computed from the definition Σ_{u,v}[guvU], exactly.
* The transpose of an elementary crossing equals the reverse crossing.
* Ψ = Φ^T and R = R^T held in every full-space case listed under §5.

## §2. Squared singular values at one crossing

* The diagonal block at A of B^*B is q^{ab} I: there are q^{ab} complements, and each round trip is the identity. ✓
* For X = Y, B = B_{X,X}^*. B has zero diagonal blocks because A is never a complement of itself, so tr B = 0 on the whole induced space. ✓
* B is G-equivariant and self-adjoint, and the row and column constituents each occur once. So B is a real scalar x on the row and y on the column. Then x + t y = 0 and x^2 + t y^2 = (1+t)h, so x^2 = ht and y^2 = h/t. ✓
* The Green inputs are standard. R_L^G(ρ⊗ρ') is irreducible for ρ ≇ ρ' (no nontrivial element of the relative Weyl group fixes ρ⊗ρ'). End(ρ*ρ) is the Hecke algebra of S_2 with parameter q^d, whose generic degrees are 1 and q^d. ✓ The labelling issue is finding 1.

Exact computations of B on Ind(σ⊗σ) (`sec1.py`, σ-quotient model, 1-dimensional σ):

| case | dim | symmetric | trace | eigenvalues of B | eigenvalues of B^2 |
|---|---|---|---|---|---|
| ρ = trivial of G_1, GL_2(F_3) | 4 | yes | 0 | 3 (×1), −1 (×3) | 9, 1 |
| ρ = sign character ε of F_3^*, GL_2(F_3) | 4 | yes | 0 | −3 (×1), 1 (×3) | 9, 1 |
| ρ = K, the cuspidal of GL_2(F_2) (d=2) | 35 | yes | 0 | 8 (×7), −2 (×28) | 64 = q^{d²+d} on the 7-dim row, 4 = q^{d²−d} on the 28-dim column |

The sign of B depends on ρ. Compare the first two rows: for rank-1 ρ the sign on the row constituent is ρ(det w) = ρ(−1), where w is the block swap. So the document is right to avoid choosing a sign convention (line 52). The squared values are exactly as claimed, and the degree ratio 28/7 = q^d.

## §3. Full twist on a cuspidal word (the crux)

(a) **Basis of End_G(W).**
* Path count: each crossing of a pair (i,j) offers q^{r_i r_j} complements, so a reduced word for w has q^{N(w)} paths. ✓
* Orbit count: P_A ∩ P_{A^w} has the same diagonal blocks as P_A, and its off-diagonal block vanishes exactly on the inverted pairs. So |P_A·A^w| = q^{N(w)}. ✓
* Equivariance: P_A maps paths from A to paths from A. So every orbit point has at least one path, hence exactly one, and no path ends elsewhere. ✓
* Disjoint supports: the relative position of A^w with respect to A is the matrix r_i δ_{w(i),l}, which determines w, including for equal colours. ✓
* Dimension: Σ_ν D_ν² = ∏_ρ Σ_{τ⊢m_ρ}(f^τ)² = ∏ m_ρ!. This agrees with |W(σ)| in Howlett–Lehrer. ✓

The argument is correct.

(b) **Centrality.** φ is a functor on the coloured braid groupoid; this needs the braid relations (finding 4). Δ² is central in B_ℓ, and colour-preserving lifts go from W to W. So φ(Δ²) commutes with the whole basis and lies in the centre of ⊕_ν M_{D_ν}(C). Hence it is a scalar on each isotypic component, multiplicity space included. ✓

(c) **Determinant.**
* Hom(π_ν, −) with <f,g> = f^*g ∈ End(π_ν) = C turns T^* into the adjoint. Each crossing c_k = id_P * B * id_Q is invertible, since c_k^*c_k is a positive scalar on each summand. Absolute determinants of maps between different D-dimensional inner-product spaces multiply. So det(F_W|Hom) = ∏_k det(c_k^*c_k|Hom). ✓
* Adjacent pair inside a longer word: legitimate. The flag model of P*(X*Y)*Q is an orthogonal sum over flags, the associativity identifications are isometries, and (S*T)^* = S^**T^*. ✓
* Orthogonality: P*row*Q and P*col*Q are the images of id*e*id with e the self-adjoint isotypic projection on ρ*ρ. So they are orthogonal, and Hom(π_ν, W') splits orthogonally into the D_+- and D_−-dimensional pieces. ✓
* D_± does not depend on the position or the intermediate word, because multiplicities depend only on the class in the commutative Grothendieck ring. That class is s_{(2)}s_1^{m−2} (resp. s_{(1,1)}s_1^{m−2}) in colour ρ, times the other colours. ✓
* (D_+ − D_−)/D = (f^{τ/(2)} − f^{τ/(11)})/f^τ = χ^τ((12))/f^τ, and C(m,2)·χ^τ((12))/f^τ = c(τ) (Frobenius / Jucys–Murphy). ✓
* Exponent total: for distinct colours r_i r_j D; for colour ρ, C(m_ρ,2) d² D + d D c(ν_ρ). The sum is D(Σ r_i r_j + C(ν)). ✓
* F_W = Δ^*Δ is positive definite, so the positive D-th root is legitimate. ✓

Exact tests of (2) beyond Iwahori–Hecke theory, with multiplicity spaces of dimension L = 2 in non-unipotent series (`brute.py sigma`). All matched (1)/(2), with exact minimal-polynomial checks:

| G | composition, σ (word) | dim | brute-force exponents (multiplicity) | note |
|---|---|---|---|---|
| GL_4(F_3) | (1,1,1,1), 1⊗1⊗1⊗ε | 2080 | 3 (1080), 6 (960), 9 (40) | 960 = D_ν·L with L = 2; a single eigenvalue 3^6 |
| GL_4(F_3) | (1,1,1,1), ε⊗1⊗1⊗1 | 2080 | same | |
| GL_4(F_3) | (1,1,1,1), 1⊗ε⊗1⊗ε | 2080 | 4 (1170), 6 (780), 8 (130) | |
| GL_5(F_2) | (2,1,1,1), K⊗1⊗1⊗1 | 3255 | 6 (1240), 9 (1860), 12 (155) | 1860 = 930·2, L = 2 |
| GL_5(F_2) | (1,1,2,1), 1⊗1⊗K⊗1 | 3255 | 6 (1240), 9 (1860), 12 (155) | same as K first |
| GL_5(F_2) | (2,2,1), K⊗K⊗1 | 1085 | 6 (868), 10 (217) | repeated rank-2 cuspidal in a longer word; the transposed labelling predicts 6 (217), 10 (868), which is wrong |
| GL_5(F_2) | (2,1,2), K⊗1⊗K | 1085 | 6 (868), 10 (217) | the K–K crossing is separated by the other strand |
| GL_5(F_2) | (1,2,2), 1⊗K⊗K | 1085 | 6 (868), 10 (217) | |

## §4. Cabling and multiplicities

* The braid identity Δ_n² = (cabled Δ_b²)·∏Δ_{n_i}² is standard; sliding the internal reversals through the cabled reversal is naturality. ✓
* The restriction to π_{α_1}*⋯*π_{α_b} is naturality of the block braiding. ✓
* The ν-isotypic part of the summand lies in that of W_1*⋯*W_b, and F_{W_i} acts on π_{α_i} by the scalar from (2). Dividing gives the exponent s + C(ν) − Σ C(α_i), because the cross-block strand pairs sum to Σ_{i<j} a_i a_j. ✓
* Multiplicity: C[G/U] ≅ ⊕_α (π_{α_1}*⋯*π_{α_b}) ⊗ (multiplicity spaces of dimension ∏ D_{α_i}), so the weight is D_ν L ∏ D_{α_i}. ✓
* The weights add to |G/U|: Σ_α ∏D_{α_i} · |G/P| ∏D_{α_i} = |L|·|G/P| = |G/U|. I also checked this numerically for every predicted spectrum.

## §5. Tests of formula (1) on the whole space C[G/U]

The predictor (`predict.py`) implements (1) from scratch: cuspidal counts by Möbius inversion, the degree formula above, and Littlewood–Richardson coefficients via Jacobi–Trudi and Pieri. Sanity check: Σ dim² = |G| for GL_n(F_q) with (n,q) ∈ {(2,2),(2,3),(2,5),(3,2),(3,3),(3,4),(4,2),(4,3),(5,2)}.

Brute force (`brute.py full`) builds R from its definition by coset canonical forms, independently of the braided model. Spectra are given as exponent: multiplicity. Every row matched (1) exactly, and every row passed an exact check that ∏_e (R − q^e) = 0 modulo two primes (a deliberately dropped root was correctly rejected). The largest relative floating-point error in reading off q^e was 1e-12.

| G | composition | N = \|G/U\| | spectrum (= formula (1)) |
|---|---|---|---|
| GL_2(F_2) | (1,1) | 3 | 0:2, 2:1 |
| GL_2(F_3) | (1,1) | 16 | 0:6, 1:8, 2:2 |
| GL_2(F_4) | (1,1) | 45 | 0:12, 1:30, 2:3 |
| GL_2(F_5) | (1,1) | 96 | 0:20, 1:72, 2:4 |
| GL_3(F_2) | (1,1,1) | 21 | 0:8, 3:12, 6:1 |
| GL_3(F_2) | (1,2) and (2,1) | 42 | 0:16, 1:6, 2:7, 3:12, 4:1 |
| GL_3(F_3) | (1,1,1) | 416 | 0:54, 2:234, 3:48, 4:78, 6:2 |
| GL_3(F_3) | (1,2) and (2,1) | 1248 | 0:162, 1:336, 2:572, 3:176, 4:2 |
| GL_3(F_4) | (1,1,1) | 2835 | 0:192, 2:1512, 3:750, 4:378, 6:3 |
| GL_4(F_2) | (2,2) | 1260 | 0:256, 2:272, 4:588, 6:143, 8:1 |
| GL_4(F_2) | (1,1,2), (1,2,1), (2,1,1) | 630 | 0:128, 2:56, 4:314, 6:103, 8:28, 10:1 |
| GL_4(F_2) | (1,1,1,1) | 315 | 0:64, 4:168, 6:40, 8:42, 12:1 |
| GL_4(F_2) | (1,3) and (3,1) | 2520 | 0:512, 1:336, 2:504, 3:390, 4:693, 5:84, 6:1 |

**GL_2(F_q), (1,1).** The formula gives:
* q² with multiplicity q−1: the characters χ∘det;
* 1 with multiplicity q(q−1): the twisted Steinberg representations;
* q with multiplicity (q−1)(q−2)(q+1): principal series with χ_1 ≠ χ_2.

All of these are confirmed for q = 2, 3, 4, 5.

**GL_3(F_2), (1,2), worked by hand.** The cuspidal K of GL_2(F_2) enters through α_2 = K. The contributions are:

| α_2 | exponents (multiplicity) |
|---|---|
| trivial of GL_2 | 4 (1), 1 (6) |
| Steinberg | 3 (12), 0 (16) |
| K | 2 (7) |

These are exactly the brute-force counts.

**GL_4(F_2), (2,2), repeated rank-2 cuspidal.** The (K,K) block contributes q^6 on the 7-dimensional row and q^2 on the 28-dimensional column. That is why this case separates the two labelling conventions (finding 1).

After writing all of the above I compared with the table in NOTES.md. Every overlapping case agrees entry by entry.

## §6. Remarks

* Nonnegativity: correct.
* Upper bound 2s: correct. R is a nonnegative symmetric integer matrix with constant row and column sums q^{2s} (checked), and 2s is attained exactly on the q−1 characters χ∘det: multiplicity q−1 in every computed case, as (1) predicts.
* Normalization check: correct as algebra. See finding 5 for the part I could not check.

## §7. Novelty (one web search and three fetches of the posing paper's page; not exhaustive)

Closest known statements I am aware of:

* **Borel, trivial character.** Here R is T_{w0}² in the Iwahori–Hecke algebra H(G,B) (with u ∈ U, v = w0u'w0, and w0² = 1). T_{w0}² is central and acts on the λ-component by q^{N+c(λ)} in this labelling, i.e. q^{2N − a_λ − A_λ}. This is the classical (Springer) formula for T_{w0}²; see Geck–Pfeiffer, *Characters of finite Coxeter groups and Iwahori–Hecke algebras*, ch. 9 (I did not re-check the exact numbering). The posing paper itself, as summarised, mentions the link to T_{w0}² for the complete-flag case, citing Lusztig.
* **Trivial Levi representation, any parabolic.** On C[G/P], R = q^{−2N_L}·T_{w0}² with N_L = Σ C(a_i,2). This is consistent with the cabling identity in §4, so the unipotent part of (1) follows directly from the classical result.
* **Cuspidal words.** Formula (2) for one colour is Springer's formula for H(S_m, q^d) once the crossing is normalised: ±q^{−(d²−d)/2}·B satisfies T² = (q^d − 1)T + q^d. For several colours, the extra input is the Howlett–Lehrer / Howlett–Kilmoyer intertwiners between different orderings of the Levi, whose squares are the scalars q^{r r'}. So (2) is close to known machinery: Howlett–Lehrer 1980, Green 1955, Zelevinsky LNM 869, Dipper–James.
* **Analogies.** The pattern q^{C(ν) − ΣC(α_i)} is the finite-group analogue of the ribbon twist θ_λ ∝ q^{c(λ)} for quantum gl_N. Elias–Hogancamp's categorical diagonalisation of full twists ([arXiv:1801.00191](https://arxiv.org/abs/1801.00191)) is a categorified analogue on the Hecke side.
* **Literature search.** I found no source stating (1), or the full-twist scalar for the Joyal–Street braiding, explicitly. The search was one query for "Joyal-Street braiding GL_n(F_q) full twist eigenvalue content Harish-Chandra", which returned nothing relevant.
* **Assessment.** As stated for this operator, (1) is plausibly new. To experts it is a fairly direct consequence of Howlett–Lehrer theory plus Springer's formula. The determinant argument in §3 is a neat way to avoid fixing the normalisations of the Howlett–Lehrer operators. Priority is not settled by my check.

## What I did NOT check

* The contents of Joyal–Street (1995) and Street's exposition: whether the complement formula with coefficient one is literally their braiding, and whether they give a presentation of End(W). The proof needs only the braid relations and naturality, which I checked on regular representations in small cases. Naturality is evident from the formula.
* The posing paper's §7, equation (7.2) and Proposition 7.9. The fetch returned only §§1–6.4; facts about §§2–3 come from a machine summary. Separately, that summary reported Theorem 4.1 of the posing paper as (ℛ−q²)²(ℛ−q)(ℛ−1) = 0. Since ℛ is symmetric, its minimal polynomial has simple roots: my exact check gives (ℛ−q²)(ℛ−q)(ℛ−1) = 0 for GL_2. That misprint, if real, is in the posing paper, not in PROOF.md.
* Green's degree formula and the Littlewood–Richardson rule are used as inputs. Both are standard, and both are spot-checked by the predictor's sanity checks and by the agreement with brute force.
* Repeated cuspidals of rank ≥ 2 at q ≥ 3, which would need explicit matrices for 2-dimensional cuspidals of GL_2(F_3).
* A repeated rank-2 cuspidal with a multiplicity space of dimension ≥ 2, which needs GL_6.
* Any symbolic-in-q verification.
* Check.lean: I read it and compiled it (`lake env lean`). Both lemmas print only propext, Classical.choice and Quot.sound. They are elementary algebra and do not touch the representation theory.

## Commands run (from the repository root unless noted; scratch in `.scratch/radon-review/`)

```
lean/capped.sh -m 4G uv run --with numpy python -c "import numpy"            # tooling check
lean/capped.sh -m 4G python3 .scratch/radon-review/predict.py                # predictor sanity checks
cd .scratch/radon-review
for q in 2 3 4 5; do ../../lean/capped.sh -m 4G uv run --with numpy python brute.py full 2 $q 1,1; done
for b in 1,1,1 1,2 2,1; do ../../lean/capped.sh -m 4G uv run --with numpy python brute.py full 3 2 $b; done
for b in 1,1,1 1,2 2,1; do ../../lean/capped.sh -m 4G uv run --with numpy python brute.py full 3 3 $b; done
for b in 2,2 1,1,2 1,2,1 2,1,1 1,1,1,1 1,3 3,1; do ../../lean/capped.sh -m 4G uv run --with numpy python brute.py full 4 2 $b; done
../../lean/capped.sh -m 4G uv run --with numpy python brute.py full 3 4 1,1,1
../../lean/capped.sh -m 4G uv run --with numpy python brute.py sigma 4 2 2,2 K,K
../../lean/capped.sh -m 4G uv run --with numpy python brute.py sigma 4 3 1,1,1,1 triv,triv,triv,eps     # also eps,triv,triv,triv and triv,eps,triv,eps
../../lean/capped.sh -m 4G uv run --with numpy python brute.py sigma 5 2 2,1,1,1 K,triv,triv,triv       # also 1,1,2,1 triv,triv,K,triv
../../lean/capped.sh -m 4G uv run --with numpy python brute.py sigma 5 2 2,2,1 K,K,triv                 # also 2,1,2 K,triv,K and 1,2,2 triv,K,K
../../lean/capped.sh -m 2G uv run --with numpy python sec1.py                                            # §1 braid words, §2 B
cd lean && ./capped.sh -m 8G lake env lean ../results/radon-spectrum/Check.lean
```

Logs: `.scratch/radon-review/sigma_runs.log`, `.scratch/radon-review/sigma_runs2.log`. The full-space outputs were printed to the terminal; rerun the commands above to reproduce them.
