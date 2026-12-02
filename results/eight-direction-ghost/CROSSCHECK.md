# Referee report on PROOF.md (eight-, nine- and ten-direction ghost bounds)

Reviewer: independent referee agent, 2026-11-26. Scope: `PROOF.md`, `NOTES.md`, `verify.py` in this folder,
with `../seven-direction-ghost/NOTES.md` §§2–5 read for context. Scratch scripts: `.scratch/review-eight/`.

## Verdicts

1. **ψ(8) = 12 (Lemmas 1–7):** I found no error after deriving every step of Lemmas 1–7 myself, recomputing
   all 85 mod-3 rank cases of Lemma 4 with independent code, and testing the rank claims exactly on large
   families of rational octics. The upper bound (the 12-point product) also checks out.
2. **ψ(9) ≥ 15 (Lemmas 8–9):** I found no error after deriving Lemma 9 step by step, reproducing the Lemma 8
   certificate with an independent implementation (full precision, no refinement), and running negative
   controls on the certificate procedure. This result is computer-assisted.
3. **ψ(10) ≥ 18 (Lemmas 8, 10):** I found no error after deriving Lemma 10 step by step and reproducing the
   degree-10, -11 and -12 certificates independently. The degree-12 counts match the NOTES table exactly.
   This result is also computer-assisted.

## FATAL

None found.

## GAP

None found that affects any of the three claims. Every step I could not find in the text, I could fill in
myself in a few lines (see MINOR).

## MINOR (presentation; none changes a conclusion)

- **M1, §7 line 68 (dependence on Alpers–Larman for n ≥ 9).** The citation is used only to get |S| > 16 for
  Lemma 6. It can be dropped: for n ≤ 8, Lemma 1 gives r_3 ≤ 7, so there are at least three independent cubics
  through S. Take two of them. A gcd of degree 0 allows ≤ 9 < 16 sites. A line allows ≤ 4 sites off it, so ≤ 6
  hull vertices < 16. A conic allows ≤ 1 site off it, which the exceptional-site step (2+1−1 ≤ 7) removes,
  and then Lemma 5 applies. I did not re-read the cited theorem.
- **M2, §1 line 11.** The step "r_j ≤ n−1" concludes that evaluation onto ℝ^F is not surjective. Equating
  this with r_j uses the previous paragraph's fact (2j ≤ s) that the kernel on F equals the kernel on S.
  The text should say so.
- **M3, §10 line 100.** "Choose a quartic through S" needs degree exactly four for Lemma 2(1). Multiplying by a
  monomial fixes this, as done in §7 and §9.
- **M4, §4.** Before reducing mod 3, the form should be rescaled to the product of the balanced *primitive*
  factors, because the overall rational multiplier need not be a 3-adic unit. The text says "scaling is
  immaterial" only in §8.
- **M5, §8 table.** For degree 10, all three bounds are claimed with a possible double factor, but only H_3 ≥ 4
  is needed in that case (Lemma 9). The stronger statement is certified (by both verifiers), so this is harmless.
- **M6, §5.** The conic exclusion works already for m ≥ 7 (at most six orientation-reversing elements). It is
  stated for m ≥ 8, which is harmless.
- **M7, §9 line 94.** The cubic-count step does not mention a cubic B with a repeated component (for example
  ℓ²ℓ′), where "every vanishing member of V_j is a multiple of B" can fail. The case analysis still covers it:
  gcd(q, B) = ℓℓ′ falls in the "gcd degree two" branch, and Lemma 5 excludes S lying on two lines. This is worth
  one sentence.

## What I verified independently

### Derivations (by hand, line by line)

- **Lemma 1.**
  - P_m | M_k: the sites have integer coordinates, the directions are pairwise non-proportional, and ℚ[U,V] is a
    UFD. Comparing coefficients of M_k = 0 for k < m gives L(V_{m−1}) = 0.
  - E_i ⊥ E_j for i + j ≤ s, because uv ∈ V_{i+j}.
  - r_j ≤ n for 2j ≤ s (the square identity).
  - r_j ≤ n−1 for 2j+1 ≤ s: deg(lq²) ≤ 2j+1 forces q = 0 on G, while L(q²) = 1. Swapping colours only changes
    the sign of L.
- **Lemma 2.**
  - (1) The index convention H_d = (h_{i+j}), rows i ≤ k−d, with c_j as the coefficient of x^j y^{d−j}, is
    correct. Lower-degree terms of q·x^i y^{k−d−i} have degree < k and are killed.
  - (2) h_j(M_k) = L(x^j y^{k−j}) exactly, so H_t(M_{2t}) *is* the Gram matrix of [·,·] on the restricted
    degree-t monomials, with no scalar. E_{t−1} is isotropic and E_t ⊂ E_{t−1}^⊥, so the form on E_t factors
    through E_{t−1}^⊥/E_{t−1}, which has dimension 2n − 2r_{t−1}. Hence rank ≤ 2(n − r_{t−1}).
    Lower-degree parts cannot interfere because the vectors are the monomials themselves.
  - Invariance: A(U,V) = φ((Ux+Vy)^k) with φ(x^j y^{k−j}) = h_j. Substitution in A corresponds to the transposed
    substitution in φ, which changes both monomial bases invertibly. This works over ℚ, and over ℤ_(3) or 𝔽_3
    when all C(k,j) are units.
- **Lemma 3.**
  - The change in Σ v_p(det) is C(m,2) − [b(m−b) + 2·C(b,2)] = C(m,2) − b(m−1). This is negative iff b > m/2.
  - After the move, the class vectors are (a,b) with p | a, p ∤ b. The map (a,b) ↦ (a/p, b) keeps them primitive,
    and the other vectors (a, pb) are primitive since p ∤ a. So no re-primitivisation is needed.
  - The quantity is a nonnegative integer, so the descent cannot stick.
  - Repeated-factor variant: the omitted pair would contribute 1 − 2e, giving a change ≤ C(m,2) − b(m−1) + 1.
    This is −8 for m = 10, b ≥ 6 and −4 for m = 11, b ≥ 6.
- **Lemma 4.**
  - C(8,j) ∈ {1, 8, 28, 56, 70} are prime to 3. lcm = 280 = 2³·5·7 ≡ 1 (mod 3).
  - A nonzero F_3 minor of the balanced form lifts to a nonzero ℚ-minor. The ℚ-rank of the balanced form equals
    that of the original form by Lemma 2 invariance.
  - Unordered profiles: partitions of 8 into ≤ 4 parts each ≤ 4. There are exactly the 8 listed (85 ordered).
- **Lemma 5.**
  - Hull: ≥ 2m edges, because each supporting line parallel to a direction holds a site of each colour.
  - Exceptional sites: the product B·∏ℓ_z isolates one site, with degree b + e − 1.
  - Conic: chord maps R_v exist (B_2(v) ≠ 0, else the line would be a component). R_v is affine, an involution
    on S, and its linear part has eigenvalues −1 on v and +1 on the Q-orthogonal line. The maps for different v
    are distinct. The finite affine stabiliser has rational linear parts, so the rotation order is in
    {1,2,3,4,6} and there are ≤ 6 reflections.
  - Bézout off the gcd: the homogenisations of coprime residuals are coprime, because z does not divide either.
  - Choosing a pair that realises the gcd of a space: a real vector space is not a finite union of proper
    subspaces. The sets {g : π^{e_π+1} | g} are real-linear and proper.
- **Lemma 6.** Bézout counts 16 / 9 / 4 / 1. The degree-1 case gives ≤ 11 vertices < 16. In the degree-2 and -3
  cases, e ≤ 4 and 1, so b + e − 1 ≤ 5 ≤ 7. A 4-dimensional space cannot have a cubic gcd, since dim(C·V_1) = 3.
- **Lemma 7.**
  - Case r_3 < 10 uses L(V_7) = 0 (Lemma 2(1), k = 8, d = 3) and the full column rank of H_3(P_8).
  - Case r_3 = 10 forces n = 11, because r_3 ≤ n−1. Then rank H_4(M_8) ≤ 2 < 4.
  - After that, L(V_8) = 0, so the square identity gives ≥ 15 − n ≥ 4 quartics, and |S| ≥ 18 > 16.
- **Lemma 8 procedure (verify.py).**
  - Normalisation: the two- and three-representative change is in GL_2(ℤ_(2)). Diagonal unit rescaling sends
    the third representative to U+V. Every other factor becomes U + tV (t even or odd) or tU + V (t even),
    with t ∈ ℤ_(2).
  - `times_linear` is correct. `primitive_quadratics` lists exactly one representative of each of the
    7·4^{k−1} projective primitive classes mod 2^k.
  - `rank_bound` computes the number of Smith invariants of valuation < k. That is a valid lower bound for every
    ℤ_(2)-lift, and multiplying by lcm C(k,j) keeps everything sound even where it wastes precision.
  - The refinement correctly uses parent = reduction mod 2^{k−1}, for products and for quadratics.
- **Lemmas 9 and 10.** I checked each step against the hypotheses actually available at that point:
  - Lemma 9: L(V_8) = 0 gives the quartic. M_9 = 0 gives L(V_9) = 0 and so r_4 ≤ n−1 ≤ 13. Lemma 6 gives the
    cubic. Then r_5 = 15, M_10 = P_9·ℓ = 0, L(V_10) = 0, and 15 ≤ n.
  - Lemma 10: both r_4 branches. Then ≥ 4 quintics. Every gcd case closes: 25 sites; 18 vertices < 20;
    2+9−1 = 10 ≤ 10; 3+4−1 = 6. Then M_11 = 0, M_12 = 0, and r_6 = 18 ≤ n.

### Numerical tests (all exact or rigorously certified; scripts in `.scratch/review-eight/`)

- **`verify.py --extensions`** (authors' code): passes in 7.0 s. It reproduces every count in the NOTES tables.
- **`cert.py` / `cert_run.py`** (independent code). Products are built from multisets of residues class by class,
  and ranks come from a batched minimal-valuation Smith form over ℤ/2^L.
  - Lemma 4: all 85 ordered profiles. Rank counts {(4,4): 31, (4,5): 54} match. All 8 residue strings in the
    PROOF table match. Ranks are invariant under all S_4 permutations, and the image of GL_2(F_3) on P¹(F_3)
    has order 24. Of the 80 *unbalanced* profiles, 40 fail a target, so the balancing step is genuinely needed.
  - Lemma 8, tested at the maximal modulus with **no refinement** (valid because the certified rank is
    monotone in L). Every product passed every target. Products per profile:
    - degree 9 at 2^4: 576 / 3,072 / 4,096;
    - degree 10 at 2^5 (H_3 ≥ 4, H_4 ≥ 5, H_5 ≥ 5): 16,384 / 12,288 / 114,688 / 147,456 / 301,056;
    - degree 11 at 2^1: 1 each.
  - Degree 12, with my own refinement: 0 uncertified. Final counts 16, 16, 32, 4,608, 1,152 at
    4, 4, 4, 16, 8, identical to NOTES.
  - Negative controls (the procedure must not certify false statements):
    - "H_4(P_8) ≥ 5" (false: the 12-point ghost's directions give rank 4) stays uncertified at 2^3, 2^5 and 2^6
      in every profile.
    - "H_2(P_6) ≥ 3" (false, see below) stays uncertified in profile (2,2,2) at 2^3 and 2^6.
  - Positive control: "H_3(P_8) ≥ 4" (true) is certified at 2^5 in all four 2-balanced octic profiles. This is a
    second, 2-adic proof of the H_3 half of Lemma 4.
- **`pencil.py`: pencil tests over ℚ̄.** Fix k−1 directions and let the last factor αU + βV range over all of P¹.
  This automatically includes the repeated-factor cases. The test certifies the rank bound at *every* point of
  P¹(ℚ̄) via mod-p gcds of Cauchy–Binet compressions (p = 2³¹−1, Gauss's lemma in homogeneous form), with exact
  sympy analysis of any flagged case.
  - All bases from the 16 directions with |a|,|b| ≤ 3, exhaustively: degree 8 (11,440 bases; H_3 ≥ 4, H_4 ≥ 4),
    degree 9 (12,870; H_4 ≥ 5), degree 10 (11,440; three bounds), degree 11 (8,008; H_3 ≥ 4).
  - Random samples of 15,000 bases per degree with |a|,|b| ≤ 4, 6 and 9.
  - Degree 12, P_10·Q: 300 random bases per range, each with about 28 quadratic pencils Q_0 + tQ_1, including
    U²+V², U²+3V², U²+UV+V², U²−2V², U², UV, V².
  - Result: **zero rank drops anywhere**, not even at irrational points.
  - Controls are detected correctly: the Eisenstein sextic, and the octic H_4 ≥ 5 claim, where the drop is found
    at the deleted direction and at other rational points.
- **`structured.py`:** 15 structured families, each run for degrees 8–11 with the exact ranks of the set and a
  pencil test for every (k−1)-subset; for degree 12, 45 special-Q pencils per family.
  - Families: slopes in arithmetic progression (with and without ∞), ±t, a single residue class mod 6 and
    mod 30, powers of 2, ±2^t, the orbit {t, 1/t, −t, −1/t}, Eisenstein-type slopes, squares, primes,
    harmonic, the verify.py list, Farey, and large Fibonacci-type coefficients.
  - Result: 0 failures. H_4(P_8) = 4 occurs, and is allowed.
- **`ghosts.py`, structural checks on known ghosts.** Every inequality of Lemmas 1 and 2 holds, and Lemma 2(1) was
  checked on every kernel polynomial.
  - 8 directions, n = 12: s = 7, M_8 = 8!·P_8 ≠ 0, r_3 = 10. rank H_4(M_8) = 4 = 2(n − r_3), so Lemma 2(2) holds
    with equality. rank H_4(P_8) = 4, the Lemma 4 bound attained. So the method stops at 12 for exactly the
    reason NOTES gives.
  - 9 directions, n = 18: s = 8, M_9 = −9!·P_9, r_4 = 15 (no quartic, as Lemma 8 requires), rank H_4(P_9) = 5.
  - 10 directions, n = 20: s = 9, r_4 = 15, rank H_5(M_10) = 6 ≤ 10. The hull vertex counts are 16, 18 and 20,
    exactly 2m.
  - The seven-direction 10-point ghost: s = 6, r_3 = 10 = n, no cubic.
- **`misc.py`.**
  - r_j = 3j for j = 3..6 on points of a nodal cubic, a cuspidal cubic, a line plus a conic, and three lines.
  - Low-degree analogues of the rank lemma, over all bases with |a|,|b| ≤ 3:
    - degree 5 (H_2 ≥ 3): no drops at all;
    - degree 7 (H_3 ≥ 4, the seven-direction parity lemma): 10 pencils drop over ℚ̄, but none at a rational
      direction outside the base;
    - degree 6 (H_2 ≥ 3): 104 bases have a rational drop at a new direction. So the degree-6 analogue is
      **false**.
- **Small analogues (m = 5, 6, 7).** I built the 6-direction ghost with n = 6: one D_6-orbit on the ellipse
  x² + 3y² = 28, with directions (0,1), (1,0), (1,±1), (3,±1).
  - S lies on a conic and M_6 = 2880·P_6 ≠ 0, with rank H_2(P_6) = 2. So both the conic exclusion (which needs
    m ≥ 7) and the degree-specific rank lemma genuinely fail at m = 6. The method cannot be pushed past the
    trivial bound ψ(6) ≥ 6.
  - For m = 5, the same template (a quintic rank lemma, then two conics) gives only ψ(5) ≥ 6. The ghost above
    with five of its directions attains 6.
  - For m = 7, the template gives 10, which matches the known upper bound.
  - No analogue contradicts a known value.

## What I did not check

- The literature citations: Alpers–Larman Theorem 2.2, Alpers–Gritzmann Figure 12, Ghiglione Table 3.1. I also
  did not check the priority screen. The upper-bound witnesses themselves were recounted.
- The bounded box search (`search_box.py`, `box15.cpp`) and its counts, and the "exploratory screens" paragraph
  of NOTES (512 of 7,680; mod-3 nonic; mod-11 decic). None of these enters the proof.
- Standard facts used without proof, which I checked by derivation only, not formally:
  - plane Bézout;
  - finite subgroups of GL_2(ℚ) have rotation orders in {1,2,3,4,6};
  - existence of a strictly positive supporting affine function at a polygon vertex.
- Nothing here is formalised in Lean. The finite certificates are trusted on the strength of two independent
  Python implementations (the authors' and mine) agreeing, plus the controls. Both run on CPython integer and
  numpy int64 arithmetic; I checked that int64 values stay below 2^62 in my batched code.
- I did not search for complex (non-rational) configurations beyond what the pencil tests incidentally cover.
  The claims concern rational forms only.
