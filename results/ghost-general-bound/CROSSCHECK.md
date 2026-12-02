**Verdict: NO ERROR FOUND** in the general theorem: Lemmas 1, 2, 4, 5, 6, Corollary 7 (bounds (4), (5)), refinement (6), Theorem 8 with its constant 1/9, and formula (7) for m >= 1024. Lemma 3, the weighted-support remark, Corollary 16, Lemmas 9, 12, 13, 14, Proposition 15 and Lemma 17 are also correct as stated.
One misstatement outside PROOF.md: the rank lemma in README.md drops the hypothesis m >= 2 and is **false for m = 1**. Several presentation issues are listed below. None affects a result.
Theorem 11 and Corollary 18 (computer-assisted) were not re-run. Their method is sound in principle. Independent p-adic counterexamples I built agree exactly with the primes and class profiles the verifier certifies or refuses (Section 5).

Referee: independent adversarial review, 2026-11-26. I formed my view and wrote my own tests before opening `verify.py` or `checks/TOM_general_rank_bound.py`. I read both only at the end, to compare them with the text (Section 5.4).

---

## 1. Summary of the most important findings

1. **The core chain is correct.** Lemma 1 gives P | A_k and m <= k <= n. Lemma 2 bounds |S| by the sum of catalecticant ranks. Lemma 4 balances the classes, Lemma 5 is the unique-minimal-term minor, Lemma 6 pins the pivot, and Corollary 7 follows. I checked each step by hand and tested it directly in exact arithmetic. The tests cover about 7,900 forms P*Q, about 1.2 million (class, t) pivot checks of (3) and (6) in actually balanced coordinates, about 23 million rank checks of (2), and 3,400 zero-line-sum arrays for Lemma 2. Nothing failed.
2. **Lemma 3 is not needed for Theorem 8 or (7).** Bounds (4) and (5) hold for every d, so summing them over d already gives (u+1)(k+1-u) without Lemma 3. The proof of Theorem 8 nevertheless cites Lemma 3. Lemma 3 is correct but only sketched. It is genuinely needed for Lemma 9's length claim, Theorem 11, Proposition 15, Lemma 17 and Corollary 18.
3. **Independent check of the certificate machinery.** For (m, k, d) = (11, 11, 5) I constructed two rigorous Q_2-points, verified by multivariate Hensel. Each is a form with 11 distinct roots in P^1(Q_2) and rank H_5 <= 5, so it has a nontrivial kernel. Both have balanced 2-adic profile (4,4,3), and that is exactly the one profile on which the run's dyadic test fails. The verifier then falls back to p = 3 there.
   For (7,7,3), (9,9,4) and (13,13,6) I built six rigorous Q_3-points. Every one lies in a profile that the run's ternary test fails, and the verifier certifies those three cases at p = 2.
   So the tests never certify a profile that has a genuine local counterexample. They are not vacuous, and the local obstructions they claim are real. This is evidence, not a proof, that the implementation is sound.

---

## 2. Priority 1: the general theorem

### Lemma 1 (first nonzero moment): statement true, proof correct
- A_j(-b_i, a_i) = sum over the lines of direction (a_i, b_i) of (label)^j times (line count difference) = 0. The linear factors are pairwise non-proportional, so P | A_j over the UFD Q[U,V].
- k >= m holds because a nonzero multiple of P has degree >= m. "L kills all polynomials of degree < k" holds because powers of linear forms span each homogeneous degree in characteristic 0. L(1) = 0 is part of this, either from A_0 = 0 or from P | A_0 with deg 0 < m.
- k <= n holds by Newton's identities on an injective rational projection. Injectivity plus disjointness gives distinct root multisets. Correct.
- Tested on 3,400 arrays (products of binomials, optionally times random Laurent multipliers, and binary products). In every case the first nonzero degree lay in [m, |S|-1], A_k vanished at every (-b_i, a_i), and k <= n held for the binary ones.

### Catalecticant set-up and rank invariance (Section 2, first paragraph): correct
- (d_U^i d_V^(k-d-i))(d_U^j d_V^(d-j)) A = k! h_(i+j), so H_d is the apolarity pairing. A linear substitution acts invertibly on both operator spaces.
- Tested: H_d ranks are unchanged under the integral and diag(1, p) substitutions used in balancing. About 20% of the 7,900 test forms were checked; there were no failures.

### Lemma 2 (filtered evaluation): statement true, proof correct
- Take a homogeneous g of degree d whose restriction lies in E_(d-1). Multiply g - r by monomials of degree k - d and apply L. This gives sum_j g_j h_(i+j) = 0, so the coefficient vector of g lies in ker H_d.
- Hence dim E_d - dim E_(d-1) >= (d+1) - dim ker H_d = rank H_d. Summing gives |S| >= dim E_k >= sum of the ranks. The only hypotheses used are "L kills degree < k" and supp L contained in S.
- Tested per degree, not just in sum: dim E_d - dim E_(d-1) >= rank H_d for every d <= k on all 3,400 arrays. There were 623 equality cases and no violation.

### Lemma 3 (binary rank sequence): statement true, proof correct but terse
- The result is classical: the apolar algebra of a binary form is a complete intersection.
- I re-derived every step of the sketch. Kernels form an ideal. A nonzero e-dimensional kernel in degree d gives at least e+1 dimensions in degree d+1, by the echelon/leading-exponent argument. Ranks are therefore nonincreasing after the first failure d0. Symmetry b_d = b_(k-d) then forces b_(d0) = d0 when d0 <= k/2, and a plateau up to k - d0.
- Gap in exposition only: "a strict decline before the middle ... would force a later increase by symmetry" deserves the one-line argument b_(k-d0) = b_(d0) < b_(d0-1) = b_(k-d0+1).
- Tested: the rank sequence equalled min(d+1, k-d+1, R) exactly on all 7,900 forms and 3,400 arrays. This includes orbit products, powers, monomial quotients and 2-adically clustered roots.
- **Not needed for Theorem 8 or (7).** Section 1, item 2 explains why. Presentation issue: the proof of Theorem 8 says "Apply (1) and Lemma 3" where "sum (4) over d" suffices.

### Lemma 4 (balanced coordinates): statement true, proof correct
- The potential change is C(m-a, 2) - C(a, 2) = C(m,2) - a(m-1). That is -1 per in-class pair, 0 per mixed pair and +1 per out-of-class pair. It is negative for a > m/2.
- Primitivity is preserved: in-class vectors become (a/p, b) with b a unit, and the others become (a, pb) with a a unit. The potential is a nonnegative integer, so the process terminates.
- My implementation asserts the exact potential change at every step. Over all runs it made about 13,000 balancing steps at p = 2, 3, 5, 7 with no assertion failure. The final largest class always lay in [ceil(m/(p+1)), floor(m/2)].
- One-repeat version: the bound C(m,2) - a(m-1) + 1 < 0 holds already for m >= 4. The stated m >= 7 is a stronger hypothesis than needed, which is harmless.
- Presentation: the proof moves the heavy class to "first coordinate zero" (the V class in the (a,b) <-> aU+bV convention), whereas Lemma 6 places the chosen class at U. Both are reached by unimodular changes, so nothing breaks.

### Lemma 5 (weighted Hankel pivot): statement true, proof correct
- Index ranges: the minor exists exactly when s <= min(d+1, k-d+1, J+1, k-J+1).
- Every permutation term of the s x s minor has index sum sJ, so the t-part of the weight is the same for all terms. Any non-antidiagonal term uses an index < J, which has strictly larger weight because J is the least index of minimum weight. The term h_J^s is therefore the unique term of least valuation. Strictness depends on taking the least minimizing index, and the lemma does that.
- Tested: rank H_d >= min(d+1, k-d+1, J+1, k-J+1) for every d, every class and 10 values of t per form. About 23 million checks, no failure.

### Lemma 6 (two classes after weighting): statement true, proof correct
- The cheapest choice is unique because 0 < t < 1 is strict on both sides. A class factor's V-term costs >= 1 > t. Another factor's U-term costs >= t > 0.
- At t = 0 or t = 1 uniqueness fails, so excluding the endpoints is necessary and correctly done.
- The lower bounds W + (1-t)(a-i) for i < a and W + t(i-a-q) for i > a+q are right.
- Dividing by binomials lowers each weight by v_i in [0, w], and the argument accounts for this correctly. Lemma 6 needs no distinctness or balance; only Corollary 7 uses balance.
- Tested directly, and this is the crux. After running my own Lemma 4 balancing, I moved every class (not only the largest) to U and computed the pivot J for t in {1/100, 1/10, 1/4, 1/3, 1/2, 2/3, 3/4, 9/10, 99/100, random}. I checked both inequalities of (3) and the refined (6).
  - Coverage: about 1.2 million checks at p = 2, 3, 5, 7, m in {2..10, 12, 13, 15, 18} and k up to 34. This includes k = 2^j - 1 (w = 0 at 2), k = 2^j, k = 3^j - 1, and k = 2m.
  - Direction sets: random of several heights, slope progressions, powers of 2, 2-adic and 3-adic clusters (1, 2^e j) and (1, 3^e j), and orbits of rational maps of projective order 3, 4 and 6.
  - Quotients Q: random, powers of a factor of P, products of factors of P, monomials, 2- and 3-adically weighted, and products of random linear forms.
  - Result: no failure of (3) or (6).

### Corollary 7, bounds (4) and (5): statements true for m >= 2, proof correct
- (4): in balanced coordinates a largest class has a >= s_p and m - a >= ceil(m/2) >= s_p. With t = 1/2 this gives J, k-J >= s_p - 2w. Correct.
- (5): I re-derived it. The discriminant of z^2 - (m-2w)z + a(m-a) - wm is (m-2a)^2 + 4w^2. The smaller root is the max-min over t, it lies below min(a, m-a) when w > 0, and it increases in a up to m/2. Integrality of J gives the ceiling. "When w = 0 this is s_p" uses s_p <= m/2, which holds for m >= 2.
- (5) is never weaker than (4), because sqrt(x^2 + w^2) <= x + w.
- Tested on all forms above at p = 2, 3, 5, 7, plus on the first moments of the 3,400 arrays: no failure for m >= 2. The bound is attained only in degenerate cases: (m,k,R) = (2, *, 2), (3, 3, 2), (5, 5, 3), (7, 7, 4) (full rank), and (6, 6, 2). The last is Lemma 12's order-6 orbit, where (5) at p = 3 gives exactly 2.
- **Edge case (statement false outside its hypothesis):** for m = 1, bounds (4) and (5) are false. A = U^3 has ranks [1,1,1,1], but the formula with w = 0 at p = 2 claims rank H_1 >= 2. PROOF.md correctly assumes m >= 2. **README.md's "Proved rank lemma" paragraph omits m >= 2, so as written it is false for m = 1.** Add the hypothesis there.

### Refinement (6) and the finite formula: correct
- The coefficient of weight exactly W at index a+j lies in [a, a+q], so its normalized weight is <= W - w_*. Combined with the lower bounds this gives (6).
- Taking max over t, then min over the admissible largest-class sizes a in [s_p, floor(m/2)], is the right order of quantifiers.
- psi(m) >= min_(m <= k <= B_m(m)) B_m(k) is right because n >= k.
- Implicit: R_(m,k) must be capped at floor(k/2)+1 before forming R(k+2-R). This is harmless, since the true rank is at most that.

### Theorem 8: statement true, proof correct
- Kummer and Legendre give v_2 C(k,i) <= floor(log2 k). I checked this against binomials for k < 200 and against the carry formula for k < 3000. So w <= floor(log2 m^2) for k <= m^2.
- (u+1) <= floor(m/2)+1, so (u+1)(k+1-u) is increasing in k.
- For k > m^2, Lemma 1 already gives n >= k > m^2 >= (m+2)^2/4 >= (u+1)(m+1-u). The proof writes "2n >= k+1", which comes from the support form; for binary ghosts n >= k is stronger. This is not an error.
- Computer check for m = 2..6000: the side conditions u <= floor(m/2), (m+2)^2 <= 4m^2 and (u+1)(m+1-u) <= m^2 all hold. u > 0 first at m = 73.
- Asymptotic constant: u = m/3 - O(log m), so the bound is about (m/3)(2m/3)/2 = m^2/9. The numeric ratio to m^2 is 0.1047 at m = 10^3, 0.1103 at 10^4, 0.11110 at 10^6 and 0.1111109 at 10^8. Correct.
- Presentation: the boxed bound is not monotone in m. It gives 109,592 at m = 1023 but 109,535 at m = 1024, because floor(log2 m^2) jumps. psi is nondecreasing (delete a direction), so a running maximum may be used.
- Presentation: the bound is no better than max(m, ceil(3(m-1)/2), 56) until m = 79, where it first exceeds them (154 versus 117). Readers should know Theorem 8 is vacuous for small m.

### Formula (7), m >= 1024: statement true, proof correct
- Every inequality in the proof holds:
  - w <= h+1 on [m, 2m];
  - delta <= w^2/(m-2s) < 1, using m - 2s >= (m-4)/3 and 3(h+1)^2 + 4 < 2^h for h >= 10;
  - 2w <= 4(h+1) <= 2^h/12 for h >= 10;
  - (m/4)(7m/4+2) > (m+2)^2/4.
- I checked both auxiliary inequalities for h = 10..199.
- Computer check, m = 1024..6000:
  - For every k in [m, 2m] I used the exact w(k). The (5)-rank is >= r and the length is >= r(m+2-r) in every case. The least slack is 361 sites, at m = 1024.
  - For k in (2m, m^2], the crude (4)-rank is >= m/4 and the length at k = 2m+1 is >= r(m+2-r) for every m.
  - m = 1024 gives r = 332 and the bound 115,204, matching README.md.

### Weighted-support remark (after Theorem 8): correct
- The interpolation polynomial at one site has degree |S|-1, so k <= |S|-1. Zero line sums give P | A_j exactly as before, including A_0 = 0.
- Lemmas 2 and 4-7 use only "L kills degree < k" and rationality of the weights.
- My 3,400 arrays include non-binary integer weights; Lemma 2 and Corollary 7 held on all of them.

---

## 3. Priority 2-3: Lemma 3 (above), Corollary 16

### Corollary 16: statement true, proof correct
- Binary case: matched pairs along occupied lines give a homogeneous rational linear system in the site coordinates. The original real solution lies in its real solution space, where rational points are dense. A nearby rational solution keeps the sites distinct, and the per-direction bijections keep every line count equal. New collinearities are harmless.
- Weighted case: imposing all incidences preserves the zero-line-sum equations exactly. Merged lines would also be harmless, since 0 + 0 = 0.
- Presentation: preserving "nonincidences" is not actually needed.

---

## 4. Priority 4: Lemmas 9, 12, 13, 14, Proposition 15, Lemma 17

### Lemma 9: statement true, proof correct
- Squared-factor case: the form is w^(k-1)(alpha w + beta z), with at most 2 roots.
- Real-split case: at most 2 real roots.
- Conjugate case: the ratio z/w is injective on P^1(Q). Ratios of roots are roots of unity in an imaginary quadratic field, so there are at most 6.
- Tested: 300 random forms with 7 to 14 distinct rational roots and random Q all had rank H_2 = 3. Sharpness: a 6-root order-6 orbit product has rank H_2 = 2.
- The length claim 2n >= 3(k-1) needs Lemma 3 and k >= 4.

### Lemma 12: statement true, proof correct
- I verified it exactly with orbits of T(u,v) = (-3v, u+3v). For m = 6, 18, 30 (1, 3, 5 orbits) the middle ranks are 2, 8, 14, each exactly m/2 - 1. With an even number of orbits (m = 12, 24) the middle rank was full.
- Re(V+iU)^m has rank sequence [1, 2, ..., 2, 1] for m = 5, 8, 13, 20.
- Relevant to Theorem 11: the m = 18 orbit example has rank H_7 = 8 exactly. That is precisely the rank Theorem 11 must certify at m = k = 18 (r = 8). This form gives length 96 = 2*48, so the claimed lower bound 48 has zero slack against it.

### Lemma 13: correct
- sum_d min(d+1, m-d+1) = floor((m+2)^2/4), checked for m < 30. The ceilings are 15 and 18.
- The construction through X = e^(tU), Y = e^(tV) is right.

### Lemma 14: asymptotic part correct; finite lists not run
- I checked the arithmetic by hand: at least H^2/4 >= m coprime pairs; at most 2HN+1 labels per direction; log2(N+1) <= 3l + 4.61 <= 11l; 33mHNl < N^2. Hence 2n <= N^2 = O(m^3 log^2 m).
- I did not run the 20 binary witness lists. The verifier's `check_witnesses` does.

### Proposition 15: correct as a conditional statement
- (1/3)(13/12 - 1/3) = 1/4 checks out. The window, monotonicity and the k > m^2 cases are handled correctly.

### Lemma 17: statement true, proof correct
- I checked each step:
  - equality forces the leading-form ideal to equal Ann(A_k);
  - the Koszul-complex Euler characteristic shows the middle homology I/(X,Y)I is 2-dimensional (socle B_k of dimension 1, B_0 of dimension 1);
  - the generator degrees r and s come from Lemma 3 and the length rs;
  - lifting to f, g gives the full vanishing ideal;
  - J(w) != 0 from e_w(x-u) and e_w(y-v);
  - the divided-difference determinant T(z,w) has joint degree <= k and vanishes off the diagonal, so L_z T(z,w) = lambda_w J(w) is independent of w.
- Tested on 534 equality arrays: the Jacobian-times-weight product was constant and nonzero on all of them. These arrays were all small (k <= 4, r = 2), so this is weak evidence. I did not test the m = 6, 7, 8 examples myself.

---

## 5. Sections 6 and Theorem 11, Corollary 18 (computer-assisted)

### 5.1 Is the method sound in principle? Yes
- **Lemma 10, coordinate normalization.** GL_2(F_2) is S_3 on three classes, and PGL_2(F_3) is S_4 of order 24, and both lift to GL_2(Z_(p)). Three representatives in distinct classes can be sent to U, V, U+V exactly, up to units, by a Z_(p)-change. This works because l_3 = alpha l_1 + beta l_2 with alpha, beta units.
- **One-repeat balancing for k = m+1.** Valid for m' >= 4.
- **Dyadic test.**
  - (8) is H_d c = 0.
  - Constraint (10): 2^(-beta) A is a unit times primitive factors times a primitive quotient (Gauss). The a factors reduce to U, so the ordinary chart coefficient of U-degree j < a has valuation >= beta + a - j. Chart (9) is the substitution U -> U - V, and h'_0 = 0 comes from the exact representative.
  - Lifting: the quadratic term vanishes modulo 2^(l+1) for l >= 1. min_j(v_j + min(v(h_j), l)) is a valid lower bound for beta.
  - Refinement: h_i = 2^(beta - v_i) e_i mod 2^(beta - v_i + 1), because odd binomial parts are 1 mod 2.
  - An empty survivor list is a genuine local obstruction.
- **Ternary test.** A unit pivot's Schur complement is determined modulo the current modulus. Dividing by 3 preserves rank. Products of class lifts and primitive quotients normalized at their first unit cover all local inputs.
- **"All profiles at the same prime" is necessary and correctly required.** A configuration's 2-adic and 3-adic profiles are unrelated, so certifying some profiles at 2 and the rest at 3 would not cover every configuration.
- **Theorem 11's proof.** The required rank per (m, k) follows from the stated rule. I recomputed the table: every required r satisfies r <= floor(k/2)+1. The tail k > floor(2(N-1)/3)+1 is covered by Lemma 9.
- **Corollary 18's logic.** I checked it line by line given the certificates. For m = 9: k = 10, 11 give lengths 32 and 36; k >= 12 gives 33; k = 9 forces R = 5. For m = 10: lengths 40, 40, 44 and 39, then the R = 5 pairing argument. The E_5 = E_4-perp and nondegeneracy steps are right, and the "unique quintic" count holds because dim E_4 = 15.

### 5.2 Independent structured probes of the certified ranks
- I built forms with many distinct rational roots and low catalecticant rank: products of orbits and sub-orbits of rational maps of projective order 6, 4 and 3, optionally times their own factors, extra linear factors or random quotients.
- For every (form, m) with m <= (number of distinct roots) and (m, k) in Theorem 11's table, I checked rank H_(r-1) = r. Over 67,757 such pairs (four seeds) there was no violation.

### 5.3 p-adic local points versus the verifier's choices (new evidence)
- **Method.** Fix k-2 random rational roots. Beam-search over residues (x, y) mod p^e for the last two roots so as to maximize the p-adic valuation of the gcd of the maximal minors of H_d. When the best valuation grows linearly in e, apply rigorous multivariate Hensel to the square system H_d(x,y)c = 0 with c normalized. The system is square in these cases, where k = 2d + 1. The Hensel condition is v(G) > 2 v(det Jac).
- **Results** (trials with linear growth / trials run):

  | (k, d) | p = 2 | p = 3 |
  |---|---|---|
  | (7, 3) | 0/4 | 3/12 |
  | (9, 4) | 0/16 | 4/16 |
  | (11, 5) | 4/16 | 0/16 |
  | (13, 6) | 0/16 | 3/16 |
  | (15, 7) | 0/12 | 0/12 |
  | (8,3), (10,4), (12,5), (14,5), (16,5), (17,6), (18,7), (19,8), (20,7), (19,6), (21,6) | 0/12 each | 0/12 each |

- **Hensel confirmations.** Rigorous points, each with all k roots distinct and distinct from the fixed roots:
  - 2 at (11, 5, p = 2), precision 2^23 and 2^24;
  - 2 each at (13, 6, p = 3), (9, 4, p = 3) and (7, 3, p = 3), precision 3^21 or more.
- **Comparison with the verifier** (imported read-only):
  - `certify_rank` returns prime 2 for (7,7,3), (9,9,4) and (13,13,6), and prime 3 for (11,11,5). This is exactly what the local points force.
  - At (11,11,5) the dyadic test fails on profile (4,4,3) only. Both rigorous Q_2-points have balanced 2-adic profile (4,4,3), and the profile is stable under perturbation beyond the Hensel precision.
  - All six rigorous Q_3-points have 3-adic profiles on which the verifier's ternary test reports failure: (3,3,1,0) at k = 7, (3,3,3,0) at k = 9, (5,4,2,2) at k = 13.
- **Consequences.**
  - The certificate tests are not trivially passing, and they refuse genuine local counterexamples.
  - Full middle rank for 11 distinct rational factors (m = k = 11) cannot be proved by any 2-adic argument, and Theorem 11 rests on the 3-adic test there. I found no Q_3-points at (11, 5) in 16 trials. This is consistent with that test, not a proof of it.
  - Likewise, at k = 7, 9 and 13 no 3-adic argument suffices.

### 5.4 Code versus text (read at the end)
- `rule_out_pairs` implements (8), (9), (10) and the beta refinement as described: exact h'_0 = 0, the exponent max(a-j, 0) - v_j, and normalization of the first odd entry.
- `ternary_certificate` uses the class order U, U+V, V, U+2V, the stated lift sets, normalized primitive quotients and unit-pivot elimination.
- `certify_rank` uses m' = k exactly when k = m+1. The precisions for (6,6,6), (9,6,4) and (9,5,5) match the text.
- I found no mismatch.
- The coordinator's `checks/TOM_general_rank_bound.py` tests (4) and (5) on the form itself, without running the balancing. My tests additionally exercise Lemma 6 and (6) in the balanced coordinates the proof uses.
- `verify.py`'s `stress()` uses (m+p)//(p+1) = ceil(m/(p+1)) and len(q) - 1 = q correctly.

---

## 6. Classified list of issues

| # | Location | Class | Issue |
|---|---|---|---|
| 1 | README.md, "Proved rank lemma" | statement false as written | The hypothesis m >= 2 is missing. For m = 1, A = U^3 has rank H_1 = 1 < 2. PROOF.md Corollary 7 has the hypothesis. |
| 2 | PROOF.md, proof of Theorem 8 | presentation | Cites Lemma 3, which is unnecessary because (4) holds for every d. "2n >= k+1" for k > m^2 could be the stronger n >= k from Lemma 1. |
| 3 | PROOF.md, Lemma 3 | presentation (terse proof) | Correct. The symmetry steps should be written out; one line each. |
| 4 | PROOF.md, Theorem 8 | presentation | The boxed bound is not monotone in m (1023 gives 109,592; 1024 gives 109,535). It is vacuous for m <= 78 relative to max(m, ceil(3(m-1)/2), 56). |
| 5 | PROOF.md, Lemma 4 | presentation | The heavy class is sent to V ("first coordinate zero"), whereas Lemma 6 uses U. The one-repeat version needs only m >= 4. |
| 6 | PROOF.md, Lemma 6 | presentation | "In balanced coordinates" is not needed for (3) itself; only Corollary 7 uses balance. |
| 7 | PROOF.md, Section 4 finite formula | presentation | R_(m,k) must be capped at floor(k/2)+1 before forming R(k+2-R). This is implicit. |
| 8 | PROOF.md, Corollary 16 | presentation | Preserving nonincidences is unnecessary. |
| 9 | PROOF.md, Theorem 11 / Lemma 10 | dependency | Correctness rests on the implementation. Section 5 gives strong but non-exhaustive evidence. |

There are no items of the form "the statement in PROOF.md is false" and none of the form "the proof in PROOF.md has a gap".

---

## 7. What I did NOT check
- I did not re-run `verify.py` (finite_lower_bounds, check_witnesses, stress, searches). I only imported it to query `certify_rank`, `binary_certificate`, `split_dyadic_certificate`, `ternary_certificate` and `profiles2` for k = 7, 9, 11, 13 and d = 3..6.
- I did not check that every (m, k) row of Theorem 11 is certified, and I did not audit `split_dyadic_certificate` or `linear_solutions` beyond reading them.
- The 20 upper witnesses (Lemma 14's lists and the README upper column) and the dihedral-orbit and mask searches.
- Lemma 17 on the m = 6, 7, 8 equality ghosts, and the signed-Jacobian claims of Corollary 18.
- Literature and priority claims in NOTES.md.
- A full exact solution of the local-point systems. My sympy resultant attempt, `local_points.py`, was too slow and was stopped; I used the beam search plus Hensel instead. The absence of growth in a probe row is weak evidence only.
- Asymptotic statements beyond the stated arithmetic. For example, I did not check whether 1/9 is sharp for this method, beyond Lemma 13.

---

## 8. Commands run
All commands were run from the repository root, one at a time, under `lean/capped.sh -m 4G`. Scratch files are in `.scratch/ghost-general-review/`.

```
python3 .scratch/ghost-general-review/test_rank_lemmas.py 1 200        # Lemmas 3-6, (3), (5), (6), Cor 7, invariance
python3 .scratch/ghost-general-review/test_rank_lemmas.py {2,3,4,5} 2500
python3 .scratch/ghost-general-review/test_lemma2.py 1 400              # Lemmas 1, 2 (per degree), Cor 7 on arrays
python3 .scratch/ghost-general-review/test_lemma2.py {2,3} 1500         #   (seed-1 "failures" were m=1, outside Cor 7)
python3 .scratch/ghost-general-review/check_arith.py 6000               # Theorem 8 side conditions, (7) with exact w, 1/9
python3 .scratch/ghost-general-review/test_examples.py 1 400            # Lemmas 9, 12, 13 + Theorem 11 structured probes
python3 .scratch/ghost-general-review/test_examples.py {2,3,4} 6000
python3 .scratch/ghost-general-review/test_lemma17.py 1 600 ; ... 2 3000
python3 .scratch/ghost-general-review/probe_padic.py K D P SEED TRIALS LEVELS BEAM   # (7,3),(9,4),(11,5),(13,6),(15,7)
.scratch/ghost-general-review/probe_batch.sh                             # 11 further (k,d), p = 2,3, seed 7
python3 .scratch/ghost-general-review/hensel_check.py 11 5 2 1 {1,10,11,12} 25 40
python3 .scratch/ghost-general-review/hensel_check.py {13 6 3 1 8|13 6 3 1 13|9 4 3 1 0|9 4 3 1 8|7 3 3 1 0|7 3 3 1 3} 25 40
python3 .scratch/ghost-general-review/xcheck_primes.py                   # verifier's prime per case (read-only import)
python3 .scratch/ghost-general-review/xcheck_ternary.py                  # verifier's ternary per profile vs Q_3 points
python3 -c "...crossover of Theorem 8 with max(m, 3(m-1)/2, 56)..."      # inline
uv run --with sympy python .scratch/ghost-general-review/local_points.py 7 3 1 3   # abandoned (too slow), not used
```
