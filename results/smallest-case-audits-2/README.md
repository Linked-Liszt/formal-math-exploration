> The 22-item audit found five theorem errors, one detector-index manuscript misprint and one overbroad remark. The final typeset slit formula was unavailable. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# A14. Smallest-case audits of finite inverse problems

**22 source claims audited. Six numbered results fail as stated in the audited versions, one additional remark fails under a literal extension, and 15 pass their stated tests.** Two findings concern complete data: a one-parameter family with identical real cyclic bispectra at length eight, and a positive-dimensional ambiguity in blind periodic scanning even when adjacent illuminated regions overlap. The cyclic result has an all-length correction. The STFT corrections below cover the specified parameter regimes.

Source versions and access checks are dated **2026-11-29**. The statements below use the authors’ mathematical quantifiers in condensed notation. Each section links its own exact verifier. The scope of the journal checks varies by paper and is recorded for each failure. [Proofs](PROOF.md) · [Source and search log](NOTES.md)

## 1. FAIL — cyclic bispectrum, Proposition II.1

Bendory, Boumal, Ma, Zhao and Singer, §II, arXiv:1705.00641v2 (2017-10-06), IEEE Transactions on Signal Processing 66 (2018), 1037–1050. For N≥5 the bispectrum determines a signal up to cyclic translation in either of the following cases. For complex signals the nonzero Fourier support is 1,…,K with optional DC and K≥(N+1)/2. For real signals it is ±1,…,±K with optional DC and N/3≤K≤(N−1)/2. Both versions expressly allow zero DC and claim recovery from the bispectrum alone. [Journal manuscript, §II](https://pmc.ncbi.nlm.nih.gov/articles/PMC5966049/) · [v2](https://arxiv.org/abs/1705.00641v2)

At **N=8, K=3, zero DC**, the following real signals have the same 64 bispectrum entries and different Fourier magnitudes.

    x = (12,0,-4,0,-4,0,-4,0)
    y = (17,0,-1,0,-15,0,-1,0)

**Correction.** This is the only exceptional parameter choice in the stated real and complex ranges. At the exception every signal on the specified support has a full positive one-parameter fibre modulo shifts. Multiply the four odd Fourier modes by t>0 and the two supported even modes by t⁻². Every nonzero cubic has two odd factors and one even factor. One additional nonzero Fourier magnitude suffices to recover the shift orbit. Appendix K's last step invokes the amplitude system of Lemma V.1, whose frequency 4 is missing here. Algorithm 1 already estimates the power spectrum separately. Exact rank, support and phase tests cover all admissible K, both DC choices and N=5,…,15. The proof covers larger N. [Verifier](verify_bispectrum.py) · [Lean certificate](Check.lean)

## 2. FAIL — known periodic STFT window, Theorem 2.1

Bendory, Cheng and Edidin, §2, arXiv:2112.02836v2 (2022-09-22), JFAA 29:1 (published 2022-11-30), pp. 2–4. Put a=gcd(L,N). For generic known w∈ℂᵂ, a generic x∈ℂᴺ is recoverable up to global phase from 2(2W−1)+ceil((4a−1)(N−W−a)/a) magnitude samples of the step-L periodic STFT (1.1). The article and preprint give the same hypotheses. [Typeset article](https://par.nsf.gov/servlets/purl/10417200) · [v2](https://arxiv.org/html/2112.02836v2)

**Correction at W=L=1.** All measurements give exactly the coordinate magnitudes for every nonzero w. For N≥2 each nonzero coordinate has an independent phase, leaving N−1 angles on the full-support locus modulo global phase. At N=2 take x=(1,2), y=(−1,2), w=(1). At N=1 one measurement suffices, whereas the formula is −1. Equation (3.3) has no overlap index when W=a. The count also fails as a guarantee for larger disjoint sections. A positive corrected slice is W=2, L=1, N≥3: three frequencies at each of N−1 consecutive positions suffice generically. Tested W=1 through N=10 and this overlapping slice at N=3,…,10. [Verifier](verify_known.py)

## 3. FAIL — blind periodic STFT window, Theorem 2.4

Same versions, §2, pp. 4–5. A generic (x,w)∈ℂᴺ×ℂᵂ is recoverable modulo the group of Proposition 3.4 (dimension printed as a+2) from at most 3(2W−1)+ceil((4a−1)(N−W−2a)/a) step-L magnitudes. The actual action consists of a common phase, reciprocal residue-class scalings and a discrete modulation. Both source versions index frequency modulo N. [Typeset article](https://par.nsf.gov/servlets/purl/10417200) · [v2](https://arxiv.org/html/2112.02836v2)

**Correction for an overlapping scan.** At N=4, W=3, L=2 there is generically **one real dimension of local ambiguity after quotienting by the printed group**, even with all eight measurements. An exact example is (x,w)=((1,2,3,4),(1,2,5)) versus ((3,2,1,4),(5,2,1)). The two measured intensity rows for both pairs are (576,260,64,260) and (144,20,16,20). The squared amplitude ratio of signal coordinates 0 and 2 distinguishes their orbits. In §3.3.3 the +a and −a frames coincide and 2W−1 distinct frequencies are unavailable. At every two-position scan N=2a, L=a, a<W≤N, the generic quotient fibre has local dimension at least 2W−N−1. At W=N, L=1, every pair also has the conjugate-swapped solution; already ((1,2),(1,3)) and its swap give a collision at N=2. At N=W=L=1 the count is −3 and the single magnitude suffices modulo the group. There is a separate count failure with three distinct overlapping frames at N=3, W=2, L=1: the bound is six, the quotient dimension is seven, and all nine magnitudes suffice generically. Tests cover this full-data repair, conjugate swap for N=2,…,10, every strictly shorter overlapping width at N=4,6,8,10 for two positions, and exact Jacobian rank at three rational points. [Verifier](verify_blind.py) · [Lean certificate](Check.lean)

## 4. FAIL — real affine phase retrieval, Theorem 2.4

Gao, Sun, Wang and Xu, §2.1, arXiv:1608.06117v1 (2016-08-22), Advances in Applied Mathematics 93 (February 2018). For m≥2d, the set of (A,b)∈ℝᵐˣ⁽ᵈ⁺¹⁾ for which x↦|Ax+b| is injective is claimed to be non-open. Both versions use the perturbation (2.4). [Typeset article](https://sciences.ucf.edu/math/qsun/wp-content/uploads/sites/10/2016/09/1-s2.0-S0196885817301318-main.pdf) · [v1](https://arxiv.org/abs/1608.06117v1)

**Correction.** Add d≥2. In dimension one the entire injective locus is open: some two nonconstant rows must have distinct centres −b/a, an open condition. For example, rows (1,0),(1,1) have a nonzero determinant in the lifted coordinates (x²,x). The classification proves openness around *every* retrievable frame. The proof’s E₂₁ requires a second coordinate. Exhausted the scalar row alphabet {−1,0,1}² for m=2,3,4 and checked the higher-dimensional perturbation at d=2,3,4. [Verifier](verify_real_affine.py)

## 5. FAIL — complex affine phase retrieval, Theorem 3.3

Same versions, §3.1. For m≥3d the analogous injective locus in ℂᵐˣ⁽ᵈ⁺¹⁾ is claimed to be non-open. More precisely, some retrievable 3d-row pair satisfying Theorem 3.2(ii) has a nonretrievable perturbation of A at fixed b within every positive Frobenius tolerance. The construction repeats a nonsingular basis three times with noncollinear offsets for each basis row. [Typeset article](https://sciences.ucf.edu/math/qsun/wp-content/uploads/sites/10/2016/09/1-s2.0-S0196885817301318-main.pdf) · [v1](https://arxiv.org/abs/1608.06117v1)

**Correction.** Add d≥2 to both assertions. Write the scalar measurements as |cⱼx+bⱼ|. Their nonconstant rows must have three noncollinear centres −bⱼ/cⱼ. This characterizes injectivity by a union of open conditions. Offsets 0,1,i with cⱼ=1 have a lifted determinant of 4. The perturbation (3.6) again uses E₂₁. Tested all frames over a six-row finite alphabet at m=3,4,5 and perturbations at d=2,3,4. [Verifier](verify_complex_affine.py)

## 6. FAIL in the audited manuscript — holographic slit reference, Theorem 3.8

Barmherzig, Sun, Li, Lane and Candès, §3.2.2, arXiv:1901.06453v2 (2019-04-22) and DOE-hosted manuscript dated 2019-04-23. For the slit R(t₁,t₂)=1[t₂=n−1], with m≥4n−1 and 0≤k₁,k₂<m, the printed result is m⁴S(k₁,k₂)=nF(k₂), where F(k)=1+2(n−1)(1−cos(2πk/m)). S is the columnwise reshape of diag(T* T) from (3.4). Both manuscripts print k₂. Access to the August 2019 IOP typesetting stopped at the publisher preview. [v2](https://arxiv.org/html/1901.06453v2) · [DOE copy](https://www.osti.gov/pages/servlets/purl/1562461) · [Journal record](https://doi.org/10.1088/1361-6420/ab23d1)

**Correction.** Use nF(k₁). The slit integrates rows, and inversion differences rows. Remark 3.4 uses mk₁+k₂, whereas columnwise indexing in (2.4) and (3.4) gives k₁+mk₂. The first possible discrepancy occurs at n=2, m=7. At n=2, m=8, pixel (4,0) gives the integer 10 after scaling by m⁴. The printed expression gives 2. This exchanges the detector direction in the predicted noise weighting. Exhausted every pixel for n=1,…,4 and m=4n−1,…,4n+1 by solving the reference cross-correlation equations. [Verifier](verify_slit.py)

## 7. FAIL under literal extension — finite-alphabet Remark 4.1

Bendory, Edidin and Gonzalez, §4, arXiv:2301.10647v2 (2023-04-07), ACHA 2023. The remark says that passing from real to complex alphabet entries leaves the theory unchanged. Both the publisher text and v2 say this. We tested the literal extension of Proposition 4.2 using the paper’s unsigned cyclic-distance multisets and its conjugated autocorrelation (2.3). The numbered proposition itself specifies real entries. [v2](https://arxiv.org/html/2301.10647v2) · [Publisher text](https://www.sciencedirect.com/science/article/pii/S1063520323000325)

**Correction.** For generic complex letters use the *directed*, labelled counts at each lag. At N=3, (0,1,i) and (0,i,1) have identical unsigned coloured distances by reflection, but their lag-one autocorrelations are −i and +i. This occurs on a nonempty real Zariski-open set of alphabets. At N=1,2 reversal keeps every lag. For real letters the opposite directed contributions have the same coefficient. [Verifier](verify_complex_remark.py)

## 8. PASS — periodic STFT gauge invariance, Proposition 3.4

Bendory–Cheng–Edidin v2, §3.3.1 (2022-09-22). Every element of G=S¹×(ℂ*)ᵃ×μᵣ with R=N/a preserves each labelled measurement magnitude. In the frame indexed by r the residue scalings cancel, and the modulation is constant across that frame. Checked the exponent and residue identities at every supported index, for N=1,…,15, L=1,…,N and W=1,…,N. Arbitrary scalar parameters are covered symbolically. [Source](https://arxiv.org/html/2112.02836v2) · [Verifier](verify_gauge.py)

## 9. PASS — two real letters, Theorem 3.1

Bendory–Edidin–Gonzalez v2, §3 (2023-04-07). For generic real α,β and any two words of length N on those letters, equality of autocorrelations, homometry of the α supports, homometry of the β supports, and homometry of the labelled partitions are all equivalent. All four fibre partitions agree on every binary word for N=1,…,10. [Source](https://arxiv.org/html/2301.10647v2) · [Verifier](verify_binary.py)

## 10. PASS — general real alphabet, Proposition 4.2

Same v2, §4. For generic real α₁,…,αₖ, equality of the autocorrelations of two signals on that alphabet is equivalent to homometry of their ordered partitions. Exhausted all words for K=1,2,3,4 through N=8,8,7,5 respectively, starting at one and allowing missing letters. Compared both separating and seeded integer alphabets with all unsigned colour-pair counts. [Source](https://arxiv.org/html/2301.10647v2) · [Verifier](verify_alphabet.py)

## 11. PASS — sparse real alphabet, Theorem 4.3

Same v2, §4. With the first letter fixed at zero and the remaining real letters generic, two words have the same autocorrelation iff their full ordered partitions are homometric, including the zero sites. Same complete word ranges as §10; the zero-letter coefficients were removed from the measured signal and retained in the partition test. [Source](https://arxiv.org/html/2301.10647v2) · [Verifier](verify_sparse.py)

## 12. PASS — labelled singleton atoms, Proposition 5.5

Same v2, §5. For any two ordered partitions of type [N−K,1,…,1] with K singletons, homometry is equivalent to a common dihedral isometry preserving all labels. Exhausted placements at N=1,…,7 for K=0,…,N, including empty-background and empty-singleton boundary controls. [Source](https://arxiv.org/html/2301.10647v2) · [Verifier](verify_singletons.py)

## 13. PASS — five-site ambiguous bracelet count, Theorem 4.4

Erickson–Jones, §4, arXiv:2412.08997v4 (2026-08-27). If hₙ counts non-singleton homometry classes of binary length-n bracelets of weight five, their ordinary generating function is

    2x¹⁰/((1−x²)(1−x⁴)²) + (x¹⁰+4x¹⁵)/((1−x⁵)(1−x¹⁰))
    + (x¹²+x¹⁸)/((1−x⁶)(1−x¹²)) + 4x¹⁶/(1−x⁸)² + 4x²⁰/(1−x²⁰).

Every coefficient for n=1,…,26 agrees with direct orbit enumeration and grouping by the ten unordered Lee distances. The first nonzero value is h₁₀=3. Each ambiguous fibre contributes one regardless of size. [Source](https://arxiv.org/html/2412.08997v4) · [Verifier](verify_bracelets.py)

## 14. PASS — square-free Fourier order, Theorem 1.1

Caragea–Lee, §1, arXiv:2409.09793v4 (2025-04-20). For square-free N≥4 every principal r-row Fourier minor is nonzero when r∈{2,3,N−3,N−2}. Tested all required sets for N=5,6,7,10,11,13 by integer cyclotomic reduction and Jacobi’s complementary-minor identity. A singular control occurs at order four. [Source](https://arxiv.org/html/2409.09793v4) · [Verifier](verify_squarefree.py)

## 15. PASS — square-divisible Fourier order, Theorem 1.2

Same v4, §1. For non-square-free N≥4 and every 2≤r≤N−2, at least one principal r-row Fourier minor vanishes. Constructed and evaluated an actual zero for every size at N=4,8,9,12, including direct checks of the large complementary witnesses. [Source](https://arxiv.org/html/2409.09793v4) · [Verifier](verify_squareful.py)

## 16. PASS — uniform frequency steps on a grid, Proposition 4.3

Caragea–Lee–Malikiosis–Pfander, §4, arXiv:2505.24326v3 (2025-12-07). Let q be prime, q∤M, A an arithmetic progression in ℤ/M of step d, and B an equally large set on which multiplication by d is injective. The Fourier minor on A,B is nonzero over the finite field containing a primitive Mth root. Tested every start, step, nonempty length and admissible support at M=1,…,8 and q∈{2,3,5,7}, q∤M. A gcd with the cyclotomic polynomial tests all primitive roots in that characteristic. This checks the algebraic rank condition for separated grid indices. [Source](https://arxiv.org/html/2505.24326v3) · [Verifier](verify_progression.py)

## 17. PASS — projected cyclic recovery, Theorem 3.1

Balanov, Katz, Bendory and Edidin, §3, arXiv:2605.25533v1 (2026-05-25). For odd p=2q+1≥7, real θ, nonvanishing Fourier modes 1,…,q and Assumption 3.6, every real θ′ matching the first three population moments of (1.1) belongs to θ’s dihedral orbit. Assumption 3.6 excludes chain angles in πℤ, requires the initial signed triple cosine to distinguish every sign triple except the true triple and its negative, and excludes −σ₁β₁+σⱼβⱼ∈πℤ for 3≤j≤q−1. Tested p=7,9,11,13,15, including the smallest case where only the terminal consistency check exists. At each p, eight seeded Gaussian-integer Fourier-coordinate trials and four integer real-space trials leave precisely the two reflected branches, each with p shift anchors. [Source](https://arxiv.org/html/2605.25533v1) · [Verifier](verify_projected_recovery.py)

## 18. PASS — projected third moment, Proposition 3.3

Same v1, §3.1. For positive a,b,c≤q, up to permutation the only contributing cases are a+b=c, giving 2 Re(zₐzᵦ conjugate(z꜀)), and a+b+c=p, giving 2 Re(zₐzᵦz꜀), where z are the positive Fourier coefficients. Every other entry among those indices vanishes. Exhausted all signed character contributions at odd p=3,…,17, with p=3,5 as additional checks below the recovery threshold. Repeated indices retain their multiplicities. [Source](https://arxiv.org/html/2605.25533v1) · [Verifier](verify_projected_cubics.py)

## 19. PASS — pinhole reference, Theorem 3.7

Barmherzig et al. v2, §3.2.1 (2019-04-22). For the unit bottom-right pinhole and every detector pixel, m⁴S(k₁,k₂)=n². Tested all pixels at n=1,…,4 and m=4n−1,…,4n+1 from the actual cropped inverse and reference support. [Source](https://arxiv.org/html/1901.06453v2) · [Verifier](verify_pinhole.py)

## 20. PASS — block reference, Theorem 3.9

Same v2, §3.2.3. For the all-ones n×n block and every detector pixel, m⁴S(k₁,k₂)=F(k₁)F(k₂), with F from §6. Same all-pixel ranges as §19. The row/column exchange found for the slit preserves this symmetric product. [Source](https://arxiv.org/html/1901.06453v2) · [Verifier](verify_block.py)

## 21. PASS — switching-polynomial basis, Theorem 1

Ceko, Pagani and Tijdeman, §2.1, arXiv:2010.07862v3 (2021-04-09), explicitly restating Hajdu–Tijdeman (2001). On the real m×n rectangle take distinct primitive directions (a,b) with canonical sign, M=Σa<m and N=Σ|b|<n. A polynomial represents zero line sums iff it is a unique real linear combination of xⁱyʲ times the product of the direction factors, 0≤i<m−M and 0≤j<n−N. Tested all 326 valid systems on rectangles with sides 1,…,5 and nonempty direction subsets of {(1,0),(0,1),(1,1),(1,−1),(2,1),(1,−2)}. For every system the translates have zero projections, are independent, and exhaust the line-matrix nullity. [Source](https://arxiv.org/abs/2010.07862v3) · [Verifier](verify_switch.py)

## 22. PASS — finite Radon normal spectrum, Theorem 4.1

Motorin–Yamashita, §4, arXiv:2606.18002v2 (2026-09-06). On GL₂(𝔽q) the only possible eigenvalues of the Radon operator of Definition 2.27 are 1,q,q² (the proof uses partition (1,1)). Tested q=2,3,4,5,7, every nonzero determinant and every basis vector of the coset space, by applying (H−I)(H−qI)(H−q²I) to the unnormalized normal operator H. This includes the smallest nonprime field. [Source](https://arxiv.org/html/2606.18002v2) · [Verifier](verify_radon.py)

## Reproduction

From the repository root run the Python suite, then the standalone Lean check. The Python scripts use only the standard library and run in a few seconds. The suite reports success when each documented outcome is reproduced, including the counterexamples.

    lean/capped.sh -m 6G python3 -B results/smallest-case-audits-2/verify.py
    (cd lean && ./capped.sh -m 12G lake env lean ../results/smallest-case-audits-2/Check.lean)

Lean checks equalThird, outsideShift, blindTwoFrames and blindMagnitudeRatio in namespace SmallestCaseAudits. Their printed axioms are subsets of propext, Classical.choice and Quot.sound. The all-size arguments, source interpretations and priority remain for independent review.

**Independent referee priorities**

1. Compare Proposition II.1 and the last paragraph of Appendix K with the support, triple enumeration and all-length correction in the proof.
2. Reconstruct the eight labelled blind STFT intensities, the five-dimensional group orbit and the rank-eight minor at an integer point.
3. Check the slit formula in the final IOP typesetting and independently trace the detector indices from (2.1) to (3.4).
4. Verify the scalar affine criteria on frames with zero rows and the directed-count interpretation of the complex-alphabet remark.
