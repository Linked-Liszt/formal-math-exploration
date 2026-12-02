# Notes: two-pixel triangular decoding (run R1 of the queue, Lean slot)

## What the sources say ( from `lit/papers/`, via `pdftotext -layout`; no text copied here)

- **Dulio–Pagani 2019 (DAM 268, 54–69), Sections 2–5.**
  - Theorem 2 is the four-direction uniqueness criterion, quoted from Brunetti–Dulio–Peri 2013. It is an "iff".
  - Lemma 10 says the enlarging regions of λ0 and λδ meet no other region. Remark 11 allows other overlaps.
  - Example 12: the 51 × 51 grid with overlapping translates.
  - Theorem 13: α*_u = x*(λ0+u) − round(x*(λ0+u)). Its proof splits ‖y‖² into one function per translate.
  - Bound (13): |α*| ≤ 4/9. Corollary 16: plain rounding. Section 5.2: the 5 × 5 example.
- **Erratum (DAM 356, 403–404).** Lemma 10 fails for λ0 in general but holds for λδ: the erratum's Lemma 1 says
  (λt + E) ∩ (λδ + E) = ∅ for all t ≠ δ. It then replaces λ0 by λδ throughout. In PROOF.md (Proposition 4) the
  erratum's Lemma 1 is shown to be exactly condition C, so it is correct under the uniqueness hypotheses. What fails is
  Theorem 13 in either form, not the corrected lemma.
- **Ascolese–Dulio–Pagani 2024 (DAM 356, 293–306), Sections 2–4.**
  - Definition 1: simple cycles. Proposition 1: a single double point.
  - Lemma 1: for w ∈ D one of (x^w ∓ 1)F_S is {−1,0,1}-valued. **False** (PROOF.md §3).
  - Theorem 2: uniqueness ⟺ condition C. The "if" half holds (re-proved here via the decoder plus Hajdu–Tijdeman).
    The "only if" half is **false** (Lean certificate).
  - Theorem 3: the double-pixel formula, already known to fail. Bound (8) also fails on the paper's own Example 2
    grid, which its Fig. 1 shows with overlapping regions: the supremum there is 0.744.
  - Remark 4: plain rounding under disjointness, already known to fail.
- **The statement in the task message.**
  - Two-pixel decoding is correct as stated, under exactly the conditions stated: a triangular ±1 pixel, and a ±2
    pixel private to its translate.
  - Two refinements: (i) the ±2 pixel need only be triangular, not private; (ii) take the coefficient from the double
    pixel, `(Q − b)/m`, not `s(P − x_p)`. The two agree exactly, but the second does not propagate noise.
  - "The erratum's corrected Lemma 10 asserts this under the uniqueness conditions": confirmed and proved (PROOF.md,
    Proposition 4).
  - Under the papers' hypotheses no case was found where a valid ordering or a private double pixel is missing. One
    exists only outside them, in the counterexample to necessity.

## What was tried and what happened

- **Exact tests of the decoder** (`verify.py` A):
  - 5 × 5 and 7 × 9: all 2^15 patterns on the ghost support, from the minimum-norm solution and two other real
    solutions each.
  - Example 12: the coordinator's 13-pixel image, the 30 extremal images, and 120 random images, each from the
    minimum-norm solution and from a random real solution.
  - The 2024 six-direction Example 2 grid (18 × 18, four overlapping translates): random images.
  - No failures. Both rule variants were tested.
- **Random direction sets** (`verify.py` B; the scratch runs `.scratch/rounding-repair/t1b.py`, `t1c.py` covered about
  360,000 grid instances in total, repeats possible):
  - Four directions and six-direction simple cycles; grids up to h + 5 by k + 5; |E| ≤ 10 for the uniqueness decision.
  - Checked: C ⟺ private double pixels; C ⟹ certificate and exact decoding; the 2019 conditions agree with C. No
    exception.
  - True uniqueness was decided by exhaustive search for {−1,0,1}-valued ghosts. The triangular parametrisation makes
    this a 3^|E| tree with pruning; it was cross-checked by plain enumeration at the lexicographically largest pixels.
  - Four directions: uniqueness ⟺ C in every sampled grid.
  - Six directions: 12–13% of the grids failing C were nonetheless uniquely determined (6,612 of 53,124 in one
    run, 2,563 of 19,788 in another).
- **Triangular-only single pixels.**
  - With all b ≥ 0, λ0 + E is always private under C (PROOF.md Lemma 3).
  - With negative b it need not be. in one sample of 40,000 random trials, 410 four-direction uniqueness grids have a shared λ_min + u; the
    smallest is (0,1), (3,−1), (1,−1), (2,1) on 8 × 5. All of them decoded exactly. The noise threshold drops to 1/8
    with lex-min pixels and returns to 1/6 when the lex-max pixel is used for the last translate.
- **Lean engineering.**
  - The decoder is defined by structural recursion (`coeffsUpTo`), so it is computable over ℚ and the kernel
    evaluates it (`Examples.lean`, a few seconds).
  - Grid kernels are proved by greedy peeling certificates, re-checked by `decide +kernel`: 24 steps for 5 × 5,
    62 for 7 × 9, 124 for 9 × 14.
  - Line sums of the translates are a finite integer check over the lines that meet the grid.
  - The coverage check on Example 12 (2,601 pixels × 15 translates) takes about 90 s.
  - Sanity: false variants of the kernel checks fail (`.scratch/rounding-repair/Sanity*.lean`).
- **Not done.**
  - The kernel statement for Example 12 in Lean. A peeling certificate would need about 2,600 steps over 2,601
    pixels; feasible in principle but not attempted.
  - The general Hajdu–Tijdeman theorem in Lean.
  - The bit-search decoder in Lean.

## T4 search coverage

- **Exact values.**
  - Example 12: 40/77, every translate checked.
  - 2024 Example 2 grid: 35961/48316.
  - Family (1,3), (1,5), (1,0), (3,8) on 7 × N: 4610224485804/4591906665979 at N = 43, the first N where the
    floating-point value exceeds 1 (searched N = 17…89).
- **Floating point (numpy, `.scratch/rounding-repair/t4.py`).** 175 random four-direction sets with u4 = u1 + u2 + u3,
  each on its largest-area uniqueness region with |E| ≤ 450. Maximum 1.059, for (8,7), (9,4), (8,11), (25,22) on
  58 × 84. The Gram matrices stayed well conditioned (least eigenvalue ≈ 7). The growth comes from the ℓ¹ norm of
  the dual vectors spreading over many pixels.

## Literature check (web search only, no PDFs fetched)

Searched: a correct decoding or rounding for bounded-grid binary tomography with a double point; corrections to the
2019 or 2024 papers beyond the erratum; citing work; polynomial-time reconstruction of uniquely determined images
for four directions. Found:

- The 2019 paper and its erratum records: [arXiv 1707.05231](https://arxiv.org/abs/1707.05231),
  [Polimi record](https://re.public.polimi.it/handle/11311/1106081). The erratum record says the corrections do not
  alter the results. No further correction found.
- The 2024 paper: the [author manuscript](https://flore.unifi.it/retrieve/a4711b60-4890-41e4-891a-19273022761a/ebra_revision.pdf)
  is indexed. No correction or comment found.
- Brunetti–Dulio–Peri 2013, the four-direction uniqueness characterisation:
  [catalogue record](https://publires.unicatt.it/it/publications/discrete-tomography-determination-of-bounded-lattice-sets-from-fo-14/).
  Not read; the abstract claims a complete characterisation.
- Pagani–Tijdeman, "Algorithms for linear time reconstruction by discrete tomography" (DAM 2019), and Ceko–Pagani–
  Tijdeman, part II ([arXiv 2010.07862](https://arxiv.org/abs/2010.07862)). They reconstruct in linear time the values
  outside the union of the switching domains: peeling, as in our kernel certificates. Inside, the ambiguity is the
  ghost space, which these papers do not resolve with a binary constraint. Closest prior work found. Not read beyond
  the abstracts.
- Hajdu 2005, "Unique reconstruction of bounded sets in discrete tomography"
  ([math.unideb.hu PDF](https://math.unideb.hu/sites/default/files/inline-files/unique.pdf), not opened); Hajdu–
  Tijdeman 2001: the algebraic description of ghosts used for the kernel statement.

No source found states the two-pixel parity decoding, the equivalence of condition C with private double pixels, or
the failure of necessity in the 2024 Theorem 2. This is a search result, not a priority claim.
