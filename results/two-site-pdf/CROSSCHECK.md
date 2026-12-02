# Referee report: proposed all-real proof of the planar two-site exclusion

Reviewed 2026-11-26. Object of review: `NOTES.md`, section "Proposed proof for arbitrary real planar
lattices and offsets" (lines 11–78), with the setup in `README.md`. Line numbers below refer to `NOTES.md`
unless stated otherwise.

## Verdict

I re-derived every step of sections 1–3 and tested each inequality, each "only these vectors" claim and
each case comparison numerically. I found no error and no gap in the argument for its stated scope,
which is two genuine two-site patterns. There are no FATAL items. The only GAP concerns the sentence that
the result "would settle the planar lower bound" of Wang and Torquato. That needs one more case, a genuine
two-site pattern against a Bravais lattice of twice the density, which the notes exclude explicitly
(README line 15). I sketch a repair below that closes that case. The repair is my own and nobody else has
reviewed it.

## FATAL

None found.

## GAP

**G1. Scope of the final conclusion (README line 15; the claim's "would settle the planar lower bound").**

The proof compares two *genuine* patterns, meaning 2v ∉ L for both. Wang–Torquato (arXiv 2502.02819v1,
§I–II, fetched once on 2026-11-26) define a crystal as n points in a fundamental cell of a lattice. They
call a lattice the n = 1 crystal and define n_min(d) as the least n admitting inequivalent crystals with
the same theta series. The text I read neither requires the cell to be primitive nor requires the two
crystals of a pair to have the same minimal n. Under that reading, n_min(2) ≥ 3 needs three exclusions:

1. Bravais versus Bravais. This is classical, since planar lattices are determined by their theta series.
2. Genuine versus genuine. This is the proof under review.
3. Genuine two-site pattern G = L ∪ (v+L) versus a Bravais lattice M of twice the density. This case is
   not covered.

Under the strict reading (primitive cells and equal n), case 3 is not needed. Either way the claim should
say which reading it uses.

The proof does not cover case 3 by itself. M can be written as a two-site pattern on any index-2
sublattice, but then its phases lie in {0, π}. Genuineness is used in several places: in section 1's
"basis phases not both in {0, π}", in D's "every j=1 vector is visible", in the P-vs-P (k² > 1/3) step
"at least one of (0,1), (−1,1) is visible", and in P-vs-P (k² ≤ 1/3) through X ∉ {0, π}. All of these
fail for M.

*Repair sketch (mine; checked numerically, see V9).* Use the notes' normalisation. G's first visible
squared length is 1, which equals the minimum norm of M\*, with e = (1,0). Covolumes are k for Λ = L\*
and 2k for M\*. Write f = (σ, 2k), 0 ≤ σ ≤ 1/2, for the second reduced basis vector of M\*. Then
W_M(t) = 2·#{M\* at t}, all positive weights are multiples of 4, and W_M(t) = 4·[t a positive integer
square] for t < |f|², where |f|² ≥ 4k².

- **G of type D.** Any M\* vector outside ℤe shorter than h would put mass where W_G has none, so
  |f|² ≥ h. At h, the non-horizontal part of W_G is 2(1+cos Y) (for z < 1/4) or 4 (for z = 1/4), and it
  must be a multiple of 4. This forces z = 1/4 and a single pair f = (±1/4, 2k), so M\* = ⟨2p, b⟩ up to
  reflection.
- **G of type P with k² > 1/4.** Then W_M is horizontal below 4k².
  - X = 0 is impossible: the row-one vector of norm k²+s² < 4k² is visible.
  - Otherwise W_G(1) = 4, and the notes' P-versus-D derivation (lines 46–55) applies unchanged, because
    it uses only W(1) = 4 and k² > 15/64. That gives the form i² + Cij + Cj² with phases iX + jπ and
    1/4 < C < 3.
  - For C ∈ (1,3), the non-square shell 4−C lies below 4k² = 4C − C², a contradiction.
  - For C = 1, |f|² = 3 forces σ = 0, so W_M(3) = 4 < W_G(3).
  - For C ∈ (1/4,1), G's second shell min(4C, 1+2C) has weight 4 (8 when C = 1/2). This forces σ = C or
    1−C, i.e. M\* = {i p + j(p+q) : j even}.
- **G of type P with k² ≤ 1/4.** Here k² ≥ 3/16 by Hermite's bound applied to M\*, and the notes'
  k² ≤ 1/3 facts hold. W_G(1) = 2(1+cos X) + 2(1−cos X)[E=1] + 4[F=1] lies in 4ℤ only if E = 1, i.e.
  k² = 2s − s². Then F = 8s ≥ 1. Whether F = 1 or F > 1, the second shell forces M\* = ⟨u, 2b⟩.

In every surviving case M\* is an index-2 sublattice of Λ, i.e. M = L ∪ (w+L) with 2w ∈ L. Section 3
never uses genuineness, so it forces v ≡ g·w (mod L) for a lattice symmetry g, hence 2v ∈ L, a
contradiction. The W's in fact already differ at 16k² (D), 4 − C (P, C < 1), 4 − 2s (P, E = 1, F > 1)
or 15/4 (P, F = 1). At those shells the difference is 2(1 − cos 2Y) or 2(1 − cos 2X), which is nonzero.

This is a sketch. If the claim is to cover the loose reading, it needs to be written out and reviewed
like the main proof.

## MINOR

- **M1 (line 28).** The reason given for "otherwise any such vector is twice a primitive vector" is
  incomplete as stated. The missing line: if a visible unit vector is m·p with m ≥ 2, then p is shorter
  than 1 and so extinct (phase π). Hence 2p is visible with squared length 4/m², which must be ≥ 1, so
  m = 2. The conclusion is correct.
- **M2 (lines 33, 48).** "k² ≥ 15/64" is actually strict (h > 1 and z² ≤ 1/16 give 4k² > 15/16), and so
  is "|i+2s| ≤ 1/4". Neither affects anything.
- **M3 (line 44).**
  - "plus 4 if F₂ = 1" is vacuous, because F₂ > F₁ ≥ 1.
  - When s₁ = 0, the shell E₁ = k²+1 also contains ±(1,1). This is not mentioned, but it is harmless:
    only W₁(E₂) and W₁(1) are used, and E₂ < E₁.
  - The proof also leaves out, as obvious, that (1, 4/3] contains no integer square, so no horizontal
    vector sits at E₂.
- **M4 (lines 57–59).** Several facts used are left unstated:
  - Below h, W_D lives only on integer squares, and (1,4) contains none. That is why W_D(4−C) = 0 for
    C ∈ (1,3), why W_D(3) = 0 when z > 0, and why the shell h is not shared with a horizontal vector
    when 1/4 < C < 1.
  - Both (1,1) and (1,−2) are visible, because X ∉ {0, π}.
- **M5 (line 73).** "Choose a representative X using inversion" has to mean fixing a real representative,
  say X ∈ [0, π]. Only then are X/2 and cos(Y − X/2) well defined.
- **M6 (lines 22, 65–76).**
  - The symbols X, Y and C are reused in section 3 with new meanings (there C = |b|²; in section 2
    C = |p+q|²).
  - "Length" means squared length throughout; line 13 says so once, which is easy to miss.
  - In the coefficient-uniqueness step, one should say that the union of the two supports is locally
    finite, so a smallest disagreeing index exists.
- **M7 (README line 11; NOTES line 93).** The "exceptional near match" (P with C = 3/4 against D with
  z = 1/4, agreeing in reciprocal space through squared length 3) is not a near match in direct space.
  At unit cell area the very first sorted squared distances differ: 0.2602 against 0.3203 (V8). This is
  not an error, but "near match" could mislead a reader.

## What I verified independently

All scripts are in `.scratch/review-two-site/`, which is git-ignored, so they may disappear. They were
run through `lean/capped.sh -m 4G`, single-threaded. Equality tests use a tolerance of 1e-9 to 1e-12.

**Derivations, by hand, line by line.**

- **Section 1.** I checked:
  - the Poisson identity, including the factor 1/(τ·area L);
  - cancellation of the imaginary part;
  - that equal N gives equal area and equal W;
  - pair weights in [0, 4] with sole extinction phase π;
  - that "both basis phases in {0, π}" is equivalent to 2v ∈ L.
- **Section 2.**
  - P/D dichotomy: a visible unit vector is primitive or exactly twice an extinct primitive, never a
    higher multiple, and P/D is an intrinsic property of the pattern.
  - Both normal forms, together with the reductions s ∈ [0, 1/2] and z ∈ [0, 1/4] by translation along
    the horizontal row and reflection.
  - D: h > 1, k² > 15/64, 16k² > h, horizontal weights 4 exactly at n², and D vs D.
  - P vs P (k² > 1/3): rows |j| ≥ 2 lie above k²+1; at most one positive integer square fits in I; the
    "distance to nearest integer = s" rule.
  - P vs P (k² ≤ 1/3): b is extinct; X ∉ {0, π}; E, F ≥ 1; s ≤ 1−√(2/3) < 1/5; k² ≥ 2s−s²; k² > 1/8;
    4k²+(1−2s)² > k²+1, which needs s > 0 or k > 0; the full list of vectors of norm ≤ k²+1; both
    branches E₂ > 1 and E₂ = 1.
  - P vs D: the X = 0 branch; exclusion of |j| ≥ 3 and of both parities in |j| = 2.
  - The unit-direction analysis, including the identity 1 + cos X + cos Y + cos(Y−X) =
    4cos(X/2)cos(Y/2)cos((Y−X)/2).
  - The basis p, p+q: the form i² + Cij + Cj², phases iX + jπ, k² = C − C²/4, the bound 1/4 < C < 3,
    and h − (4−C) = (C−1)(4−C) + z².
  - Each bullet for C ∈ (1,3), C = 1 and C ∈ (1/4,1), including z = 1/4 ⇒ C = 3/4 (the other root, 5/4,
    is out of range) and the row-one lengths 5/2 + i(i+1)/4 that avoid 13/4.
  - Both lattices always carry the same k and the same normalisation, because both are fixed by the common
    W. All three comparisons (D–D, P–P, P–D) are exhaustive, including boundary and equality cases.
- **Section 3.**
  - The five lattice types cover all reduced forms 0 ≤ B ≤ A ≤ C; rectangular A < C with B = 0 falls
    under the first bullet.
  - Each shell holds exactly the listed vectors:
    - the A shell is ±a when A < C;
    - the C shell is ±b plus horizontals when B < A, and ±b, ±(b−a) when B = A;
    - the C+A−B shell is ±(b−a) plus horizontals when 0 < B < A;
    - for A = C, the shells 2A ± B hold no coordinate of size ≥ 2;
    - the X = π cancellation of odd rows works via (i, j) ↦ (−i−j, j), and 4C−A is the unique |j| = 2
      minimum;
    - the hexagonal 3A shell is the six differences of the triple.
  - The cosines determine the phases up to the stated symmetries, and each stated symmetry preserves the
    form.

**Numerical tests.**

- **V1. Poisson identity** (`poisson.py`). Random L and v, τ ∈ {0.3, 1, 3}, about 300 lattices. Worst
  relative error 7e-16.
- **V2. Per-lattice claims of section 2** (`sec2_random.py`, seeds 1–3, 20,000 each). Random reduced
  lattices of every symmetry type plus near-boundary and elongated ones, generic and special phases,
  random unimodular basis changes. Each configuration is put in normal form by code that uses only the
  definitions, and every claim is then tested. Coverage: 53,676 P with k² > 1/3 (7,360 of them using
  the integer-square branch), 5,243 P with k² ≤ 1/3, 1,081 D, and 6,629 P with W(1) = 4 and
  k² > 15/64 (1,489 with X = 0). Zero failures. (A first run showed three failure types; all were bugs
  in my script — truncation, the t = 0 shell, and a tolerance at X = 2e-4 — and were fixed.)
- **V3. P vs D and P vs P comparisons** (`sec2_compare.py`).
  - 18,804 valid P(C, X) against D(z, Y) at equal k, including C ∈ {1/4+1e-6, 1/2, 3/4, 3/4+1e-7,
    1±1e-6, 1, 3−1e-6} and z ∈ {0, 1/4−1e-7, 1/4}. The first differing shell was *exactly* the one the
    proof names every time: 4−C, 3, min(h, 1+2C, 4C), or 13/4.
  - All 866 sampled P with C outside (1/4, 3) were invalid.
  - 4,727 P(X = 0) against D: the difference occurs at or before k²+s².
  - 8,854 P–P pairs with k² ≤ 1/3, including forced E₂ = 1 and F₁ = E₂: always a difference within
    [1, k²+1].
  - The smallest weight difference at the first differing shell (3.6e-8) occurred only next to the
    non-genuine limit X → π.
- **V4. Unit-shell analysis** (`sec2_unitshell.py`). 60,000 P lattices with b, b−u, (0,2) or (−1,2)
  placed exactly on the unit circle and compensating phases; 10,791 of them are valid P with W(1) = 4.
  Never more than two visible unit pairs, never a visible unit vector with |j| ≥ 2, and X = 0 always
  gave k² ≥ 3/4.
- **V5. Section 3 by brute force** (`sec3_bruteforce.py`). 133 lattices (oblique, rectangular, centred,
  rhombic, square, hexagonal, near-boundary), 3 phase pairs each. On a 181² torus grid I refined every
  grid local minimum of Σ(shell-sum differences)² — 5,291 minima in the main run — by Nelder–Mead.
  Every zero found was in the automorphism orbit. Two flagged points on the square lattice sat
  1.7e-4 from the orbit near (π, π). Their shell sums agree only to 1e-12 because cos is flat at π; the
  exact algebra places them on the orbit, so this is a tolerance artefact. The smallest non-zero local
  minimum was 4.9 over all runs (22 in the main run).
- **V6. Direct-space attack** (`attack.py`, `attack2.py`). Cell area 1, aspect ratio up to about 6,
  least squares on the first M sorted per-site squared distances.
  - Fixed random target, 200 targets × 30 starts. M = 12: exact non-isometric matches are common, so 12
    distances are not enough. M = 30: best RMS 3.5e-2 at parameter distance ≥ 0.05.
  - Both patterns free, 400–500 starts per M (M = 16, 18, 20, 24, 40). The longest exact non-isometric
    prefix found was **20 distances**, in the M = 16 run: two elongated cells (aspect 3.9) with the same
    height and the same vertical offset, differing in shear and horizontal offset, so the first rows
    coincide. At M = 18 one exact match of length 18 of the same kind appeared. For M = 20, 24 and 40
    there were no exact matches; best RMS 1.1e-2, 2.0e-2 and 3.8e-2.
  - Why the near misses fail: every exact prefix match came from the short rows of strongly elongated
    cells. It breaks as soon as the next row of either lattice enters.
- **V7. Special families** (`families.py`, `families2.py`). About 79,000 patterns over three runs:
  rectangular,
  centred/rhombic (x = 1/2), hexagonal, square and generic lattices, with offsets at rational points of
  denominator 2–8 and at random.
  - No exact non-isometric ties in the first 24 distances.
  - The closest well-separated pair (parameter distance ≥ 0.05) is 0.114 apart in L2 over 24 squared
    distances.
  - I polished 200 of the closest pairs jointly on the first 48 distances. Every one collapsed to an
    isometric pair.
- **V8. Exceptional shapes and half-vector limit** (`exceptional.py`, `halfvector.py`).
  - The reciprocal near matches (C = 3/4 with z = 1/4, and C = 1 with z = 0) differ at the first
    direct-space distance.
  - Half-vector limit: I built genuine patterns on the two inequivalent index-2 sublattices of the square
    lattice (2ℤ×ℤ and the checkerboard) with offset w + εδ and optimised δ. The RMS mismatch is about 2ε
    for ε from 0.1 to 0.001. Both patterns converge to the same Bravais lattice, so these near misses are
    close as point sets. They are not counterexamples, and the theorem claims no stability.
- **V9. Scope probe for G1** (`dtype_bravais.py`, `bravais_recip.py`, `bravais_probe.py`).
  - D-type genuine against Bravais: 4,000 checks of the 16k² mismatch formula, no violations.
  - Reciprocal check: 42,121 comparisons between genuine G (from the families that survive the low shells,
    plus random) and every M\* shape the shells allow. No W match.
  - Direct space: the best Bravais fits agree exactly for at most 20 distances (rectangular L with
    v = (a, 1/2) against the Bravais lattice with shear a). At M = 30 the best RMS is 4.1e-2.

## What I did not check

- I did not re-run or audit the exact finite search in `verify.py` or the table at NOTES lines 80–93.
- No Lean formalisation exists, and I wrote none. Every numerical check uses floating-point arithmetic
  with tolerances. Boundary cases were tested at chosen points and by sampling, not by exact arithmetic.
- The direct-space attacks are local optimisations over a bounded box (aspect ratio up to about 6,
  M ≤ 40). They give evidence, not exhaustion.
- The G1 repair sketch is mine. I checked it numerically but have not written it out with the care of the
  main proof, and no one else has reviewed it.
- I read Wang–Torquato only through one fetch of the arXiv HTML page, answered by a summarising tool. I
  did not settle which convention for n their conjecture intends. I did not check priority or the
  literature-search claims at NOTES lines 1–9.
