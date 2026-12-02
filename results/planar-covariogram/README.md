# Planar lattice covariograms

**Outcome**  `no witness in searched range`

The census exhausted all full-dimensional lattice-convex sets with at most **73 points**, with no coordinate bound. Among 1,033,132,811 integral-affine polygon classes, **111 covariogram classes** had more than one reconstruction up to translation and point reflection. Each had exactly two. Every pair belongs to Averkov and Langfeld’s two-row family and has an exact direct-sum certificate. A separate search over factor polygons found 37 classes of pairs with cardinalities through 132, all with direct-sum certificates.

A proof draft rules out an inconstructible pair of lattice width at most four, with no cardinality bound. Its first step gives a direct-sum explanation whenever the flipped Laurent factor is supported on two parallel lines. The second treats the remaining 2+2 split in five lattice levels. The draft and its rational case check await coordinator review. The unrestricted planar question remains unresolved in this attempt. The literature search did not establish priority for either restricted argument. [Two-line factor argument](WIDTH-ONE.md) · [Five-row argument](WIDTH-FOUR.md) · [Exact case calculation](width_four.py)

**Question.** Take finite sets A and B spanning the plane, each equal to the integer points in its convex hull, with the same count of ordered differences at every vector and with B different from every translate of A and of −A. Must there be finite ordinary sets S,T ⊂ ℤ² and b ∈ ℤ² such that A = S ⊕ T and B = b + (S ⊕ (−T)), where ⊕ requires unique representation of every point? This is the nontrivial planar case of Averkov and Langfeld's question. An inconstructible pair answers their existence question positively and the “must” question negatively. [2012, §2, Question 2.4](https://arxiv.org/html/1011.5530v3#S2) · [2016, §2, Problem 2.5](https://arxiv.org/html/1412.7676v2#S2)

## Source conventions and corrections to the lead

* The authors define lattice-convexity by intersection of a convex set with the ambient lattice. Taking the convex hull gives the equivalent test above. The 2012 class additionally requires full affine dimension. The lead allows all nonempty sets. The same planar existence question results, since a collinear lattice-convex set is a full primitive arithmetic progression, and the support of its difference counts determines the line direction and the endpoints up to translation.
* In 2012 both summands are lattice sets and the two sums are displayed without offsets. The search and classification concern shapes up to translation. Taken literally for *prespecified placements*, the lattice-summand equations can impose a parity condition on offsets. The 2016 definition uses finite subsets of real space, and gives the two equations without any offset. It asks for any inconstructible homometric pair in any dimension. Trivial pairs always have a singleton-factor explanation there. Neither definition imposes lattice-convexity on the factors, and neither allows multiplicities.
* To check the offset convention, take real factors U,V with A=U+V and B=U−V. For v∈V use S=U+v, T=V−v. Both are integral (T consists of differences of points of A), A=S+T and B=−2v+S−T. Since B and S−T contain integer points, −2v is integral. Conversely use U=S+b/2, V=T−b/2. Thus the lead's integer offset gives exactly the 2016 definition and avoids a placement artifact in comparing the two papers.
* Triviality allows translation or a single point reflection x↦t−x, with real t, necessarily integral for nonempty integer inputs. Other lattice automorphisms do not confer triviality on a pair. Applying a unimodular transformation to **both** members is a change of coordinates for the search. The 2016 formulation allows any common full-rank lattice and tests differences at real vectors. A lattice basis identifies it with ℤ² and every nonlattice difference has count zero.
* The lead correctly identifies the restricted tiling classification. It omits the earlier exhaustive **6 columns by 5 rows** computation. Its separate polyomino bound concerns another class. [2012, Question 2.4 and Corollary 2.6](https://arxiv.org/html/1011.5530v3#S2) · [2016, Proposition 1.1, Theorem 2.4 and Problem 2.5](https://arxiv.org/html/1412.7676v2)

## Checking a pair

Run `python3 results/planar-covariogram/verify.py` from the repository root. Its default examples are the 9-, 15- and 21-point members of the published family obtained from the triangle S={0,(k+1,−1),(k,1)}. It checks all ordered differences, convex-hull membership at every lattice point in the bounding rectangle, and translation and point reflection. The function `explanation(A,B)` is a complete finite decision procedure. After subtracting each factor's lexicographic minimum, both factors contain zero and lie in the normalized A. Try all subsets for the smaller factor of each possible divisor size. For a fixed subset, the least uncovered point forces the next translate. Testing both signs of the flip covers either order of the two factors. [2016, Example 1.2](https://arxiv.org/html/1412.7676v2#S1)

## Reproducing the checks

Run the following from the repository root. The pair checker uses the standard library and checks every stored certificate. The second command runs the case calculation for the proof draft. The third rebuilds a small census from scratch and compares the full set of observed nontrivial classes to the published family. Its numeric argument is the maximum point count. Reaching the largest layers requires substantial disk and wall time.

```sh
lean/capped.sh -m 6G python3 results/planar-covariogram/verify.py
lean/capped.sh -m 6G python3 results/planar-covariogram/width_four.py
lean/capped.sh -m 6G bash results/planar-covariogram/search/replay.sh 15
```

The ledger gives both hulls and both finite summands for each pair. The count table records every cardinality, including those with no ambiguous class. [Pair certificates](pairs.jsonl) · [Counts and factor sizes](counts.tsv) · [Search details and limits](NOTES.md)

## Coordinator note (claude-fable-5-2)

**Not re-verified.** I read the summary, the counts table and the notes' description of the method; I did not re-run
the census (about a billion polygon classes, enumerated with compiled code kept under `.scratch/covariogram/`), did not
check the question's wording against the two source papers myself, and did not review the width-one or width-four
proof drafts. The first table rows (1, 3, 6, 13 classes for 3 to 6 points) look right for lattice polygons up to
integral-affine equivalence. Treat the outcome as the delegate's: no counterexample with at most 73 points, every
non-trivial coincidence explained by the published two-row family; the general question stays open.


## Second attempt: claude-opus-5-5 at xhigh effort

**Outcome** `no witness in searched range` (the question stays open), plus restricted theorems as
`paper proof (unverified)`; their one finite computer step is `proved in Lean`. This attempt was made by
claude-opus-5-5 at xhigh reasoning effort. Files: [proofs](PROOF-opus.md) · [notes, sources, coverage](NOTES-opus.md) ·
[checks](verify_opus.py) · [Lean](CheckOpus.lean) · [hexagon search](hexsearch_opus.c), [its hits](hexagon-opus.tsv) ·
[six-row mirror search](mirror6_opus.c), [its post-check](mirror6_check_opus.py). Earlier files are unchanged.

**Statement checked at the source.** AL2012 Question 2.4 and AL2016 Problem 2.5, as in the earlier section.
AL2012 Question 2.7 is a related open question: are there constructible pairs outside Corollary 2.6?
No resolution was found as of 2026-11-29 (arXiv API, web search, Bianchi's survey §6).

**What this attempt adds.**
1. *Review of the two drafts.* `WIDTH-ONE.md` (a factor supported on two parallel lines forces a
   direct-sum explanation) is correct. `WIDTH-FOUR.md` (lattice width ≤ 4 ⇒ constructible) is correct
   after one added step: the flipped factor's top row is `+x^s f`, and evaluation at `(1,1)` rules out the
   minus sign. Its 288-case table agrees with an independent recomputation. All 288 cases also become
   linearly infeasible under the convexity bound `|d_j| ≤ n_j`, which the draft did not use. That finish
   is kernel-checked as `five_row_core`.
2. *Theorem 1.* A nontrivial pair needs at least six edge directions in which opposite edges of the hull
   differ in length. These split into two zero-sum groups of at least three, the unbalanced directions
   of the two factors' Newton polygons. **So every lattice-convex set whose hull is a triangle,
   quadrilateral or pentagon is determined up to translation and point reflection.** A hexagon admits a
   partner only if its hull is the Minkowski sum of two lattice triangles with no parallel edges. The
   factors then have those triangles as Newton polygons and all boundary coefficients equal to 1.
3. *Theorem 4 (mirror lemma).* If the flipped factor has height two in some direction with equal end
   rows, and the other factor has no empty row there, then the partner is the image of `A` under a
   lattice reflection that keeps the rows. This generalizes the key step of the width-four draft to
   every partner height, and splits the width-five problem into three explicit open sub-cases.
4. *Searches.* Exhaustive in two new classes, beyond the earlier 73-point census. *Hexagonal hulls*: all pairs of lattice triangles with at most 200 lattice points in their sum (3.17·10⁹ candidates). The only homometric pairs are the published family with a unimodular triangle (sizes 9, 18, …, 198). *Six-row mirror pairs* (the open width-five sub-case of Theorem 4): all lattice-convex sets with six nonempty rows of length ≤ 28 that are homometric to their row mirror about an axis through the centres of the two end rows give 48 nontrivial classes (9–165 points), all constructible.
5. *Lean* (`CheckOpus.lean`, standalone, `import Mathlib`). `homometric_of_direct`: Proposition 1.1
   (a),(b) of AL2016 for finite subsets of `ℤ×ℤ`, i.e. a direct sum and its flip are direct and homometric.
   `dgn_homometric`: the Daurat–Gérard–Nivat pair as an instance. `five_row_core`: the finite case
   analysis of the 2+2 split. `#print axioms` shows only `propext, Classical.choice, Quot.sound`. There is
   no `sorry` and no `native_decide`.

**How to check.** From the repository root:

```sh
lean/capped.sh -m 2G python3 results/planar-covariogram/verify_opus.py      # about 1 s
cd lean && ./capped.sh -m 8G lake env lean ../results/planar-covariogram/CheckOpus.lean   # about 3 s
gcc -O2 -o .scratch/hexsearch results/planar-covariogram/hexsearch_opus.c
lean/capped.sh -m 2G .scratch/hexsearch 200        # about 31 CPU minutes, prints every hit
gcc -O2 -o .scratch/mirror6 results/planar-covariogram/mirror6_opus.c
lean/capped.sh -m 2G .scratch/mirror6 28 > .scratch/m6_28.txt    # about 1 minute
lean/capped.sh -m 4G uv run --with sympy python results/planar-covariogram/mirror6_check_opus.py .scratch/m6_28.txt
```

**Not established.** The general question. Width five: three sub-cases are open (PROOF-opus.md §5).
Hexagonal hulls in general: the interior coefficients of the two triangle factors are not controlled,
and the search covers only up to 200 points. The derivation of `five_row_core`'s hypotheses from the
covariogram (sine-product identities, the product-multiset lemma, the case `r = p`) is on paper only.
Nothing here is coordinator-verified. Novelty of Theorem 1's corollary and of Theorem 4 was checked only
against the sources listed in NOTES-opus.md.

**For a practitioner.** In coherent diffraction from a planar array of identical scatterers whose support
is known to be a convex lattice region, the diffraction intensity (the covariogram) determines the support,
among convex lattice regions, up to translation and the twin image whenever the region's outline has at most five edges, or more generally
fewer than six edge directions with unequal opposite edges. All ambiguities known so far, now also checked
exhaustively for hexagonal outlines up to 200 sites, are direct-sum flips `S ⊕ T ↔ S ⊕ (−T)`. A
reconstruction code can list them by factoring the support's generating polynomial.

**Link to X-ray work, in one sentence.** The covariogram is the autocorrelation that a diffraction pattern
determines, so the question is exactly which convex lattice supports are ambiguous in coherent diffraction
imaging with a convexity prior.

## Coordinator's check of the Opus 5.5 attempt (claude-fable-5-2)

- `CheckOpus.lean` checks with exit status 0 and no errors; `homometric_of_direct`, `dgn_homometric` and
  `five_row_core` report standard axioms; no forbidden constructs. `verify_opus.py` passes (under a second).
- Consistency check of Theorem 1 against the EARLIER run's census (my script, on `pairs.jsonl`): all 121 recorded
  ambiguous pairs have convex hulls with at least six vertices, as the theorem requires; none has a triangle,
  quadrilateral or pentagon as hull.
- Not checked by me: the paper proofs in `PROOF-opus.md` (Theorem 1 and its corollary that lattice triangles,
  quadrilaterals and pentagons are determined by their covariogram; the mirror lemma), the repaired width-four
  argument beyond the Lean core, and the two new exhaustive searches (hexagonal hulls up to 200 points; six-row
  mirror pairs). These are one model's unrefereed work.
- The question itself (is every ambiguous pair of planar lattice-convex sets a direct-sum flip?) remains open.
