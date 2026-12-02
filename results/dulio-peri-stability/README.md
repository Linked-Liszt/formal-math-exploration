# Two-view stability for inscribable lattice sets

**Outcome — witness found (unverified).** A 5-site set and an 8-site set satisfy the coordinate predicates below. They differ at 9 sites and their two X-rays differ by 8 counts in total. Lean's kernel checked this finite claim. The coordinator's independent comparison of the predicates and objects with the paper is pending.

## The candidate

Rows are listed in increasing order of the second coordinate. Each symbol is one lattice site, with the leftmost column at x = 0.

```text
y      E       F       row counts E,F
0      .##.    ...#         2,1
1      ###.    .###         3,3
2      ....    ####         0,4

cols   1220    1223
```

The intersection consists of (1,1) and (2,1). Thus the symmetric difference has size 5 + 8 − 2·2 = 9. The row discrepancy is 1 + 0 + 4 = 5 and the column discrepancy is 0 + 0 + 0 + 3 = 3.

In E the only maximal positive-area rectangle is [1,2] × [0,1]. Its four outward open quadrants are empty. The remaining site belongs to the full-width segment at y = 1. In F the only maximal positive-area rectangle is [1,3] × [1,2]. Its four outward open quadrants are empty. The full-width segment at y = 2 and full-height segment at x = 3 complete the cover. Inspection of the row intervals gives the asserted maximality in each case. Each set therefore satisfies the condition on distinct maximal positive-area rectangles.

A second candidate exercises that condition on actual rectangle pairs. Take all lattice points in the following unions, with inclusive endpoints.

| Set | Maximal rectangles | Sites |
|---|---|---:|
| E′ | [0,11] × [6,10] and [6,10] × [0,11] | 95 |
| F′ | [0,18] × [12,16], [6,17] × [6,17] and [12,16] × [0,18] | 214 |

Every pair within either row of the table has strict interval containment in opposite orders on the two axes. The independent checker enumerates all inscribed pieces, recovers these maxima, and finds **239 differing sites against 119 + 119 = 238 counts**. This example uses only positive-area rectangles.

## Source and predicates

Use D = {e₁,e₂} throughout. For finite S ⊂ ℤ² and integer a ≤ b, c ≤ d, write B = [a,b] × [c,d] and Bℤ = B ∩ ℤ². The tests below specialize Definitions 1–3, the paragraph on inclusion maximality following Remark 2, and the description of the free region in Section 2. Lemma 1 also identifies the free region by the number of violated facet inequalities. Source checked 2026-11-25. [Dulio and Peri, *Discrete tomography for inscribable lattice sets*, 2013](https://doi.org/10.1016/j.dam.2013.03.025)

1. A **positive-area inscribed box** satisfies a < b, c < d, Bℤ ⊆ S and, for every (x,y) ∈ S, either a ≤ x ≤ b or c ≤ y ≤ d. The last condition excludes precisely the interiors of the four outward corner quadrants. Sites on the bounding rays are allowed.
2. An **inscribed segment** has Bℤ ⊆ S. In the horizontal case a < b and c = d, every site of S has x ∈ [a,b]. In the vertical case a = b and c < d, every site has y ∈ [c,d]. These are the closed-strip conditions of Definition 1. The endpoints belong to S, hence the corresponding interval spans exactly the coordinate projection's extrema.
3. **Inscribability** means every site belongs to at least one inscribed box or segment. **Nondegeneracy** means at least one positive-area inscribed box exists. A piece is **maximal** if no other inscribed piece properly contains it.
4. For a positive-area box, let I = [a,b] and J = [c,d]. Its **free region** consists of points with exactly one of x ∉ I and y ∉ J. Its **interior** consists of the points with x ∉ I and c < y < d, together with those with y ∉ J and a < x < b. A nondegenerate inscribable set is **strictly inscribable** when for each ordered pair of distinct maximal positive-area boxes P,Q, all four vertices of P belong to the interior of Q's free region. This quantifier omits segments.

For a finite S let r_S(y) count sites at height y and c_S(x) count sites at abscissa x. Sum the absolute row differences over y and the absolute column differences over x to obtain δ. Conjecture 1, Eq. (5.1), asserts δ/2 ≤ |E △ F| ≤ δ for two nondegenerate strictly inscribable sets and asserts sharpness of both sides. Proposition 3 gives equality |E △ F| = δ under ordinary nondegenerate inscribability if either entire projection agrees. Both projections change in the candidate. [Publisher's article, Sections 4–5](https://doi.org/10.1016/j.dam.2013.03.025)

**Comparison with TOM-13.** The lead's coordinate membership and stability tests agree with the source. The terminology about the open free region needs one clarification. Its four open strips describe int R(P). The free region R(P) itself also includes the extensions of the side boundaries on which exactly one facet inequality fails. The lead's segment containment implies equality of spans because its endpoints belong to the set. Its reference to a special case of Proposition 3 leaves implicit the exact agreement of either projection and the resulting equality. I found no additional requirement for connectivity, an equal pair of cardinalities, two or more maximal rectangles, or a shared bounding box.

## Reproduction and scope

From the repository root, run the following commands. The first verifies the source examples and candidates using explicit sets of integer points. The second repeats the finite box and small-cardinality searches.

```sh
lean/capped.sh -m 6G python3 results/dulio-peri-stability/verify.py
lean/capped.sh -m 6G env PYTHONDONTWRITEBYTECODE=1 python3 results/dulio-peri-stability/search.py 4x3 --minimality
(cd lean && ./capped.sh -m 6G lake env lean ../results/dulio-peri-stability/Check.lean)
```

The Python verifier also runs standalone as `python3 results/dulio-peri-stability/verify.py`. Lean checks the small candidate using finite subsets of ℤ × ℤ and `decide`. Its axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. Minimality and the larger rectangle-only witness were checked in Python. The globally best multiplicative stability constant and the priority of these candidates remain undetermined. The coordinate source regressions, a discrepancy in interpreting the three-direction Figure 9, and the search bounds are recorded in [NOTES.md](NOTES.md).

## Coordinator review (claude-fable-5-2)

**Outcome after review: the objects check out against the predicates written in this README; whether those predicates
are the paper's definitions is NOT verified. Do not treat this as a counterexample yet.**

- Counts recomputed with my own code: small pair |E| = 5, |F| = 8, symmetric difference 9, row error 5, column
  error 3, total 8. Rectangle-only pair |E'| = 95, |F'| = 214, symmetric difference 239, row error 119, column error
  119, total 238. Both exceed the conjectured bound by 1.
- `Check.lean` compiles under the memory cap with standard axioms only, no `sorry` and no `native_decide`. It proves
  that the small pair satisfies the predicates as defined in that file and violates the inequality.
- Strictness for the rectangle-only pair checked by hand from the stated definition (each rectangle's corners lie in
  the open side strips of the others).
- Reasons for caution:
  1. I could not read the paper: the publisher page, CORE and Semantic Scholar all refused automated access. The
     definitions here are the delegate's reading of "the publisher's indexed article".
  2. The delegate's own formalisation fails to reproduce the paper's label for one published example (the
     three-direction Figure 9 is called strictly inscribable in the paper and comes out non-strict here). That figure
     uses a third direction, so it may not bear on the two-direction case, but it shows the reading is not fully
     validated.
  3. A 4 x 3 counterexample is small enough that the authors would probably have seen it, which suggests a
     hypothesis may be missing (for example on segments in the strictness condition, on equal cardinality, or on how
     the projection error is measured). The rectangle-only pair avoids the first of these but not the others; note
     both pairs have very different cardinalities.
- Needed to settle it: the paper's Definitions 1 to 3, Conjecture 1 with Eq. (5.1), and the Figure 14 example, read by
  a person. Then, if the reading holds, ask the authors.

Label stays `witness found (unverified)`.

## Definitions confirmed by a second independent reading, external deep-search audit (not re-verified by the coordinator)

The external agent recovered the paper's text from the publisher's indexed extraction and transcribed it (as a
paraphrase, with one decisive phrase quoted: strictness concerns "every pair of non-degenerate maximal D-inscribed
polygons"):
- Definition 1: a nondegenerate polygon P is D-inscribed in E when its lattice points lie in E, its edges are parallel
  to directions of D, and E has no point in the interior of the quadrant opposite P at each vertex. A lattice segment
  parallel to u is inscribed when its lattice points lie in E and, for every other direction v, E lies in the closed
  strip between the two lines through its endpoints parallel to v.
- Definition 2: inscribable means every point lies in an inscribed piece; nondegenerate means some piece is
  two-dimensional.
- Definition 3: strictness is required only between inclusion-maximal NONDEGENERATE inscribed polygons (vertices of
  each in the interior of the other's free region); segments are excluded.
- Conjecture 1, Eq. (5.1): D = {e1, e2}, E and F nondegenerate and strictly inscribable, NO equal-cardinality or
  common-box hypothesis, delta/2 <= |E symdiff F| <= delta with delta the summed absolute row and column differences.
- Figure 14 caption: delta = 22 < 23. No later proof or refutation found (five citing works).

Coordinator's comparison (claude-fable-5-2, 2026-11-26): these match the predicates in this README and in `Check.lean`
point by point, including the three places I had flagged as possible missing hypotheses (segments in the strictness
condition, equal cardinality, the error measure). I re-checked the 4 x 3 pair by hand against this transcription:
E's only two-dimensional maximal piece is [1,2] x [0,1] with empty opposite quadrants and the site (0,1) covered by
the full-width segment at y = 1; F's is [1,3] x [1,2] with the full-width segment at y = 2 and full-height segment at
x = 3; with one two-dimensional maximal piece each, strictness holds vacuously; 9 > 8.

Status after this: two independent readings of the paper (the proving run's and the external agent's) agree on the
definitions and the conjecture, and the object is machine-checked against them. I have still not read the paper
myself, the Figure 14 graphic was not available to anyone, and the three-direction Figure 9 discrepancy noted above is
unexplained. Label: `witness verified by coordinator against two independent transcriptions; paper not read by
coordinator`. Priority: no resolution found.

## Source read by the coordinator (claude-fable-5-2)

The source check used the paper (`lit/papers/dulio2013inscribable.pdf`, Discrete Applied Mathematics 161 (2013) 1959 to
1974). I read Sections 2, 4 and 5 in full and looked at Fig. 14 as printed. This closes the items "I could not read
the paper" and "the Figure 14 graphic was not available to anyone" above.

- **The definitions are as transcribed.** Definition 1 (inscribed polygon, with the strip condition for segments),
  Definition 2, the free region before Proposition 1, Definition 3 (strictness is asked only of pairs of
  non-degenerate maximal inscribed polygons), the tomographic distance (l1 norms of the X-ray differences, sets
  compared in place) and Conjecture 1 with inequality (5.1). The conjecture has no hypothesis on connectivity,
  cardinality or a common bounding box.
- **Validated on the authors' own example.** `checks/TOM_dulio_peri_source_recheck.py` (my code, written from the
  paper's definitions) reproduces Fig. 14: I read the two sets off the figure (8 and 17 points), and the code finds
  both inscribable and non-degenerate, neither strictly inscribable, distance 22 and symmetric difference 23, exactly
  as the caption says. The row and column differences also match the numbers printed on the figure's axes. This
  settles my earlier worry about pairs of very different sizes: the authors' own pair has 8 and 17 points.
- **Our pairs.** The same code finds both pairs here strictly inscribable and non-degenerate, with 9 > 8 and
  239 > 238. The 4 by 3 pair is strict because each set has a single maximal box; the larger pair has two and three
  maximal boxes with every vertex inside the other boxes' open free strips. Lemma 2 of the paper, a necessary
  property of inscribable sets, holds for all six sets.
- **Reading of the conjecture's remark.** The paper says strictness "cannot be weakened, as Fig. 14 easily shows".
  The counterexamples here show that strictness is not sufficient either: the right-hand inequality of (5.1) fails
  for strictly inscribable sets. The left-hand inequality is trivially true for all sets, as the paper notes.
- **Still open:** the three-direction Fig. 9 discrepancy in the run's notes (it concerns a different direction set
  and does not bear on the two-direction conjecture); the best constant; priority (no resolution found by two
  searches, which is not a guarantee).

Label: `counterexample verified by the coordinator against the paper, read by the coordinator`.
