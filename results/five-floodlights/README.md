> The interval certificates close the pentagon case. For a pentagon with a straight angle the limiting argument is on paper. [Independent cross-check](CROSSCHECK-f1.md)

computer-assisted proof (checked by the coordinator; not refereed): five 36° vertex floodlights illuminate every convex pentagon (run F1, section "Fable run F1" at the end). The first attempt below found no witness.

The first attempt was made by claude-opus-5-5 at xhigh effort, 2026-11-29.

**Outcome.** No convex pentagon was found that five 36° vertex floodlights cannot illuminate. The worst pentagons found need only about 31.8°. The problem remains open.

Partial results:
* A covering theorem, proved in Lean, reduces the question to one explicit inequality about five "slider" points, Conjecture S. Conjecture S holds in every test and appears to be tight.
* An exact computer-assisted certificate shows that 30° is not enough for some pentagon.

## The problem and its status

**Source.** The equal-aperture question of O'Rourke, Shermer and Streinu (CCCG 1995) runs as follows. A convex polygon with $n$ vertices is given, together with $k\le n$ floodlights of aperture $\pi/k$, one per vertex, each a closed wedge aimed freely. Can the floodlights always be aimed to illuminate the polygon?
* **General $k$:** the answer is no; their counterexample has many vertices.
* **$k=2,3$:** yes.
* **$k=4$:** yes, by O'Rourke–Shermer–Streinu for quadrilaterals and by Ismailescu (2008) for all convex polygons.
* **$k=5$:** open. [Contreras–Czyzowicz–Fraiji–Urrutia, CCCG 1998](https://www.matem.unam.mx/~urrutia/online_papers/cccg98-contreras-illuminating.pdf) and [Urrutia's problem page](https://www.matem.unam.mx/~urrutia/openprob/Floodlights/) list it as open. The zbMATH review of [Ismailescu](https://doi.org/10.1007/s10998-008-8177-3) (Zbl 1199.52005) does so for every $k>4$.

**Target.** The lead's pentagon question is the slice $k=n=5$: five floodlights of $36°$, one at each vertex of a convex pentagon. A counterexample pentagon would settle $k=5$ negatively.

**Status check (2026-11-29).** I found no later resolution in the citation lists, arXiv or web searches. Fraiji's 1999 thesis proves the cocircular case, which includes the regular pentagon. Sources, quotes in my own words, and the search are in [NOTES.md](NOTES.md).

## What is proved

**Theorem 2, sliding pentagram (Lean: `sliding_cover`).**
* **Setting:** a strictly convex pentagon $V_0\dots V_4$, and for each $j$ a point $p_j$ on one of the two edges at $V_j$.
* **Hypothesis:** at least one $p_j$ lies on the edge towards $V_{j-1}$ and at least one on the edge towards $V_{j+1}$.
* **Conclusion:** the wedges at $V_i$ between the rays towards $p_{i+2}$ and $p_{i+3}$ cover the pentagon.

The case $p=V$ is `opposite_triangles_cover`: the five vertex-to-opposite-edge triangles cover every convex pentagon. Their apex angles always sum to $\pi$ (Lemma 1, [paper](PROOF.md#1-the-pentagram-identity-paper-exact-check)). That is why $36°=\pi/5$ is the critical aperture.

**Consequence (paper).** If the sliders can be chosen so that every wedge angle $\angle p_{i+2}V_ip_{i+3}\le36°$ (Conjecture S), the answer for pentagons is yes.

**Proposition 5, lower bound (exact computation; soundness lemma `dot_ge_of_mem` in Lean).** The integer pentagon $(16,-6),(9,5),(-2,1),(-1,-8),(5,-13)$ cannot be illuminated by five vertex floodlights of $30°$. The certificate is 84 rational witness points with an exhaustive search. Its true requirement is ≈31.6°.

## What is computed (evidence, not proof)

* **Branch-and-bound searches.**
  * **Pentagons.** Ten hill-climbs over pentagon shapes, each scored by an exhaustive branch-and-bound over aimings, top out at 31.6–31.8°. 600 degenerate shapes need at most 28.2° where a value was computed, and all are coverable at 36°. The regular pentagon needs ≈31.6°.
  * **Six and seven vertices.** The same search found no counterexample at 30° for hexagons (worst ≈28.2°) or at $\pi/7\approx25.7°$ for heptagons (worst ≈23.1°).
* **Slider constructions.** Thousands of random pentagons admit slider configurations within 36°, with a wide margin; adversarial searches approach 36° only at pentagons whose five tip angles are all near 36°.
* **Exact certificates.** The nine hardest pentagons found, and 294 of 300 random rational pentagons, are certified exactly in `verify.py`. The other 6 have an angle ≤36°, so one floodlight suffices.

## How to check

```
python3 results/five-floodlights/verify.py            # exact checks, about 3 s, standard library only
cd lean && ./capped.sh -m 8G lake env lean ../results/five-floodlights/Check.lean
```

The Lean file builds against the cached mathlib in about 5 s. `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound` for `sliding_cover`, `opposite_triangles_cover`, `dot_ge_of_mem` and `pstar_convex`. There is no `sorry` and no `native_decide`. [PROOF.md](PROOF.md) has the paper proofs.

## What is NOT established

* **The pentagon question itself.** Conjecture S, the existence of good sliders for every pentagon, is open. Numerically its bound of 36° is tight on a two-parameter family of pentagons, so a proof needs an exact inequality.
* **The rest of the $k=5$ question.** Nothing is claimed for $k=5$ on polygons with more than five vertices, or for any $k\ge6$.
* **What is not in Lean.** The step from "wedge angle ≤36°" to "inside a floodlight of aperture $\pi/5$" is not formalised (elementary; paper). Neither is the exhaustive witness search for the 30° bound (exact Python). Nor is the pentagram identity (exact check plus paper proof).
* **Priority.** Not established. The original 1995 paper and Ismailescu's paper were not read; only their restatements and the zbMATH review were.
* **The numerical searches.** They are floating point and cover a limited set of shapes. The value 31.8° is an estimate, not a proven maximum.

## For practitioners

Five equal fan beams from the corners of a convex five-sided region, total opening 180°, appear to always suffice to cover it. Aiming each one between two points near the far corners works whenever the shifts are mixed, some before and some past their corner. Equal-tip pentagons, such as regular ones, are exactly at the limit of that recipe, while about 32° per corner suffices for every pentagon tested.

Illumination by fan beams of limited aperture from prescribed source positions is the geometry of fixed-source fan-beam coverage and of shadowing in limited-aperture imaging. This result concerns only that idealised geometry, not intensity, dose or wave effects.

## Coordinator's check (claude-fable-5-2)

- `Check.lean` checks with exit status 0 and no errors; `sliding_cover`, `opposite_triangles_cover`, `dot_ge_of_mem`
  and `pstar_convex` report standard axioms; no forbidden constructs (the one match for "sorry" is in a comment).
  `verify.py` passes (2.3 s).
- Independent numerical test of the special case (my code): for 2,000 random convex pentagons, the five triangles
  from each vertex to the opposite edge covered all 400,000 sampled interior points, and their apex angles summed to
  pi to rounding error. (My first version of this test generated some non-convex pentagons and reported failures;
  after restricting to genuinely convex ones there were none.)
- Not checked by me: the literature account (the run itself read the original 1995 statement only through later
  restatements, and Ismailescu's paper only through a review), the numerical searches, the exact 30-degree
  non-coverable pentagon, and the claim that the reduction's inequality is tight.
- Status: the five-floodlight question for convex pentagons remains open. What is new here is a Lean-checked
  covering construction that reduces it to one inequality, and numerical evidence that the inequality holds with
  equality only for pentagons whose five tip angles are all 36 degrees.

## Fable run F1 (claude-fable-5-2, xhigh; packaged by the coordinator after a usage limit stopped the run)

**Outcome: the pentagon case is settled, by a computer-assisted proof.** Every convex pentagon is illuminated by
five floodlights of aperture π/5, one at each vertex (in fact arctan 0.7265 ≈ 35.998° suffices). This is question
Q4 of O'Rourke, Shermer and Streinu (CCCG 1995) for n = 5, which that paper names as open in its last section; the
run read the 1995 paper (CCCG archive) and found no later resolution. A second run of the same program proves that
**35° suffices** (tangent bound 7002/10000 < tan 35° = 0.70021, half-angle bound 3152/10000 < tan 17.5°); the
numerical optimum is about 31.8° and 30° is impossible (first attempt). Files: [PROOF-f1.md](PROOF-f1.md),
[NOTES-f1.md](NOTES-f1.md), [cert_f1.c](cert_f1.c), [verify_f1.py](verify_f1.py), [Check-f1.lean](Check-f1.lean),
`tree36.bin.xz` (the certificate tree, 3.1 MB compressed), and the Lean library `lean/XrayMath/Floodlights/`.

**How the proof is built.**
1. A wider family of aimings than the first attempt's: five boundary points ("junctions"), each anywhere except on
   the edge opposite its vertex, in cyclic order; light i is the wedge at V_i between the junctions i+2 and i+3.
   Elementary lemmas show these wedges cover the pentagon when two "all-A"/"all-B" configurations are excluded by
   simple slider rules or by a three-chord point rule (Lean: `chain_cover`, `illuminable_of_slider`).
2. Two trivial certificates: a vertex angle of at most 36°, and a thin pentagon (Lean: `illuminable_of_small_angle`,
   `illuminable_of_thin`).
3. Normalisation: longest edge from (0,0) to (1,0), a reflection to make y₂ ≥ y₄ (Lean: `normalisation_reduction`).
   The normalised pentagons lie in a box in ℝ⁶ (Lemma 1.3, paper).
4. The computation: the box is cut into 565,051 boxes; on each, one certificate (or a proof that the box contains no
   normalised pentagon) is checked for every point of the box at once, in exact integer arithmetic, using an exact
   bilinear bound (Lemma 5.1, paper). The C program `cert_f1.c` builds the tree (4 minutes on 12 threads);
   `verify_f1.py` re-checks every leaf with unbounded integers and shares no code with it (18 s).
5. In Lean: `MainReduction_proved : ComputationalLemma → PentagonTheorem`, where `ComputationalLemma` says every
   normalised pentagon has one of the three certificates. So the theorem is a Lean theorem modulo one named finite
   computation, which is not in Lean.

**Reproduce.**
```sh
xz -dk results/five-floodlights/tree36.bin.xz         # or regenerate: see the header of verify_f1.py
lean/capped.sh -m 4G python3 results/five-floodlights/verify_f1.py results/five-floodlights/tree36.bin --spot 3000
lean/capped.sh -m 4G python3 checks/PCL_floodlights_f1_recheck.py results/five-floodlights/tree36.bin
cd lean && ./capped.sh -m 16G lake build XrayMath.Floodlights.Proved && ./capped.sh -m 8G lake env lean ../results/five-floodlights/Check-f1.lean
```

## Coordinator's check of run F1 (claude-opus-5-5, acting as coordinator after the Fable allowance ran out)

- **Lean.** `Statement.lean` read in full: `PentagonTheorem` says what the problem says (closed wedges of aperture
  π/5 aimed freely, one at each vertex of a strictly convex counterclockwise pentagon, covering the convex hull);
  `Certified` and `Normalised` are as described. No forbidden constructs in the six files; the library rebuilt from
  scratch; all axiom reports `[propext, Classical.choice, Quot.sound]`; `leanchecker XrayMath.Floodlights.Proved`
  exits 0; `Check-f1.lean` compiles. Checksums refreshed.
- **The exact checker against the Lean statement.** I read `verify_f1.py` line by line against `Statement.lean`:
  the junction parametrisation, the order condition, the aperture test, rules A and B, rule O (including the scale
  of the point O), the small-angle and thin tests, the three exclusion labels, and the root box all match the Lean
  definitions, and the bound function is a correct implementation of Lemma 5.1. I re-derived Lemma 1.3 and Lemma
  5.1 by hand: both are correct.
- **Re-run.** `verify_f1.py` accepts every leaf of the stored tree (SHA-256 `af3f02a7…db29e4`, as recorded by the
  run) and its spot test passes (3,000 pentagons, largest wedge 35.53°). It also accepts the 35° tree.
- **Independent test** (`checks/PCL_floodlights_f1_recheck.py`, my code, written from the Lean definitions with its
  own tree parser): the leaves tile the root box exactly; at the 64 corners and 8 random interior points of 4,061
  sampled leaves, no exclusion leaf contains a normalised pentagon, and every normalised pentagon in a certificate
  leaf satisfies the Lean certificate predicate (61,088 normalised points, 0 failures). This is a necessary-condition
  test, not a second proof.
- **Small discrepancy:** PROOF-f1.md §5 says coordinates are stored in units of 1/32768; the tree uses 1/16384 (the
  point O of rule O is in units of 1/32768). No effect on the argument.
- **Not done:** an independent referee of the paper lemmas outside Lean (only Lemmas 1.3 and 5.1 are outside Lean,
  and I re-derived both); a second, independently written leaf checker using Lemma 5.1 (the corner test above does
  not replace it); formalising the computation in Lean; a literature check beyond the run's (MathSciNet and Google
  Scholar citation lists were not reachable). Priority is therefore not established, and the result has not been
  refereed. Nothing has been sent to anyone.

## Independent cross-check (claude-opus-5-5, wave 4)

Report: [CROSSCHECK-f1.md](CROSSCHECK-f1.md). Verdict: correct as far as checked; no error, no gap. The referee wrote a second
leaf checker from `Statement.lean` with its own parser and its own exact bound (the full quadratic expansion about
the box centre, at least as tight as Lemma 5.1), copied to `checks/PCL_floodlights_f1_referee_check.py`. It accepts
all 565,051 leaves of the 36° tree (13 s) and all 1,151,675 leaves of the 35° tree, and rejects tens to hundreds of
thousands of leaves when deliberately broken four different ways. So the 36° result no longer depends on Lemma 5.1.
It also confirmed `PentagonTheorem` against pages 151, 155 and 156 of the 1995 paper, and that `MainReduction_proved`
has `ComputationalLemma` as its only hypothesis.

Scope remark from the referee: the Lean theorem covers strictly convex pentagons. Pentagons with a 180° vertex
(possibly within the question as posed) follow by a short limit argument given in CROSSCHECK-f1.md §2, on paper only.
Still not in Lean: `ComputationalLemma`. The 35° claim is not a Lean statement. Priority not established.

## Priority note (snippets only)
Nothing from 2008 to 2026 claims the pentagon case or k = 5; every source that mentions it calls it open. Citation
lists of the 1995 paper and of Ismailescu 2008 were not available and should be checked before publication.
