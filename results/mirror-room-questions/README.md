> The ten-side result allows absorbing point posts. The simple-polygon bound concerns the lattice certificate method, and the optical answer for trapezoid holes depends on the endpoint charts and meaning of an image. [Independent cross-check](CROSSCHECK.md)

paper proof (unverified)

# Five mirror-room questions, run A12

**The minimum with unrestricted absorbing posts is 10 sides. With one ordinary hole the two- and three-source minima are 26 and 38, and the minimum is 12n for n≥4. With one pinched hole the minima are 12n−2 or 12n−3 for n≥2, depending on the side convention.** The 26 is the authors’ published result. The ten-sided room uses eleven posts. All new results in this folder await independent review.

The five sections below follow the source numbering. The links go to the individual questions including their premises. [questions.py](questions.py) prints their complete original wording from v1, retaining the source mathematics and normalizing whitespace. [Proofs and finite covers](PROOF.md) · [Search log, sources and coverage](NOTES.md) · [de Winter and Tokarsky, §10, read 2026-11-29](https://arxiv.org/html/2611.13226v1#S10)

## 1. How fast does the number of one-source rooms grow?

Count congruence types with exactly one interior A-point and exactly N maximal sides in a hole-free lattice room on the isosceles-right tiling T. The pinwheel is the unique 12-side room. None of the three 13-side types contains it. The source census ends at 20. [Question 1](https://arxiv.org/html/2611.13226v1#S10.I1.i1)

**The count grows exponentially in N**, in the precise sense that its logarithm is Θ(N), even when N is specified exactly. Independently notching the straight snake gives the lower bound at every sufficiently large N. Bounded side vectors give the upper bound. The exponential growth constant and an asymptotic equivalent remain undetermined.

| Sides | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | **21** | **22** | **23** | **24** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Types | 1 | 3 | 4 | 19 | 67 | 84 | 253 | 783 | 1,346 | **2,635** | **6,912** | **14,335** | **29,362** |

## 2. Can more than four posts improve on 16 sides, and what is the unrestricted minimum?

**Yes. The minimum is 10**, for exactly two or for at least two sources. The model allows finitely many interior B- or C-point absorbers, counts no sides for them, and requires all other B- and C-points of the closed room to be corners. The sharp minima with one, two and three posts were 18, 17 and 16. Four posts cannot beat 16. [Question 2 and §4.2](https://arxiv.org/html/2611.13226v1#S10.I1.i2)

The witness boundary in cyclic order is
```
(-2,-1), (-2,1), (-1,1), (1,3), (3,1),
(4,1), (4,-1), (3,-1), (1,-3), (-1,-1).
```
The sources are (0,0) and (2,0). Place posts at all eleven remaining interior lattice sites. [verify.py](verify.py) reconstructs them exactly. [posts.py](posts.py) excludes **every** boundary with at most nine sides, allowing any number of posts and any source separation. It uses crossing parity and tile-side arithmetic. Backtracking all shortest walks at ten sides yields exactly **one congruence type**, even when more than two sources are allowed. It has eleven posts. [Complete decagon census](decagons.py)

## 3. Does 12n hold, which rooms attain it, and which graphs are assemblies?

The paper gives the lower bounds at n=1,2,3, the pinwheel and snake upper constructions, and asks separately for all realizable trees and other planar assembly graphs. The earlier referee confirmed the all-n hole-free minimum. [Question 3](https://arxiv.org/html/2611.13226v1#S10.I1.i3) · [Prior referee review](../mirror-room-four-sources/CROSSCHECK.md)

**Every equality room is an assembly, and every assembly is an equality room.** This holds on T for disjoint polygonal boundary components with any number of holes. The lower bound is always 12n. For a prescribed graph the following is a finite necessary and sufficient test with no optical or triangular-tile search. Embed it as an induced subgraph of the square grid. Give every spoke at each vertex a left or right quadrant. The two ends of each edge must select the same cell; each cell takes at most one edge. Whenever two spokes at a vertex select the same quadrant, at least one must be occupied. On each edge at least one endpoint must have two spokes selecting its designated quadrant. An embedding and choices passing all tests give coordinates of a room. Trees give exactly the hole-free equality rooms. [Graph recognizer and witness generator](assemblies.py) · [Proof, §3](PROOF.md)

Across all 369 eight-site grid placements up to isometry, **322** admit assemblies, including 255 whose graph is a tree. These are counts of placements. The abstract-graph recognizer tries different placements of the same graph. The verifier also constructs and audits actual rooms for each accepted placement of sizes one through eight.

### Ordinary and pinched holes

Here n denotes the **exact** number of sources. A genuine hole is bounded by a simple polygon disjoint from the outer boundary. A pinch is the single contact of the outer and inner polygons in §4.4. Split sides count the pinch as an endpoint in each polygon, even on a straight line. Maximal segments join collinear pieces through it.

| Source count | One genuine hole | One pinch, split sides | One pinch, maximal segments |
|---|---:|---:|---:|
| 1 | **21** | **17** | **16** |
| 2 | 26 | 22 | 21 |
| 3 | **38** | **34** | **33** |
| n≥4 | **12n** | **12n−2** | **12n−3** |

The two-source row is published. All other rows have exact witness generators and lower bounds here. For one genuine hole and three sources, the 37-side exclusion checked 427,776 oriented graph states and 276,480 fan completions. With several disjoint holes, the bound and equality characterization hold at every n: a specified (n,h) attains 12n precisely when some accepted n-vertex assembly graph has cycle rank h. Higher minima for every infeasible equality pair (n,h) with h≥2 were not computed. Multiple pinches, mixed pinches and holes, and self-crossing outer boundaries are outside the analysis. [Hole proofs and tile coordinates](PROOF.md) · [One-hole search](onehole.py) · [One-source search](single.py)

## 4. Can a simple polygon with fewer than 24 sides contain two mutually invisible interior points?

**The unrestricted question remains unresolved here.** Tokarsky's 1995 example has 26 sides; Castro's simple room has 24, as do later examples of Tokarsky and Thomson. The straight two-source snake in the verifier is Castro's room. The 22-side pinched room published by Wolecki and the 21-maximal-segment Thomson example have different topology. The paper's two-source pinched classification is within T. It supplies upper examples for the unrestricted pinched problem. [Question 4](https://arxiv.org/html/2611.13226v1#S10.I1.i4) · [Tokarsky 1995](https://doi.org/10.1080/00029890.1995.12004679) · [Wolecki v3](https://arxiv.org/abs/1905.09358)

**The optimum across all planar lattices for the hypotheses of Lemma 2.2, with sources in the doubled lattice and no posts, is 24.** The allowable mirrors reduce to the square or triangular lattice cases; an axial rescaling suffices for rectangular or centred rectangular lattices. Hence a sub-24 simple example would require an optical argument outside that certificate. We have no exhaustive exclusion over arbitrary polygon coordinates, arbitrary interior point pairs or other blocking mechanisms.

The source asks no analogous all-n minimum for the equilateral-derived or 30°–60°–90° tilings. On E, the equilateral tiling subdivided into 30°–30°–120° triangles, Proposition 3.4 forces the 12-sided star whenever the room contains the full star and all included equilateral centres are corners. Its centre is invisible. On K, Theorem 7.2 gives 27 for a simple room with at least two interior A-points and every C a corner; 15 types attain it. The nonagon of §7.2 has invisible **corners**. The square-tile two-source minimum is 34. The source also gives 20 for one thin mirrored partition on T. The verifiers include the E star and the K 27-gon; the census of 15 K types and the partition and square-tile censuses are cited results. [Sections 3–7 and Appendix C](https://arxiv.org/html/2611.13226v1#S7) · [Coordinates and checks](tilings.py)

## 5. Which multi-hole arrangements exchange labels, and can a ray join interior points with mutually invisible base images?

For the paper's edge-to-edge reflected trapezoids, Proposition 8.2 singles out the three-short-base triangular hole in the one-hole case. With several disjoint holes there is an exact parity test: **a loop exchanges labels iff the sum of its windings about holes bounded by an odd number of whole tile sides is odd**. Count straight subdivisions at tile endpoints. [Question 5](https://arxiv.org/html/2611.13226v1#S10.I1.i5)

In the paper's coordinates with metric dx²+3dy² the path (0,6) → (15/2,−7/2) → (18,−12) has one reflection. Both endpoints are interior in the specified patch of 128 triangular rings. The specified endpoint folding charts take both to the **same** invisible acute corner of the base trapezoid. Transporting a label along the ray exchanges the acute vertices relative to those charts. If **distinct** invisible base images are required, the answer is no for this trapezoid: a straight segment joins any two distinct points of the convex tile. Odd holonomy makes the chart convention essential. [Exact ray verifier](trapezoids.py) · [Patch, charts and proof](PROOF.md)

## Reproduction and scope of the formal check

From the repository root, run these commands sequentially. The Python witness suite takes about six seconds here. The complete three-source exclusion and one-source census are separate replayable searches with checkpoints. All geometric computations use integers or fractions.

```sh
lean/capped.sh -m 6G env PYTHONDONTWRITEBYTECODE=1 python3 results/mirror-room-questions/verify.py
lean/capped.sh -m 6G env PYTHONDONTWRITEBYTECODE=1 python3 results/mirror-room-questions/onehole.py --checkpoint .scratch/mirror-room-questions
bash results/mirror-room-questions/growth.sh
(cd lean && ./capped.sh -m 12G lake env lean ../results/mirror-room-questions/Check.lean)
```

[Check.lean](Check.lean) proves `MirrorQuestions.square_gap` for all eight-sector intervals. It kernel-checks `two_charges`, `disjoint_holes`, `pinch_bound` and `collar_parity` under the stated counting hypotheses. The polygon reductions, exact searches and optical arguments are supplied on paper or in the executable verifiers. The coordinate examples are ray-tracing benchmarks with absorbing posts, shared boundary vertices and ordinary specular reflections.

## Independent cross-check priorities

1. Reimplement the nine-side winding cover and test its root bound, source exclusions and first/last turn.
2. Check the spare braced arrow at a missing quadrant of each complete grid square, the split-fan exception at a pinch and the graph-to-room converse.
3. Replay the 37-side exclusion and the Burnside census independently. Verify both side conventions on the square-pinch graft.
4. Audit the lattice reduction for Q4 and the endpoint charts and reflected macrotriangle sequence for Q5.
