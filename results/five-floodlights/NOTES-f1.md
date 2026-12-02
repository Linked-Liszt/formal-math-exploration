# Notes for run F1 (five 36° floodlights on a convex pentagon)

Run F1 was made by claude-fable-5-2 on 2026-11-29. It continues the earlier run in this folder ([README.md](README.md), [PROOF.md](PROOF.md), [NOTES.md](NOTES.md)). The arguments are in [PROOF-f1.md](PROOF-f1.md). Everything here is unverified until the coordinator has re-checked it.

## 1. What the sources say

**O'Rourke, Shermer, Streinu, "Illuminating convex polygons with vertex floodlights", Proc. 7th CCCG (1995), pp. 151–156.** The scan is in the conference archive: [Paper26.pdf](https://www.cccg.ca/proceedings/1995/Paper26.pdf) (found through the [contents](https://www.cccg.ca/proceedings/1995/Contents.pdf)). I read all six pages. The earlier run had not found it.

* **Cones are closed.** §1: a point is illuminated if it lies in or on the boundary of some floodlight cone.
* **Q1** (§1): a convex polygon of n vertices and k ≤ n vertex floodlights, each of angle π/k; can the lights always be assigned to distinct vertices and oriented to illuminate P? Answer NO for large k (their main result). YES for k = 2 and, by Urrutia, k = 3. "It remains open at this writing whether Q1 is true even for k = 4."
* **Q4** (§4): n vertices, n floodlights of angle π/n, one per vertex. Theorem 4.1 (proof sketched): NO for some large n. Their evidence suggests n = 45.
* **The pentagon case is singled out.** §5, last sentence, in my words: four π/4 lights suffice for any quadrilateral, so Q4 is YES for n = 4, but the authors do not know whether four π/4 vertex lights suffice for all convex polygons with more than four vertices, nor whether five π/5 lights suffice to illuminate all convex pentagons.

So the statement proved in this run is Q4 for n = 5, which the 1995 paper names as open. It is also the case k = n = 5 of Q1. Q1 for k = 5 on polygons with more than five vertices is a different statement and is not addressed here.

**Ismailescu, "Illuminating a convex polygon with vertex lights", Period. Math. Hungar. 57 (2008) 177–184, doi 10.1007/s10998-008-8177-3.** The paper itself was again not reachable. The zbMATH review (Zbl 1199.52005, by E. Hertel), read at [MaRDI Q1046804](https://portal.mardi4nfdi.de/wiki/Item:Q1046804): every convex n-gon with n ≥ 4 can be illuminated by four 45° vertex floodlights, and the question for which k > 4 every convex n-gon (n ≥ k) can be illuminated by k vertex floodlights of 180°/k remains open.

**Search for a resolution (2026-11-29).**

* arXiv API, all fields "vertex floodlights" or "floodlight illumination": three records, of which only arXiv 2304.11429 (Alegría et al., rotating-rays Voronoi diagrams) concerns this subject; it treats edge-aligned floodlights.
* Web searches: "vertex floodlights" with π/5, five floodlights, pentagon; Ismailescu 2008 with "open"; "k floodlights" with π/k for 2020–2026; O'Rourke's 1998 open-problem list.
* Sources found: those already listed in [NOTES.md](NOTES.md), plus the 1995 paper.

No resolution of k = 5, or of the pentagon case, was found. I did not check MathSciNet or Google Scholar citation lists (not reachable from here), and I did not read O'Rourke's 1998 list or Ismailescu's paper.

## 2. Route chosen, and why

The earlier run reduced the question to "Conjecture S": the sliding-pentagram family with junctions on the two edges at each vertex ("narrow family") always reaches 36°. That conjecture is tight on a two-parameter family, so no computation with a margin can prove it. I looked for a proof for some time and did not find one (§5).

The route that worked:

* **A wider family of aimings.** Each junction may slide over all four edges that are not opposite to its vertex. The covering criterion is elementary (PROOF-f1.md §3).
* **A computer-assisted proof.** The pentagons, normalised so that a longest edge is the segment from (0,0) to (1,0), form a bounded subset of ℝ⁶. That set is cut into boxes, and on each box one certificate is verified in exact integer arithmetic for all pentagons of the box at once.
* **Why it terminates.** The wide family needs about 32° on the hardest shapes found, so 36° leaves a margin everywhere, including at degenerate shapes.

The narrow family is not enough for this method. Its margin vanishes at a degenerate shape: a triangle with angles 72°, 36°, 72° in which one base vertex is doubled and the fifth vertex lies on a side. The subdivision did not terminate there (§4). In the wide family that shape has a margin of several degrees.

## 3. Exploration before the proof (floating point, evidence only)

Scratch code is in `.scratch/floodlights-f1/` (git-ignored).

| Question | Finding |
|---|---|
| Pinwheel through one interior point c (the wedge at V_i runs from the ray through c to the exit point of the ray from V_{i+1} through c) | Covers for every c. The best c needs up to 40.5° on 300 random pentagons, so it is not enough. |
| Rigid fan (five wedges of exactly 36° whose directions differ by 72°) | Fails for 238 of 298 random pentagons. |
| Junctions on the conic through the five vertices | The chain map is a product of five elliptic Möbius maps, each a rotation by 2π/5 of the hyperbolic plane bounded by the conic. Rotation angles are super-additive, so the chain always closes somewhere on the conic. But legitimate chains near the vertices exist for only 250 of 299 random pentagons. Not used. |
| Narrow family with conservative accounting (PROOF-f1.md §7.3) | A sufficient condition for Conjecture S. It holds for 87 %, 71 % and 92 % of three samples of about 2,600–3,000 random pentagons. |
| Greedy chain from a vertex (four wedges of exactly 36°, the fifth takes the rest) | Some start vertex worked for all 8,229 random pentagons tried, and for all 15,450 small perturbations of 515 equal-tip pentagons. No proof. |
| Narrow family, branch and bound over sliders | The hardest pentagon found needs 31.8°, the same as for general aimings. The regular pentagon needs 31.62° (general aimings: 31.53°). |

## 4. The computer-assisted proof: log

The program is [cert_f1.c](cert_f1.c). All acceptance tests are exact 128-bit integer inequalities; floating point only proposes certificates. Runs used 12 threads on the shared machine, each through `lean/capped.sh -m 6G`.

| Tangent bound (aperture) | Family | Result | Time |
|---|---|---|---|
| 1 (45°) | narrow | all boxes certified | 1 s |
| 0.8390 (40°) | narrow, first search heuristic | 165,367 boxes of total volume 3·10⁻¹² left open | 4.5 min |
| 0.8390 (40°) | narrow, better search | all boxes certified | 7 s |
| 0.7812 (38°) | narrow | all boxes certified | 23 s |
| 0.7535 (37°) | narrow | all boxes certified | 64 s |
| 0.7265 (36°) | narrow | does not terminate near the doubled 72°–36°–72° triangle | stopped |
| 0.8390 (40°) | wide | all boxes certified | 9 s |
| 0.7265 (36°) | wide, non-strict order | all boxes certified | 240 s |
| **0.7265 (36°)** | **wide, final program** | **all boxes certified; 565,050 splits, 565,051 leaves** | **239 s** |
| 0.7002 (35°) | wide | see README, section "Fable run F1" | |

Notes on the log:

* The open boxes of the first 40° run were a failure of the search heuristic, not of the family. A valid slider choice exists there, and the improved search (moves of two neighbouring sliders together, fixed and pseudo-random restarts) finds it.
* The final 36° tree: leaves by label are nonconvex 52,617; long edge 52,630; symmetry 33,320; small angle 5,613; thin 61; chain 420,810. Deepest leaf at depth 32. File of 8,822,135 bytes, SHA-256 `af3f02a732b6c81b68f84b6072a0316a847eb14ae24086ab394db71107db29e4`.
* The independent checker [verify_f1.py](verify_f1.py) accepted every leaf (18 s). Its spot test pushed 3,000 random pentagons through the tree and found every sample point covered; the largest wedge angle met was 35.53°.
* Tests of the checker itself (`.scratch/floodlights-f1/selftest.py`): the bound of Lemma 5.1 was compared with the value at 60 sample points for each of 4,000 random boxes and forms, with no violation. Twelve single-bit corruptions of the tree file were all rejected (eight failed a leaf test, four no longer parsed).

## 5. Approaches to a conceptual proof, and where each stopped

* **Conjecture S by flows.** The apertures of a narrow chain are α_i = t_i − x_{i+2} + y_{i+3}, where x_j and y_j are the angular positions of the junction p_j seen from V_{j+3} and V_{j+2}. Moving a junction passes angle between two neighbouring lights with a loss x_j − y_j, which equals the angle subtended at p_j by the edge opposite V_j, minus t_j. At each vertex at least one direction of sliding has non-negative loss. Conservative accounting gives PROOF-f1.md §7.3, which does not cover all pentagons.
* **Projective structure.** With all junctions ahead, the map "junction on edge j ↦ junction on edge j+1" is a Möbius map, so closed chains with equal apertures are fixed points of a Möbius map depending on the aperture. To first order at the pentagram the multiplier of the all-ahead chain is A/B < 1 (PROOF-f1.md §7.2). I did not find a global statement.
* **First-order analysis at equal-tip pentagons.** For an equal-tip pentagon a_k + b_{k+1} = 72°. The claim "some vertex chain closes" becomes: ten explicit linear forms in the perturbation have no common positive point. A linear program confirmed this for 1,400 equal-tip pentagons. The certificates have at least four terms and no visible pattern.
* **Conic model.** See §3. The lifted chain map has translation number at least one full turn. The junctions it produces are often far from the vertices.

Conjecture S remains open. It is not needed for the theorem.

## 6. What a later run could do

* Formalise the computational lemma in Lean. The tree has 420,810 chain leaves; each needs about 20 bilinear bounds on integers below 2⁹⁰. A reflective checker with `decide +kernel` would be needed; it was not attempted.
* Lower the aperture. The same program can be run with a smaller tangent bound. The numerical optimum for pentagons is near 31.8°, and 30° is impossible (earlier run).
* The case k = 5 on polygons with more than five vertices is untouched.
