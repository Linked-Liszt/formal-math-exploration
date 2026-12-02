# Search record

## Source and status

Read Vígh's Section 2 before the numerical search. Definition 2.1 permits a triangle, any pair of vertices as a chord (edges included), and parallel opposite sides. Contact is needed only to restrict the minimum to finitely many candidates. Section 1 supplies convexity and nonempty interior. The lead's squared inequality is equivalent. There was no substantive change of statement. For at most four vertices the polygon itself works. Corollary 3.2 proves the pentagon case including both directions of equality. Theorem 4.1 gives the general bound $\min(2m,|P|^2/m)$, where $m$ is the maximum inscribed quadrilateral area, hence the universal factor $\sqrt2$. The regular octagon shows a limitation of those two candidates. [Vígh, Sections 2–4](https://arxiv.org/html/2610.08168#S2)

Vígh reports 16,830 random polygons with 5–10 vertices. Table 1 gives random-sample maxima 1.3183, 1.3163 and 1.2678 for 6, 7 and 8 vertices. Of 50 bundle-optimization runs, 33 ended near pentagons, 11 at affine-regular hexagons, three at affine-regular heptagons, and three near hexagons. The best was about $2.3\cdot10^{-7}$ below the conjectured constant. The last section gives an example where limiting a search to three flush edges misses the optimum. [Vígh, Table 1 and Section 5](https://arxiv.org/html/2610.08168#S2)

The arXiv submission history showed only v1 dated October 6, 2026. An OpenAlex lookup by DOI returned zero citing works. Searched the identifier and author with “chord quadrilateral”, “hexagons proof counterexample”, and “Lean proof formalized”, and searched for local optimality of the regular pentagon in Kuperberg's problem and bounds for hexagons on three equally spaced lines. No later resolution or prior proof of the neighborhood claim surfaced. This is a limited citation and keyword search. The older results used for the symmetric case are explicitly attributed in the proof. The unrestricted problem predates the chord restriction. [Submission history](https://arxiv.org/abs/2610.08168) · [OpenAlex work](https://openalex.org/W7221004519) · [Kuperberg 1983](https://doi.org/10.5169/seals-37185) · [Fodor–Grundbacher](https://arxiv.org/abs/2506.05185) · Repository's earlier catalogue search

## Overall best rational polygons

These coordinates are integers in counterclockwise order. Each ratio is the minimum over **all** chord quadrilaterals for that input. The number of bounded tuples includes redundant supports touching at a corner. It counts line choices, so several tuples can give the same enclosure.

| Vertices | Ratio, rounded | Unoriented directions | Bounded tuples | Smallest ear / polygon area |
|---:|---:|---:|---:|---:|
| 6 | 1.341640760298373 | 14 | 11,011 | $2.47\cdot10^{-8}$ |
| 7 | 1.341640739931350 | 20 | 48,070 | $9.06\cdot10^{-9}$ |
| 8 | 1.341640733728390 | 26 | 140,725 | $9.06\cdot10^{-9}$ |

~~~text
6   (10000000,0) (3090170,9510565) (-8090170,5877853)
    (-8090171,-176156) (-8090170,-5877853) (3090170,-9510565)

7   (10000000,-1) (9999999,1) (3090170,9510565) (-8090169,5877853)
    (-8090170,5877852) (-8090170,-5877853) (3090170,-9510565)

8   (9999999,-1) (10000000,1) (3090170,9510565) (-8090169,5877853)
    (-8090170,5877850) (-8090170,-5877852) (-8090169,-5877853) (3090170,-9510565)
~~~

The hexagon comes from a shallow bump on an edge. The heptagon and octagon come from clipping corners. The resolution of the coordinate grid influences how small these gaps can be. Decimal closeness alone would say little about the supremum. The local theorem covers these types of limits, without giving an explicit radius that places a particular numerical input in its neighborhood. The exact checks establish the strict inequalities on the three specific inputs.

## Exploration

First investigated hexagons, then heptagons and octagons. The floating explorer sorted the two oriented supports per chord and precomputed, for each forward turn below $\pi$, the signed doubled area contribution of the path from one support contact via the line intersection to the next contact. On a closed path these add to shoelace area. For each pair of normals it minimized the path cost on each of the two cyclic arcs with at most one intervening normal per arc. Joining the paths considers every triangle and quadrilateral. A two-line cycle cannot close with both turns below $\pi$. Cross-checked against the exact enumerator on Vígh's asymmetric pentagon in Remark 4.3 (ratio $1854/1435$) and on the reported winners. Floating rankings are heuristic outside the exact grid census.

- For each vertex count used seed $261008168+n$ and scale $10^7$. Tested 1,000 sets of rounded random circle points and 1,000 square-sample hulls conditioned to have $n$ vertices (each hull from $2n$ uniform integer points). Random maxima were 1.2559623232, 1.2839972157 and 1.2814908526. These three winners had respectively 15, 21 and 28 distinct directions, the full generic counts.
- Per count, made 200 corner-cut and 200 edge-bump proposals on regular or coordinate-perturbed pentagons. Chose $n-5$ distinct features, a logarithmically uniform scale between $10^{-7}$ and $10^{-1}$, independent cut fractions, or an edge position between 0.1 and 0.9 and an outward offset. Rounded coordinates to integers. Broad local ascent started from the top six and six sampled random polygons, the rounded regular $n$-gon and up to 12 cut/bump starts. Used 12 step sizes $0.07\cdot10^7(0.58)^j$, 54 Gaussian proposals per step size, moving one, two or all vertices. Accepted only strict improvements on convex polygons. The ascent made 16,200, 16,200 and 15,552 proposals, respectively. These counts include rejected proposals.
- A second experiment imposed $\operatorname{area}(\text{every ear})/|P|\ge 1/D$. For each of nine $(n,D)$ choices used 48 starts and 101,376 Gaussian coordinate proposals (22 scales, 96 proposals per scale per start). Seeds were $504721+n$ for each size's three runs in sequence. Started from circle, regular-perturbation, bump and cut families. The six-vertex batch included an exact affine-regular hexagon. Feasibility was checked before accepting an improvement. The table gives the highest score found at each floor, verified by exact enumeration on that polygon. No assertion of optimality at fixed floor follows.

| Vertices | Ear floor $10^{-2}$ | Ear floor $10^{-3}$ | Ear floor $10^{-4}$ |
|---:|---:|---:|---:|
| 6 | 1.337689289 | 1.341312240 | 1.341600813 |
| 7 | 1.332803856 | 1.340780624 | 1.341469513 |
| 8 | 1.327932024 | 1.340045368 | 1.340961490 |

The hexagon values rose toward the pentagon value as the imposed floor fell. A genuine hexagon can exceed $4/3$ even at a 1% ear floor. The observations are consistent with a global supremum approached only in a pentagonal degeneration. They do not exclude a different interior maximizer. The broad sampler took about 3.5 seconds and the nine floor optimizations about 66 seconds here, using a compiled floating-point evaluator driven by Python. Scratch exploration code is outside the deliverable. The exact checks below use only Python's standard library.

## Exact finite census

Enumerated every six-, seven-, and eight-point subset of $\{0,1,2,3,4\}^2$. Kept it only if every point was a strict hull vertex. Coordinates are fixed, with no quotient by translations or other symmetries. This gave 8,760 hexagons, 2,772 heptagons and 331 octagons. The maxima were $4/3$, $32/25$ and $16/13$. Here are maximizers in the same order.

~~~text
(0,0) (1,0) (2,1) (2,2) (1,2) (0,1)
(0,1) (1,0) (2,0) (4,1) (4,3) (2,4) (0,3)
(0,1) (1,0) (2,0) (4,1) (4,3) (3,4) (1,4) (0,2)
~~~

The checker first computes the full minima on those examples. To certify the upper bounds for the census it needs just one qualifying enclosure per polygon. It tries edge-parallel parallelograms using exact strip widths, then actual edge half-planes, then the full set of chord supports as needed. All decisions use integers or fractions. The default exact check took 2.2 seconds. The combined census and all nine ear-floor checks took 14.4 seconds (under 16 MiB peak RSS in that run). Run with ordinary Python assertions enabled. [Checker](verify.py)

## Proof attempts and limits

The paper's failed deletion induction does not yield the hexagon inequality. A smaller candidate family from a largest inscribed pentagon was also tried. Delete a smallest hexagon ear, take each of the five pentagon apex templates, and for any side spanning the omission try translating its line or replacing it with either incident hexagon edge. In a separate floating test, this menu stayed below the proposed bound on 50,000 rounded circular hexagon proposals (invalid inputs skipped), all strict hexagons in the census, and 512 multiscale hill climbs. This family gives upper bounds. Its success in these tests is not a proof that the candidates suffice globally.

The proof in this package treats a different construction near the affine-regular limit. Choosing a largest inscribed pentagon gives exact contact on all five apex lines. The three relevant side midpoints on each pentagon edge stay separated and inside that edge. Concavity then pays for their aggregate first variation with a strict margin. Far from the regular shape, the midpoint location, the margin, and the small-error estimates used here need not persist. For the three-equally-spaced-lines theorem an exact area split avoids this obstacle. Unequal spacings give different triangle costs, and the proof does not cover them. Neither argument establishes the general hexagon case. [Proofs](PROOF.md)
