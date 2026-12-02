no witness in searched range

**Outcome.** No counterexample was found. A paper proof gives the sharp local bound near every affine-regular pentagon, uniformly in the number of vertices. The general hexagon case remains unresolved by this attempt.

## Statement

“Every polygon $P$ satisfies $q_{\mathrm{ch}}(P)\leq\frac{3}{\sqrt{5}}\,|P|$, and equality holds only for affine-regular pentagons.” Here polygons are convex with nonempty interior. A chord joins any two vertices, and $q_{\rm ch}$ minimizes the area of a containing polygon of at most four sides, each parallel to a chord. [Vígh, Conjecture 2.2 and Definition 2.1, arXiv:2610.08168v1](https://arxiv.org/html/2610.08168#S2)

## What is proved

Fix an affine-regular pentagon $K$. In some Hausdorff neighborhood of $K$, every polygon satisfies the conjecture, including strictness for every genuine hexagon. The ratio on hexagons in this neighborhood has supremum $3/\sqrt5$, approached by adding a vertex just outside one edge of $K$. The argument also yields the corresponding local statement for Kuperberg's unrestricted enclosures of convex bodies.

The proof starts from a largest inscribed pentagon. Its five apex lines support the whole polygon. Moving the other sides of its five candidate enclosures to polygon edge lines costs, in total to first order, at most $4\phi$ times the area outside the pentagon, where $\phi=(1+\sqrt5)/2$. The available allowance across five enclosures is $5(3/\sqrt5)>4\phi$. A linear stability estimate for pentagons handles changes in the pentagon's own shape. Separate short arguments cover central symmetry, arbitrary truncations of a smallest pentagon ear, and adjoining one point to an affine-regular pentagon, without a proximity assumption. [Paper proof and scope](PROOF.md)

A second sharp result covers **all hexagons with two vertices on each of three equally spaced parallel lines**, including every lattice hexagon of lattice width two. The enclosing quadrilateral can use only edge directions and has area at most $4/3$ of the hexagon's area. Equality in this family occurs exactly for affine-regular hexagons. The six-vertex grid maximizer is one. Lean checks the real inequality used in the proof and the finite certificate for that example. [Three-line theorem](PROOF.md#a-sharp-global-bound-for-hexagons-on-three-equally-spaced-lines) · [Lean check](Check.lean)

## What is computed

| Vertices | Best ratio in the search, exact value rounded | Exact maximum on the $5\times5$ point grid |
|---:|---:|---:|
| 6 | 1.341640760298373 | $4/3$ |
| 7 | 1.341640739931350 | $32/25$ |
| 8 | 1.341640733728390 | $16/13$ |

All three best polygons have rational vertices and lie strictly below $3/\sqrt5=1.341640786499874\ldots$. Their coordinates, the search coverage, and the distinction between the heuristic runs and the exhaustive grid are in [NOTES.md](NOTES.md).

## How to check

Read [PROOF.md](PROOF.md) for the theorem. From the repository root, the first command enumerates every bounded support-line triple and quadruple for the reported best polygons. The second also certifies the entire grid census and the nine reported winners from optimizations with lower bounds on ear area.

```sh
lean/capped.sh -m 8G python3 results/chord-quadrilateral/verify.py
lean/capped.sh -m 8G python3 results/chord-quadrilateral/verify.py --grid --floors
```

For completeness, slide each side of any admissible enclosure inward until it supports the polygon. This preserves containment and boundedness, and can only decrease area. All resulting normals occur among the two orientations perpendicular to every vertex difference. For a cyclically sorted triple or quadruple of distinct normals, boundedness is equivalent to every consecutive angular gap being strictly less than $\pi$ (otherwise a nonzero recession direction exists). Each support meets the common intersection at a contact point of the original polygon. Thus consecutive boundary lines meet at a vertex of the intersection, allowing repetitions for a line touching only a corner. The checker intersects these lines, verifies all half-plane inequalities, and uses the rational shoelace area. Opposite parallel sides are included. The reported overall and ear-floor winners are tested directly against $5q_{\rm ch}^2<9|P|^2$. [Exact checker](verify.py)

Check the three-line algebra and sharp example from the Lean workspace.

~~~sh
cd lean
./capped.sh -m 6G lake env lean ../results/chord-quadrilateral/Check.lean
~~~

The square of area 4 encloses the centered integer hexagon of area 3. Lean checks the doubled areas, containment in the square, the correspondence of the 12 sorted oriented normals with vertex differences, and the area lower bound for every bounded triple or quadruple selected from that list. Every positive adjacent-normal determinant divides 6, so the computed intersection coordinates are multiplied by 6 and the shoelace sum by 36. The geometric completeness argument is the one above. All printed axiom lists are subsets of `propext`, `Classical.choice`, and `Quot.sound`. [Lean check](Check.lean)

## Limits

The local theorem has no explicit neighborhood radius here. Neither a global upper bound at the conjectured constant nor global nonattainment for genuine hexagons follows from the search. The local theorem and the geometric reduction for the three-line theorem are paper-only and await independent review. Literature priority has not been established.
