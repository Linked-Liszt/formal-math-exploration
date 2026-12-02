# A local bound at the affine-regular pentagon

Write $c=3/\sqrt5$ and $\phi=(1+\sqrt5)/2$. These are paper proofs, pending independent review.

**Local theorem.** Each affine-regular pentagon $K$ has a Hausdorff neighborhood in which every convex polygon $H$ satisfies $q_{\rm ch}(H)\le c|H|$, with equality exactly at the affine-regular pentagons. The neighborhood works simultaneously for every vertex count. For unrestricted enclosing quadrilaterals the same local statement holds for all planar convex bodies.

The proof gives no numerical radius. For genuine hexagons the supremum *in this neighborhood* is exactly $c$. Add a point just outside the middle of an edge of $K$. Every enclosure contains $K$, whose unrestricted minimum quadrilateral area is $c|K|$, while the hexagon areas tend to $|K|$. The local theorem gives strict inequality for each such hexagon sufficiently close to $K$. [Vígh, Sections 1–3](https://arxiv.org/html/2610.08168#S2)

## 1. The five pentagon candidates have a linear stability estimate

For a pentagon $P$ near $K$ of area $S$, let $T_i$ be the enclosure from the posing paper at vertex $i$. Use the three edge lines nonincident to $i$ and the parallel to the chord from $i-1$ to $i+1$ through $i$. Near $K$ these five intersections are quadrilaterals with the same incidences as at $K$. Put $r_i=|T_i|/S$. At $K$ all five equal $c$. In a smooth affine normalization fixing three labeled vertices, write $d$ for the Euclidean distance of the other four coordinates from their values at $K$. We claim that, for a constant $k>0$ and sufficiently small $d$,
$$
 \min_i r_i\le c-kd,\qquad \frac15\sum_i r_i=c+O(d^2).
$$

Here is the derivative calculation. Write $b_i$ for the area of ear $i$ divided by $S$, with indices modulo five. By the two area dissections and Lemma 3.3(a) in Section 3, $r_i-1$ is the sum of terms $b_i b_{i+1}/t$ and $b_i b_{i-1}/t'$, where the two normalized denominators are $1-b_i-b_{i+2}$ and $1-b_i-b_{i-2}$ in some order. At $K$ all $b_i=b=1/(2+\phi)$, and both denominators equal $\phi b$. For an infinitesimal change $e_j=db_j$, differentiation gives
$$
 dr_i=2e_i+\phi^{-1}(e_{i-1}+e_{i+1})
                  +\phi^{-2}(e_{i-2}+e_{i+2}).
$$
The diagonal coefficient uses $2/\phi+2/\phi^2=2$. Gauss's pentagon identity $1-\sum b_i+\sum b_i b_{i+1}=0$ gives $\sum e_i=0$ on differentiation, since $2b\ne1$. Consequently $\sum dr_i=0$. [Vígh, Section 3, including the remark on Gauss's identity](https://arxiv.org/html/2610.08168#S3)

The linear map from shape velocities to $e$ is injective. Fix the three vertices $A_1=(0,1), A_2=(-1,0), A_5=(1,0)$ as in that section. If all $e_i=0$, the constant unnormalized area of ear 1 forces $dS=0$, so every unnormalized ear has zero derivative. The dissections $t_3=S-a_1-a_4, t_4=S-a_1-a_3$ for the unnormalized areas fix the two remaining height derivatives at zero. The ears at 2 and 5 then fix the two horizontal derivatives at zero, by the two triangle determinants. Any other normalization fixing three noncollinear vertices differs by a smooth change of coordinates with smooth inverse.

The displayed matrix from $e$ to $dr$ is positive definite. Its quadratic form is the sum over unordered pairs of $w_{ij}(e_i+e_j)^2$, with $w_{ij}=\phi^{-1}$ for neighbors and $\phi^{-2}$ otherwise. The weights incident to each index sum to 2, and vanishing of every pair sum forces $e=0$. Thus every unit shape velocity produces a nonzero vector $dr$ with zero sum. Its minimum entry is negative, uniformly so by compactness of the unit sphere. Taylor's formula for the five smooth rational functions now gives both estimates.

## 2. Start from a largest inscribed pentagon

By affine invariance we may fix $K$ regular. Take $H$ tending to $K$. For polygonal $H$, maximize the area over hulls of at most five *vertices* of $H$, and call a maximizer $P$. There are vertices of $H$ tending to each corner of $K$, for instance maximizers of a fixed linear functional exposing just that corner. Hence $|P|\to |K|$. By compactness any subsequential limiting hull of its five points lies in $K$ and has full area, hence equals $K$. Thus $P$ is eventually a pentagon converging vertex by vertex to $K$ after cyclic labeling. This applies uniformly to the choice of maximizer and to unbounded vertex counts. Set $S=|P|$, $\tau=|H|-S$. In particular $d,\tau\to0$, and $S$ stays bounded away from zero.

Each apex line of Section 1 already supports $H$. Indeed, removing the apex leaves a quadrilateral with the chord between its two neighbors as one side. If any vertex of $H$ lay farther out than the apex in the normal direction to this chord, its triangle on the chord would have larger area. The hull with the remaining four vertices would contain that triangle and the quadrilateral, with disjoint interiors, contradicting maximality of $P$. This uses the maximal-area principle also used for four vertices in the posing paper. [Vígh, proof of Theorem 4.1](https://arxiv.org/html/2610.08168#S4)

## 3. Use three samples along each side of the inscribed pentagon

Fix an edge $e$ of $P$, of length $L$. Give its line coordinate $u\in[-1,1]$ on the edge, increasing at speed $2/L$ per unit length. Let $f(u)$ be the maximum outward perpendicular height in $H$ over this coordinate. It is concave, nonnegative and piecewise linear. At every $u$,
$$
  0\le f(u)\le 2\tau/L ,
$$
since the triangle on $e$ with the outermost point as apex lies outside $P$ except for its base. Also
$$
  \sum_{e}\frac L2\int_{-1}^1 f(u)\,du\le\tau.
$$
Indeed the regions being integrated lie in $H\setminus\operatorname{int}P$, and a point above an edge along its outward normal has the foot on that edge as its unique nearest point in $P$. The interiors for distinct edges are disjoint.

Three of the five $T_i$ use the line of $e$. Mark the midpoints of their sides on this line. In the limit these three marks have coordinates $-a,0,a$, where $a=\phi-1$, and the corresponding side lengths are $\phi L,L,\phi L$. To check, use affine coordinates for the limiting pentagon $A=(-1,0), B=(1,0), C=(\phi,1), D=(0,\phi), E=(-\phi,1)$. For edge $AB$ the intervals are
$$
 T_E:[1-2\phi,1],\qquad T_D:[-1,1],\qquad T_C:[-1,2\phi-1].
$$
For example, the apex line through $C$ is parallel to $BD$ and meets $y=0$ at $\phi+1/\phi=2\phi-1$. Midpoints and length *ratios along the same line* are affine invariant. Cyclic symmetry gives the other four edges.

Write $u_1<u_2<u_3$ for the actual midpoint coordinates and $\ell_j$ for the corresponding side lengths of the templates. These quantities vary continuously, so the marks stay strictly inside the edge, uniformly separated from each other and the endpoints. At each mark choose a supporting edge line of $H$ through the point at height $f(u_j)$. At a break of the upper graph either incident graph segment works. In particular every chosen direction is a chord direction of $H$. Its graph slope is $O(\tau)$, since a supergradient of a nonnegative concave function bounded by $2\tau/L$ at a mark a fixed distance from both endpoints has this bound by the secant inequalities. Edge lengths of $P$ stay bounded above and below.

Replace each of the three edge lines of $T_i$ with the line just selected at the midpoint of its own side, keeping the apex line. This gives an enclosure $U_i$ of $H$. Its normals converge to the template normals, so it is bounded, with the same cyclic incidence of adjacent sides for sufficiently small perturbations. Its fourth line is parallel to a chord between vertices of $H$, by the choice of $P$. For each $T_i$ one has
$$
 |U_i|-|T_i|=\sum_{\text{three sides}}\ell_j f(u_j)+O(\tau^2).
$$
For detail, the first variation of area on a side is the integral of its signed outward displacement over the old side. The displacement here is an affine function of position, whose mean on that interval equals its value at the midpoint, $f(u_j)$. This is true even when part of the displacement is inward. Each of the finitely many vertices moves $O(\tau)$, since adjacent lines meet uniformly transversely and the coefficients of the new lines differ by $O(\tau)$ in a fixed bounded coordinate region. Cutting the strips off at the old endpoints therefore incurs only $O(\tau^2)$ area at the corners, also when both incident sides move. Equivalently, differentiate the shoelace formula for the adjacent line intersections, smooth functions of these line coefficients. The constants are uniform near $K$ and independent of the number of edges of $H$.

Concavity bounds each integral below by the integral of the piecewise linear interpolant on $-1,u_1,u_2,u_3,1$. Dropping the nonnegative endpoint terms, the resulting weights on $f(u_j)$, including the factor $L/2$, are $w_j=L(u_{j+1}-u_{j-1})/4$, using $u_0=-1,u_4=1$. Their limits as fractions of $L$ are $1/4,a/2,1/4$. The ratios $\ell_j/w_j$ consequently tend to $4\phi,2/a,4\phi$, where $2/a=2\phi$. Summing over the five edges and applying the disjoint-area bound gives
$$
 \sum_i (|U_i|-|T_i|)\le (4\phi+o(1))\tau .
$$
Individually $|U_i|-|T_i|=O(\tau)$. The strict margin needed below is $4\phi<5c$, equivalent to $2<\sqrt5$.

## 4. Combine the minimum and the average

Write $\Delta=q_{\rm ch}(H)-c(S+\tau)$. The individual enclosure for a minimizing $i$ in Section 1 and the average of all five enclosures give, respectively,
$$
 \Delta\le -kSd+C\tau,\qquad
 \Delta\le C'd^2-(c-4\phi/5+o(1))\tau .
$$
Here $C,C'$ can be taken positive and fixed near $K$. Put $\delta=(c-4\phi/5)/2>0$. For a sufficiently small neighborhood the coefficient subtracted from $\tau$ in the second inequality is at least $\delta$. Take a convex combination with fixed weight $\lambda>0$ on the first inequality so small that $\lambda C<(1-\lambda)\delta/2$. Because $S$ stays bounded below, the term $(1-\lambda)C'd^2$ is absorbed by half the negative linear term $-\lambda kSd$ when $d$ is small. Consequently $\Delta\le-\eta(d+\tau)$ for some $\eta>0$. If $\tau=0$ the two nested bodies coincide, and $d=0$ means the pentagon is affine-regular. Equality for such pentagons is the known regular example. This proves the local theorem.

In fact this is linear stability in distance to the family of affine-regular pentagons, in the fixed coordinate scale near $K$. Indeed, $P$ is within $O(d)$ of an affine-regular pentagon by the three-vertex normalization, whose inverse stays uniformly bounded here. Every point of $H$ is at outward height at most $2\tau/L$ beyond each edge line of $P$, by the same triangle-area bound even when its perpendicular foot is outside the segment. Translating each edge line that distance outward gives a polygon containing $H$ with vertices $O(\tau)$ from the corresponding vertices of $P$. Thus the distance from $H$ to the affine-regular family is at most $O(d+\tau)$. The stability constants and the size of the neighborhood are existential.

For an arbitrary compact convex body with interior, maximize the area of the hull of at most five of its points, a continuous maximization on a compact set. The same convergence and apex-support arguments apply. At each interior mark an upper concave graph has a supporting line with the same slope bound. Those lines are admissible for the unrestricted problem. The remainder of the proof is unchanged, including strictness when $\tau>0$. When $\tau=0$ the body equals the pentagon and the pentagon theorem and regular example apply.

## Global families

**Removing a smallest ear in part.** Let $ABCDE$ be any convex pentagon with a smallest ear at $A$. The bound holds for every convex polygon inside it retaining $B,C,D,E$ as vertices. In particular any truncation of that corner to form a hexagon satisfies strict inequality, of arbitrary cut depth.

Choose a retained point $X$ of maximum outward height above $BE$ and take it to be a vertex. Height zero gives the core quadrilateral itself. Otherwise $X=rA+sB+tE$ with nonnegative coefficients summing to 1. In the pentagon $XBCDE$, the ear at $X$ has $r$ times the original ear area at $A$. The ears at $C,D$ are unchanged. The ear at $B$ is at least $r|ABC|$, by linearity of the signed triangle determinant and because $E,A$ lie on the same side of $BC$. Likewise the ear at $E$ is at least $r|DEA|$. Thus the ear at $X$ is smallest. Its enclosing template uses the three old edge lines and the line through $X$ parallel to $BE$. All four enclose the retained polygon. The pentagon theorem bounds its area by $c|XBCDE|$, strictly below $c$ times the area of a polygon with further extreme vertices. [Vígh, Theorem 3.1](https://arxiv.org/html/2610.08168#S3)

**Adding a single point to an affine-regular pentagon.** Every genuine hexagon $H=\operatorname{conv}(K\cup\{X\})$ for affine-regular $K$ satisfies strict inequality, at arbitrary distance. In the coordinates of Section 3 suppose the new point lies beyond $AB$. This is the only edge beyond which it lies, because all five old vertices remain extreme. The outer quadrilateral $FCDE$, with $F=(0,-\phi)=EA\cap BC$ on the extended lines, contains $H$. All four of its directions are chords. Write $S=2+\phi=|K|$, $s=2-\phi$, and $X=(x,-h)$. Then $|H|=S+h, |FCDE|=S+\phi=cS+s$. If $h\ge s$, this enclosure suffices. If $0<h<s$ and $x\ge0$, the apex line of $T_A$ has equation $y=-s(x+1)$, so its half-plane contains $X$. The other three edge lines still support $H$. Thus $T_A$ encloses $H$ with area $cS$. For $x<0$ use $T_B$ by reflection.

**Central symmetry.** More generally, let $D=(H-H)/2$ for any convex polygon $H$. Then
$$
 q_{\rm ch}(H)\le \tfrac43 |D|.
$$
In particular every centrally symmetric polygon satisfies the strict conjectured inequality. This is a corollary of known parallelogram results. A tight parallelogram with independent strip normals $u,v$ has area $w(u)w(v)/|\det(u,v)|$, where $w$ is the width function. Widths agree for $H,D$, hence their minimum enclosing parallelogram areas agree. An optimal parallelogram of $H$ can be chosen with both directions parallel to edges of $H$ (Schwarz et al., Lemma 1). It is a chord quadrilateral. Petty's theorem bounds the parallelogram minimum for the centrally symmetric body $D$ by $4|D|/3$. For centrally symmetric $H$, $D$ is a translate of $H$ and $4/3<c$. [Schwarz et al., optimal parallelograms](https://ptolemy.berkeley.edu/publications/papers/95/decimator_design/comp_geom.pdf) · [Fodor–Grundbacher, introduction and attribution to Petty](https://arxiv.org/abs/2506.05185)

## A sharp global bound for hexagons on three equally spaced lines

**Theorem.** If a genuine convex hexagon has two vertices on each of three equally spaced parallel lines, it has an enclosing quadrilateral of area at most $4/3$ of its area using only **edge** directions. The constant is sharp. In particular this holds for every lattice hexagon of lattice width two, regardless of the lengths of the segments or the offsets of their centers.

Take the three lines as $x=-1,0,1$. Write $a,m,b$ for their vertical segment lengths, reflecting left and right to put $a\le b$. On the upper boundary, let $u$ be the height of the middle vertex above the line interpolating the two end vertices. On the lower boundary, let $v$ be the analogous depth below its interpolating line. Both are positive by strict convexity at the middle vertices. Their sum is $m-(a+b)/2$. Scale vertically to set $u+v=1$. Write $d=(a+b)/2$, $y=(b-a)/2$. Then $m=1+d$, $0\le y\le d$, and the hexagon area is $S=1+2d$, by summing the two unit-width trapezoids.

Keep both vertical ends and extend one of the two upper edges and one of the two lower edges, using their supporting half-planes. On the extended half of the upper graph the gap is a triangle of width 1 and end height $2u$, hence area $u$. The lower gap has area $v$. The waste is 1, which is at most $S/3$ if $d\ge1$.

Now $d<1$, so $m>a,b$. Outside the left end, the extended left upper and lower edges meet after a horizontal distance $a/(m-a)$, giving an outside triangle of area $A$. The corresponding right triangle has area $B$, where
$$
 A=\frac{(d-y)^2}{2(1+y)},\qquad B=\frac{(d+y)^2}{2(1-y)}.
$$
Using the four sloping sides costs exactly $A+B$ in waste. Another enclosure keeps the two left sloping sides and the right vertical end. Either right sloping side completes it. The added areas are the same left triangle and the upper or lower gap over $[0,1]$, so a choice costs at most $A+\min(u,v)\le A+1/2$.

It suffices that the smaller of these two costs is at most $S/3$. If $2(1+2d)y\ge1-d$, then
$$
 3(d-y)^2\ \le\ 3(d-y)\ \le\ (4d-1)(1+y),
$$
where the last inequality is the case assumption rearranged. This gives $3(A+1/2)\le S$. In the complementary case,
$$
 4(1+2d)y^2\le\frac{(1-d)^2}{1+2d}\le(1-d)(1+3d).
$$
Since $A+B=(d^2+(1+2d)y^2)/(1-y^2)$, this gives $3(A+B)\le S$. This proves the bound, independently of the relative vertical positions of the three segments.

**Equality.** For $d<1$ the first case is strict because $0<d-y=a<1$. The complementary case starts from a strict inequality before squaring and is strict as well. For $d>1$ the waste 1 is strictly smaller than $S/3$. At $d=1$, if $y>0$, the left triangle still exists and $A<1/2$, so its enclosure costing at most $A+1/2$ is strict. If $d=1,y=0$ but $u\ne v$, that same enclosure costs $1/2+\min(u,v)<1$. The sole possibility for equality has end widths $a=b=1$, middle width $m=2$ and $u=v=1/2$. The three midpoints are collinear. Subtracting their affine height function gives vertices $(-1,\pm1/2),(0,\pm1),(1,\pm1/2)$, an affine-regular hexagon.

An integer linear functional realizing lattice width two takes just three possible integer values on the vertices. A line contains at most two extreme points, so all three levels carry exactly two. For sharpness, the integer hexagon $(0,0),(1,0),(2,1),(2,2),(1,2),(0,1)$ is affine-regular and has $q_{\rm ch}/S=4/3$ by the exact enumeration in the checker and the finite Lean certificate. The enclosing bound uses only edge directions, so the same example makes that stronger assertion sharp as well. [Exact check](verify.py) · [Lean certificate](Check.lean)
