# Vertex floodlights on polygons

All polygons below are filled, strictly convex, and labeled counterclockwise. All angles are in radians unless degrees are indicated. A light is a closed, freely rotatable wedge. The assignment of unequal lights to the vertices is a choice. Positive results for all strict quadrilaterals extend to convex quadrilaterals with a redundant collinear vertex by taking strict convex approximations. Pass to a fixed assignment and convergent directions and approximate each convex combination by the same combination of the approximating vertices.

## 1. Exactly what survives of the triangle argument

Write $A_i$ for the interior angles, $b_i$ for the assigned widths. Aim from the outgoing edge towards the interior. A sufficient test for coverage is a full corner $b_i\ge A_i$, or, when every $0<b_i<A_i$,
$$
\prod_i \sin b_i\ \ge\ \prod_i \sin(A_i-b_i).
$$
Indeed put $e_i=V_{i+1}-V_i$, $h_i(x)=\det(e_i,x-V_i)$. In the polygon all heights are nonnegative. The ray making angle $b_i$ from $e_i$ is a positive multiple of
$$
e_i+t_i(V_{i-1}-V_i),\qquad
t_i=\frac{|e_i|\sin b_i}{|e_{i-1}|\sin(A_i-b_i)}.
$$
The determinant of $x-V_i$ with this ray vector is $t_i h_{i-1}(x)-h_i(x)$. A missed point would have $h_i>t_i h_{i-1}$ for all $i$, hence all heights positive. Multiplication contradicts $\prod t_i\ge1$. This proof includes the boundary. The product argument is kernel-checked for every finite nonempty index type in `edge_product_cover`. The acute case leading to the actual polar-coordinate lights is `edge_product_lights`. Conversion from an assigned angle to this sine formula and the Jensen step below are on paper.

Put $m=(n-2)\pi/n$. If some prescribed light reaches some corner, assign it there. Otherwise all $b_j<A_i$ and in particular $b_j<m$. Concavity of $\log\sin$ on $(0,\pi)$ gives $\sum_i\log\sin(A_i-b_j)\le n\log\sin(m-b_j)$. Average the residual log product over cyclic assignments. Each corner receives each light exactly once. Thus
$$
\prod_j\sin b_j\ge\prod_j\sin(m-b_j)
$$
suffices on **every** convex $n$-gon. In particular equal lights of half the average interior angle always suffice. The center of the regular polygon is precisely this far from each incident edge as seen from its vertex, proving sharpness for edge-aligned lights, even allowing independent choices of incident edge. At $n=3$ the bound is 30°, at $n=4$ it is 45°, and at $n=5$ it is 54°. Thus this direct extension cannot give the unrestricted pentagon theorem. Fraiji used the triangle version, and the equal-width polygon bound also occurs in the rotating-rays literature.

The edge-aligned construction can always discard all but three lights. Within the polygon each light's dark set is its intersection with a single strict half-plane, hence convex. An empty intersection of these dark sets has an empty subintersection of size at most three by the finite planar Helly theorem. This recovers the published three-light half-mean-corner bound directly; even the assignments with unequal widths passing the sine-product test enjoy this property.

### Three 36° lights suffice for every equiangular pentagon

Let $l_i=|V_iV_{i+1}|$. After cyclic relabeling there are two inequalities $l_1\le l_0$ and $l_2\le l_3$. Indeed, traverse the cyclic differences $l_{j+1}-l_j$ in steps of two, which visits every index. Unless all vanish, a negative difference is followed somewhere by a nonnegative one in this traversal. Lean checks the finite assertion as `five_edge_valley`.

Triangulate by the diagonals $V_2V_0,V_2V_4$. In the ear $012$ the base angles sum to 72° because the corner at 1 is 108°. The angle $x$ at 0 is opposite the shorter side $l_1$, hence $x\le36°$. Likewise in ear $234$ the angle $y$ at 4 is opposite $l_2\le l_3$, hence $y\le36°$. In the middle triangle $024$ the angles at 0 and 4 are $108°-x$ and $108°-y$. The angle at 2 is consequently $x+y-36°\le36°$. Illuminate the three triangles from 0, 4 and 2 respectively. This gives a short computer-free proof for the entire equiangular class, with two lights to spare.

### Even allowing diagonals as aiming references fails

Consider the pentagon $(112,-46),(27,104),(-101,44),(-109,-27),(-8,-127)$. There is no 36° cover in which **every** light has a boundary ray through another vertex. This allows both senses of rotation and every other vertex, independently for each light. For a reference vector $u$ and target vector $z$, membership in one of the two sectors at tangent $t=72655/100000$ is exactly $0\le\pm\det(u,z)\le t(u\cdot z)$. The rational tangent strictly exceeds $\tan(\pi/5)$ since $(5-t^2)^2<20$ and $5-t^2>0$. If a smaller wedge had worked, enlarge it while keeping its anchored side fixed.

The 23 interior points in the verifier exclude all $8^5$ choices of these sectors. The verifier checks all point and convexity predicates, and the Lean kernel independently computes the masks from the integer coordinates and excludes every choice. Thus **every** 36° cover of this pentagon needs at least one light whose two boundary rays both avoid the other vertices. This restricts how a computer-free proof could extend the triangle aiming rule. It leaves the prior unrestricted pentagon theorem intact.

## 2. Explicit failure for every integer n ≥ 70,000 (paper proof)

This quantifies the two-cluster idea in Theorem 4.1 of the 1995 paper. Both parities are included. Start with the five points in order
$$
L_-=(-4,-2),\quad A=(0,-1),\quad R=(2,0),\quad B=(0,1),\quad L_+=(-4,2).
$$
Keep the three points $L_-,R,L_+$. Replace $A,B$ by clusters of sizes $\lfloor(n-3)/2\rfloor,\lceil(n-3)/2\rceil$ respectively. At a cluster of size $k$ use $t=j/n^3$, $0\le j<k$, and vertices
$$
(-4t,\ \pm(1+t+t(1-t)/4)).
$$
Use minus signs in decreasing $t$ at $A$ and plus signs in increasing $t$ at $B$. The original five points belong to the polygon. To check strict convexity, extend each parabola to $t=1$, giving the corresponding $L_\pm$. The lower chain is a strictly convex graph in $x$ with slope at $A$ equal to $5/16<1/2$, the slope of $AR$. The upper chain is its reflected concave graph, with possibly a different sampling. The lower and upper graphs continue linearly to $R$ and meet the vertical segment at the left. These graphs bound a convex polygon and all turns are strict. Every clustered vertex is within $5/n^2$ of its anchor, since $t<1/n^2$ and the vertical displacement is at most $5t/4$.

**Angular coordinates.** In each triangle $ABC$ with $C$ one of $R,L_-,L_+$ let $a,b$ be the angles at $A,B$. A point on its side of the base line has base angles $u=\angle BAx$, $v=\angle ABx$. The open triangle corresponds bijectively to $(0,a)\times(0,b)$: the two rays intersect since $u+v<a+b<\pi$, and their intersection is inside both supporting sides through $C$. Conversely its two angles uniquely locate an interior point. By the sine rule the distances from the anchors are $2\sin v/\sin(u+v)$ and $2\sin u/\sin(u+v)$.

Restrict to $u,v>s=3/40$. All upper endpoints are at most $\pi/2+\arctan(1/4)$, so $\sin u,\sin v\ge\sin s$ on these rectangles. Both distances exceed $2\sin s>0.14$. If a cluster light contains such a point, the direction to it measured at the anchor differs from the direction at the actual apex by less than $75/n^2$: a disk of radius $5/n^2$ around the anchor subtends half-angle at most $\arcsin((5/n^2)/0.14)<75/n^2$ at the point. Here $\arcsin z\le2z$ for $0\le z\le1/2$. Enlarge each light by this allowance on both sides and translate its apex to the anchor. The resulting union of directions at each anchor has angular measure at most
$$
(n/2)(\pi/n+150/n^2)=\pi/2+75/n<\pi/2+0.002 .
$$
Only an upper bound by this union is used. The same enlarged intervals apply on both sides of the base.

**Cost of the isolated lights.** The absolute Jacobian of the map from Cartesian area to the $(u,v)$ rectangle is
$$
J=\frac{\sin(u+v)}{|x-A|\,|x-B|}
 =\frac{\sin^3(u+v)}{4\sin u\sin v}
 \le\frac{\sin u+\sin v}{4\sin u\sin v}\le\frac{1}{2\sin s}<27/4.
$$
The gradients of the two direction angles are the perpendicular radius vectors divided by the squared radii, up to signs, giving the first equality. For the first inequality use $0<\sin(u+v)\le1$ and $\sin(u+v)\le\sin u+\sin v$. All three triangles lie in the original five-point hull, whose diameter is less than 7 by checking its vertex pairs. Each isolated light meets any one triangle in area at most $49\pi/(2n)$ by the circular-sector bound. In any trimmed angular rectangle the three isolated lights therefore cover area at most
$$
3(27/4)49\pi/(2n)<(3/20)^2.
$$

Let $U$ and $V$ be the measurable sets of trimmed directions missed by the enlarged anchor intervals at $A$ and $B$ respectively. If a cover exists, the product $U\times V$ must be covered by isolated lights. Thus at least one of $|U|,|V|$ is less than $3/20$. **In each triangle at least one anchor therefore spends more than its base angle minus $s+3/20=0.225$** in that triangle's angular interval.

**Contradiction.** At the left triangles the two base angles are $\pi/2+\arctan(1/4)$ and $\arctan(4/3)$, interchanged by reflection. The obtuse angle cannot be paid at either anchor, since $\arctan(1/4)>0.225+0.002$. Thus both anchors spend more than $\arctan(4/3)-0.225$ on the left. At the right triangle both angles are $\arctan 2$. One anchor must spend more than $\arctan 2-0.225$ on its disjoint right interval. Its sum exceeds its entire budget since
$$
\arctan 2+\arctan(4/3)=\pi/2+\arctan(1/2),\qquad \arctan(1/2)>0.452.
$$
This rules out all aimings. Rational checks of the constants use $\pi<22/7$, $\sin s\ge s-s^3/6$ and $\arctan z\ge z-z^3/3$ for the positive arguments here. The verifier generates exact integral coordinates under a common scaling for either parity. The argument in this section establishes the infinite range without enumeration or a monotonicity assumption about Q4.

### Exact area computation lowers the threshold to n ≥ 720

For this construction change $R$ to $(3,0)$ and take $t=j/n^6$. The last lower-chain slope at $A$ is still at most $5/16<1/3$, so strict convexity persists. Both parities use the same formulas. The following finite area bound replaces the crude sector estimate. All mesh computations in `mesh.py` are integer or rational, including the construction and comparison of directions.

At each anchor start with angular direction $(s,c)=(1,64)$, meaning horizontal sine component $s$ and vertical cosine component $c$, up to normalization. Advance by approximately 0.0015 radians, with integer rounding as specified in the verifier. Stop strictly before each triangle's true endpoint; the respective endpoint directions are $(3,1)$ on the right and $(4,3),(4,-1)$ on the left. Write $R_0,S_0,B_0$ for lower bounds on the resulting angular lengths. Each consecutive gap is checked between 1499 and 1501 microradians by its exact tangent and the bounds $t-t^3/3\le\arctan t\le t$. The initial angle has sine $1/\sqrt{4097}>0.015$. Thus the distances from the anchors exceed 0.03 throughout all these angular rectangles. Translation and enlargement as before now give the angular budget $K=1.571500$ at either anchor, since $\pi/2+334/n^4<K$.

For any pair of grid directions $(s,c),(S,C)$ the rays meet at the point with homogeneous coordinates
$$
(\pm2sS,\ cS-sC,\ cS+sC),
$$
where the last component is positive (it is checked). A rectangular angular cell corresponds to a convex quadrilateral cut out by its four bounding rays. To an isolated observer it projects to a closed interval between the extreme directions of its four corners. The vertex is outside every cell: the grids stop short of the triangle boundary, and all cells are inside the original polygon. In fact every corner of every cell lies strictly to the same horizontal side of each observer, as checked explicitly. Reflect if necessary and sort by slope in the right half-plane.

To count how many cells a single light could touch, keep the lower and upper endpoint ranks of all cell intervals. A window hitting any intervals can be slid forward to start at the least upper endpoint among those intervals and retains every hit. For each possible starting rank, count intervals whose lower endpoint is no later than the window end and whose upper endpoint is no earlier than the start. All coincident rays are included at the window end; the first rank of a tied start direction retains every interval ending at that direction. The window is conservatively enlarged to tangent $z/(1-z^2/2)$, $z=22/(7\cdot720)$, using $\sin x\le x$, $\cos x\ge1-x^2/2$. This simultaneously bounds all $n\ge720$. The maximal cell counts for the three observers $(R,L_-,L_+)$ are $(11083,14821,14821)$ on the right and $(12281,19489,16946)$ on the left rectangle with the small angle at $A$. Reflection gives the same total on the other left rectangle. Multiplying the respective sums by $(1501\cdot10^{-6})^2$ bounds the angular area the isolated lights cover there; denote these upper bounds by $C_r,C_l$.

Let $x,y$ be the enlarged angular measures used at $A,B$ in their entire right-side triangle intervals. The two left-side budgets are at most $K-x,K-y$. With $[z]_+=\max(0,z)$, a putative cover must satisfy all three inequalities
$$
[R_0-x]_+[R_0-y]_+\le C_r,\qquad
[S_0-K+x]_+[B_0-K+y]_+\le C_l,\qquad
[B_0-K+x]_+[S_0-K+y]_+\le C_l .
$$
These are the areas of products of directions missed by the two clusters, as in the paper proof. In microradians the three lower lengths are respectively $822,607,1200$ times 1499. The verifier exhausts $0\le y\le x\le K$ by closed boxes of side 500 microradians, extending the final boxes beyond $K$ harmlessly. For the first test use the upper endpoints of a box, and for the other two use the lower endpoints. Every box violates at least one inequality. Interchanging $x,y$ treats the other half of the square, even for odd cluster-count differences, since both were bounded by the same $K$. This establishes the exclusion for the full continuous aiming domain at every $n\ge720$.

For $n=3,4$ the equal-width edge test in §1 proves Q4 directly. The previous computer-assisted pentagon result gives $n=5$. The intervening range $6\le n\le719$ is unclassified here. For the special class of cocircular polygons, Fraiji's Chapter 6 already gives a positive result even for prescribed angles of total π.

## 3. Pentagon lower bound and exclusion of the regular pentagon

The counterexample to aperture $\alpha=\arctan(6201/10000)$ has integer vertices
$$
(781793,-322445),\ (467830,262980),\ (-112190,61386),\ (-53778,-418009),\ (235405,-648605).
$$
The verifier checks strict convexity and that all listed test points lie strictly inside. At each vertex sort the rays to these points by oriented angle. All directions lie in an interval shorter than π. If an arbitrary width-$\alpha$ light hits any test points, moving its starting ray to the first hit direction retains them all. For equal directions take the first tied index. An empty light can be aimed arbitrarily through a test point. Thus it suffices to try the finite windows starting at sorted indices. From a given start the last hit is determined exactly by positive dot product and $10000\det\le6201\,\mathrm{dot}$. The last index is nondecreasing as the start advances. Tie-breaking may drop earlier collinear points for some redundant starts; all first-in-tie windows are represented.

A search node gives an inclusive range of possible start indices at each vertex. The verifier overestimates each light by the interval from its least possible start to the last hit of its greatest possible start. If the union misses a point, the entire node is impossible. Otherwise bisect a nonsingleton range into two disjoint ranges exhausting it. At a singleton tuple the test is exact. This finite recursion excludes every orientation tuple. It uses Python integers and no tolerances. For the strict lower bound, the set of widths admitting a cover of this fixed polygon is closed: pass to convergent aiming directions on the compact torus for widths tending to their infimum. Closedness of wedge membership and finiteness of the lights give coverage at the limit. It follows that $\alpha_5>\alpha$, about 31.803051°. The earlier universal upper bound is 35°.

**The regular pentagon is strictly easier.** Take unit circumradius and center $O$. Let $q_i=-cV_i$ with $c=\cos(\pi/5)$, the midpoint of the edge opposite $V_i$. Aim light $i$ from the ray towards $O$ to the ray towards $q_{i+1}$. It contains the entire part of the pentagon between the consecutive radial rays $Oq_i,Oq_{i+1}$: the boundary arc between the midpoints is seen from $V_i$ in order between its two endpoint rays (convexity), and the wedge contains $O$, so it contains the segments from $O$ to that arc. The five sectors exhaust the pentagon. With $V_i=(1,0)$ in rotated coordinates, the width has tangent
$$
\frac{c\sin(2\pi/5)}{1+c\cos(2\pi/5)}=\frac{\sqrt{5+2\sqrt{5}}}{5}<0.62.
$$
Here $c\cos(2\pi/5)=1/4$ and $c^2=(3+\sqrt5)/8$. This is an upper bound for the regular pentagon regardless of whether its best aiming has this symmetry. In particular the regular pentagon cannot attain the universal critical aperture.

**A computer-free neighborhood of the regular pentagon.** Suppose, after a similarity, that each vertex differs from its corresponding unit regular pentagon vertex by at most $1/64$. Triangulate the regular pentagon from the origin and interpolate the vertex perturbations linearly on each triangle, fixing the origin. The resulting map $F$ takes the regular pentagon onto the perturbed one: all five radial triangles still have positive orientation and the origin is inside their cyclic fan (each direction changes by at most $\arcsin(1/64)$). On each original triangle the linear part of $F-\mathrm{id}$ is a matrix of two displacement columns times the inverse of the matrix of the two original unit radius vectors. Its operator norm is at most
$$
\frac{\sqrt2}{64\sqrt{1-\cos(2\pi/5)}}<1/32 .
$$
The singular value in the denominator follows from the two-column Gram matrix. The bound is global by splitting a segment at its crossings with the fan. Thus for every apex and every target the displacement of their difference vector is at most $1/32$ of its original length. Its direction changes by at most $\arcsin(1/32)$. Enlarge each regular aiming interval by this amount on both sides and move it to its perturbed vertex; these lights cover all image points, including their apices.

Their widths are strictly below 36°: the tangent of the difference between $\pi/5$ and the regular construction's width exceeds $(0.72-0.62)/(1+0.72\cdot0.62)>0.069$ by monotonicity of tangent subtraction and $\tan(\pi/5)>0.72$. Thus the difference exceeds $0.069-0.069^3/3>0.068$, while $2\arcsin(1/32)\le2/\sqrt{1023}<0.063$. This positive subcase includes noncocircular perturbations.

**Local five-light hexagon consequence.** Fix any strict pentagon and insert a sixth boundary point strictly inside one edge. Its five original vertices admit a 35° cover by the earlier certificate. Triangulate the resulting labeled boundary from a fixed interior point, and interpolate any small perturbation of its six vertices, fixing the interior point. On each of the six fixed nondegenerate triangles the operator norm of the linear part of the displacement tends to zero with the perturbation, just as above. Thus the global displacement has Lipschitz constant $\eta\to0$. For any resulting strict convex hexagon, enlarging each original sector by $\arcsin\eta$ on both sides gives a cover. In a sufficiently small neighborhood this costs less than 1° in total width. The newly inserted vertex can therefore be the designated dark vertex throughout that neighborhood. The neighborhood depends on the initial pentagon and the insertion point.

**Algebraic endpoint.** The tangent of the universal acute critical aperture is real algebraic. Indeed a sector with positive tangent $t$ is described by choosing a unit vector $(u,v)$ and taking its two boundary directions to be $(u,v)$ and $(u-tv,v+tu)$. Membership uses polynomial determinant inequalities. Universal quantification over convex pentagons, existential quantification over the five directions, and universal containment of their convex hull (using barycentric coordinates) give a first-order real-field formula over the rationals in $t$. Quantifier elimination makes its positive solution set semialgebraic over the rationals. Its finite lower endpoint is therefore algebraic, and belongs to the set by the fixed-polygon compactness argument above and intersection over polygons. This argument supplies neither its minimal polynomial nor an attaining polygon.

## 4. Four prescribed lights of total π suffice on every quadrilateral (paper proof)

Sort the positive widths $a\ge b\ge c\ge d$, scale down to sum π, and write $q=\pi/4$. If any corner is at most $a$, place $a$ there. Henceforth every corner exceeds $a$, so in particular $a<2q$. If $c\ge q$, use §1 with four virtual 45° lights. The Helly argument retains at most three of them. Place the three widest available lights at those sites (enlarging as necessary), and assign unused lights to vacant vertices. This also follows from the equal-light theorem of Contreras, Czyzowicz, Fraiji and Urrutia. [CCCG 1998, §3](https://www.matem.unam.mx/~urrutia/online_papers/cccg98-contreras-illuminating.pdf)

**Balanced end widths.** Suppose $a+d\ge 2q$. Here the mean corner in §1 is $2q$. Its cyclic assignment test reduces to $\prod\sin x\ge\prod\cos x$, over the four widths. For a short verification let $h=-\cos(a+d)=\cos(b+c)\ge0$, $X=\cos a\cos d$, $Y=\cos b\cos c$. Subtracting the cosine product from the sine product gives
$$
(X+h)(Y-h)-XY = h(Y-X-h)
 = \tfrac12 h\,[\cos(b-c)-\cos(a-d)]\ge0
$$
because $0\le b-c\le a-d<\pi/2$. This establishes the claim in this case.

**A geometric alternative for the two widest lights.** Now $a+d<2q$ and $c<q$, hence $b+c>2q$ and $b>q$. Let the diagonal at each corner split its angle $A_i$ into $p_i$ on the outgoing-edge side and $r_i$ on the incoming-edge side. Opposite corners with widths $p_i,p_{i+2}$ illuminate the two whole triangles sharing their diagonal, one each. The same holds with $r$ in place of $p$. Try the four such pairs; any pair whose ordered widths fit $a,b$ concludes the proof.

Suppose all four pairs fail. For consecutive corners, $p_i+r_{i+1}$ is π minus the angle at the diagonal intersection in the triangle on side $i$. Hence these sums alternate between $\lambda$ and $\pi-\lambda$, and after a cyclic relabeling $p_0+r_1=p_2+r_3=\lambda\le2q$. In each of these two rows at least one entry is $\le q\le b$. If two small entries are in the same column ($p_0,p_2$ or $r_1,r_3$), a tested pair succeeds. Otherwise the small entries are in opposite columns; rotate by two if needed so they are $p_0,r_3$. Failure of their respective column pairs forces $p_2>a$ and $r_1>a$. Thus $p_0,r_3<\lambda-a$. The other two pieces at corners 0 and 3 sum to $p_3+r_0=\pi-\lambda$. These two adjacent corners have mean
$$
L=(A_0+A_3)/2 < (\pi+\lambda-2a)/2 \le 3q-a.
$$
The other pair has mean $H=\pi-L$. Write $L=2q-\delta$, $H=2q+\delta$, so $\delta>a-q$. This alternative only needed $a\ge b\ge q$ and failure of the two-light tests.

**Place the wide lights at the lower-mean pair.** Try both assignments of $a,b$ to the low pair and both of $c,d$ to the high pair. By concavity of $f(x)=\log\sin x$, the average residual log sum over the four trials is at most
$$
f(L-a)+f(L-b)+f(H-c)+f(H-d).
$$
All arguments are strictly between zero and π by the full-corner test and positivity of the widths. We show this last expression is at most the log sum of the four widths.

Write $a=q+A$, $b=q+B$, $c=q-C$, $d=q-D$. Then $A\ge B>0$, $0<C\le D$, and $A+B=C+D$. Since $a+d<2q$, we have $D>A$ and $B>C$. In particular $D\le2A$. Since $\delta>A$,
$$
L-a\le d,\qquad L-b\le c,\qquad H-c\ge b,\qquad H-d\ge a .
$$
For example $L-a=q-\delta-A\le q-2A\le d$. The low comparisons all lie below $q$, and the high comparisons above $q$. The function $g(x)=\log\sin x-x$ increases up to $q$ and decreases thereafter, by $g'(x)=\cot x-1$. The four comparisons imply the sum of $g$ at the residuals is no larger than at the widths. Both quadruples have sum π, so this remains true for $f$. At least one trial passes §1. This proves the arbitrary-split quadrilateral assertion at π, and enlargement gives every greater total. Every branch uses at most three lights after Helly's reduction. Consequently even the three widest supplied lights suffice: if a smaller light was used, replace it on site with an unused larger one. Equivalently three prescribed widths $a\ge b\ge c$ satisfying $a+b+2c\ge\pi$ suffice by giving the four-light theorem a virtual second copy of $c$.

**A sharp two-light consequence.** Any two prescribed positive widths totaling at least $3\pi/4$ suffice on every convex quadrilateral. At total $3q$, either the wider $a$ covers a corner, or $a<2q$, $b>q$, and $a\ge3q/2$. Failure of the two-triangle tests would imply $L<3q-a\le a$, contradicting the assumption about all corners. For sharpness take a square and two widths just below $2q$ and $q$. Each light must reach the other's apex: otherwise a neighborhood of that apex can only be covered by its own light, which would need the full $2q$ corner. For adjacent apices the wide light, constrained to contain the common edge, cannot reach the next corner along its other incident edge. The small light would need at least $q$ to reach that corner while retaining the common edge. For opposite apices neither remaining corner lies within $q$ of the small light's diagonal ray. The wide light would therefore need to see both, separated by $2q$. This rules out both placements. By taking the two other prescribed widths to zero, this also gives a lower bound $3q$ for the four-light universal total. Indeed any sequence of covers has a subsequence with fixed assignment and convergent aims; zero-width rays can be discarded because the complement of their union is dense in the square and the other wedges are closed. Thus the sharp four-light total lies in $[135°,180°]$.

**Pentagons with prescribed widths.** The general sufficient condition in §1 applies with $m=3\pi/5$. In addition, if all five widths reach 35°, the preceding repository certificate applies, and Fraiji's theorem applies to cocircular pentagons at total π. For a shape-independent, arbitrary-split bound, 260° suffices: if the top three have total at least 180°, use Urrutia's three-light theorem; if the fourth width reaches 45°, use Ismailescu's four equal lights theorem; if the fifth reaches 35°, use the pentagon result. If all three tests fail the total is strictly less than $180°+45°+35°$. Conversely a universal total must exceed $5\arctan(6201/10000)$ by the equal split in §3 (the same conclusion holds if distinct widths are required, by compactness). The arbitrary-split 180° question for general pentagons remains unresolved here. [Urrutia](https://www.matem.unam.mx/~urrutia/openprob/Floodlights/) · [Ismailescu](https://doi.org/10.1007/s10998-008-8177-3)
