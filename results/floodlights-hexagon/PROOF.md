# Positive hexagon certificates

Throughout, “covers” includes the polygon boundary, and all aimings are fixed before quantifying over points of the polygon.

## Equiangular hexagons

**Theorem.** Six equal 30° vertex lights suffice on every convex hexagon with six 120° interior angles.

Extend three alternate sides to a triangle. The corresponding inward half-planes form an equilateral triangle, since their outward normals differ by 120° and they contain the hexagon. Each remaining side cuts off one corner parallel to the opposite side. Use this triangle's side as unit and its two unit directions at 60° as an oblique coordinate basis. Write the three cut lengths as x,y,z (a cut removes length x on both sides at its corner). In boundary order the remaining six vertices are

    (x,0), (1-y,0), (1-y,y), (z,1-z), (0,1-z), (0,x).

The side lengths on the parent triangle are 1−x−y, 1−y−z, 1−z−x. For the triangle formed by the other three sides the parent side is 2−x−y−z: for instance, the intervening cut lengths on either side of the edge of length x are 1−x−y and 1−x−z. The normalized sum of cuts of this second triangle is therefore (3−2s)/(2−s), where s=x+y+z. If s>1 this new sum is less than 1. Choose the parent with sum at most 1, and permute its corners by a rotation or reflection. The entire class is now contained in the closed tetrahedron x≥y≥z≥0, x+y+z≤1. Its vertices are exactly ROOT in the checker.

An integer start vector (u,v) in this basis has its 30° counterclockwise endpoint direction (u−v,u+2v). Indeed the linear map is √3 times rotation by 30°, as is seen on the two basis vectors. For a missed light with apex P=(a,b), the target must satisfy one of two strict inequalities: its displacement from P is strictly right of the start ray or strictly left of the end ray. The covectors of those inequalities, written with the greater-than sign, are (v,−u) and (−u−2v,u−v). The polygon itself has the six weak inequalities U≥0, V≥0, U+V≤1, U+V≥x, U≤1−y, V≤1−z. Thus all normals are constant for fixed directions, and all right sides are affine in the three shape parameters.

For each of the 64 possible choices of dark sides, the checker seeks two or three constraints such that:

1. A strictly positive weighted sum of their normals is zero, and at least one of the constraints is strict.
2. The same weighted sum of right sides is nonnegative at *all four* corners of the parameter simplex.

Affineness gives the second inequality throughout the closed simplex. Adding the target constraints would give zero strictly larger than a nonnegative number. Opposite parallel normals give two positive weights by cancellation. For triples the cyclic three pair determinants are coefficients of a zero vector combination. When they all have the same strict sign, their absolute values are the required weights. No completeness theorem for that test is needed. Equal affine forms can serve multiple dark-side choices. The checker takes the union of the certified choices and requires all 64.

Each tree node splits a tetrahedron along the plane through an edge midpoint and the two vertices opposite that edge. The two closed children cover the parent, including their common face. A leaf specifies six integer start vectors, in vertex order. Replaying every leaf proves the theorem throughout ROOT. Guidance from floating point, subdivision choices and the search for aims do not enter the replay. This proof uses the external exact checker. The standalone Lean theorem supplies a general reduction with the same dark-side interpretation.

## General hexagon reduction and tested boxes

For six arbitrary vertices, fix six proper acute wedges and a choice of one side to violate at each apex. Use the affine forms that are nonnegative on the illuminated sides. If a nonnegative weighted sum, with at least one positive weight, is nonnegative at every vertex, it is nonnegative on their convex hull. A simultaneous strict violation gives a negative sum. Repeat for all 64 side patterns. The standalone Lean file proves this implication and chooses a single polar aim per vertex when the aperture inequalities hold.

The full-dimensional examples fix the first two vertices at (0,0) and (100000000,0) by similarity and move each coordinate of the four other vertices independently by the stated radius. For every moving vertex, the integer ray u and the ray 100000u+57735 Ju (J is counterclockwise quarter-turn) form a wedge narrower than 30°, since 3·57735²<100000². The polygon lies in the convex hull of all 24 vertex-box corners, with repeats allowed. For either strict dark half-plane at a moving apex, its normal is fixed. Bound its right side below by the minimum over the four possible apex corners. Intersect the resulting closed, enlarged dark half-planes with the outer hull. The checker clips in homogeneous integer coordinates and finds no two-dimensional piece surviving all six lights. This suffices: the uncovered set for the guaranteed closed wedges is relatively open in the full-dimensional outer hull, so if nonempty it contains a two-dimensional piece. Every actual wedge contains its guaranteed wedge. This certifies entire eight-dimensional boxes, with no interpolation between separately checked boxes.

## Six lights near three doubled corners (analytic)

**Theorem.** Let T be any nondegenerate triangle of shortest side s. Replace each corner by *two* points at Euclidean distance at most s/144 from it, in arbitrary directions. If they are the vertices of a convex hexagon, six vertex lights of aperture 30° cover it. The construction also covers their convex hull without the extremality assumption.

Orient T counterclockwise. At each original corner start a 30° reference wedge at its outgoing side and open toward the interior. These three wedges cover T. For completeness, if any corner is at most 30° its wedge alone works. Otherwise let A_i be its angle and e_i its outgoing edge. The ray at the far side of the wedge is a positive multiple of e_i−t_i e_(i−1), with

    t_i = |e_i| sin(30°) / (|e_(i−1)| sin(A_i−30°)).

For a point in T put h_i=det(e_i,X−V_i)≥0. Missing the i-th wedge gives h_i>t_i h_(i−1). Multiplying three strict misses contradicts ∏t_i≥1: the edge lengths telescope, and concavity of log sin on (0,π) gives ∏sin(A_i−30°)≤sin(30°)³. This is the earlier triangle argument.

Write θ for the direction of the outgoing edge at each original corner. Give its two replacement lights the angular intervals [θ−7.5°,θ+22.5°] and [θ+7.5°,θ+37.5°]. Every ray of the reference wedge has at least 7.5° clearance inside one of these two intervals, including the outgoing edge itself.

For a target X in the new hull, take the same convex combination of original corners as the combination of replacement vertices defining X. The resulting Y in T satisfies |X−Y|≤s/144. If Y is at least s/9 from all three corners, select a reference light covering Y and one of its two intervals with the stated clearance. Replacing its apex and Y by the actual apex and X changes the vector by at most s/72, hence the direction by at most arcsin(1/8). Here the elementary bound follows by drawing the tangents to a disk of radius s/72 around the original vector endpoint. If Y is within s/9 of a corner, instead use the outgoing ray at the *preceding* corner directed toward that corner. Its length is at least s, and the vector change is at most s/9+2s/144=s/8. The same angular bound applies. Finally sin(π/24)>1/8, for instance by sin t≥t−t³/6, 3.14<π<4. This proves coverage including edges and vertices. It gives one analytic rule on full-dimensional shape regions extending to arbitrarily thin parent triangles.

# Negative polygons

## Coordinates and angle budget

For each specified n choose positive R,L,Y with Y≥1 and L/R>Y−1. Keep the isolated vertices (−L,−Y), (R,0), (−L,Y). The other vertices form lower and upper clusters beginning at A=(0,−1), B=(0,1). Put M=10¹²n³, d=(L/R−Y+1)/2>0, f(t)=1+(Y−1)t+d t(1−t). For the lower cluster take (−Lt,−f(t)) with t=j/M, j ranging down from k−1 to 0, where k=floor((n−3)/2). For the upper cluster use (−Lt,f(t)) in increasing order of j from 0 to n−4−k. The boundary order is left lower singleton, lower cluster, right singleton, upper cluster, left upper singleton. All coordinates are rational.

Extending the curves to t=1 gives the left singletons. The lower graph is strictly convex, the upper strictly concave. The limiting lower slope at A is (Y−1+d)/L < 1/R, the slope of the segment to the right singleton. Reflection gives the upper join. The polygon is strictly convex, contains the same five-point hull for both parities, and has exactly n vertices. The displacement from each cluster lamp to its anchor is less than (L+Y+d)/(10¹²n²). The decisive checks use only interior points of the five-point hull. No monotonicity assumption about Q4 is used.

## Finite point obstruction for an interval of sizes

Use signed directions (s,c) from A and (S,−C) from B, written as integer horizontal and vertical components respectively (so the first direction is literally (s,c)). The intersection of these rays has homogeneous coordinates

    (2sS, cS−sC, cS+sC).

The checker requires matching nonzero horizontal signs and a positive forward intersection, normalizes the denominator to be positive, and tests all five strict polygon edge inequalities. Each retained point has a row (its direction index at A) and a column (its direction index at B). Floating trigonometry only proposes the integer direction vectors. All subsequent predicates use integers or rationals.

For sizes n through m inclusive, each original aperture is at most π/n. Translating a lamp to its anchor can change the direction to a target at distance D from the anchor by at most arcsin(displacement/D). Enlarge on both sides. The checker enforces D>10⁻⁶ at every target and verifies that the total increase is <10⁻⁶ radians using arcsin t≤2t for 0≤t≤1/2. It uses the tangent upper bound (z−z³/6+z⁵/120)/(1−z²/2), z=355/(113n)+10⁻⁶, by the alternating Taylor bounds for sine and cosine. At the isolated lamps it omits the enlargement.

At an anchor all target rays lie in one angular interval shorter than π by convexity. Order nonempty label groups by first ray, checking the index order. For each group the separation between its last ray and the first ray with index difference at least q strictly exceeds the enlarged aperture; this is tested by determinant and dot product. Later first rays are still farther away. Thus a cluster lamp covers only labels within a block of q consecutive indices. The two clusters can collectively pay for at most floor((m−3)/2) such row blocks and ceil((m−3)/2) column blocks. Paying for a block grants its entire rows or columns.

At an isolated vertex any nonempty angular window can move its starting ray forward to its first hit direction and keep all hits. All first-in-a-tie windows are included. The two-pointer scan uses the conservative tangent bound with both angle endpoints closed. A mask contained in a preceding mask can be discarded. An empty light is dominated by any listed mask. Thus every actual aiming is included.

Each singleton mask collection is organized as a binary tree with the union of its children at each node. Delete the union of three current nodes from the target graph. If the remaining edges cannot be covered using the row and column budgets, every descendant triple fails. Otherwise split a nonleaf node, or return survival when all three are leaves. Proving exclusion explores both children whenever a split is necessary.

For q=1 a row of degree greater than the column budget is forced. A surviving row can either be purchased or all its neighbors must be purchased. Rows with identical neighbors can be purchased together in the first branch: whenever one of them is omitted all their neighbors must already be paid, making payment for the others redundant. The analogous forced-column simplification is optional. When the original graph has two disconnected parts, enumerate the allocation of column budgets. For each part the number of rows of degree above budget is a lower bound; the (b+1)-st largest column degree is also a lower bound when only b columns can be purchased. Enumerate every allocation of rows compatible with the lower bounds.

For q>1, keep the set of columns required by rows that the recursion has skipped. The fewest length-q blocks covering a specified set of indices is found by repeatedly starting a block at its least index. At the first outstanding row branch: either start a row block there, or add all its columns to the requirements. A block covering this first row can be slid forward to start there, since earlier row obligations have already been discharged. If a row's neighbors together with the current required columns exceed the column budget, that row must be paid for. Lower-bound the number of remaining row blocks by greedy coverage of all such forced rows. This proves completeness of the finite aiming exclusion. The standard-library and optional C++ implementations use the same argument.

## One certificate for every n≥110

For the tail use R=2, L=3, Y=2. Reuse the rational polygon above with M=10¹²n³. The test now uses *cells with positive angular width*. A fixed finite point set would lose force as the number of lamps increases.

At A measure signed angles from upward vertical and at B from downward vertical, positive toward the right in both cases. Construct q phase classes of small angular bins. All the bins at a given anchor, even across different classes, have disjoint interiors. The program checks order in each horizontal half-plane by determinants; bins meeting the vertical axis are omitted. With t the exact tangent of a bin width, the program checks 0<t<1 and uses t−t³/3 as a lower bound on its width. Denote the minimum of these lower bounds by w. The integer rays suffice to define the bins without any transcendental computation in the proof.

For one bin at A and one on the same side at B, intersect the four pairs of endpoint rays. The checker requires all four intersections forward and strictly inside the fixed five-point hull. These conditions give an entire valid product cell: the angular sums remain below π by monotonicity in the absolute base angles, and the four bounding rays cut out a convex quadrilateral. Its corners are the computed intersections, and all intermediate pairs of rays intersect inside it. The distance to A (respectively B) is 2 sin v/sin(u+v) (respectively 2 sin u/sin(u+v)), with u,v absolute base angles. The endpoint sine checks and concavity of sine give both distances >0.0001 throughout every retained cell.

Translate every cluster lamp to its anchor and enlarge both sides to retain every hit in the cells. Each anchor has at most n/2 lamps. By the displacement bound, their union of directions has length at most

    K = 355/226 + 2(L+Y+d)·10000/(10¹²·110)

uniformly for n≥110. Angular length is counted across both sides combined. Each singleton retains its true fixed site and may use the conservative tangent bound for width π/110.

**Sampling argument.** At each anchor choose one phase class uniformly, then one angle uniformly in *every* bin of that class. The expected number of chosen angles in the enlarged union of lamp directions is at most K/(q w): sum the illuminated lengths in the disjoint bins, dividing each by its own width and by q. Therefore there is a choice of phase and rays with at most floor(K/(q w)) lit indices, separately at each anchor. This is only an averaging proof; the checker enumerates all phase pairs and uses no random samples. In particular a lamp need not cover or miss any given bin in its entirety.

For a particular phase pair, each retained cell is an edge of the row-column graph. The four corners seen from an isolated observer are all strictly in a common horizontal half-plane, so the extreme corner rays bound the whole cell projection. An angular window hitting any set of closed projection intervals can be moved to start at their least upper endpoint and still hit them all: every lower endpoint remains no later than its new end. The sorted sweep lists these windows inclusively; among equal upper endpoints its first occurrence includes all ties. For each triple of singleton windows remove every cell they might hit. In every remaining cell, the intersection of the two chosen rays must be illuminated by a translated cluster lamp. Thus the lit row or column indices cover every remaining edge, with each budget at most floor(K/(q w)). The graph test excludes this for all triples. Reflection in the horizontal axis exchanges the two phase classes, interchanges the upper and lower singleton and preserves the relaxed equal budgets, so only the unordered phase pairs need testing. The certificate applies on both parities of n.

## Partial subdivision of unrestricted hexagon space

Fix diameter endpoints A=(0,0), B=(8,0). Their two distance disks imply every vertex has horizontal coordinate in [0,8] and absolute vertical coordinate in [0,8]. The two boundary chains lie on opposite sides of the diameter, allowing an empty chain. By reflection and relabeling it suffices to put 0, 1 or 2 of the four other vertices on the lower chain. Give the four vertices their boundary order in each case. This gives three eight-coordinate root cubes. Bisect each coordinate three times to give a grid of 8⁸ closed unit cells per root. Certified larger boxes count for all their descendants. Shared faces are included; the counts refer to grid indices.

The first rule uses two diameter lights. If the box bounds all vertices between heights −D and U, aim from A at the half nearer B, and from B at the half nearer A. From each apex the required width is at most arctan(2D/8)+arctan(2U/8). The checker requires positive denominator and tests its tangent against 1/√3 by squaring. Next eliminate impossible shapes if some intervertex distance always exceeds the diameter, or a cyclically ordered triple always has nonpositive determinant. Both tests use conservative interval arithmetic.

The last rule enumerates all triangulations by splitting at every possible third vertex on a base edge. It allows a triangle to be lit from *any* vertex of the hexagon. For each prospective apex, test every pair of nonzero sight vectors to the triangle corners by a positive lower bound on their dot product and an upper bound on the absolute determinant. Require three times the squared determinant bound to be at most the squared dot lower bound. All target directions from a convex vertex lie in an angular interval shorter than π; hence if every pair fits, the two extremes fit. The apex itself belongs to every wedge there. A triangle lies in any convex wedge containing its vertices. Hall's criterion on the four triangles decides whether distinct fitting apices can be assigned. A successful assignment covers the hexagon. These tests apply to every strictly convex member of a certified cell. The subdivision leaves open cells in every root and makes no universal claim.

### Accelerator for contiguous index blocks

The C++ option accelerates the same finite graph test. On either axis, normalize a cover of the indices that are actually paid for to greedy disjoint length-q blocks. At most one such block crosses a fixed cut separating the two graph components. The quick test may pay one lamp and discard *all* indices that any crossing block might cover, an enlargement. The exact test enumerates no crossing or each of its q−1 possible starts on each axis. Remove its covered indices and debit one block when chosen. The remaining budgets can be distributed between the two sides. Allowing a block in one side's subproblem to extend into the other side is harmless, as the proof credits it only within its own subproblem.

For a fixed cap b on one side's column blocks, a row whose neighbors cost more than b is forced. Greedy coverage of the forced rows gives a lower bound on the row budget. The transpose gives the dual constraint: for trial row budget a, the columns whose neighbors cost more than a must collectively cost at most b. The solver enumerates all budget pairs that pass. In the subsequent recursion, a column whose surviving neighbors cannot fit in the remaining row blocks is compulsory. The rest is the first-outstanding-row recursion above. Some internal observer-tree nodes have a search-fuel limit; reaching it returns *possible*, leaving both descendant branches to examine. At a triple of actual masks there is no fuel limit. All bit shifts are unsigned. The pure Python path uses unbounded integers. It also splits the two sides when possible, using the unsplit recursion as a fallback.

## A fixed hexagon requiring more than 28.16°

Take the six integer vertices, counterclockwise,

    (997358,72642), (329254,856551), (−552784,570088),
    (−665529,−27889), (−481331,−633931), (373033,−837461).

For this hexagon the minimum common aperture γ satisfies

    arctan(5355/10000) < γ ≤ arctan(53602/100000).

For the lower bound the stored integer targets are strictly interior by all edge determinants. At each of the six vertices separately, a nonempty lamp can advance to its first hit direction and keep all its hits, since its target rays lie in an interval shorter than π. Enumerate that starting ray inclusively using the positive dot product and the determinant/tangent test. At a tied start the first representative retains every tie. Each of six binary trees stores the bitwise union of possible masks at its internal nodes. Whenever the six current unions omit any target, no tuple beneath that node can cover. The traversal exhausts every tuple. Minimum width is attained: take convergent orientations modulo 2π along a sequence approaching the infimum, then for each target pass to one of the finitely many lights along a subsequence. Closedness of wedge membership gives coverage at the same limiting tuple.

For the upper bound, the stored integer starts and their rotations with the larger tangent give six fixed closed wedges. Exact homogeneous clipping from the box checker at radius zero proves coverage of the whole hexagon. The values in degrees (about 28.1690° and 28.1922°) are descriptive conversions; the certificate uses the rational tangents. These bounds concern one fixed input.

### Connection to the standalone Lean statement

In a checked equiangular contradiction, the dark constraints have left-side slacks equal to the negatives of the corresponding illuminated-side forms. The weighted identity expresses the sum of illuminated-side forms as the sum of the weighted polygon slacks plus the nonnegative combined right side. At each polygon vertex all the weak polygon slacks are nonnegative. Giving unused lamps weight zero therefore supplies the weights in Certificate. At least one dark constraint had a positive weight. Oblique coordinates multiply determinant signs by a common positive area scale; the same conclusion holds in the Euclidean basis. Lean separately proves oblique_aperture for every nonzero start, including the exact comparison with tan(π/6). Translating the external tree and its inequalities into instances of the Lean hypothesis remains a paper-and-program step.
