# Pencil, slice and moment arguments

## Setup

Let D(X) be the projective directions of nonzero differences and U(X) the projective normals with constant plane occupancy. For a spectral pair of size mp in prime three-space, with 1<m<p, the character matrix is square. Orthogonality in both orders and the minimal polynomial of a primitive p-th root give D(B) ⊆ U(E) and D(E) ⊆ U(B). A uniform plane has occupancy m. The p+1 planes through a line of occupancy a have total occupancy mp+pa, since each off-line point is counted once. In particular U contains no full projective line, which would give pa=m. A plane with >p points determines every direction in it by pigeonhole, hence would supply a full uniform pencil for the partner. Thus each plane has at most p points. Every line direction is annihilated by a partner difference by pigeonhole, so every line lies in a uniform plane. The resulting sharper pencil count, if k of its planes are uniform, is

    mp+pa ≤ km+(p+1−k)p.                                      (1)

With k≥1 this gives a≤min(m,p−m). These reductions are those of Fallon–Mayeli–Villano, §§2–3. In every family of parallel planes at least one partner slice contains m points, and every direction of such a slice is in the associated projective line of U. We use the dual spaces throughout, so no anisotropy assumption on the dot product is needed. [Definitions and elementary bounds](https://arxiv.org/html/1902.02936)

## Size 2p, any prime p≥5

**Four normals per pencil suffice.** It suffices that every projective line meet D(B) in at most four points, for just one member B. Write N=|D(B)| and n for its intersection with a projective line. In PG(2,p) the sums of n and n² over lines are (p+1)N and N²+pN (count ordered pairs of distinct points). If every n≥2 then

    0 ≥ Σ(n−2)(n−4) = N²−(5p+6)N+8(p²+p+1).

Its discriminant is −7p²+28p+4<0 for p≥5. Some pencil thus contains at most one determined direction. In the corresponding p parallel affine planes every slice of B is collinear and has at most two points by (1). Mass 2p forces doubletons in all p slices with one common direction. Compare any two, written x,x+v and y,y+λv. The four cross-differences have directions represented by y−x+t v for t in {0,−1,λ,λ−1}. These are distinct for distinct t, and [v] gives one more direction in the same projective line. If λ is different from ±1 this makes five. Consequently, orienting the pairs gives B=S ⊔ (S+v), |S|=p. Its character sum factors by 1+ζ^{u·v}, nonzero for every u since p is odd. Every pair of frequencies orthogonal on B would therefore be orthogonal on S. A p-dimensional function space cannot contain 2p nonzero mutually orthogonal vectors. This proves the claim and replaces the equal-chord cap census in the last step of the old proof.

**Obstruction to the local descent.** At p=31 let T(x,y)=(2x,16y). Its orbit C through (1,1) is a five-point cap on xy=1. Let f have mass two at the origin and mass one on each orbit through the following seeds.

    (1,3) (1,8) (1,22) (5,9) (5,15) (5,16)
    (5,17) (5,28) (7,4) (7,11) (7,19) (7,29)

The twelve orbits are disjoint of size five. The lines of slopes 15,23,27,29,30 all have mass two in their respective parallel classes. These are precisely the chord slopes of C and precisely the uniform slopes of f. Every line has mass ≤5, and five is attained. These assertions can be proved by substituting the 62 listed points, including multiplicity, into y−sx and x for the verticals, as in verify.py. In the common-mask test the cap is already in the rotated quotient coordinates. Thus the implication excluding *every* common mask at slice size five and height five fails, even with the exact mask. The earlier bound p−1−ceil((p−1)/4) is consistent with this example. Gluing the different projections of a single three-dimensional pair imposes extra constraints. We have neither a spectral lift of this example nor a proof excluding size 2p for all primes.

**Central symmetry.** At any odd prime in any dimension, a centrally symmetric spectral set of size N≡2 mod 4 is impossible. Translate its center to zero. The row involution on its character matrix has N/2 two-cycles (even cardinality excludes the unique fixed point). Hence conjugating its determinant Δ gives −Δ. Since Δ·conj(Δ)=N^N, the quotient Δ/N^(N/2) squares to −1. But adjoining i to Q(ζ_p) gives Q(ζ_{4p}) of twice the degree. This even-order version of the determinant argument in Ferguson–Iosevich §10.4 excludes central symmetry at every size 2p and at 78 over F₁₃. [Odd-order argument](https://arxiv.org/html/2610.30712v1)

## Sharpening the all-prime terminal step to five

**Theorem.** For p≥13 prime, D(B) must meet some projective line in at least six points in a size-2p spectral pair. By duality U(E) must do so as well. This theorem needs only the cap condition and size on B; the following five-direction exclusion is actually geometric.

Suppose all its pencil sizes are ≤5. If all were ≥2 the sum of (n−2)(n−5) would give N²−(6p+7)N+10(p²+p+1)≤0, with discriminant −4p²+44p+9<0. As before B consists of p parallel doubletons, one in each of p parallel planes. On projection along their common direction the bases form a graph of p points, one over each of the p slices.

We give the details of the planar arc argument. A six-cap cannot determine just five slopes in odd characteristic p≥13. Take a missing slope to be vertical and write its points as (x_i,y_i). At every point the five outgoing slopes comprise the same five-element set. For i≠j put s=s_ij. For k different from i,j one has

    (s_ik−s)/(s_jk−s) = (x_k−x_j)/(x_k−x_i).

All factors are nonzero. The product of left sides over k is one. For P(X)=∏(X−x_i) the product of right sides is −P′(x_j)/P′(x_i). Thus any two of the nonzero derivatives are negatives, impossible on three indices in odd characteristic. Fewer than five slopes is impossible at one vertex. It follows that no three projected bases are collinear, since their lifts would give such a six-cap in a plane.

In the coordinates furnished by the parallel slices the bases are (t,F(t)), t∈F_p. At vertex i its p−1 chord slopes omit one finite value d_i. The same product identity now has left side (d_j−s)/(d_i−s) and right side −1 because P=X^p−X. Hence 2s_ij=d_i+d_j. Interpolate with the vertex 0: for i,j nonzero distinct this gives j(d_i−d_0)=i(d_j−d_0). Thus d_i is affine in i and F is quadratic, with nonzero quadratic coefficient by the cap condition. A shear, rescaling and translation put the bases at (t,t²). This proves the needed special case of the classical oval theorem directly. [Planar arc literature](https://arxiv.org/abs/1705.10940)

Write a_t≠0 for the signed height gap in the doubleton above t. Fix s. For every t≠s/2 the two bases at t and s−t have difference (s−2t)(1,s). Normalize its first coordinate to one. In the direction plane over slope s there are at most four normalized heights of cross-secant directions since the vertical direction is already used. In this set of at most four field elements the unsigned gap ±a_t/(s−2t) occurs on at least two different unordered pairs: compare the endpoints at t first with one endpoint at s−t, then with the other. The second pair of normalized heights is a nonzero translate of the first and cannot coincide with it in odd characteristic. There are at most six unordered pairs altogether. Thus the p−1 indices t give at most **three** distinct unsigned gaps at s.

By Cauchy–Schwarz at least (p−1)(p−4)/6 unordered pairs of indices collide for each s. For fixed t≠u the equation a_t/(s−2t)=±a_u/(s−2u) has at most two solutions in s: after clearing denominators each sign gives a linear polynomial which cannot vanish identically since its poles are distinct and both numerators nonzero. Summing collisions gives p(p−1)(p−4)/6 ≤ 2 binomial(p,2), or p≤10. This contradiction proves the theorem.

## Local obstruction at the improved six-direction threshold

For p=31 put g=the least field representative of multiplicative order six, and take C={(g^i,g^(−i)):0≤i<6}. Its six chord slopes are 1,5,6,25,26,30. For the projection give the origin multiplicity two and take the three-point orbits under (x,y)↦(g²x,g^(−2)y) through

    (1,13) (1,20) (1,23) (2,3) (2,6) (3,14) (3,22)
    (4,6) (6,3) (6,7) (6,22) (8,21) (8,25) (11,26)
    (12,15) (12,30) (16,9) (16,23) (17,1) (17,12).

Direct intercept counts give mass 62, maximum six on a line, and **exactly** the same six uniform slopes. Thus a common-mask descent even to five cannot be universal. Both test objects are in the same quotient coordinates. The projected multiplicities are at most two. Independent primal and dual coordinate choices in a single pencil do not remove this configuration. The new five-direction theorem concerns all pencils of one set simultaneously.

## A Boolean witness to the local obstruction for 2p

The double fiber in the earlier local examples can be removed. Let G={1,5,6,25,26,30} in F₃₁. Take the ordinary set

    {(0,0),(0,1)} ∪ (2G × {2,5,27,30}) ∪ (4G × {3,9,15,17,23,29}).

It has 62 distinct points. Counts of y−sx for s in G are all two. Counting all 32 line classes gives maximum six and no other uniform slope. The same G is the exact chord-slope set of the six-cap {(g,g⁻¹):g∈G}, since its slopes are −1/(gg′) for g≠g′. Thus injectivity of the quotient, the height-six bound, and a cap in the exact common mask all hold at once. Even the strengthened single-pencil test cannot force the all-prime terminal bound. The example has no asserted lift to a spectral pair. [Direct integer checks](verify.py)

## Exact finite slice lemmas over F₁₃

Each row gives an impossible **noncollinear** planar set with at least n points, at most k determined slopes and at most h on a line.

| k | n | h | literal masks after fixing a triangle |
|---:|---:|---:|---:|
|5|8|5|55|
|7|8|3|330|
|8|10|3|462|
|5|7|3|55|
|4|6|6|11|
|9|11|4|462|

Translate and apply an invertible linear map sending three noncollinear points to (0,0),(1,0),(0,1). A larger set contains an n-subset containing the triangle. Enlarge its direction mask to k slopes containing 0,∞,−1. This leaves binomial(11,k−3) choices, with overlaps harmless. For each choice retain precisely the off-triangle sites whose chords to the triangle are allowed. A Boolean variable selects each such site. Forbid every pair with forbidden slope. On each allowed line forbid all subsets of size h+1 minus its number of fixed triangle points. A totalizer enforces at least n−3 further sites. This is equivalent, in both directions, to feasibility in the normalized mask. Each individual instance has a checked DRAT and a second solver verdict. A separate recursive extension adds points in sorted order, checking slopes to earlier vertices and the multiplicities of these slopes. This gives the same exhaustive exclusions. Small positive instances use the same encoding. [Generator](certify.py) · [Point insertion search](slices.py)

## Exclusions of 104 and 117

Let m=8 or 9. Malikiosis §6 already restricts these cases to m parallel p-point layers. In particular one may start with either member in this form. The following argument applies to every orientation of its layers, since only the initial universal height and line bounds are needed. For each direction plane take at least eight points of a partner slice. Its line bound is ≤5, so these are noncollinear. The first finite lemma gives at least six directions on every projective line of U. Thus (1) yields a≤3 for both m=8 and m=9. Apply the second finite lemma to eight points on each partner slice again. Now each projective line meets U in at least **eight** points. Its upper bound is 13. [Parallel-plane reduction](https://doi.org/10.1007/s43670-023-00078-2)

Suppose a nonzero homogeneous polynomial of degree ten vanishes on U. A nonfactor projective line has at most ten zeros. There are at most ten factor lines, even with multiplicities ignored. For N=|U| and pencil sizes n, the preceding incidence identities give

    Σ(n−8)(n−10) = N²−239N+14640 ≤ 10(13−8)(13−10)=150.

The left side is ((2N−239)²+1439)/4 >150. This also excludes smaller positive degrees by multiplication by a linear form to reach degree ten. For j=1,…,10 the moment polynomial Σ_{x∈E}(v·x)^j vanishes on U by uniformity and the field power sums. Consequently it vanishes identically. The constant moment vanishes since 13 divides |E|. This is the incidence method of Ferguson–Iosevich, Lemma 8.5. [Preprint](https://arxiv.org/html/2610.30712v1)

For each normal v its counts n_t modulo 13 therefore annihilate 1,t,…,t^10. The Vandermonde rank is eleven. The evaluations of 1,t span the two-dimensional orthogonal space by the field power sums. A nonconstant affine profile takes all residues once, with 0 represented by 0 or 13, giving total 78 or 91. Otherwise the counts are uniformly m or lie entirely in {0,13}. For a secant of occupancy a, all 14 planes through it are nonempty. If t have occupancy m the pencil identity reads (13−m)t=13(14−m−a). It forces t=0 or 13, giving a=14−m or 1. Both contradict 2≤a≤13−m. This proves both exclusions. It rederives Proposition 13.1 of the preprint under the now-proved moment hypotheses.

There is a further restriction at m=6. If every pencil meets U in at least eight points, the same degree-ten argument holds. The only profiles are then uniform, six counts of 13, or the permutation of 0,…,12 (the zero cannot be lifted to 13). Set q(v)=Σ binomial(n_t,2) and k(v)=(q(v)−13 binomial(6,2))/13. The three values of k are respectively 0,21,7. But summing q counts each pair on exactly 14 projective normals, giving Σ k=6(169−6)/2=489, indivisible by seven. Thus each member at 78 must have a pencil with ≤7 uniform normals. The same conclusion at 52 follows directly from the previous secant contradiction with m=4.

## Projection criterion at 39 and 52

Fix a two-dimensional normal space and project E along its annihilator. The quotient multiplicity f has mass mp, with line counts equal to occupancies of planes upstairs. Choose k known uniform slopes including the vertical, and let s₁,…,s_L be the *remaining* slopes (some may also be uniform), L=p+1−k. Count the lines through each (x,y). For g_i(t) the mass on y−s_i x=t one has

    Σ_i g_i(y−s_i x)=m(L−1)+p f(x,y).                          (2)

Modulo p expand each profile in its unique reduced polynomial of degree <p. In each positive degree j the coefficients c_ij obey Σ_i c_ij s_i^r=0 for r=0,…,j by the binomial expansion. No binomial factor vanishes and equality on the grid implies polynomial equality in the indicated degree range. Vandermonde rank gives degree ≤L−2=d. If a degree-d term occurs, all its coefficients are λw_i for w_i=1/∏_{h≠i}(s_i−s_h) and λ≠0. The degree-(d−1) terms for d≥2 are w_i(A+B s_i). This follows from the leading coefficient in Lagrange interpolation of 1,X,…,X^(L−2) and the nullspace dimensions. Translating (x,y) shifts the ith argument by an affine function of s_i. Thus one translation kills every degree-(d−1) coefficient simultaneously when degree d occurs.

For p=13 and m=3 choose k=9, so d=3. Enumerating the centered coefficients of polynomials over F₁₃ gives the following entire list of nonconstant reduced profiles that can have integer sum 39 and counts in [0,13].

| Form | Allowed leading coefficients |
|---|---|
| 3+a t³ | 2,3,10,11 |
| 9+a t³ | 4,6,7,9 |

Every nonconstant polynomial of degree j≤3 has a unique translation killing its degree-(j−1) coefficient. To check the table, form the allowed coefficient tuples with this coefficient zero and leading coefficient nonzero. Evaluate at all 13 residues and include a tuple exactly when its least-residue sum can reach 39 by replacing some zero values by 13. This also checks the possible lifts of zeros in the presence of a full plane. The eight listed entries already sum to 39 before lifting. If any cubic occurs, all five profiles are simultaneously centered cubics by (2). The constant terms sum to 15+6r, 0≤r≤5. None equals 12 modulo 13 as (2) requires. Hence all profiles are constant modulo 13.

At m=4 take k=10, d=2. The analogous list consists of a t²+4 for nonzero square a, and a t²+8 for nonsquare a. There are no nonconstant linear cases. Again all have sum 52 without lifting. If a quadratic occurs, all four are simultaneously centered and the constant sum 16+4r, 0≤r≤4, cannot be 12 modulo 13.

In either case a profile constant modulo 13 is identically m or has exactly m entries of 13 and the other entries zero. If b profiles have the latter form, (2) yields b≡1 mod 13 and 0≤b≤L<13. Thus b=1 and f is the Boolean indicator of m parallel quotient lines. This proves injectivity on E and confinement to m parallel planes with normal in the chosen pencil. Conversely this projection has exactly 13 good slopes. [Source of the polynomial method, §§8–10](https://arxiv.org/html/2610.30712v1)

**Size 39.** Any ten-point slice determines at least nine directions by the third finite lemma and the line bound of three. It therefore puts the partner in three layers. We show that even a single three-layered member E is impossible. Each of its three slices contains 13 points and determines at least nine directions. Projecting B along the annihilator of the layer direction plane gives three full parallel lines injectively as above, with a layer normal orthogonal to the first layer normal. These *particular* B layers also have 13 points. To see the reciprocal injectivity in matching coordinates, observe directly that E cannot determine their normal: it is not uniform for B. Hence projection of E along the B layer normal is injective. In dual coordinates the two forms are therefore

    E={(x,f_s(x),s): s∈S, x∈F_p},   B={(u,t,g_t(u)): t∈T, u∈F_p},

with |S|=|T|=3. Each injective p-point layer fills all p first-coordinate values. These coordinate choices use a primal basis and its dual. The normal of E’s layers gives the third frequency axis, the B layer normal the second primal axis.

For completeness the three-layer unitary obstruction in Ferguson–Iosevich Lemma 10.2 works at every prime p>3 for these **reciprocal graph parametrizations**. Let ζ be a primitive p-th root. The blocks H_st of the character matrix are the p×p Fourier matrix multiplied on either side by diagonal unitary matrices, with entry ζ^(xu+t f_s(x)+s g_t(u)). For two distinct s,s′, block-row orthogonality gives Σ_t U_t=0 with U_t=H_st H_s′t* /p unitary over Q(ζ). Multiply by the inverse of the first to obtain I+X+Y=0. Unitarity gives X+X*=−I, hence X²+X+I=0. The cubic roots of unity generate a degree-two extension over Q(ζ) by the degree of Q(ζ_{3p}). This would make a p-dimensional vector space into a vector space over that quadratic extension, impossible for odd p. Thus both members have H≤9; ≥9 uniform normals also force the impossible layers, so K≤8.

**Moments at 39.** Every mixed moment of either member through degree five vanishes. If all projective lines meet the partner directions D in at least three points, a degree-five curve covering D would imply
Σ(n−3)(n−5)=N²−99N+2745 ≤ 5(8−3)(8−5)=75, whereas its minimum over the reals is 1179/4. Otherwise a line contains ≤2 directions. Every one of the 13 corresponding slices consists of exactly three collinear points (a triangle supplies three directions). At least seven triples are parallel. Their distinct locations in the quotient by this direction form a seven-set with line bound three by H≤9. The fourth finite lemma gives at least six quotient chord slopes. Above each of them there are at least six determined directions: the common triple direction and at least five cross differences between two triples, by Cauchy–Davenport on their three-element parameter sets in F₁₃. A degree-five form vanishing on D must then contain each of six distinct projective lines as factors. This is impossible. The moment conclusion follows as in the degree-ten proof. The argument adapts Lemma 10.7 of the 11-preprint.

The following example explains why a second projection is needed. There is even a Boolean quotient of mass 39, height ≤8, sharing its good directions with a nine-point slice of line bound three. An explicit profile tuple and the rotated slice are in verify.py. This is a local witness only.

For the residual size-39 problem, K≤8 also implies that some U-pencil has size at most four on each side: otherwise Σ(n−5)(n−8)=N²−169N+7320≤0, whose discriminant is −719. This gives a parallel slicing of the partner in which the union of all within-slice slopes lies in a fixed four-element mask. The fifth planar lemma bounds every slice of that family by five.

## At size 39 a seven- or eight-normal projection is compulsory

Suppose one member has all uniform pencils of size ≤6. Then its partner B has all direction pencils of size ≤6. If every direction pencil had at least three points, summing (n−3)(n−6) would give N²−113N+3294≤0, impossible since the discriminant is −407. The parallel slice argument in the moment proof now gives seven parallel triples in B. The plane bound for B improves to seven, since eight points with line bound three need eight directions (second finite lemma). Consequently the seven projected triple locations form a cap.

Any two of the parallel triples determine at most five cross directions. On writing their line parameters as three-element subsets A,B′ of F₁₃ this is |A−B′|≤5. Checking the 286² ordered pairs of triples shows that both are arithmetic progressions with the same step up to sign. One can also use the equality case of Cauchy–Davenport. The step up to sign is unique for a three-term progression in characteristic 13. Thus every triple has the form b_i+{−v,0,v} for a common v. Now compare two parallel chords of the projected centers. Writing the lifted chords as w and λw+μv gives
{−2,−1,0,1,2}={(μ+j)/λ : −2≤j≤2}. Indeed each side with [v] exhausts the six permitted directions in this plane. First and second moments give μ=0 and λ²=1, as 5 and 10 are field units. All parallel chords of the projected cap are equal up to sign, and their lifts also agree up to the same sign.

There is just one affine orbit of seven-caps in F₁₃² with this equal-chord property. A representative in order is

    (0,0),(1,0),(0,1),(1,1),(2,4),(2,5),(3,5).

To verify this small classification, normalize an ordered triangle. The 210 images of the displayed set obtained by choosing its ordered affine frames are distinct. The point insertion search finds exactly these 210 supports. The separate CNF uses at least seven points, no collinear triples, and at most one unsigned displacement per slope. Each pair of selected points forces its displacement variable. Each of the 210 supports supplies one clause forbidding its simultaneous selection. An unlisted seven-cap would still satisfy the formula. Its checked refutation and a second solver exclude that possibility. The unblocked formula accepts the representative, which embeds in a tiling graph by completing along a missing slope. [Orbit and height verifier](triples.py) · [Certificate generator](certify_triples.py)

Choose the vertical coordinate with v as unit. An affine shear sets the first three center heights to zero. The equal horizontal or vertical chord equations force the seven heights to be (0,0,0,0,h,h,h): use the horizontal edge between the third and fourth centers, the vertical edge between the fifth and sixth, and the horizontal edge between the sixth and seventh. For each h=0,…,12, the 21 lifted points give a pencil containing twelve directions. To reproduce the check, normalize every difference between centers i and j after adding kv vertically, k=−2,…,2, include [v], and take the maximum intersection with each of the 183 projective lines. It is 12 in every case. This contradicts the assumed six. Thus **both members have a pencil of seven or eight uniform normals**, in addition to the sparse pencil already proved. This is the 13-prime analogue of the seven/eight projection forcing step at 11, following the six-triple argument in Ferguson–Iosevich Lemma 10.5. [Primary source](https://arxiv.org/html/2610.30712v1)

## Exclusion of the entire cardinality 39

The preceding bounds give two small projection tests sufficient to finish. At 13 the group PGL₂ acts on the fourteen slopes. Enumerating all normalized invertible 2×2 matrices gives five orbits at each of k=7 and k=8. Every quotient with exactly k good slopes is tested at the representative of its orbit with vertical good. This change is an ordinary invertible planar coordinate change. Each remaining slope has a **nonconstant actual profile** since the good mask is exact. The heights below are strictly less than 13, so actual values are least residues.

1. At height ≤7 there is no quotient of mass 39 with exactly seven uniform slopes and fiber multiplicities 0,1,2,3.
2. At height ≤9 every such quotient with eight uniform slopes is affinely equivalent to one Boolean grid Q. Its good slopes are {0,1,2,3,4,5,6,∞}. Define Q by (2) with m=3 and bad slopes 7 through 12. In ascending order of degree the six profile coefficient tuples are

       (7,0,0,0,11), (5,0,12,0,10), (3,0,5,0,6),
       (3,0,4,0,7), (7,0,7,0,3), (3,0,11,0,2).

   Counting its points on lines shows that only slope 10 has a line of mass ≥8, that it has two lines of mass eight, and that no line has larger mass.

Here are details of the exhaustive finite lemmas. With L remaining slopes, every profile has degree ≤d=L−2 by (2). Enumerate its first d+1 values in [0,H], interpolate modulo 13, and test the resulting 13 least residues against the mass and height bounds. For each of the first two bad slopes keep only lexicographically least cyclic rotations. This is lossless: translation shifts the two arguments by independently specifiable offsets. For j=d down to 1, group each remaining domain by its coefficient of degree j. Choose L−j−1 free columns. Enumerate their values from these domains, and solve for the other j+1 coefficients by the invertible minor of the Vandermonde moment matrix. Retain exactly the branches with a matching value in every domain. At the constants take the Cartesian product of the remaining domains, test (2) at every point, and accept only integers f in [0,3]. Thus every admissible tuple occurs. In the eight-mask test block exactly the images of the displayed Q under mask-preserving linear maps and translations, using the least translation as a representative. The 12 accepted tuples before blocking all belong to this orbit; all other masks have zero. At seven slopes and height seven every count is zero.

The table CNF has a variable for each feasible joint coefficient prefix (higher-degree coefficients already fixed), a unit root and a clause requiring some child of each selected prefix. At degree zero there is one leaf per remaining tuple. A unary clause forbids a failed grid test or a specifically blocked affine image. This is a finite existential decision tree; a path exists exactly when an unblocked admissible grid exists. DRAT checks the resulting CNF. Completeness of the child tables and correctness of the leaf predicate are the generator's mathematical obligations. A second implementation enumerates centered monomial polynomials and uses weighted Lagrange interpolation instead of solving the sample and pivot systems. At the larger exploratory height nine, that method gives 228 normalized seven-slope models. Only the height-seven exclusion and the eight-slope classification enter the proof. [Certificate generator](certify_profiles.py) · [Separate enumeration](profiles.py) · [Affine orbit census](census.py)

Since each member has a seven- or eight-normal pencil, these tests imply **each member has an affine plane containing at least eight points**. Otherwise all its quotients have height ≤7, ruling out both alternatives. Choose a heavy plane of E, with normal v in the frequency space. It determines at least eight directions by the eight-point slice lemma. All these directions lie in U(B) on v's annihilator, and K≤8, hence projection of B along v is a copy of Q. In this quotient the heavy line family lifts to heavy planes of B containing the direction v. Their normal w in the primal space satisfies v(w)=0. An eight-point B slice forces E projected along w also to be a copy of Q. The original heavy E plane contains w and therefore maps to a heavy line in that copy. This shows that **the two projection axes annihilate one another and the heavy directions in both quotient charts are prescribed**. Both projections are injective by the Boolean classification.

Use identical affine charts on the two copies. Starting with the displayed Q, select (x,y) with (2x+10,2y+10) in Q, then take (x,s)=(x,y−10x). Use coordinates (u,t) from the same change on the partner. Lines s=constant and t=constant are the respective heavy families. In this chart the set of r for which u+r t takes each residue three times on Q is

    R = {0,2,3,4,5,8,10,11}.

Independent identifications of the two quotients do not assume an isometry. Indeed, up to translations, write primal points as a x+b s+w h, dual points as c u+d t+v k. Here v(a)=0, c(w)=0, v(w)=0, and d(w)≠0. Also c(a)≠0, since the pairing of ker(v)/⟨w⟩ and ann(w)/⟨v⟩ is nondegenerate. For two primal points at the same s their difference on the partner has variable part

    c(a) Δx u + [d(a) Δx + d(w) Δh] t.

Replace h globally by the invertible height coordinate z=(d(a)x+d(w)h)/c(a). All within-row slopes Δz/Δx must now belong to R, by the exact Fourier zero test on the partner quotient. This calculation absorbs the unknown relative scale and shear of the two charts. It preserves all line incidences and pencil bounds.

Just three parallel rows of the primal quotient give the contradiction. Their abscissas in the indicated order are

| s | abscissas |
|---:|---|
|11|0,1,2,4,5,6,7,12|
|1|1,2,3,4,9,10,11,12|
|10|0,1,6,8,11,12|

For each row set the first height temporarily to zero. Extend one abscissa at a time, requiring slopes in R and rejecting three earlier points with equal slope from the new one. This gives 3,3,68 anchored height lists respectively. A single global shear z↦z+A+Bs sets the anchors of the two eight-point rows to zero; all thirteen anchors on the third row must still be tested. For the nine combinations of the first two rows, compute their projective difference directions, retaining at most eight on each projective line. Three combinations survive. None of their 3·68·13 extensions passes. Hence even these 22 prescribed sites cannot be lifted consistently. [Exact verifier](lifts.py)

An independent height CNF selects a residue for each site, forbids disallowed within-row differences and within-row collinear quadruples, and forces every pair of selected heights to activate its projective difference direction. Each of the 183 direction pencils has cardinality at most eight. Only the first two anchors are fixed. Kissat's DRAT and a separate CaDiCaL run refute it; the two-row instance is satisfiable. The proof uses neither a central-symmetry assumption nor restrictions on the untested lower rows. It excludes both non-centrally-symmetric and centrally symmetric candidates. [CNF generator](certify_lift.py)

## The remaining cardinalities

**Size 52.** A slice of size ≥11 gives at least ten directions by the sixth finite lemma, hence forces four layers on the other side. Any four-layered member has p-point slices, so the same argument gives reciprocal four-layer graphs exactly as above. Consequently the remaining alternatives are reciprocal four-layer graphs, or both plane bounds ≤10 and both uniform pencil bounds ≤9. In either case each member has some uniform pencil of size at most seven by the degree-ten obstruction. Four block unitaries summing to zero do not give the quadratic equation used for three.

**Size 78.** If either member has a six-secant, its line pencil has at most three uniform normals by (1). In the corresponding parallel slices on the partner every determined direction belongs to those three. More generally, with at most four directions any noncollinear slice has size at most five by the fifth finite lemma, and a collinear slice has at most six. Total mass 78 forces all thirteen slices to be six-point lines, in at most four directions. Two of them are parallel. As above the cross differences of two six-point lines give at least eleven directions in addition to the common one. Twelve uniform normals in a pencil force the other member into six layers: (1) makes the projection Boolean, its Fourier support lies in at most two lines, and a Boolean function of the form u(x)+v(y) must depend on just one coordinate (subtract two unequal rows). This is the general parallel-plane criterion of Fallon–Mayeli–Villano. The partner also has a six-secant, so applying the same reasoning in reverse gives layers on both sides. This proof also applies if either D has a pencil of size at most four, since it first produces a six-secant. Thus outside the case with both members layered, both have line bound five and every D-pencil contains at least five directions. Each U has a pencil of size at most seven by the variance divisibility above. These alternatives have not been exhausted.

At size 78 one can also describe the nearly full pencils. With eleven known uniform slopes, L=3 in (2). All profiles modulo 13 are affine. If constant they give six parallel quotient lines as in the constant-profile argument. Otherwise the three leading coefficients are all nonzero. Each profile must be the least residues 0,…,12 because their sum is already 78. The three affine arguments have constant sum 12 modulo 13 by (2). Choosing two independent arguments as planar coordinates, the third is 12−x−y. Thus f equals one exactly where [x]+[y]>12, and zero elsewhere. An eleven-normal pencil therefore forces a Boolean triangular projection or six full lines, up to an affine change. This conditional result leaves the unrestricted size unresolved.
