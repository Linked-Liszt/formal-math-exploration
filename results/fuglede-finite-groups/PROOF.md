# A 26-point spectral pair cannot exist in three dimensions over the field of 13 elements

Computer-assisted proof, pending independent mathematical review. All counts in the proof are integral. Sections 1, 2 and 4 adapt Fallon–Mayeli–Villano and Ferguson–Iosevich, especially the latter's proof at size 22. Section 3 supplies the finite statements at 13. Section 5 gives a pencil bound for arbitrary primes.

## 1. Plane pencils

Use the nondegenerate evaluation pairing of a three-space with its dual. A direction is a one-dimensional linear subspace. Write D(X) for secant directions and U(X) for normal directions in which every parallel plane has equal occupancy. Suppose (E,B) is a spectral pair of size 2p for a prime p≥5. A nonzero difference of frequencies gives a vanishing sum of p-th roots of unity. The integer polynomial whose coefficients are the occupancies has degree at most p−1. Divisibility by the minimal polynomial of a primitive p-th root makes every coefficient two. Orthogonality of the columns of the square character matrix implies orthogonality of the rows. Hence D(B)⊆U(E) and D(E)⊆U(B).

The p+1 planes through a line meeting E in a points have total occupancy 2p+pa. If their normals were all uniform, the sum would be 2(p+1), impossible. A plane with more than p points determines all p+1 directions in it, by partitioning it into p lines of any specified direction. Duality now bounds plane occupancies by p. For each direction v two elements of B have the same evaluation on v, since |B|>p. Their difference defines a uniform family of planes parallel to v. Thus lines parallel to v meet E in at most two points. Both members are caps (no three collinear).

If a projective line in the frequency space contains at least p−1 uniform normals, project E along its annihilator. On any fiber of multiplicity a the pencil count gives 2p+pa≤2(p−1)+2p, so a≤1. The resulting Boolean planar function has Fourier support in at most two lines through zero, since each uniform projection kills its nontrivial character line. In coordinates adapted to the two lines, Fourier inversion writes the function as u(x)+v(y). If two u values differ, the difference of the corresponding Boolean rows is constant and nonzero. Those rows are constant, hence v is constant. The other case gives the same conclusion with coordinates exchanged. Total mass 2p therefore places E in two parallel planes.

Two layers are impossible. Each contains p cap points, hence determines at least p directions by counting pairs (at most (p−1)/2 per direction). Their in-plane directions form exactly p directions because a full direction line is impossible. The preceding criterion puts B in two layers as well. Fix any one of the p directions of E in its layers. Each layer has (p−1)/2 disjoint pairs and one singleton in that direction. For a uniform normal annihilating that direction, each pair fills a two-point plane and the two singletons must be paired. Their difference crosses the layers, so it is independent of the pair direction. These two annihilation conditions specify at most one normal. The p corresponding projective lines in the dual form part of a pencil. The remaining pencil line contains at most p uniform normals. Thus |D(B)|≤|U(E)|≤2p. However the two slices of B, written S×{0} and T×{1}, determine p in-plane directions and |T−S| cross directions. If |T−S|≤p then all translates T−s coincide. T is invariant by a nonzero difference of S and its cardinality makes it a line, contradicting the cap condition.

Consequently each pencil has at most p−2 uniform directions. A p-point plane slice would force at least p uniform normals in one pencil on the other side, also impossible. We may start with common plane bound H=p−1.

## 2. The two finite tests on a single pencil

Fix a two-dimensional frequency subspace P. Project E to the plane dual to P, retaining multiplicity f∈{0,1,2}. Its mass is 2p. A normal in U(E)∩P determines a family of quotient lines all of mass two. Let M be the **exact** set of such line slopes and K=|M|. If a translate of P contains n points of B, its cap has every chord direction in U(E)∩P. In dual coordinates taking a normal to its kernel rotates the slope set by a projectivity, which can be applied to the entire cap. Explicitly, in dual coordinates J(a,b)=(−b,a) spans the kernel of the normal (a,b), and J sends every chord of the slice to the corresponding allowed line direction. Thus the *same* mask M must accommodate both the rotated cap and f. Every quotient line has mass at most H, the common ambient plane bound. Affine coordinate changes on the quotient induce all projectivities of the slope line; the corresponding contragredient change is available on the other side.

**Cap test.** A cap of size n needs at least ceil(binomial(n,2)/floor(n/2)) slopes. To test a mask, translate the first endpoint of a secant to zero and apply a scalar to place its other endpoint at (1,s) or (0,1). Enumerate all extensions in increasing order of the remaining point indices, requiring allowed pair directions and rejecting repeated directions from the inserted point. This covers every cap after normalization. The SAT version uses point variables, forbids bad differences and collinear triples, and enforces the size lower bound.

**Projection test.** Take infinity as a good direction. Put L=p+1−K and write the remaining slopes as s₁,…,s_L. For each such slope let gᵢ(t) be the integer mass of y−sᵢx=t. Adding the p+1 lines through a point counts all other points once and the point itself p+1 times. Removing the K uniform contributions gives

    Σᵢ gᵢ(y−sᵢx) = 2(L−1) + p f(x,y).

Write each gᵢ in its unique reduced polynomial representation modulo p, with monomial coefficients cᵢⱼ. For each j≥1 reduction of the displayed identity gives Σᵢ cᵢⱼ sᵢᵃ=0 for a=0,…,j. Indeed each variable degree is <p, so evaluation on the whole plane detects polynomial identities and the binomial coefficients of degree j are units. The Vandermonde matrix gives zero coefficients when j≥L−1. For 1≤j≤L−2 all solutions are

    cᵢⱼ = wᵢ Rⱼ(sᵢ),     wᵢ = 1 / ∏_{k≠i}(sᵢ−sₖ),     deg Rⱼ ≤ L−j−2.

Lagrange interpolation gives Σ wᵢsᵢᵇ=0 for b≤L−2 by comparing leading terms. This gives the stated kernel by dimension. The degree-zero equation is Σ cᵢ₀=2(L−1) modulo p.

Since H<p, each line mass is the unique least residue. Each bad profile is nonconstant, has degree at most L−2, maximum at most H, and integer sum 2p. A degree-e polynomial can be centered by translating its argument to kill the degree-(e−1) coefficient, since e and its leading coefficient are nonzero. Translating x,y induces shifts a+b sᵢ. Any prescribed two shifts at two distinct slopes can be attained simultaneously, even if the two profiles have different degrees. Center the first two profiles only.

Enumerate feasible coefficients from high degree down. At degree j, fix any L−1−j distinct coefficients; division by wᵢ uniquely interpolates Rⱼ and therefore fixes every other coefficient. Branch on every available value on the chosen slopes. At degree zero check the sum congruence and the integer identity at every quotient point, allowing exactly 0,p,2p above the constant term. This exhausts every projected multiset in the relaxation. Conversely these conditions suffice locally: summing the identity along a bad line recovers p times its prescribed profile after the constants cancel, and along a good line gives mass two.

## 3. Exhaustion at 13

The following rows are successive implications, on both sides of the spectral pair. Each row ranges over every field projectivity orbit of every mask of the indicated sizes. For a putative n-point slice, either the slice fails the cap test or its partner fails the projection test at the input H. A larger slice contains an n-point slice subset. The last row tests projections alone.

| Input H | n | K tested | Conclusion |
|---:|---:|---|---|
| 12 | 7 | 7 to 11 | H≤6 |
| 6 | 6 | 5 to 11 | H≤5 |
| 5 | 5 | 5 to 11 | H≤4 |
| 4 | — | 5 to 11 | K≤4 on every pencil |

In order K=5,…,11 the orbit counts are 3,5,5,5,3,3,1, respectively. They can be checked by partitioning all subsets of the fourteen slopes using the fractional linear transformations with nonzero determinant. For example at K=8 with H=12 some masks pass each separate test; using one mask for both tests matters. The generic descent is in verify.py. The certificate manifest lists the individual necessary-condition refutations; repeating a cap test at a larger n or a profile test at a smaller H only weakens the required exclusion. See NOTES.md for the representation of the CNFs.

## 4. The final geometric obstruction

Let C(p) denote the largest planar cap in which parallel chords have the same vector up to sign. For p≥5, suppose a size-2p spectral pair satisfies H≤4 and every uniform pencil on both sides has K≤4. Every projective line then meets D(E) in at most four points. Through any point of D(E) there are p+1 lines, so |D(E)|≤1+3(p+1).

Four coplanar points of E form a parallelogram. Their six pairs use at most four directions; the cap condition forces repeated directions to come from opposite edges, and two different repeated directions force a parallelogram. For a fixed determined direction d all secants thus have the same vector up to sign, by applying this fact to the four endpoints on any two parallel secants. Write the pairs as bᵢ,bᵢ+v with one common v. Project their bases along v. They are distinct and form a cap, because three collinear images would place six points in one plane.

For two parallel chords of the projected bases write their lifts as w and λw+μv with λ≠0. The secants at the ends of the first chord determine exactly the four available directions [v],[w],[w+v],[w−v] in their direction plane. Applying the same assertion to the second gives equality of the triples {μ/λ,(μ+1)/λ,(μ−1)/λ} and {0,1,−1}. Taking first and second power sums yields μ=0 and λ²=1. Thus the projected bases have the property defining C(p); at most C(p) secants have direction d. This proves the general conditional inequality

    p(2p−1) ≤ C(p) (3p+4).

To compute C(p), normalize a noncollinear triangle by an invertible affine change and extend a cap while keeping the unique unsigned chord vector for each used slope. The independent SAT formulation fixes the same triangle and assigns at most one length per slope. In a finite-slope direction the unsigned horizontal increment determines length, in the vertical direction use the vertical increment. Both checks exclude eight points at 13. Seven are attained by (0,0),(1,0),(0,1),(1,1),(2,4),(2,5),(3,5). At 11 the maximum is six.

At 13 the inequality would give 325≤7·43=301. This contradiction excludes every 26-point pair. At 11 the same descent gives 231≤6·37=222, recovering the published size-22 result. At 5 the cap test already gives H≤3. The six planes through a secant would then have at most 18 incidences rather than the required 20.

**Sharp dimension consequence.** A rank-r log-Hadamard matrix of order 2p over the field factors as dot products of two lists in r dimensions. Balanced row differences and dual orthogonality imply distinct rows and columns, so these lists are spectral partners. Conversely the dot-product matrix of a spectral pair in r dimensions has rank at most r. Embedding preserves all these products. The exclusion proves the rank is at least four at p=13, and the order-26 rank-four construction of Ferguson–Sothanaphan, Proposition 3.1, attains it. Thus four is the exact minimum dimension for this cardinality. More generally the least dimension for a 2p-point spectral set is either three or four at every odd prime: dimension two satisfies Fuglede, and 2p does not divide p². The published three-dimensional exclusions and the present result make the minimum four for p=3,5,7,11,13. [Dimension two](https://arxiv.org/abs/1505.00883) · [Construction](https://arxiv.org/html/1901.08734)

## 5. A uniform bound for any odd prime p≥5

**Theorem.** If a size-2p spectral pair exists, every projective line contains at most p−1−ceil((p−1)/4) uniform normals of either member. Every plane slice is a cap of size at most p−ceil((p−1)/4). This bound does not depend on a finite search.

Here is a range-sum argument. Let g be a nonconstant reduced polynomial of degree e whose least residues have integer sum kp, 1≤k<p. Form two multisets of field elements by assigning t multiplicity max([g(t)]−k,0) and max(k−[g(t)],0), respectively. They have disjoint support and the same positive size M. For 1≤j≤p−2−e, the power sums agree modulo p because Σ tʲ(g(t)−k)=0 by the degree bound. If M≤p−2−e, Newton's identities through M are invertible and give identical monic root polynomials for the two multisets. This is impossible. On the other hand every individual residue has at most e preimages. Counting deficits at 0,…,k−1 gives

    p−1−e ≤ M ≤ e k(k+1)/2.

At k=2 this yields 4e≥p−1. Apply Section 2 to a nonconstant bad profile after Section 1 has excluded a full plane. Every pencil has a good normal because the p parallel partner slices contain 2p points in total. There is a bad normal because the full pencil cannot be uniform. Thus e≤L−2=p−1−K and the asserted pencil bound follows. In an n-point planar cap, the n−1 chords from a single point have distinct directions. The same pencil bound for the partner gives the slice bound. For comparison, range sum p and the separate asymptotic question for kp are studied by Kiss, Markó, Nagy and Somlai. No priority is asserted for the elementary inequality. [Problem 5.2](https://arxiv.org/html/2311.06136)

For general p the unrestricted nonexistence of size 2p in dimension three remains a conjecture. Sections 2–4 give a sufficient finite criterion to exclude it; the orbit and feasibility conclusions of Section 3 are specific to 13.

## 6. Two previously excluded cardinalities in the frontier

The classical self-conjugate prime test for Butson–Hadamard determinants applies even without central symmetry. Suppose H is an N-by-N matrix of p-th roots of unity with orthogonal rows, and q≠p is a prime with qᵗ≡−1 mod p for some t. Then **the exponent of q in Nᴺ is even**. [De Launey, determinant nonexistence conditions](https://doi.org/10.1016/0378-3758(84)90062-4) · [Winterhof–Yayla–Ziegler, cyclotomic obstruction](https://arxiv.org/abs/1407.6548)

Indeed write R=ℤ[ζₚ] and α=det H. Orthogonality gives α·conj(α)=Nᴺ. The quotient R/qR is reduced because the cyclotomic polynomial divides Xᵖ−1, a square-free polynomial modulo q. Conjugation in this quotient agrees with the qᵗ-power map on ζₚ and hence on every element. If q divides the rational integer α·conj(α), then α^(1+qᵗ)=0 in the quotient. Reducedness gives α=qβ with β∈R, which removes exactly two powers of q from the right-hand side equation. Iteration proves the parity condition (R∩ℚ=ℤ).

For N=65, take q=5 since 5²≡−1 mod 13. For N=91, take q=7 since 7⁶≡−1 mod 13. Each exponent in Nᴺ is odd. Thus both sizes are impossible in every dimension over the field of 13 elements. Among the other odd candidates 39 and 117, the prime 3 has order three modulo 13. These exclusions are an application of the known determinant obstruction and are separate from the computational theorem at 26.
