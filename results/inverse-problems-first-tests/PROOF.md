# 1. The five-vertex counterexample and the finite correction

Write H for the missing-edge graph. Take H equal to a triangle on vertices 0,1,2 and two isolates 3,4. Its order is five and its three edges meet the bound with equality. Every double star plus an isolate is bipartite, whereas a triangle admits no two-coloring. Consequently Conjecture 5.5 explicitly predicts two here.

Let A be **any** permitted real symmetric matrix. If its spectrum is contained in {a,b}, orthogonal diagonalization gives A²=(a+b)A−abI (also valid with a=b). At the three distinct pairs of triangle vertices the right side vanishes. On the left the only potentially nonzero contributions are from indices 3 and 4. Thus the three vectors (Aᵢ₃,Aᵢ₄), i=0,1,2, are mutually orthogonal in the plane. Each has both coordinates nonzero. Three such vectors are linearly independent by taking inner products in a proposed dependence, contradicting dimension two.

Take the adjacency matrix of G plus diag(2,2,2,0,0). On zero-sum vectors on the first triple it acts by 2, and on the difference of the last two coordinates it acts by −1. On vectors constant on each part its matrix is [[2,2],[3,1]], with roots 4 and −1. Hence its characteristic polynomial is (x+1)²(x−2)²(x−4). This proves q=3 without invoking an earlier classification.

**Corrected theorem through order eight.** For 3≤n≤8 and |E(H)|≤n−2, q=3 precisely for a double star plus one isolated vertex or a triangle plus two isolated vertices. All other cases have q=2. Dropping n≤8 gives a candidate correction. The unrestricted bipartite version already follows from Barrett et al., Theorems 3.7 and 4.1.

| n | bipartite, decided by those theorems | triangle exception | other nonbipartite, projector certified |
|---:|---:|---:|---:|
| 3 | 2 | 0 | 0 |
| 4 | 4 | 0 | 0 |
| 5 | 7 | 1 | 0 |
| 6 | 15 | 0 | 3 |
| 7 | 29 | 0 | 11 |
| 8 | 65 | 0 | 35 |

These counts are up to isomorphism. Start with the empty graph and add each absent edge to each representative of the previous layer. Every nonempty graph has a predecessor by deletion. Canonicalize by ordering degree blocks decreasingly, minimizing the sorted edge list over *all* permutations within each block, and placing isolates last. The order n is kept separately. Test bipartiteness by all two-colorings. At n=4 this retains the empty pattern, one edge, two disjoint edges and two incident edges.

**Proof of each positive certificate.** Seek an n by r matrix U satisfying UᵀU=I and (UUᵀ)ᵢⱼ=0 on E(H). List the independent scalar equations F as the upper triangle of the column constraints followed by the designated row products. In projectors.json each record contains a rational center U₀ (numerators with common denominator 10¹⁴) and exactly as many free coordinate indices as equations. Fix the other coordinates at their center. Write J for this square derivative at U₀ and B for its inverse computed over the rationals. With ρ=10⁻⁷ the checker verifies

    ||B F(U₀)||∞ < ρ/2,       2nρ ||B||∞ < 1/2.

Each equation is a sum of at most n products. In a coordinate box of radius ρ the row sum of the absolute derivative change is at most 2nρ, counting repeated factors twice. Therefore x ↦ x−B F(x) contracts the closed box into itself. Its unique fixed point in that slice is a true zero. For each edge of G the verifier checks the center row product exceeds rρ(2 max|U₀|+ρ) in absolute value, the largest possible change there. Thus the resulting projector has exactly the prescribed off-diagonal support. Its rank r lies strictly between 0 and n, giving precisely the eigenvalues 0 and 1. Every eligible G has an edge, excluding scalar realizations. Floating-point least squares and pivoted QR only located the rational boxes.

**An unrestricted sufficient case from Nguyen's lemmas.** Suppose the union F of the cyclic connected components of H is noncomplete, and each of these components has a cycle of length other than four. Write k=e(F)−v(F). The tree components (isolates included) number T=n−e(H)+k≥k+2. Choose a spanning unicyclic subgraph in every cyclic component retaining the specified cycle. Nguyen Lemma 3.2 then gives a faithful, nonparallel, stress-free rank-three Gram representation. Add the k discarded edges by Lemma 3.3 and compress to the row span as in Lemma 3.4. The resulting rank r satisfies 3≤r≤k+3, so T≥r−1. Lemma 5.1 completes the frame using one isolate per tree, including its tight case since F is noncomplete. Lemma 6.1 restores the tree vertices by pendant extensions. This proves q=2 at arbitrary order under these extra hypotheses, conditional only on the cited preprint lemmas. It does not exhaust the boundary cases. [Nguyen, §§3–6](https://arxiv.org/html/2611.09111)

# 2. Projected Haar moments on two shells

We compute the Jacobian of real model polynomials after complexification and invertible changes of coordinates. The complexification of the degree-l harmonic space on the sphere is the spin-l representation, realized by binary forms of degree 2l under SU(2), whose center acts trivially. Use monomials X^(l+m)Y^(l−m). Rotations about the z-axis act by weight m (reversing the orientation throughout gives the same average). North-pole evaluation is, up to a nonzero scalar per degree, extraction of the middle coefficient: it is fixed by the stabilizing circle, which has a unique weight-zero line in the dual, and zonal harmonics have nonzero polar evaluation. Evaluating on the equator first rotates by a quarter turn, then varies the azimuth. In the spin representation the quarter turn substitutes (X+Y,−X+Y)/√2. Its common factor 2^(−l) and the scalar from polar evaluation can be absorbed in the input coordinates at degree l. Thus equatorial Fourier coordinate k is the sum, over l≥|k|, of the rotated weight-k coefficients times D(l,0,k;1,1), where

    D(l,k,m;c,s) = [X^(l+k)Y^(l−k)] (cX+sY)^(l+m) (−sX+cY)^(l−m).

This is an equivalent coordinate description of the source's restriction operator, including interference between degrees on the same shell. There is no l=0 input. The complexification of the real Fourier conjugacy form has independent coordinates at every m. The real form is Zariski dense, so a nonzero complex polynomial minor suffices.

Use Euler angles α,β,γ. Both azimuths are uniform and t=cos²(β/2) is uniform on [0,1], independently. Before multiplying output coordinates, the coefficient mapping input (s,l,m) to output (s,k) is

    exp(i k α) D(l,0,k;1,1) D(l,k,m;c,sin(β/2)) exp(i m γ),   c=cos(β/2).

Here the shell index s only selects a block. This expression comes directly from the two diagonal circle actions and the real rotation substitution between them. For degree d≤3 the α integral drops rows unless the output weights sum to zero. The γ integral keeps monomials with total input weight zero. Each product of surviving D terms has even total exponent of sin(β/2): in a single term its parity is m+k, by the binomial expansion. Its total degree in c and sin is even, so the c exponent is even too. It is therefore a polynomial in t of degree at most dF, after using sin²=1−t. Odd-exponent terms before the γ integration need no polynomial quadrature assertion.

All the remaining operations can be performed modulo p=65537. The γ integral is constant-term selection, implemented by averaging powers of a primitive N-th root, with N a power of two strictly greater than 3F dividing p−1. Integrate t^j by 1/(j+1). Take 3F+1 distinct field values t=c² from Pythagorean pairs c=(1−u²)/(1+u²), s=2u/(1+u²). Integrate the interpolating Lagrange polynomials to obtain weights. The checker tests every required monomial identity and the order of the root of unity. This computes the reduction of the characteristic-zero Haar polynomials: binomial coefficients are integral and the rational integrated coefficients have denominators prime to p. The finite-field nodes themselves need no real interpretation.

At each deterministic point (Python Random(4711), shell then l then increasing m), differentiate the rows of degrees 2 and 3 by the product rule. Pivots are recorded in the order discovered. Row elimination uses only previously chosen rows, so the product of pivots is the minor determinant in the recorded row and column order. minors.json gives both lists, with zero-based column indices in point order and each row a multiset of output indices ordered by shell then k. Dot products in int64 sum at most 2368 field products each for F≤12, and the three derivative terms stay below 3·2368·65536², well below 2⁶³. The binomial calculations and interpolation denominators use unbounded Python integers.

| F | coefficients | rank | minor mod 65537 |
|---:|---:|---:|---:|
| 6 | 96 | 93 | 61896 |
| 7 | 126 | 123 | 51009 |
| 8 | 160 | 157 | 4727 |
| 9 | 198 | 195 | 415 |
| 10 | 240 | 237 | 53863 |
| 11 | 286 | 283 | 45631 |
| 12 | 336 | 333 | 15528 |

The lifted minor is nonzero as a polynomial. For F≥2, two generic degree-one vectors already have trivial common stabilizer. Hence the invariant field has transcendence degree dim(V)−3, also an upper bound for the moment rank. Equality implies generic finite-list recovery by the source's Jacobian criterion, with its Proposition 4.15 extending two shells to more shells. For two shells the unprojected quadratic invariants are contained in the three entries of the shell Gram matrix per l (inequivalent irreducibles, each with a unique invariant pairing). The projected second moment is a linear image of the unprojected one. Thus its rank is at most 3F, strictly below 2F(F+2)−3 for F≥2, and first moments vanish. This also settles the degree-two side for the two shells tested. It gives no list size, numerical stability or all-bandlimit conclusion.

# 3. Four sites from radial distances

Enumerate unordered four-element subsets of the integer square [0,N]², weighting each subset once. For the edge order 01,02,03,12,13,23 let the six trial squared distances be (a,b,c,d,e,f). The doubled Gram matrix anchored at vertex 0 has diagonal (2a,2b,2c) and upper off-diagonal (a+b−d,a+c−e,b+c−f). Its determinant is the source's singularity test up to sign. Condition (1.5) tests assignments where the first and last trial edges come from incident input edges. There are 576 such edge-index assignments out of 720. The determinant is invariant under trial vertex relabeling (change the anchored difference basis by a unimodular transformation). It suffices to test the 30 orbits of the 720 permutations under vertex relabeling, marking an orbit eligible if *any* member has the required incidence. The reduction acts on indices and remains valid for repeated lengths.

For true ambiguity try *all* orbits. A competitor exists exactly when the word lies outside the original vertex-relabeling orbit, the determinant vanishes and all three principal 2 by 2 minors are nonnegative. All lengths are positive. These conditions give a positive semidefinite Gram matrix of rank at most two, hence real vectors in the plane realizing every assigned length, possibly collinear. Conversely every planar competitor yields such an assignment. Euclidean congruence including reflection is equivalent to equality of the complete labeled distances after relabeling. Competitors can lie outside the grid.

| grid | all subsets | six distinct | literal (1.5) failures, all | repeated or (1.5) fails | truly ambiguous, all | (1.5) fails among distinct | truly ambiguous among distinct |
|---|---:|---:|---:|---:|---:|---:|---:|
| 4×4 | 1,820 | 184 | 1,534 | 1,748 | 398 | 112 | 112 |
| 5×5 | 12,650 | 3,136 | 9,068 | 10,450 | 2,210 | 936 | 936 |
| 6×6 | 58,905 | 21,920 | 35,583 | 41,441 | 8,594 | 4,456 | 4,456 |
| 7×7 | 211,876 | 99,296 | 109,496 | 128,004 | 26,012 | 15,424 | 15,424 |

For example, (0,0),(0,1),(0,3),(2,4) gives (1,9,20,4,13,5). Its complete fiber modulo congruence has two classes. A representative of the other class is (0,0),(1,0),(4,2),(1,2), with edge word (1,20,5,13,4,9). Testing all 30 assignments yields just these two representatives.

The joint census finds exactly the same distinct-length subsets in the two failure columns at each tested side. This is a finite observation. The four points (0,0),(0,1),(0,3),(1,3) give (1,9,10,4,5,1). Despite the repeated 1, every eligible determinant is nonzero. The elementary witness checker tests all 576 directly, and Check.lean checks the entire assignment list. Thus the published §2 total cannot be the count for the literal (1.5) predicate alone. Its reported convention is reproduced by rejecting repeats as well. Theorem 1.3 assumes at least five points and is unaffected.

# 4a. Seven point sources

Assume seven centers in the same square as the specimen, no three centers collinear, and both specimens avoid every line through two centers. For the difference of their indicator functions to be nonzero, each point of either sign needs an opposite sign on its line to each center. Those seven lines are distinct, so at least seven points of each sign, fourteen in total, must survive. Starting with all sites, delete all sites on joining lines. In each center's pencil, whenever just one candidate remains on a line, its difference must be zero. Delete it and repeat. Fewer than fourteen possible support sites rules out a collision independently of convexity.

centers.py enumerates center subsets in increasing order. It skips a new center on an existing joining line (a forbidden triple). It prunes a prefix already leaving fewer than fourteen sites, since allowed sites can only decrease. At seven centers it performs the forced-zero reductions. Every branch closed for side 6 (638,852 size prunes, 17,468 full tuples entering reduction) and side 7 (6,133,379 size prunes, 9,095,664 full tuples entering reduction). Prune counts include partial tuples. Thus even arbitrary binary subsets with the stipulated avoidance are determined in these two boxes. The chapter's unrestricted seven-center question remains outside this result.

# 4b. The eight-vertex threshold row, and an extension

For a nonempty graph B define L(B) by adjoining two isolated vertices then a universal vertex. The same letter B below also denotes a real symmetric realization of the original block. Every realization of L(B) has the form

    A = [[D,v],[vᵀ,h]],   D = B ⊕ [d₁] ⊕ [d₂],

where every entry of v is nonzero. Suppose A has at most three distinct eigenvalues. Choose a monic annihilating cubic with x² coefficient −s by the spectral theorem (if necessary repeat roots). The top-left blocks of A² and A³ are D²+vvᵀ and D³+Dvvᵀ+vvᵀD+hvvᵀ. At a leaf j and original vertex i all powers of D have zero off-diagonal there. The cubic equation divided by vⱼ gives

    (Dv)ᵢ = (s−h−dⱼ)vᵢ.

Since B is nonempty and vᵢ≠0, subtraction gives d₁=d₂=d. The pair of leaves gives 2d+h=s. Thus Dv=dv. On span{(v,0),e_last} the symmetric matrix A has compression [[d,||v||],[||v||,h]], with two eigenvalues strictly bracketing d because its characteristic polynomial at d is negative. A nonzero vector on the two leaves orthogonal to v supplies eigenvalue d itself. So there are exactly three eigenvalues and d is the middle one. Every d-eigenvector of A has zero last coordinate by either leaf equation. Meanwhile D on v-perp has all its eigenvalues in the spectrum of A, and v itself has eigenvalue d for D. In particular B has spectrum in the same three-point set, and the restriction of v to B is a fully nonzero eigenvector at d.

Now the requested graph is L(L(K₂)). Applying the lemma outside gives a realization B of L(K₂) with a fully nonzero d-eigenvector. Applying it inside implies B has exactly three eigenvalues, hence the same three, and its middle eigenvectors vanish at its universal vertex. Contradiction. This excludes every candidate for the normalized cubic x(x−1)(x−t), t>1, including arbitrary unequal couplings and diagonals. More generally q(L(L(H)))≥4 for every nonempty graph H, by the same reasoning. In particular all connected threshold instances obtained in this way have equality by the published uniform upper bound.

For the exact upper witness on row 10, start with [[−1,1],[1,−1]], adjoin two zero diagonal isolates and border with (1,1,1,1) and diagonal zero. The resulting B has spectrum (−2,−2,0,0,2), and (1,1,1,1,2) is a 2-eigenvector. Append two diagonal-2 isolates and border with (1,1,1,1,2,1,1) and diagonal 5. The two-dimensional border changes one copy of 2 into 0 and 7. The full integer matrix in verify.py has the required support and exactly four eigenvalues. The lower bound is a paper proof.

For the neighboring published row 17, one can replay Example 3.2 exactly. Start with a three-leaf star, leaf diagonals −2,0,2, center diagonal zero, and squared edge weights 15/8,9/4,15/8. Its secular polynomial has roots −3,−1,1,3 by substitution (or residues), with all eigenvectors totally nonzero since no root is a leaf diagonal. Border along a unit −1 eigenvector with coupling norm 2 and new diagonal −1. The 2×2 block replaces −1 by −3 and 1, and the newly created 1 eigenvector is fully nonzero. Append two diagonal-1 isolates, extend that eigenvector by two nonzero entries, normalize and border along it with coupling norm √8 and new diagonal −1. The block replaces a 1 by −3 and 3. This realizes row 17 with three distinct eigenvalues, as the authors reported. The different inner graph explains why that construction cannot serve row 10.
