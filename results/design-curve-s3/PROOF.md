# Lower bounds, orbit minimizers and edge-walk exclusions

All geometric conclusions below are paper proofs pending independent review. The 600-cell proof uses a finite exact enumeration. The numerical optimization plays no part in any proof.

## 1. Two Fourier spectra and their shifted correlations

Write D for the ambient Euclidean dimension. Parameterize by rescaled arclength on the circle of period 2π, use normalized Lebesgue measure, and put v=L/(2π). A nonconstant closed rectifiable curve has such a Lipschitz parameterization with speed v almost everywhere, also when portions are retraced. Write X for its position. The 3-design hypothesis gives E Xᵢ=0, E XᵢXⱼ=δᵢⱼ/D and E XᵢXⱼXₖ=0. Conversely these moments suffice by linearity and reflection and permutation invariance of the sphere.

Consider the functions Uᵢ=√D Xᵢ and Wᵢⱼ=√D XᵢXⱼ (ordered pairs). The U are orthonormal and orthogonal to all W. The W form a Bessel family of bound one. Indeed for any complex scalar test function f, sum over j in |⟨fXᵢ,Uⱼ⟩|², use Bessel, then sum over i and use |X|²=1. Thus the **combined** family has Bessel bound one: apply the W estimate to the projection of f off the U span. This is the degree-three instance of King and Mixon's construction in Theorem 4. [Primary source](https://arxiv.org/html/2607.15386#S2)

Let aₙ and bₙ be the sums of squared Fourier coefficients of the U and W families respectively, grouping signed frequencies ±n for n>0 and counting 0 once. Then

* a₀=0, b₀=1, aₙ,bₙ≥0 and aₙ+bₙ≤2 for n>0. The last inequality applies the combined bound to each unit Fourier character.
* Σaₙ=Σbₙ=D by Parseval and |X|=1.
* Σn²aₙ=Dv² and Σn²bₙ=2Dv². For the second identity differentiate X⊗X. The cross term vanishes because X·X′=0 almost everywhere.

For a shift τ let Z=X(t)·X(t+τ). By the Fourier translation rule and real-valuedness,
Σaₙ cos(nτ)=D E Z and Σbₙ cos(nτ)=D E Z². In particular, for any real y,
Σ(bₙ−2y aₙ)cos(nτ)+D y²≥0. This square inequality couples the two spectra even at nonzero lag. All sums used here converge absolutely by the mass and energy identities.

### A short hand-check on the improvement

For τ=π/3 the sum Σ(aₙ+bₙ)cos(nτ) is at least −D/4, since Z+Z²≥−1/4. In D=4 modify the spectral costs to n²−9 cos(nπ/3). For n=0,1,2,3,4,5 they are −9, −7/2, 17/2, 18, 41/2, 41/2. For n≥6 they are at least 27. The eight units of mass at capacities 1,2,2,… cost at least −9+2(−7/2+17/2+18)+41/2=115/2. Adding back the lag term gives 12v²≥115/2−9=97/2. Thus even this single shift improves 11/3 to 97/24 for v².

### Rational certificates for the stronger bounds

Choose h in (0,1/2), offsets α,β and a finite table (x,y,w) with |x|≤1, w≥0. Put Tₙ(x)=cos(n arccos x). Subtract from Dv² the nonnegative combination of the shifted square inequalities with multipliers w. Using the two energy identities and then the mass identities gives

    Dv² ≥ base + Σ(Aₙ aₙ+Bₙ bₙ)
    base = D(α+β−Σ w y²)
    Aₙ = (1−2h)n²−α+Σ 2y w Tₙ(x)
    Bₙ = h n²−β−Σ w Tₙ(x).

For n≥12 both costs are nonnegative whenever (1−2h)144≥α+Σ|2yw| and 144h≥β+Σw. For 1≤n<12, Aₙ aₙ+Bₙ bₙ≥2 min(0,Aₙ,Bₙ); at n=0 the contribution is exactly B₀. This proves a bound for the infinite spectra with a finite integer/rational calculation.

Here are the certificate inputs. All decimals terminate and denote exact rationals.

| D | h | α | β | (x, y, w) |
|---|---|---|---|---|
|4|.2477|6.4161|5.6716|(−1,−1/8,.3362), (1/2,−3/8,.95), (1/2,−1/4,.68), (7/12,−1/4,1.55)|
|6|.20366|16.58785|13.38648|(−1,0,.5014), (−11/12,0,.4782), (−2/3,0,.0314), (−7/12,0,.5474), (−1/4,0,1.09), (−1/6,0,.0932), (3/4,−3/8,.0984), (5/6,−1/8,6.979)|

Starting with T₀=1, T₁=x, use Tₙ₊₂=2xTₙ₊₁−Tₙ. The resulting lower bounds for v² are **1984254121/466560000 > 17/4** and **43589327101903/4534963200000 > 48/5**, respectively. Both tables pass the uniform tail test. The Python verifier evaluates these exact expressions. The Lean file independently checks the rational inequalities, tail tests and the finite mass estimate, taking the analytic estimate with the tail dropped as hypothesis. The geometric and Fourier reductions are on paper.

## 2. Complete one-parameter subgroup orbits and their concatenations

In every D=2k, the conjectured minimizer is unique within finite concatenations of positive-length complete closed SO(D) orbits based at one common point p. Each piece may have its own generator, period, orientation and number of traversals. With that piece rescaled to a period of 2π, the rotation-plane normal form gives

    p·X(t) = c₀ + Σ_{n∈F} cₙ cos(nt),

where c₀ is the squared fixed component of p, the positive coefficients are sums of squared plane radii at equal absolute frequencies, and c₀+Σcₙ=1. Closure at p forces all active frequencies to be integers after the rescaling. Speed on each piece is constant. Thus expectations on the concatenation are positive length-weighted averages of piecewise time expectations.

The first moment in direction p is zero, so each c₀ vanishes. With at most k distinct positive frequencies on each piece, its second moment in direction p is Σcₙ²/2≥1/(2k). The design second moment equals this minimum. Each piece must therefore use k distinct frequencies in k planes, with cₙ=1/k. Its third moment in direction p is a sum of nonnegative terms, by expanding each cosine in characters with positive coefficients. A relation a+b=c among frequencies (allowing a=b) makes the constant coefficient strictly positive. The third moment of the whole curve vanishes, so each piece's frequency set is sum-free.

Order one such set as n₁<⋯<nₖ. For the first j frequencies S with maximum m=nⱼ, the j integers in m−S and the j in S are disjoint in [0,m], since intersection would give a sum to m. Thus nⱼ≥2j−1. Each piece has squared rescaled speed Σnⱼ²/k and length at least 2π√(Σ(2j−1)²/k). Equality of the total length forces just one positive-length piece and all nⱼ=2j−1. Plane rotations, reflections and permutations give the stated isometry. Conversely the odd-frequency candidate has antipodal halves, orthogonal trigonometric coordinates, and constant speed, so is a 3-design. In particular the restricted minima for k=2,3 are 2π√5 and 2π√(35/3).

## 3. Finite symmetry without assuming an order of traversal

For constant speed with X(t+π)=−X(t), all coordinate functions use only odd frequencies. The orthonormal Uᵢ have total energy at least the sum of the D smallest odd-mode eigenvalues with multiplicity, by the capacity-one argument of §1 applied to signed frequencies. For D=2k this is 2Σ(2j−1)². Equality forces their span to equal the first k odd frequency pairs. An orthogonal basis change then gives precisely the candidate.

On S³ this also excludes a shorter edge walk with antipodally paired multiplicities in any finite embedded graph on which the antipodal map freely pairs vertices and edges. Project onto the quotient graph, keeping one edge per paired copy. It is connected and the degree of a quotient vertex equals the even degree of either lift. Lift an Euler circuit of this quotient. If the lift ends at the negative of its start, follow it by its antipode to obtain the same arclength measure with the half-period symmetry just proved. Otherwise it and its antipode are closed loops of length L/2. Each has second moment I/4 since their second moments agree. Its four orthonormal coordinate functions (scaled by two) obey the trace bound with frequencies 0,1,−1,2, of squared costs 0,1,1,4. Therefore 4(L/(4π))²≥6, i.e. L≥4π√(3/2)>2π√5. This treats, for example, graph walks invariant as edge measures under the quaternion group acting on the left. Partial arcs not paired as edges fall outside this graph argument.

## 4. Exact equilateral arc restrictions

Let x,y be algebraic unit endpoints with common dot c, −1<c<1, and let δ=arccos c. Use the unit vectors m=(x+y)/√(2+2c), t=(y−x)/√(2−2c). The minor arc is m cos s+t sin s for |s|≤δ/2. Put P=mmᵀ+ttᵀ, H=mmᵀ−ttᵀ. Its unnormalized second integral is (δP+sin δ H)/2. Exact isotropy of N edges in S³ gives δ(ΣP−NI/2)+sin δ ΣH=0. The matrices have algebraic entries and sin δ is nonzero algebraic. For the 24- and 600-cell, δ is a nonzero rational multiple of π, hence transcendental. More generally for any such algebraic endpoints δ is transcendental by Hermite–Lindemann, since exp(iδ) is algebraic. Separate the two terms entrywise. From xxᵀ+yyᵀ=P+cH and xyᵀ+yxᵀ=cP+H one obtains

    Σ(xxᵀ+yyᵀ)=NI/2,       Σ(xyᵀ+yxᵀ)=cNI/2.                   (1)

Thus the empirical covariance of the N vertex visits is I/4. The first arc moment is a common positive multiple of x+y. In direction p write a=p·x, b=p·y. The integral of the cube is a common positive multiple of

    (2+c)(a³+b³)+3ab(a+b).                                           (2)

Indeed the cos³ integral is 2(sin(δ/2)−sin³(δ/2)/3), and the cos sin² integral is 2sin³(δ/2)/3. Substitution of p·m and p·t yields (2).

For an improving walk with edge length π/q, §1 gives 17 q² < N² < 20 q². The integer possibilities for q=2,3,5 are respectively none, 13, and 21 or 22.

* **16-cell.** q=2, so the integer-length test suffices.
* **24-cell.** q=3. Each squared coordinate of a vertex visit is 0 or 1/2 in the two-signed-coordinate realization. By (1) their sum along one coordinate is N/4, forcing even N.
* **Tesseract.** q=3, and its bipartite graph admits only even closed walks.
* **Regular 4-simplex.** The zero first moment forces equal visit counts at its five vertices, by their sole linear dependence. Its edge angle lies strictly between π/2 and 2π/3 since c=−1/4. Five edges are too short and ten already exceed the candidate.
* **600-cell.** q=5 and c=φ/2, φ=(1+√5)/2. Twice each vertex has coordinates in ℤ[φ]. On one coordinate (1) gives 2Σ(2xᵢ)(2yᵢ)=Nφ, so N is even by coefficient comparison in the basis 1,φ. Only N=22 remains.

### The 22-edge 600-cell enumeration

Twice the 120 unit vertices are the permutations of (±2,0,0,0), the 16 sign vectors, and the even permutations with arbitrary signs of (0,1,φ,φ−1). Join vertices whose unit dot is φ/2. These are the usual 600-cell coordinates, up to coordinate ordering. The verifier constructs all 120 vertices and all 720 edges. [Coordinate construction](https://doi.org/10.1090/noti2685)

Take a visited vertex p as projection axis and start the cyclic indexing at its visit. The scalar labels u=2p·x and w=2p·y are in ℤ[φ]. For an oriented edge record the four **symmetric** defects

    (u+w, u²+w²−2, 2uw−φ, (4+φ)(u³+w³)+6uw(u+w)).

Their sums must all vanish by the first moment, (1) and (2). Any radial word starts at 2 and may use only transitions observed in the graph. The verifier unions allowed transitions over every p, so possible spurious transitions can only enlarge the search.

1. From radial label 2, enumerate reachable (last label, cumulative defect) pairs for 11 steps. Each defect is eight integers. A completed 22-step word consists of one half followed by a reversed half with the same last label and opposite defect.
2. Of 141760 eleven-step states, 108 pass this necessary and sufficient matching test for the scalar transition model. Backward filtering and listing the actual half-words returns 472 half-words, giving 1298 ordered full words (with the final return to 2 implicit).
3. Grow an actual graph walk one vertex at a time, trying every neighbor including the previous vertex. At each visited index s, keep all full radial words whose labels at every observed offset (j−s mod 22) equal twice the dot of vertices s and j. If any index has no word left, this prefix cannot occur in a solution. All 120 starting vertices are tested. The exact surviving prefix counts for one through seven vertices are **120, 1440, 8640, 30240, 37440, 15840, 0**.

Every putative cyclic solution supplies a valid full radial word at each visit. A contradiction after seven vertices rules out all 22-edge walks, including walks with repeated vertices, edges or immediate reversals. The enumeration concerns full nearest-neighbor minor arcs.

## 5. Exact rounding obstruction for cyclic polygons

The successful numerical solutions close to the conjectured length suggest rounding to one finite SO(4) orbit with two rotation planes and a fixed generator per step. For such an orbit with algebraic vertices, equations (1) prevent even a 2-design. Indeed, taking each plane's trace in the first equation forces squared plane radius 1/2. Taking that trace in the second then forces the cosine of each plane's rotation angle to equal c. The generating rotation consequently satisfies G²−2cG+I=0 (also with reversed rotation signs). The whole orbit spans at most two dimensions, contradicting (1). The argument also covers rotation angles 0 and π. Thus snapping the sampled orbit to algebraic radii and roots of unity cannot produce a polygon witness in this family. With continuous circular subgroup interpolation instead, rounding to the frequencies 1 and 3 and equal radii gives exactly the conjectured smooth curve.
