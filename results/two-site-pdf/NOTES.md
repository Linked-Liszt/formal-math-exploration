# Source and prior-resolution checks

Checked 2026-11-25. In §III and Appendix B the annealing search ties the two cells together, fixes density at one, and varies fractional coordinates independently on [0,1). The deformable planar cell has |b|/|a| ∈ [1,5] and (a·b)/|a|² ∈ [0,1/2]. Fixed symmetric cells are also tested. The first objective compares histograms in bins of width 0.1ρ^(−1/d) out to twice the longest cell diagonal, with parameters (c,α)=(30,0.1) for deformable cells or (10,0.5) for fixed ones. The acceptance criterion is zero histogram discrepancy and geometric distance ξ>0.5. BFGS then refines until the sum of squared differences of the first 5^d n² ordered distances is below 10⁻⁸ (100 distances for d=n=2). The planar plots use 0.05ρ^(−1/2) bins. These are optimization parameters, not a grid exhaustion. I found no count of independent unsuccessful two-site trajectories. [Methods and tables](https://arxiv.org/html/2502.02819v1#S3).

For n=3 the authors report the Fig. 3 oblique p2/p2 pair and the Fig. 4 hexagonal-cell cmm/p3m1 (chains versus triangular clusters), square pm/pm and pgg/pmm pairs. The caption calls the last cell rhombic, the text calls it rectangular. §IV.D illustrates its all-distance argument for that last pair and says it applies to the others. I did not independently certify their multiplicities. The same section leaves the 3D two-site numerical pair uncertified. [Figures, Table III and Theorem 1](https://arxiv.org/html/2502.02819v1#S4).

A planar Bravais lattice is determined up to isometry by its radial length multiset with multiplicities. The flat-torus Laplace spectrum measures the dual lattice, and passing to the dual preserves the uniqueness conclusion. For a common L one can subtract Θ_L to compare shifted series. For different L only the sums are supplied, so the lattice theorem cannot be applied separately. Translated-theta extremum problems study a different question. [Kurlin on planar lattices](https://doi.org/10.1007/s10208-022-09601-8), [Bétermin and Petrache on translated theta functions](https://arxiv.org/abs/1607.08716).

Searched by title plus citing-paper, isospectral two-particle crystal, planar counterexample, shifted-lattice theta, torus, Patterson cyclotomic, and pointwise-distance terms. OpenAlex returned zero citing records for the journal DOI. That is a coverage limitation. Patterson studies vector-difference homometry, a stronger condition. On a fixed lattice a two-point motif has off-diagonal differences ±v modulo L, so these vector data recover it. Widdowson and Kurlin prove generic PDD results. Here the two site rows are identical by inversion, so assumptions requiring distinguishable or generic rows need checking, and generic results do not prove this universal statement. Their higher-order invariants use additional data. Local keyword searches of both .scratch/sc/CONTENTS.md and .scratch/sc/README.md for homometry, isospectrality, shifted lattices, crystals, Patterson and theta series found no entry on this conjecture. No resolution located, priority unconfirmed. [OpenAlex citation query](https://api.openalex.org/works?filter=cites:W4404280699), [Patterson](https://doi.org/10.1103/PhysRev.65.195), [PDD](https://arxiv.org/abs/2108.04798), [higher-order distributions](https://doi.org/10.1007/s40314-026-03905-z).

## Proposed proof for arbitrary real planar lattices and offsets

This is a mathematical argument for the requested two-genuine-site exclusion, pending independent review. The finite search is logically separate. Throughout, an angle is taken modulo 2π, and a “length” used as a shell index means a **squared** length.

### 1. Recovering reciprocal shell weights

Write Λ=L* in the convention k·x ∈ ℤ for k∈Λ and x∈L, and let φ(k)=2πk·v. Poisson summation of the two Gaussians gives, for τ>0,

    Σ_t N(t) exp(−πτt)
        = (τ area(L))⁻¹ Σ_{k∈Λ} (1+cos φ(k)) exp(−π|k|²/τ).

Inversion symmetry of Λ cancels the imaginary part. Equal N gives equal direct cell areas by density, hence equal reciprocal cell areas and equal reciprocal shell sums W(t)=Σ_{|k|²=t}(1+cos φ(k)). Uniqueness of the coefficients follows by taking the smallest index of disagreement, multiplying by the corresponding exponential and letting 1/τ tend to infinity. The Gaussian tails converge absolutely. Each antipodal pair contributes 2(1+cos φ), a number in [0,4]. Call a vector visible if this contribution is positive. The sole extinction phase is π. In any reciprocal basis the two basis phases cannot both belong to {0,π}, because that would imply 2v∈L.

### 2. Determining an unknown reciprocal lattice

Apply the same rescaling to both reciprocal lattices so their first positive visible length is 1. Let k>0 denote their common rescaled covolume. Two independent steps below recover the lattice shape and then the phase character.

**Two possible horizontal spacings.** Choose a visible vector of length 1. If there is a visible *primitive* such vector, take it horizontal (case P). Otherwise any such vector is twice a primitive vector: for every primitive direction at least one of its first two multiples is visible. Take that primitive vector horizontal (case D). Complete the horizontal primitive vector to a basis, subtract a horizontal multiple, and allow reflection. The two basis vectors then have coordinates

    P: (1,0), (s,k),       0≤s≤1/2;
    D: (1/2,0), (z,2k),    0≤z≤1/4.

Write (i,j) for coefficients in these bases. In D the horizontal primitive phase is π. The other basis phase belongs to neither 0 nor π, so every j=1 vector is visible. Its least squared length h=4k²+z² is strictly greater than 1: a j=1 vector is primitive and D has no visible primitive unit vector. In particular k²≥15/64. Rows with |j|≥2 have length at least 16k²>h. After subtracting the horizontal row, whose pair weights are 4 at positive integer squares and zero elsewhere, the first shell determines h and hence z. This settles D versus D.

**P versus P, when k²>1/3.** In I=[k²,k²+1], all nonhorizontal vectors have |j|=1. At least one of (0,1), (−1,1) is visible, since extinction of both would give horizontal phase 0 and second phase π. Both their lengths lie in I. For *any* nonhorizontal shell t in I, the distance from √(t−k²) to the nearest integer is s. If the observed support in I contains a number other than an integer square, use it. Otherwise use its unique positive integer square: there is room for at most one, and a visible row-one vector must occur there. Thus both lattices have the same s.

**P versus P, when k²≤1/3.** The vector (0,1) has length k²+s²<1, so its phase is π. Write X for the horizontal phase. Genuineness gives X∉{0,π}. The following two vectors are visible:

    (−1,1): E(s)=k²+(1−s)² ≥1,    pair weight 2(1−cos X)∈(0,4);
    (0,2):  F(s)=4(k²+s²) ≥1,     pair weight 4.

In particular s≤1−√(2/3)<1/5, k²≥2s−s², and k²≥1/4−s²>1/8. Below or at k²+1, rows |j|≥3 are absent. In rows |j|=2 only the pair ±(0,2) can enter, since 4k²+(1−2s)²>k²+1 (use k²≥2s−s², and k>0 when s=0). In rows |j|=1 the next possible length after E is k²+(1+s)²≥k²+1, with equality only at s=0.

Suppose s₁<s₂. Then E₂<E₁≤k²+1 and F₁<F₂. If E₂>1, the only way the first lattice can supply it is F₁=E₂. Its pair weight is 4, while the second lattice has only the E₂ pair there, with weight strictly below 4. If E₂=1, the second lattice has horizontal and E₂ weights summing to 4, plus 4 if F₂=1. In the first lattice the weight at 1 is strictly between 0 and 4, plus 4 if F₁=1. These cannot agree.

**P versus D.** D has total weight exactly 4 at 1. Let X be the phase of the horizontal primitive unit vector in P. If X=0, all row-one vectors are visible (the other basis phase is neither 0 nor π). Their minimum k²+s²≥1 implies k²≥3/4. The horizontal rows of P and D have identical weights, yet P has residual mass at k²+s²<4k² and D has none. X=π is excluded by visibility. Hence X∉{0,π}, and additional visible pairs in P must bring its unit-shell weight up to 4.

All these additional pairs have |j|=1. Indeed, k²≥15/64 excludes |j|≥3. For |j|=2, an even horizontal coefficient gives a nonprimitive unit vector, necessarily twice an extinguished vector and thus contributing 4 by itself. An odd horizontal coefficient requires |i+2s|≤1/4 and k²≤1/4, so s≥3/8. Both (0,1) and (−1,1) then have length strictly below 1, which forces X=0 by extinction of both. This exhausts the possibilities.

The possible extra unit directions are b=(s,k) and b−u, where u=(1,0), up to sign. If both have length 1 then s=1/2 and k²=3/4. In that case total weight 4 gives 1+cos X+cos Y+cos(Y−X)=0, where Y is the phase of b. The left side is 4 cos(X/2)cos(Y/2)cos((Y−X)/2); at least one pair is extinct. Thus, in every case, exactly two visible unit pairs remain. Take p=u and pick q from the other unit pair. They form a basis since the nonhorizontal one has |j|=1. Their cosines sum to zero; choosing the sign of q gives φ(p+q)=π. Set C=|p+q|². In the new basis p,p+q the norm and phases are

    Q(i,j)=i²+Cij+Cj²=(1−C/4)i²+C(j+i/2)²,
    φ(i,j)=iX+jπ,       k²=C−C²/4.

The two unit pairs supply weight 4. The pair (0,2) has length 4C and weight 4, and (2,−1) has length 4−C and positive weight 2(1−cos 2X). Neither length can be ≤1, since that would contradict first visibility or add mass to the already full shell. Hence 1/4<C<3. In D the first nonhorizontal length is h=4C−C²+z².

* For 1<C<3, the length 4−C lies strictly between 1 and 3 and is below h, since h−(4−C)=(C−1)(4−C)+z². D has no such shell.
* For C=1, P has weight strictly greater than 4 at 3: the pairs (1,1),(1,−2) supply 4 together and (2,−1) adds positive weight. D has h≥3, and equality requires z=0, giving a single antipodal pair at 3 with weight below 4.
* For 1/4<C<1, one has 1<h<4C<4 because z²≤1/16<C². In P the first visible shell after 1 is the smaller of 4C and 1+2C. This follows directly from the completed square: |i|≥2 gives at least 4−C>1+2C; i=0 gives only even j visible; for i=1 the first two lengths are 1 and 1+2C. Therefore equality requires h=1+2C. At that shell the two P pairs (1,1),(1,−2) supply weight 4 together. For z<1/4 the shortest nonhorizontal D pair is unique and contributes strictly less than 4. For z=1/4 the equation h=1+2C forces C=3/4. Now P has a positive shell at 4−C=13/4. In D the horizontal visible lengths are integer squares, the row-one lengths are 5/2+i(i+1)/4 for integral i, and higher rows have length ≥39/4. None equals 13/4.

This rules out P versus D. Consequently the reciprocal lattices, and therefore their dual direct lattices, are isometric.

### 3. Determining the offset on the recovered lattice

Align the lattices. Subtract the known constant contribution 1 per reciprocal vector from W. The data now give the sum of cosines on every reciprocal shell. Choose a Gauss-reduced reciprocal basis a,b and write

    A=|a|², B=2a·b, C=|b|²,   0≤B≤A≤C;
    X=φ(a), Y=φ(b).

The form is Ai²+Bij+Cj². A reciprocal lattice symmetry acts on the phases by its basis substitution (or inverse). It induces an isometry on the direct lattice. Recovering X,Y up to these substitutions recovers v modulo L up to isometry.

* **A<C and B<A.** The A shell gives cos X. On the C shell subtract horizontal multiples, whose cosines are now known, leaving cos Y from ±b. When B=0 independent coordinate reflections are symmetries and these cosines suffice. When B>0 use the shell C+A−B to recover cos(Y−X) from ±(b−a) after subtracting horizontal terms. Indeed |j|≥2 gives at least 4C−B²/A>C+A−B, and on rows |j|=1 the two stated pairs are successive minima. The three cosines fix the relative sine signs; the simultaneous sign change is inversion. If one sine vanishes its sign is immaterial.
* **A<C and B=A.** Recover cos X as above and choose a representative X using inversion. At C, subtract horizontal terms; the two remaining pairs give cos Y+cos(Y−X)=2cos(X/2)cos(Y−X/2), up to the known common factor 2. For X≠π this determines Y up to Y↦X−Y, induced by the reflection fixing a and sending b to a−b. For X=π, all odd j rows cancel on every shell by i↦−i−j. The shortest |j|=2 shell, 4C−A, then gives cos(2Y−X) after removal of horizontal terms; the minimizers are ±(−1,2) and higher even rows are longer. Thus Y is known up to sign and addition of π. Inversion and the same reflection generate both ambiguities at X=π.
* **A=C, 0<B<A.** The first shell gives cos X+cos Y. The shells 2A−B and 2A+B give cos(X−Y) and cos(X+Y). No coordinate of absolute value ≥2 enters them, by the bound 4A−B²/A>3A in either coordinate. These values give the product cos X cos Y, hence the unordered pair of cosines and the relative sine signs. Coordinate swap and inversion are symmetries.
* **A=C, B=0.** The first shell gives cos X+cos Y and the diagonal shell gives cos X cos Y after division by 4. The square allows coordinate swaps and independent sign changes.
* **A=C=B.** The three reciprocal vectors a,b−a,−b form an equilateral triple summing to zero. Write their phases u,v,w and let Z=e^(iu)+e^(iv)+e^(iw). The A shell gives Re Z; the 3A shell consists of the six ordered differences of the triple and gives |Z|²−3. Thus Z is known up to conjugation. The three unit complex numbers have product one and are the roots, with multiplicities, of T³−ZT²+conjugate(Z)T−1. Permuting the triple acts by lattice symmetries and conjugation by inversion.

These cases cover all positive definite binary Euclidean lattices, with no arithmetic assumption on their entries or on v. Together with section 2 this gives the proposed exclusion. The point for independent review is the recovery of the unknown lattice in section 2, in particular the contribution of extinct reciprocal directions. No finite-prefix theta identity or Sturm bound is used.

## Exact finite search

The broad run used every primitive integral form Q(x,y)=ax²+bxy+cy² with 1≤a≤c≤32, 0≤b≤a, gcd(a,b,c)=1. These are reduced Gram matrices with off-diagonal entry b/2; primitivity quotients out rational rescaling. We used all torus points (p/m,q/m), 0≤p,q<m, gcd(p,q,m)=1, for **each exact order m=3,…,18**. Order one collapses to a single coset, and order two gives a Bravais lattice. Rectangular and centered-rectangular examples and arbitrary reduced oblique forms inside the box are included. There was no restriction on the class number. We removed inversion, rectangular sign reflection when b=0, the reflection (p,q)↦(−p−q,q) when b=a, and the swap when a=c, taking their generated orbits. Each transformation preserves the form. Missing an isometry could only leave extra comparisons.

Write 4ac−b²=d h² with d squarefree. Use Q/h for squared length, giving every form within a group area √d/2. Compare *different* shapes and orders in each group, with a common integer grid whose denominator is lcm(h in group) times lcm(1,…,18)². Different d cannot match after rescaling to equal area: a nonzero shell has positive rational squared length in these units; the relative squared-length scale required to equalize areas in different square classes is irrational. For every member of a group the inclusive cutoff is t≤128⌈√d⌉ in units Q/h (at least 256 cell areas in squared-length units). The self term is included on both sides.

For each pattern, bucket by the total count and sum of all squared distances through that cutoff, on the common grid. These are exact functions of the entire prefix; differing keys exclude equality of the prefix. The code sums a quadratic progression along each horizontal row, bounding y and then x by the identity 4aQ=(2ax+by)²+(4ac−b²)y². For each tied bucket it enumerates the complete shell histograms and compares them, including multiplicities. No digest or floating tolerance decides equality. The search keeps only one square class in memory. The independent small box checks exercise row endpoints, negative coordinates and moment arithmetic.

| Integral height | Exact orders | Forms | Square classes | Patterns after symmetry | Tied moment buckets | Tied pairs | Equal shell prefixes |
|---|---|---:|---:|---:|---:|---:|---:|
| 10 | 3–12 | 204 | 88 | 43,287 | 37 | 37 | 0 |
| 32 | 3–18 | 5,238 | 1,062 | 4,153,437 | 2,707 | 2,735 | 0 |

All 2,735 filter collisions in the broad run separated on individual shells within the same cutoff. No candidate required modular certification. The finite enumeration omits quadratic-irrational form coefficients without a rational rescaling, unbounded integral coefficients, and offsets outside the stated torsion orders. Section 2 of the proof separately addresses real parameters. For its exceptional P and D shapes at C=3/4 and z=1/4 the script uses quarter-turn phases and exact integer shell weights. Both have weights 4 at 1, 5/2 and 3, followed by respective weights 4 and 0 at 13/4. These are reciprocal-space near matches from the proof, not collisions of the direct-space search.
