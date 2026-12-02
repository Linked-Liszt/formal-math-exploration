# Proofs and certificate interpretation

## 1. Periodic Diracs on a full-period clock

Use period one in the coordinates below (divide physical time by τ). The 2008 window is sinc(Bt), with Bτ odd. Its periodic response at the minimum cutoff Bτ=2K+1 is
$$D_K(s)=\frac{1}{2K+1}\sum_{m=-K}^K e^{2\pi i m s}.$$
A unit atom at u gives sample D_K(n/N−u). The 2002 paper uses B sinc(Bt), multiplying the data by B. Choosing odd Bτ places both retained endpoints strictly inside the passband.

For each K≥1 take the unit-weight measures supported at (4j+1)/(4K) and (4j−1)/(4K), 0≤j<K, with positions read modulo one. The two supports are disjoint by their residues modulo four. The unshifted comb's character sum is K at multiples of K and zero otherwise, by the geometric series. In the passband only 0 and ±K survive. Thus the two filtered signals are
$$\frac{K}{2K+1}\{1+2\cos(2\pi K s\mp\pi/2)\}.$$
At s=n/(2K) both equal K/(2K+1) at every tick. At s=1/(2K+1) the difference is nonzero since 0<2πK/(2K+1)<π. The verifier evaluates the original sums, including every mode and atom, for K=1,2 in the fourth/eighth cyclotomic rings, with twelfth/fortieth roots for the extra-tick controls. It omits the common divisor 2K+1 during arithmetic. In Lean residue 3 in place of −1 is the same comb after permuting its atoms.

For any N≥2K+1 all passband modes are distinct modulo N, so the sample DFT separates them. If two measures with at most K atoms have the same coefficients, their difference has L≤2K distinct atoms. Any L consecutive known zero coefficients give a square Vandermonde matrix on distinct nonzero nodes, times a nonsingular diagonal accounting for the starting exponent. Its kernel is trivial. This proves uniform uniqueness even for signed weights. For N<2K restrict positions to K pairwise disjoint open intervals in increasing order and take strictly positive weights. This is an open chart of dimension 2K. The real sample map is continuous. If injective, padding its values with zeros would give a continuous injection into the same-dimensional Euclidean space with image in a proper subspace, contrary to invariance of domain. These arguments cover every positive integer N for this fixed kernel. The failed extension would invert two identical sampling columns at +K and −K in (22) of the 2002 paper or (10) of the tutorial. Both sources impose a count excluding that collision.

## 2. Uniform phases of complex linear forms

For a **finite** matrix A define phase equality entrywise with sgn(0)=0 and use positive real scale for phase-only reconstruction. Use unit complex scale for intensity reconstruction. A nonzero kernel element collides with zero in either experiment. Hence assume full column rank. A colliding pair that is inequivalent in its own experiment is then complex-linearly independent: if proportional, any nonzero measured row forces exactly the allowed scale.

Suppose x,y have the same phases. At every row the product (Ax) times the conjugate of (Ay) is real (and simultaneous zeros cause no problem). Consequently x+iy and x−iy have equal intensities in every row. The change of two-vector basis is invertible, so the two results remain independent.

Conversely take two inequivalent u,v with equal intensities. Choose a unit η distinct from the finitely many values −(Au)ⱼ/(Av)ⱼ at nonzero rows. Set x=u+ηv and h=i(u−ηv). At a common zero, Ax=Ah=0. At each remaining row a=(Au)ⱼ and b=η(Av)ⱼ have equal magnitude, so i(a−b)/(a+b) is real (multiply by the conjugate denominator). Take a common ε>0 small enough that 1+ε(Ah)ⱼ/(Ax)ⱼ is positive on all these rows. Now x and x+εh are independent and give the same phases. This proves the equivalence for every finite matrix and every dimension. The projective phase criterion of Bandeira et al. already expresses the closely related condition using directions modulo π and ignoring rows where either value vanishes. The small common perturbation above implements the zero and orientation conventions of Chen–Ng. The argument uses uniformity over signals.

For a three-column frame with row a, define the real linear functional H↦aHa* on 3×3 Hermitian matrices. The intensity of x is the image of xx*. With ≤7 rows the real kernel has dimension ≥2. On the unit circle of a two-plane in it the determinant is a real continuous odd function, hence some nonzero H is singular. Full column rank excludes any nonzero semidefinite member: aH a*=0 for every row of A would force all rows to annihilate a square root of ±H. Thus H is rank-two indefinite. Its signed spectral decomposition uu*−vv* yields an intensity collision, hence a phase collision. This covers *every* seven-row or smaller matrix.

Use the eight rows in FirstTests.frame in Check.lean. The eight lifting rows have rank eight, and their kernel is spanned by
$$H=\begin{pmatrix}2&2i&-2+i\\-2i&-2&1\\-2-i&1&0\end{pmatrix},\qquad \det H=12.$$
Each coordinate row in verify.py expands aHa* in diagonal coordinates followed by real and imaginary parts of H₁₂,H₁₃,H₂₃. The alternating eight-column minors give a nonzero null vector. The Lean proof derives the linear constraints directly from the eight Gaussian-integer rows. Every nonzero kernel member is invertible, whereas xx*−yy* has rank ≤2. Thus equal intensities imply xx*=yy*, exactly unit-scale equivalence including zero. The phase-only minimum is eight. Nonvanishing of the determinant of the cofactor matrix reshaped as H is a real-polynomial open condition on the entries of A, so generic eight-row frames work as well. No stability estimate follows from the collision argument.

## 3. Blind two-band gains

Let A=FD with the common circular-convolution DFT scale and known nonzero filter coefficients absorbed into the observations. On band b the equations are zᵢ=y_b Aᵢ x. All fixed y_b are nonzero. Work where every observed entry is nonzero. On any candidate two-column support S, choose one reference r per band. The equations
$$(z_r A_{i,S}-z_i A_{r,S})h=0\qquad(i\ne r\text{ in that band})$$
are necessary. They are sufficient when Aᵣ,ₛh≠0 at both references: back-substitute y_b=zᵣ/(Aᵣ,ₛh). A one-dimensional kernel with this property gives exactly one scaling orbit.

Take Aᵢ=(1,t,t²) at t=1,2,3 (and 4 if observed), x=(1,1,0), y=(1,1). This dictionary has rank three by Vandermonde. At the (2,1) split each of the three candidate supports gives a nonzero equation and a kernel generator with both entries nonzero. Explicit full triples h and band gains are (1,1,0); (1,1), then (5,0,1); (1/3,2/7), then (0,5,−1); (1/2,2/3). All give (2,3,4). Their distinct supports exclude scale equivalence. The two wrong-support competitors are genuine distinct physical signal/filter pairs since D has full column rank.

At four rows, in support order 12,13,23, the first ratio row restricts the vector (−1,1,5). For bands (123)|(4) the second full row is (−2,2,14), giving wrong-support determinants −4 and 4. For bands (12)|(34) the second row is (−1,1,19), giving −14 and 14. The true support has rank one and h=(1,1), up to scale. The calculation excludes every smaller support too: each singleton is contained in a pair, and every admissible line has both coordinates nonzero.

Each required nonzero entry, minor, and reference product after inserting the two-coordinate kernel generator is a polynomial. The point above certifies their simultaneous nonvanishing. True-support rank at four is at most one identically since it contains the true vector. Thus these counts hold on a nonempty complex Zariski open. Column and row permutations cover each true support and every labelled partition of the indicated sizes. In fact for **any fixed** two active nonzero weights and nonvanishing gains, independently rescale the two corresponding columns and the band outputs in the example to realize the same nonvanishings for that fixed pair. Thus almost every D works for each fixed true pair; the exceptional sets may depend on that pair. For n>4 one can retain four rows meeting both bands, so the same generic uniqueness applies. This proof concerns three dictionary columns and a partition into two nonempty bands.

## 4a. Consecutive missing entries on a cycle

Over the complex numbers the rank-at-most-r square determinantal variety has dimension r(2n−r), by factoring a generic point as UVᵀ modulo an invertible r×r basis change. Observing nl entries requires r(2n−r)≥nl for dominance. Test the least integer satisfying this inequality. Normalize the first r rows of U to Iᵣ in the factor chart. The differential of entry ij is dUᵢ·Vⱼ + Uᵢ·dVⱼ, omitting the fixed dUᵢ terms. Observe exactly (j−i) mod n ≥ n−l. A full-row-rank Jacobian over F₁₀₁ proves an integer minor nonzero in characteristic zero. The complex submersion gives a Euclidean open image, hence dominance; constructibility then gives a nonempty Zariski open in the image. The dimension obstruction proves equality.

The 45×45 determinant at n=9,l=5 is 74 mod 101 with seed zero. Every one of the 32 requested specializations was nonsingular. A second certificate in Check.lean stores rows of U,V as three binary coordinates. It constructs the Jacobian and counts 45 pivots by checked bitwise F₂ row additions. The proof connecting pivots to dominance is on paper. The same mod-101 test finds a surjective differential for all 45 pairs 1≤l<n≤10. The status of a subsequent all-orders proof claim is recorded in NOTES.md. These tests concern generic complex rank only.

## 4b. A missing diagonal

Dressler–Krone's Example 2.6 counts four generic complex completions at order four. The text following Question 3.15 gives 44 as a numerical prediction at nine. Aluffi's earlier Theorem 4.8 and Example 4.10 compute the degree of precisely this projection: for n=k² and rank n−k it is
$$\sum_{j=0}^n(-1)^j {n\choose j}\prod_{i=0}^{k-1}
\frac{{n-j+i\choose k}}{{k+i\choose k}}.$$
At n=4,9 this gives 2,42. The projectivized generic partial array has a nonzero known entry, so fixing that entry's value fixes the overall scale uniquely, giving the same affine count. No calculation underlying the 44 prediction is supplied in the source, so the cause of that numerical overcount cannot be diagnosed. No step of a proof of the real Question 3.15 rests on it.

For a direct check at four, take the exact partial matrix in Bernstein–Blekherman–Sinn Example 3.1 with rows
(x,−3/2,−1,1), (−5,y,1,−2), (−2,1,z,−1), (1,−1,−1,w).
The top-right 2×2 block has determinant one. Rank two is equivalent to the four Schur equations in FirstTests.diagonal_four. Eliminating z,w gives 2xy−4x−4y+7=0 and xy−x−y−1=0. Hence x+y=9/2 and xy=11/2. Each ordering of the two roots (9±√(−7))/4 gives one completion with z=(3−x)/(5−2x), w=(6−2x)/(5−x). Neither denominator vanishes. There are exactly two complex completions and no real ones. Their simplicity and the nonzero pivot/discriminant persist locally. The same two bilinear Schur eliminations at general data have at most two intersections in P¹×P¹ (or eliminate one variable to get a quadratic); the example realizes this count transversely. Negative discriminant reproduces the known real positive control.

### Checking the real fibre in nine dimensions

The dots below are the nine free real diagonal entries.

```text
  ·  22 -25  49  30  57  -6   2  -3
-55   ·   8  31 -15  31  51  37 -13
 30 -80   ·  51  41 -32  33   4 -23
 -2 -27 -58   ·  21 -25 -46  29  52
-10  54  -4 -44   · -63 -40   7  74
-29 -62 -18  -5 -51   ·  27 -47 -35
 32  -8  30 -37 -36 -24   ·  35 -34
 28 -22   7 -22   7  46  70   ·  26
 19  38   7   1 -54  56 -38 -22   ·
```

The integer off-diagonal array and Gaussian dyadic centers are in diagonal-fibre.json. The following proof uses only the arithmetic tests in diagonal_boxes.py and the published generic degree. The centers were obtained from an elimination and numerical complex root approximations. They may equally be treated as arbitrary rational inputs to the verifier.

Write T=2⁴⁴⁸. Divide each integer pair in the centers by T and interpret it as a complex number. Take closed polydiscs in the complex max norm with common radius r=2⁻¹⁸⁰. At a given off-diagonal array, let H be the determinant in the first six rows and last six columns. Let F be the vector of its nine bordered 7-minors, in row-major order of the bordering row and column. Where H≠0 these nine equations are equivalent to rank six by the Schur complement. Each is multiaffine in the diagonal and has degree at most five. Its coefficient on a subset of diagonal variables is the determinant of the remaining constant minor with the Laplace cofactor sign. The code accounts for the column order.

For a center c let J=F′(c). The verifier evaluates F(c), J and H(c) exactly. For a Gaussian integer, |Re|+|Im| is an upper bound on its modulus and max(|Re|,|Im|) is a lower bound. Integer coordinates are scaled by a common T⁵ after evaluation. Fraction-free elimination gives det J. If M bounds the largest entry modulus of J and D bounds |det J| from below, the adjugate expansion gives the inverse norm bound B=9! M⁸/D in the induced max norm.

Use s=2+maxⱼ floor((|Re cⱼ|+|Im cⱼ|)). On the disc every |xⱼ|≤s. A degree-d monomial with coefficient a contributes at most |a|d s^(d−1) to the gradient row sum and |a|d(d−1)s^(d−2) to the absolute second-derivative sum. Terms of insufficient degree contribute zero. Sum these estimates to obtain P for the first derivatives of H, and L for the largest second-derivative sum of an F component. All tested centers satisfy
$$ |H(c)|>Pr,\qquad BLr<1,\qquad B\|F(c)\|_\infty+BLr^2<r.$$
Hence H stays nonzero. The map z↦z−J⁻¹F(z) maps the closed disc strictly inside itself and has Lipschitz constant at most BLr there (integrate the derivative on each line segment). It has a unique zero of F as its fixed point. At that root F′ is invertible by the same norm bound. Different discs, including conjugate partners, are pairwise disjoint. A disc centered on the real locus has a real root by conjugation and uniqueness. A nonreal disc misses the real locus by a checked imaginary-coordinate bound. This certifies 42 distinct simple completions, two real.

**Exhaustion and persistence.** Each simple Schur solution is a local analytic branch over the full 72-dimensional partial-array space by the implicit function theorem. All 42 branches exist simultaneously over a complex neighborhood of this array, in disjoint discs after shrinking the neighborhood. Real branches stay real and conjugate branches stay nonreal at nearby real inputs. There is no room for an additional solution, even at the center: the complex rank-at-most-six determinantal variety is irreducible (it is the closed image as a set of the factor parametrization). The preimage of the generic degree-42 open set is dense in its ordinary complex topology. If an extra completion existed at any base point of this neighborhood, a small neighborhood of that completion, disjoint from the 42 branch graphs, would contain a completion over a generic base point here. That fibre would have at least 43 points. The same argument applies in the closure of the graph in a projective compactification of the diagonal variables: the closure is irreducible and the generic fibre is the same after restricting to a smaller open set, since the boundary has smaller dimension. Thus the count is stable against escape to infinity. The exhibited chamber has real minimum rank six. A chamber with zero real completions would be required to answer the real typical-corank question in the affirmative.
