# Normalized degree-eleven cubature on the unit sphere

A positive formula is an atomic probability measure integrating all restrictions of polynomials of degree at most eleven against normalized surface area. All node counts below count distinct points, including both members of an antipodal pair.

## A symmetry-free 44 lower bound

Use Legendre polynomials Pₗ normalized by Pₗ(1)=1. For integer coefficients in ascending order take

    10003,25490,42946,47863,57292,53803,54875,47572,40611,
    31268,18739,11948,0,0,-5564,-1687,-2640.

Let f be their Legendre expansion. Its value at 1 is 432519. The exact rational real-root count on [−1,1] in verify.py is zero, hence f is positive throughout. This one-variable sign test is computer-assisted. For every l the addition theorem makes the weighted double sum of Pₗ(pᵢ·pⱼ) nonnegative, being a positive multiple of a sum of squared harmonic moments. For 1≤l≤11 it vanishes by exactness. All coefficients above degree 11 are nonpositive. Thus the weighted double sum of f is at most 10003 and at least its diagonal contribution 432519 Σwᵢ². Since Σwᵢ²≥1/N, N≥432519/10003>43. This verifies the degree-specific lower bound independently of the general Cheng–Yu theorem.

## Invariants and orbit sizes

Put (i,j,k)=(x²,y²,z²), X=ij+jk+ki and Y=ijk. The full signed permutation group O_h has orbits of size 6 at axes, 8 at cube corners, 12 at edge midpoints, 24 at a point with exactly one zero and unequal other squares or a nonzero point with just two equal squares, and 48 elsewhere. This follows by choosing a permutation of the squared coordinates and signs of the nonzero entries. Each of the first three types is a single orbit. The determinant-positive subgroup O has exceptional orbits of 6,8,12 (points on rotation axes), all others of size 24. Averaging weights over a group that preserves the support preserves exactness and positivity. Thus equal orbit weights entail no additional exclusion.

Group averaging leaves only symmetric polynomials in i,j,k for O_h. The elementary symmetric generators have original degrees 2,4,6 and the first is 1. Consequently the surviving tests through degree 11 are 1,X,Y,X²,XY. For O there is also the determinant character part: split any O-invariant polynomial into the even and odd parts under a fixed reflection. The odd part changes sign under every reflecting hyperplane of O_h and is divisible by

    J = xyz (i−j)(j−k)(k−i).

The quotient is O_h-invariant. The nine distinct linear factors are x,y,z and the six coordinate sums/differences. Only a constant and a multiple of x²+y²+z² can occur in the quotient through degree 11. Hence J is the sole extra test on the sphere, with integral zero. Write Δ=X²−4X³−4Y−27Y²+18XY. The cubic with roots i,j,k is Z³−Z²+XZ−Y. Its discriminant is Δ and J²=YΔ.

The five symmetric integrals are 1,1/5,1/105,1/21,1/385 in that order. For example expand each polynomial and use the monomial moment of i^a j^b k^c, namely the product of (2a−1)!!, (2b−1)!!, (2c−1)!! divided by (2a+2b+2c+1)!!. This follows by factoring the independent Cartesian Gaussian moments into radius and uniform direction. In particular X has mean m=1/5 and positive variance V=1/21−1/25=4/525.

## Forty-four nodes

Between 44 and 49 inclusive, only 44 and 48 are representable as unions of O-orbits. Enumerate subsets of {6,8,12} plus a multiple of 24. At 44 the only choice is 8+12+24. At 48 the only choice is 24+24. For O_h a single 48-orbit is also possible.

On the corner and edge orbits (X,Y) equals (u,1/27),(v,0), with u=1/3,v=1/4. Write t,s for the third orbit's invariants and w for its total mass. Three test polynomials vanishing on both fixed orbits have integrals

    A = w(t−u)(t−v)             = 1/70
    B = w(t−u)s                 = −2/3465
    C = w(s−(4/9)(t−v))         = 2/63.

These force t=u+(B−4A/9)/C=19/165 and s=(t−v)B/A=89/16335. The resulting Δ=−22784/5490375 is negative, impossible for three real squared coordinates. This excludes both possible full-group orbit types and every rotation-only orbit, even allowing signed weights. The real algebra from the five raw moments to this contradiction is kernel-checked in Check.lean.

## Forty-eight nodes and the two octahedral minima

One X-value cannot give positive variance. With just two orbits label the smaller X-value t and the larger one u. Their masses must be (u−m)/(u−t) and (m−t)/(u−t). The variance equation gives u=m+V/(m−t). On two distinct X-values, Y is an affine function of X. The mean of Y and the XY moment determine that function as L(X)=X/11−2/231. Write H(X)=L(X)Δ(X,L(X)). To cancel the signed J moments the squared magnitudes times the squared masses must agree. Substituting u gives exactly

    (u−m)² H(t) − (m−t)² H(u)
      = −32(105t²−42t+5)(12705t²−4970t+389) / [45299486925(5t−1)²].

The first quadratic has negative discriminant. The second has two roots, one below m and one above it. They are each other's partners u,t under the variance equation. Both have H>0. These signs and identities are checked over an exact quadratic extension in verify.py. Each cubic Z³−Z²+tZ−L(t) has three distinct positive real roots. Indeed its discriminant and L(t),t are positive. Two negative roots −a,−b would give the third 1+a+b and X=ab−(a+b)(1+a+b)<0. All roots are below one since they sum to one.

At each t take square roots of the three cubic roots in increasing order, and negate the first coordinate for the larger t. Apply all 24 determinant-positive signed permutations to each representative and divide its orbit mass by 24 for the per-node weight. J has opposite signs on the two orbits. The squared identity therefore gives exact cancellation, and all five symmetric moment equations hold by construction. The two orbits are disjoint by their different X. This proves exactness, positive weights, and 48 distinct nodes. The generator in verify.py returns exact algebraic numbers using rational isolating intervals, so the output precision can be chosen at use time. This recovers Popov's known rotation rule. [Popov's degree-11 entry, §3](https://www.mathnet.ru/links/d1b273d75c6c95dc541c6b9e98aced39/semr778.pdf)

With full symmetry a single 48-orbit has zero X variance. Two full 24-orbits have J=0 on each, incompatible with H>0 on both roots just proved necessary. At 50 nodes take all signed permutations of the positive square roots of (1,0,0), (1/3,1/3,1/3), (1/2,1/2,0), (1/11,1/11,9/11) with respective total masses 8/105, 27/160, 256/945, 14641/30240. Exact substitution in the five moments is included in verify.py. Thus the two minima are 48 for O and 50 for O_h.

## Other symmetries

For T_h use cyclic permutations and arbitrary signs. The exceptional orbits are 6 (axes), 8 (cube corners), and 12 (one zero, both other coordinates nonzero). All other orbits have size 24. Counting from 44 through 47 leaves only 44, either 8+12+12+12 or 8+12+24. In the former case (X−1/3)Y vanishes everywhere, contradicting its nonzero integral B above. In the latter case let D=(i−j)(j−k)(k−i). Both D and XD are T_h-invariant and integrate to zero by interchange of i and j. The cube contributes zero. If the two other orbits have distinct X, the equations force D=0 on each. The zero-coordinate orbit then has the edge-midpoint invariants and the 44-node contradiction applies. If they have the same X, the conditional average of Y on the resulting two X-levels must equal L(X), by the same two-moment regression above (positive variance rules out one level). At the isolated cube level L(1/3)=5/231 differs from 1/27. This proves exclusion. Popov's distinct T_h 48-point positive rule attains the minimum. Positive weights follow directly from his formulas with t=√22 and h=√(947−197t). [Popov, pp. 376–378](https://www.mathnet.ru/links/3a0a1ad5337b22dad24595c72b4596b0/semr495.pdf)

For icosahedral rotations I the exceptional orbits have sizes 12,20,30, one of each, and a generic orbit has size 60. Below 62 the general bound leaves only 50=20+30 and a single orbit of 60. McLaren's §6.1 degree-6 equation on the three exceptional orbits requires a positive vertex contribution if either of the other masses is positive. His §6.3 excludes the single general orbit by the nonreal roots of the requisite sextic. All three exceptional orbits together attain 62 with positive weights, and are also centrally symmetric. Hence 62 is the minimum for I and I_h, using McLaren's published computations. [McLaren, §§6.1–6.3 and Table 2](https://www.linux.ime.usp.br/~tmacedo/Monte_Carlo/Optimal%20Numerical%20Integration%20on%20a%20Sphere.pdf)

For pure tetrahedral rotations the 48-node O rule is also admissible. Orbit sizes are 4,4,6 and generic 12, so the unresolved smaller counts are 44 and 46. For D₂,D₃,D₄ rotations the same 48-node rule is an upper bound by subgroup inclusion. Global minimality in these lower-symmetry classes remains unresolved here.

For the dihedral rotation groups Dₙ with n≥12 there is a simple exact minimum, 5n+2. Let L be the number of distinct nonpolar latitude levels and e the number of poles in the support. The product of squared differences from the L levels and one linear factor per included endpoint (1−z or 1+z) is nonnegative on [−1,1], vanishes on the projected rule and has positive integral. Thus 2L+e≥12. Each nonpolar level costs at least n points by axial rotation. With zero or one pole this requires at least 6n nodes; with both poles it requires at least 5n+2. To attain the latter, take the seven Gauss–Lobatto latitudes (endpoints and the five zeros of P′₆), with their positive weights for dz/2. Replace each interior latitude by a regular n-gon at longitudes 2πj/n sharing the latitude's mass equally. Rotation about the polar axis and the half-turn about the x-axis preserve the rule. For degree ≤11<n all nonconstant azimuthal Fourier modes integrate to zero on each ring. The surviving azimuthal averages are polynomials in z through degree 11, which Lobatto integrates exactly. This gives the matching upper bound. [Normalized Lobatto formula, Lemma 2.2](https://arxiv.org/html/2609.40210)
