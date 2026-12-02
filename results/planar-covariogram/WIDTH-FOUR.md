# The five-row case

**Status.** Proof draft for coordinator review. The deduction uses a finite exact calculation in `width_four.py`. No step relies on the cardinality census.

**Claim.** Every homometric pair of finite planar lattice-convex sets of lattice width at most **four** has a direct-sum explanation, with unrestricted cardinality.

## Reducing the remaining factor split

Choose a common lattice frame in which the vertical height of A is at most four. The vertical height of B is the same by homometry. In the Laurent factorization A=FG, B=F*G (up to monomials), a height-zero factor gives a trivial pair and a height-one factor gives a direct-sum explanation by the preceding argument. The only remaining split is 2+2 at height four. [Width-one argument](WIDTH-ONE.md)

The difference counts at maximum vertical lag are the cross-correlation of the horizontal bottom and top intervals. Its support length and maximum give the sum minus one and minimum of the two lengths, so their unordered pair is known. Point-reflect B if necessary to make the bottom lengths of A and B agree. This merely exchanges the roles of the flipped and unflipped factors. We can also simultaneously reflect both sets so that the bottom length m is at most the top length n. Translate to put their common bottom interval at [0,m−1]. Use the notation [k]=1+x+⋯+x^(k−1).

For integers s and L and H'=x^s H(x⁻¹), the two products have the following normal form over ℚ(x)[y].

    A = (1+Hy+x^s y²) ([m]+Qy+x^L[n]y²),
    B = (1+H'y+x^s y²) ([m]+Qy+x^L[n]y²).

To see it, write the bottom and top rows of the flipped factor as f and x^s h, each of f,h having minimum exponent zero. The bottom product in A is [m], and in B it is also [m] with rev(h) in place of f. Thus f=rev(h). Integral factors of an interval polynomial are reciprocal after removing monomials, so h=f. Divide the flipped factor by f and multiply its partner by f. The top row of A gives the displayed top coefficient of the partner up to a monomial. All denominators arising here are nonzero at x=1. Thus each row has a well-defined sum of coefficients before and after this normalization.

If H=H', A and B coincide. Otherwise the height-one rows I=[m]H+Q and J=[m]H'+Q are unequal full intervals of equal length. Their difference is anti-reciprocal about exponent s+m−1, meaning D(x)=−x^(s+m−1)D(x⁻¹). Two distinct translates of an interval are reflections of each other about a unique common midpoint. Their nonzero difference has this same unique anti-reciprocity exponent. Consequently J=x^(s+m−1)I(x⁻¹), and Q=x^(s+m−1)Q(x⁻¹). The height-three rows, after a common shift by −s, have the same form with x^(L−s)[n] in place of [m]. This gives the second relation Q=x^(s+n−1+2(L−s))Q(x⁻¹).

If Q=0 and m=n, the unflipped factor `[m](1+x^L y²)` is reciprocal, so the pair is trivial. If Q=0 and m<n, both [m]H and [n]H are nonempty full intervals up to translation. The difference of degrees and the ratio at 1 fix the interval lengths to m and n, as in the width-one argument. Thus H is a monomial with coefficient 1. Both displayed factors of A are 0/1 and give the required direct sum.

Assume Q≠0. Its two reciprocity exponents must agree, whence 2L=2s+m−n. If m=n, then L=s, and the entire unflipped factor is reciprocal, giving a trivial pair. For m<n, the lengths have equal parity. The unflipped factor is now invariant under the row-wise reflection (i,j)↦(m−1+sj−i,j) by the equation for L on its outer rows and the reciprocity of Q on its middle row. On the normalized flipped factor the substitution (x,y)↦(x⁻¹,x^s y) sends H to the indicated H' in the middle row. Therefore B is the image of A under this row-wise reflection. This lattice automorphism is a constraint to test, and is not one of the trivial equivalences.

## Testing the reflection

Write the row lengths of A from bottom to top as (m,a,c,b,n). The first and third interior rows are occupied because H≠H' gives a nonzero difference on each. The middle row is occupied since its real slice has length at least (m+n−2)/2≥1 by convexity and equal parity. For row j, subtract m−1+sj from the sum of its left and right endpoints. These five signed, doubled displacements are (0,p,q,r,0). Reflection negates all five. Since I≠J, we have p≠0 and can choose the horizontal coordinate sign to have p>0.

At any positive vertical lag h, the horizontal Fourier transform of the difference counts must be real after removal of the phase coming from the slope s at lag h. Explicitly, for all real θ, with l and d the five lengths and displacements, the identity is

    Σᵢ sin((dᵢ₊ₕ−dᵢ)θ) sin(lᵢ θ) sin(lᵢ₊ₕ θ) = 0.

Indeed an interval of length l and endpoint sum v has transform exp(ivθ) sin(lθ)/sin(θ) at frequency 2θ. In the reflection comparison the common phase from sh is removed before taking the imaginary part.

At lag three this gives sin(rθ)sin(mθ)sin(bθ)=sin(pθ)sin(aθ)sin(nθ). The leading Taylor coefficient implies r>0. Products of sines with positive integer frequencies determine their unordered list of frequencies. To check this, clear Laurent monomials in the exponential form to obtain a product of factors 1−z^k. The least positive degree and its coefficient give the smallest k and its multiplicity. Cancel these factors and repeat. Hence

    {r,m,b} = {p,a,n}  as multisets.

Lag two gives, suppressing θ in each argument,

    sin(q) sin(c) (sin(n)−sin(m)) = sin(r−p) sin(a) sin(b).

If r=p then q=0, and lag three forces a=m,b=n. The lag-one identity reduces to the product of sin(p), sin(m)−sin(n), and sin(m)+sin(n)−sin(c). None vanishes identically, by positivity, m<n and linear independence of sines at distinct positive frequencies.

Otherwise q and r−p have the same nonzero sign by their leading Taylor coefficients. Let M=m+n, u=|q|, v=|r−p|. In terms of z=exp(iθ), the sine difference on the left contributes (1−z^(n−m))(1+z^M) up to a monomial and a constant. Multiplying the exponential identity by 1−z^M and comparing normalized products as above gives

    {2u,2c,n−m,2M} = {2v,2a,2b,M}  as multisets.

There are 2·3!·4!=288 systems of homogeneous linear equations, from the common sign and the two multiset permutations. Exact rational elimination with the signs m,a,c,b,n,p,r,n−m,u,v>0 leaves the following possibilities after scaling m to 1. The last column gives the coefficient of θ³ at lag one, which must vanish.

| m | a | c | b | n | p | q | r | Σ(dⱼ₊₁−dⱼ)lⱼlⱼ₊₁ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 4 | 3 | 4 | −2 | 3 | −18 |
| 1 | 1 | 2 | 4 | 3 | 4 | −1 | 3 | −10 |
| 1 | 1 | 2 | 7 | 3 | 7 | −7 | 3 | 56 |
| 1 | 1 | 7 | 7 | 3 | 7 | −2 | 3 | 126 |

Run `python3 results/planar-covariogram/width_four.py` to reproduce the table. It rejects a linear space only if a strictly positive form vanishes on it or two such forms are opposite multiples. It checks that all remaining spaces have dimension one and verifies their signs and moments. This exhausts the 2+2 case. A separate implementation cancelling Laurent exponents directly at lags two and one also exhausted the reflection branch.

The proof leaves open the 2+3 split already at width five, as well as larger widths. No novelty or formal verification is claimed.
