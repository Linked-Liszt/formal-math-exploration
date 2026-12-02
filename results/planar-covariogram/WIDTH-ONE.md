# A width-one Laurent factor forces a direct-sum explanation

**Status.** Proof draft from this attempt, for independent review. This is a sufficient condition for a geometric explanation. The general planar problem remains open as far as the status check found.

**Claim.** Suppose A and B are nontrivially homometric finite planar lattice-convex sets. Write their indicator polynomials, up to monomial translations and possibly point reflection of B, as FG and F*G, where * inverts both variables and the factors have integer Laurent coefficients. If the exponent support of F has lattice width one, A and B admit a direct-sum explanation with a lattice-convex two-row tile. There is no sign or convexity assumption on F or G.

Consequently this gives the direct-sum explanation for **every pair of lattice width at most three**, with no bound on cardinality or on row lengths. The width of a lattice set is the minimum, over primitive integral linear functionals, of the maximum value minus the minimum value.

## Normalization

Choose a lattice basis that places the two rows of F at heights 0 and 1. A horizontal shear can give both rows the same leftmost exponent, which a translation takes to zero. Write F=p(x)+q(x)y. Translate G so its bottom row is c(x) at height 0 and its minimum x exponent in that row is 0. All translations here only change overall monomial units of the data. Put [s]=1+x+⋯+x^(s−1) for positive s.

Each occupied row of A or B is a full interval. Their bottom-row equations, after aligning left endpoints, are pc=[m] and rev(q)c=[n], where rev(q)=x^deg(q)q(x⁻¹). Every integral divisor of a geometric interval polynomial, normalized to minimum exponent zero, is reciprocal because it is a signed product of cyclotomic factors other than x−1. Thus rev(q)=q, rev(p)=p and the aligned reciprocal of F is q+x^e p y, with e=deg(q)−deg(p)=n−m. The signs of the two indicators agree because evaluation at (1,1) gives their common positive cardinality.

Work temporarily in ℚ(x)[y]. Set R=G/c, whose bottom coefficient is 1. The two indicators are now

    A = ([m]+[n]y)R,       B = ([n]+x^e[m]y)R.

If m=n, the aligned indicators coincide. Interchange A and B and repeat the normalization if necessary so that n>m. Set M=m+n. We show by induction that each row of R is empty or a translate of 1+x^M+⋯+x^((k−1)M) for some k≥1. In particular R will turn out to be a finite 0/1 Laurent polynomial.

## The interval calculation

Let I and J be the indicator rows at the current height in A and B, respectively, C the current row of R, and D its preceding row. Then

    I = [m]C + [n]D,       J = [n]C + x^e[m]D.

Eliminating C gives

    [n]I = [m]J + [e][M]D,

since [n]²−x^e[m]²=[e][M]. This identity follows on multiplying by (1−x)² and using e=n−m.

When D=0, either both rows are empty or [n]I=[m]J aligns their left endpoints. If a,b are their lengths, matching right endpoints gives n+a=m+b, and evaluating at 1 gives na=mb. Thus a=m, b=n and C is a single monomial in the nonempty case.

Otherwise translate horizontally so that D=1+x^M+⋯+x^((k−1)M). The row identity becomes

    [n]I = [m]J + [e][kM].

All three polynomials have nonnegative coefficients. The support of [n]I contains the support of [e][kM], so I contains the integer interval from 0 through kM−m−1. Call this the required interval. Write a=|I| and b=|J|. We have a≥kM−m≥n>m and, from na=mb+ekM, also b≥kM−n≥m. In particular J is occupied.

If I extends the required interval at the right end, the two products [n]I and [m]J must have the same rightmost exponent since their coefficients agree beyond the support of [e][kM]. Reading inward from that exponent, their first m coefficients coincide, with values 1 through m. At distance m the first product has coefficient m+1 and the second at most m. Hence the rightmost nonzero coefficient of their difference is exactly m positions inside the common end. That difference is [e][kM], so the extension has length exactly m. Reading from the left proves the same assertion there. Either end may have no extension.

Subtract [n]D from I. The k occupied blocks of length n in [n]D leave k−1 gaps of length m spaced by M. Each optional endpoint extension contributes one more length-m block in the same progression. Therefore I−[n]D equals [m] times a run of monomials spaced by M, or zero. Since I−[n]D=[m]C, this proves the induction step.

Both factors in A=([m]+[n]y)R now have coefficients 0 or 1. Since A also has coefficients 0 or 1, sums of support points have unique representations. The second indicator flips the dense two-row tile. Restoring translations or undoing a point reflection of B preserves constructibility (swapping summands reverses the flipped sum). This proves the claim. In fact the argument only used interval rows in the chosen direction. For lattice-convex inputs, the two-row set summand now meets the hypotheses of the published classification. [Averkov–Langfeld, 2012, Theorem 2.5 and Corollary 2.6](https://arxiv.org/html/1011.5530v3#S2)

## Why width three is covered

Equality of covariograms is the Laurent-polynomial identity AA*=BB*. Unique factorization gives A=FG and B=F*G up to a monomial, since the coprime factors remaining after cancellation of gcd(A,B) are associates of each other's reciprocals. A sign unit is excluded by evaluation at (1,1). For the algebraic characterization see the discussion before Problem 2.3. [Averkov–Langfeld, 2012, §2](https://arxiv.org/html/1011.5530v3#S2)

Fix a direction of width at most three for A. Heights of F and G in this direction add because the product of the two extremal row polynomials is nonzero at either end. A height-zero factor divides a nonempty interval row and is reciprocal up to a monomial. If either factor is reciprocal, the pair is trivial. Thus both heights are positive, and at least one equals one. If it is G, point-reflect B to flip G in place of F. The claim applies in both cases.

The argument leaves open flips for which both grouped Laurent factors have width at least two in every direction. It supplies no assertion of literature priority or Lean verification.


## Arbitrary separation of the two lines

The same explanation works if the exponent support of the flipped factor is contained in **two parallel lattice lines**, even when the lines are not consecutive. Choose integral coordinates with factor rows at 0 and g>0. After translating the reciprocal once, its rows are also at 0 and g. Split both products by the residue of y modulo g. In each occupied coset write y=c+gj and use j as the vertical coordinate. The shear aligning the factor's row starts in these coordinates is the same for all cosets. The coset restrictions still have interval rows. Multiplication by F and by its aligned reciprocal acts separately on each coset of the common multiplier.

The resulting dense two-row tile is independent of the coset. Indeed [m]/[n]=p/q comes from the same two normalized end polynomials of F. If p=q the flip is trivial. Otherwise the ratio evaluated at 1 gives m/n and its degree difference gives m−n≠0. Together these fix m,n. Thus the induction gives the same factor tile in every occupied coset and gives a possibly different 0/1 set of translation vectors in each. Return to the original coordinates and take the union of these translation sets. The sums are direct within a coset by the row result and between cosets by their distinct residues. The reciprocal tile uses the same global monomial normalization on all cosets. For support on a single line the univariate reciprocity argument already applies.
