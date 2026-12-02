# Exact witnesses and the finite-width obstruction

## Opposite detectors and signed differences

For a binary row a of specified width n, set Pₐ(X)=Σ aᵢ Xⁱ, indexing from 0. Section 2's readings are β⁻¹Pₐ(β⁻¹) and β⁻ⁿPₐ(β). Thus a change is invisible in both directions exactly when its signed difference polynomial vanishes at β and at β⁻¹. The factors removed here depend only on the base and width. A row can be placed above an all-ones row of the same width if one requires the occupied set's minimum enclosing rectangle to have the stated dimensions. The added row has the largest possible reading and no alternative.

Trim zero coefficients at both ends of a nonzero difference and call the result D. Its reciprocal D* = X^deg(D) D(1/X) records reversal. Multiplying by Xᵏ restores its position and preserves both zeros. The two §6 symmetries are exactly D=D* and D=−D*. A padded difference symmetric up to sign necessarily has equal numbers of padding zeros at both ends, so trimming retains that symmetry. A switch on any proper interval, including a switch with internal unchanged digits, produces a member of the same full-row fiber.

## The quartic pair

Use q=X⁴−X³−X²−X+1. Its endpoint signs at 1 and 2 ensure a root β>1. Reciprocity gives q(β⁻¹)=0. Modulo 2 this quartic has no linear factor and remainder X+1 upon division by X²+X+1 (equivalently evaluate at an element of order 3). Thus q is irreducible over the rationals by monicity and Gauss's lemma.

Take u=0111101111010 and v=1001100000001. Their difference polynomial is
[
 P_u-P_v=-(X^8+X^6+X^5+X^3+1)q .
]
For each of the 8192 binary rows, reduce P modulo q using integer Horner steps. The remainder (−56,25,70,98), in ascending degree, occurs exactly for u and v. This is a computer-assisted finite count, independently checked via real inequalities in Lean. Both end coefficients of u−v are −1, ruling out inverse symmetry. Coefficients 3 and 9 (zero-based) are 0 and 1, ruling out symmetry. Every valid alternative to u must be v, so testing the two symmetries on this one difference suffices.

## The shorter sextic pair

For f=X⁶−X⁴−X³−X²+1, a root β lies between 1.401268367939 and 1.401268367940 by direct rational substitution. The reciprocal is also a root. At width 12 take u=011010000001 and v=100010101100. Now Pᵤ−Pᵥ=(X⁵+X−1)f. Opposite end signs rule out symmetry. Coefficients 1 and 10 are 1 and 0, ruling out inverse symmetry. Both exhaustive exact remainder enumeration and the Lean certificate below give the full two-element fiber.

## How the real-number Lean certificates exclude every third row

For each base the kernel proves a root exists in a rational interval [l,h] of width 10⁻¹². An integer table wᵢ satisfies wᵢ ≤ 10⁶lⁱ ≤ 10⁶βⁱ ≤ 10⁶hⁱ ≤ wᵢ+1. Endpoint arithmetic is rational and exact. For every binary row a its integer score S(a)=Σaᵢwᵢ therefore lies between 10⁶Pₐ(β)−n and 10⁶Pₐ(β). If Pₐ(β)=Pᵤ(β), its score lies in [S(u)−n,S(u)+n]. A subset-sum recursion branches on each bit, subtracting wᵢ from the remaining budget if the bit is one. An induction proves coverage. Kernel evaluation of this short list leaves exactly the stated rows in both cases. Their equality at the root and its reciprocal follows separately from the polynomial identities. This proof of the real fiber needs no irreducibility hypothesis or approximate measurement.

## Which differences can occur

A nontrivial difference forces β to be algebraic. For algebraic β>1 let f be its minimal polynomial over ℚ and take G=lcm(f,f*) up to a nonzero scalar. Then a finite trimmed ternary polynomial D is an invisible difference **if and only if G divides D**: the two roots impose the two irreducible divisors and conversely those divisors suffice. Since the extreme coefficients of D are units, any base admitting such a difference is an algebraic unit. When f is reciprocal, a single remainder class already determines the opposite-reading class. For general f one must use G.

The signed pattern is realizable starting at row a exactly when its +1 coefficients occupy ones of a and its −1 coefficients occupy zeros (for D=Pₐ−Pᵦ). A non-singleton row without a symmetric switch therefore requires at least one applicable nonzero multiple of G, with every applicable nonzero multiple failing both reversal tests after trimming. This is a finite decision criterion at every fixed width and base. Because G is reciprocal up to sign, a trimmed multiple GQ is symmetric up to sign precisely when Q is. The ternary constraint on GQ and compatibility with a still matter.

An asymmetric **difference** alone is weaker than the matrix-level counterexample. Indeed any base allowing an invisible difference D also allows a difference failing both symmetry tests: multiply D by 1+Xᵏ+X³ᵏ for k>2 deg(D)+2. The three separated copies retain ternary coefficients and their unequal gaps preclude either reversal symmetry. Such a pair still has a move on each individual copy. The full-fiber checks above close this quantifier gap.

## Why the all-base minimum computation is exhaustive

At width n enumerate every trimmed ternary D of length at most n, normalizing the first coefficient to +1, identifying reversal up to sign, and omitting both reversal eigenvectors. A counterexample must supply one of these D. Factor gcd(D,D*) over ℚ and retain each irreducible f with a real root greater than 1, tested by the exact Sturm variation difference at 1 and +∞ (the factor X−1 is treated separately). This includes every physical base that could give a counterexample. For each candidate f calculate G as above. Generate all binary words by taking all subset sums of 1,X,…,Xⁿ⁻¹ in ℤ[X]/(G), keeping the complete fibers. At every row of every nonsingleton fiber check every other member for either trimmed symmetry. All divisions and comparisons here use exact arithmetic.

Through width 11 even the asymmetric difference screen is empty. Width 12 gives five possible irreducible factors and actual rows without symmetric switches at three of them. This proves global minimum width 12 by exhaustive computation. At β=1 the readings reduce to ordinary bit counts; a nonconstant row has two adjacent unequal digits, whose swap is inverse symmetrical. For β≥2 even one reading is injective by strict domination of all lower finite powers by the leading one. These boundary cases supply no shorter example.
