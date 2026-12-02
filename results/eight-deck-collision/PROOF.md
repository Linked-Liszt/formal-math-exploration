# Exhaustiveness and the reversal identity

## What is being counted

Let N(p,w) count the strictly increasing index tuples in w spelling p. If |w|=n and |p|=j≤k≤n, double-count embeddings marked inside k-sets:
```
choose(n-j,k-j) N(p,w) = sum_{|q|=k} N(p,q) N(q,w).
```
Thus a k-deck determines all lower decks. Work over the integers with noncommuting letters X₀,X₁. The ordered product G(w)=∏(1+X_b) encodes every N(p,w) as its coefficient of p. In the quotient by terms of degree >k every generator 1+X_b is a unit by the finite geometric series. We may strip common end symbols from an equal-deck pair and append common symbols without disturbing equality through k. At length ≤k equality through k implies equality of the words.

It suffices to test each length for pairs differing at both endpoints. Exchange the words so the first starts with one. At the shortest length this retains every unordered pair exactly once. For a word and its reversal with matching ends, remove one letter from each end of the word. The shortened pair still consists of reversals, remains distinct and agrees through k. Its orientation can again be normalized.

## Unrestricted first stage

Write dᵢ=xᵢ−yᵢ∈{−1,0,1} and D(z)=∑dᵢzⁱ, with the leftmost symbol at index zero. Testing the wildcard pattern Jᵃ1 gives ∑binom(i,a)dᵢ=0 for 0≤a<k. Equivalently (z−1)^k divides D. The tests span all polynomials of degree <k over the rationals. Testing binom((i−1)/2,a), the odd positions have integral coefficients, so the even-position contribution must be integral. Testing binom(i/2,a) gives the corresponding odd-position constraint. This is the A6 reduction. [Seven-deck proof](../seven-deck-collision/PROOF.md)

For each parity, enumerate two disjoint groups of positions. The residue vector of one assignment must negate that of the other. Keep every such join, and match even and odd halves on opposite ordinary moments. The endpoint constraints are d₀=1 and dₙ₋₁≠0. Each permitted ternary vector has one decomposition into four assignments.

For the in-memory lengths through 63, census.cpp retains the A6 joins in RAM. Each component of the fractional residue is scaled by 4^(k−1). For lengths 64–67, stream.cpp uses a denominator 2^(a+v₂(a!)) in degree a, sufficient by the product formula for the half-integer binomial. The degrees use separate fields and an extra carry bit per field. After addition or biased subtraction, masking restores the independent residues. In both programs the coefficients are computed by multiplying the series for (1+t)^(±1/2) by (1+t)^floor(i/2). This includes exponent −1/2 at position zero. Each stored-quarter bucket may contain many keys and each key many records. The full residue is compared before emitting a pair of quarters.

A fixed linear combination of ordinary binomial moments modulo 2^64 is a necessary equality. Hash collisions can only add candidates. In the disk version both parities use the same bucket for the same target, with the odd hash negated. Each row carries its whole half in base three. Sorting within each bucket and visiting all equal keys preserves multiplicity. Exact binomial moments are rechecked after decoding each signed difference. Outputs are checkpointed by parity, match bucket and length.

## Unrestricted completion

Weight a pair of marked indices i<j by
```
H(i,j) = choose(i,l) choose(j-i-1,h),        l+h+2 ≤ k.
```
(The letters l,h count wildcards before and between the two marks.) This counts the choices of the other positions. Each H is extended symmetrically off the diagonal and set to zero on the diagonal. In the original A6 implementation, requiring both marks to be ones gives linear equations in the common bits after free/free terms cancel. census.cpp joins subsets on a 64-bit linear combination of these equations.

For the disk search, assign each marked bit b the signed weight 2b−1. This signed pattern count is an integer linear combination of ordinary pattern counts. Put cᵢ=xᵢ+yᵢ−1. It is zero at fixed differences, and ±1 at each free position. The two signed letters in x and y are cᵢ+dᵢ and cᵢ−dᵢ. Subtracting their two-mark products and dividing by two yields
```
sum on free i of cᵢ sum on j of H(i,j)dⱼ = 0.
```
In families.cpp, unrestricted mode assigns a separate column to each free position. For mirrored common bits the two reflected columns are added, counting a middle letter once. Reduction modulo the prime 65,521 preserves every integer solution. Row-reduction expresses the pivot signs in terms of the nonpivot signs. All nonpivot signs take both values. For many nonpivot signs the program splits them in half and joins on the first two pivot equations with each of the four possible right sides. Every pivot is then checked for a residue of +1 or −1. A nonempty full-column-rank system has no signed solution. All survivors are reconstructed and checked on the full integer decks. This makes the procedure exhaustive even if some modular constraints lose rank.

The full-deck trie starts with one empty pattern. At each letter b, visit existing pattern nodes in decreasing order of length, adding the old count for p to the count for pb. Thus a position is used at most once. Every embedding either ends there or was already counted. For the C++ censuses, each stored deck count is at most choose(109,9), safely within 64 bits. The standalone Python and Lean checks use unbounded natural numbers.

## Why an eight-deck reversal collision is a nine-deck collision

Work with formal power series completed by degree. Let T be the substitution X_b ↦ (1+X_b)⁻¹−1. For A=G(w), B=G(reverse w), one has T(A)=B⁻¹ and T(B)=A⁻¹. Hence
```
T(A−B) = B⁻¹(A−B)A⁻¹.
```
If A−B first differs from zero in degree j, the right hand side has that same leading term. The substitution multiplies the leading term on the left by (−1)^j. In characteristic zero j must be even. Consequently agreement through 2m implies agreement through 2m+1 for a reversal pair. The argument extends to every alphabet. In particular the two restricted minima R(8) and R(9) coincide (at the lengths of interest n≥9). A palindrome itself is excluded from both minima.

## Exhaustive reversal search

In a normalized reversal pair, dᵢ=−dₙ₋₁₋ᵢ and the common bits are symmetric. At a center position d=0 automatically. In the coordinate 2i−(n−1), all even moments vanish identically. The one-mark tests through order nine reduce exactly to four equations
```
sum eₜ tʲ = 0,     j = 1,3,5,7,
```
with one ternary sign eₜ per positive doubled radius t. The largest radius has sign +1 by normalization (the sign is taken on the left member). The polynomial change of basis is invertible over the rationals. These four equations are equivalent to the one-mark constraints only. The length-49 counterexample in verify.py satisfies even the order-nine divisibility test and has different eight-decks.

There is an exact mixed-moment formulation. For every t≤k and nonnegative gap sizes a₀,…,aₜ with t+∑aⱼ≤k, sum over increasing t-tuples of positions. Weight the difference of the products of their bits in the two words by the product of binomial coefficients choosing aⱼ unused positions from gap j, including the two outside gaps. This is exactly the difference of the counts for the wildcard pattern Jᵃ⁰1Jᵃ¹1…1Jᵃᵗ. Equality of all these sums is necessary. It is sufficient because the indicator of a required zero is one minus the indicator of a required one; expanding this identity at all zero positions recovers every literal pattern count. The search uses t=1 for signed differences, t=2 for linear constraints on the remaining bits, and all literal patterns for the final decision.

reverse.cpp tables all ternary assignments on the twelve smallest radii and searches the other radii in descending order. For any tested odd polynomial P of degree at most seven, a partial sum can be cancelled only if its absolute value is at most the sum of |P(t)| over all remaining radii. Every pruning threshold is calculated on those very radii, in integers. The implementation tests coordinate powers and products t∏(t²−r) with integer r chosen for pruning efficiency. The remaining moment vectors are joined by a 64-bit linear hash and all four coordinates are verified exactly. For n≤109, even an absolute bound of 8·55·109⁷ for the terms in a supporting-plane dot product fits in signed 64 bits. The unsigned hash arithmetic is deliberately modular.

Each surviving sign vector is filled using the two-mark equation above with mirrored columns. For the faster implementation the scalar column aᵢ is a fixed hash of the vector of coefficients. Five signed contributions at a time are added using a precalculated table. If T is the sum of all free columns, assigning +1 on a subset requires twice the subset sum to equal T modulo 2^64. If T is even this is one subset-sum equation modulo 2^63. List every left subset and every right subset; the join retains all matches, including duplicate sums. When there is a free sign, fixing one to −1 and explicitly trying both global sign choices at a match recovers every assignment: global negation preserves the homogeneous equations. The last test is the exact full deck. The initial search at 64–100 used the equivalent binary form with a fixed term and sorted subset sums. The revised implementation also recovers the six known order-seven reversals at 48.

For a sharded length the five signs following the outermost sign form a base-three number. The 243 disjoint jobs cover all their assignments. An unfinished shard never certifies an exclusion. At shorter lengths already excluded in the unrestricted search a reversal cannot collide either.

## Structured search and recursion

For positive integers a₁,…,aₖ, a pure product ∏(1−z^aⱼ) automatically passes the kth-order one-mark test. Try all nondecreasing exponent lists with sum n−1. Multiplication by later factors of shift ≥a leaves coefficients below a unchanged, so an out-of-range coefficient there rejects that branch. Accept final coefficients only in {−1,0,1}. Reflection multiplies this polynomial by (−1)^k in the sense z^(n−1)D(1/z)=(−1)^k D(z). Filling its zeros symmetrically produces two palindromes for even k and a reversal pair for odd k. This restriction was used for discovery. The separate unrestricted and reversal exclusions impose their respective full search domains. Borwein and Mossinghoff studied the height-one product search for the one-mark polynomial. [§2 and Table 1](https://www.cecm.sfu.ca/~pborwein/PAPERS/P153.pdf)

A second recursion supplies a guaranteed lift. If U=G(x) and V=G(y) agree through k, set E=U−V. For any word C, UC⁻¹V−VC⁻¹U=EC⁻¹V−VC⁻¹E in product notation (C stands for its series). Since C⁻¹V and VC⁻¹ have constant term one, the degree-(k+1) terms cancel. Whenever both group words reduce to positive words, these words agree through k+1. The empty C gives the usual x y versus y x doubling. To enumerate seam cancellations write C as a prefix of the right word followed by a suffix of the left word. Its inverse then cancels at the two sides of the seam. Testing each valid C for both concatenations yields the finite lifts in verify.py. Different positive reductions of the same group word agree by free reduction. These lifts establish upper bounds, not a recurrence for the exact minima.

## The padded order-nine check

The optional ORDER_NINE build of stream.cpp applies the same fractional joins at degree nine, retaining sign +1 at position zero and allowing the last sign to be zero. For n=72 the packed residue and its carry bits use 67 bits, so this build uses a 128-bit unsigned key and compares that full key after bucket selection. The ordinary-moment hash remains 64-bit and every matching moment is rechecked over the integers. The two-mark solve uses nine-deck weights with no reflection restriction.

Any same-nine-deck pair of length at most 72 can have its common prefix removed, be oriented with first difference +1, and be padded on the right with common zero letters to length exactly 72. Conversely, any surviving completed difference would be an actual collision at that length. Thus this single padded census tests all smaller lengths at once.

## Conclusions

The general order-eight census has zero full pairs at every n from 8 through 66 and two disjoint pairs at 67. The unrestricted order-nine padded row has 537 one-mark differences and zero completions, covering 9 through 72. In the reversal search every length from 64 through 108 has zero normalized full-deck pairs at order nine; the smaller lengths are covered by unrestricted exclusion. At 109 exactly two pairs survive. Combined with the parity identity this gives S(8)=67, R(8)=R(9)=109, and 73≤S(9)≤109. The lower bounds and counts use the computations. The explicit upper witnesses are checked in Lean.
