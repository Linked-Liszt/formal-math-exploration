# 1. Cyclic almost difference sets

Write C(s)=|D∩(D+s)|. Since Σ_{s≠0} C(s)=k(k−1), division by v−1 fixes the low value λ and the number of high shifts. In the following rows both levels are required. The counts of low and high shifts are respectively (4,49), (40,13), (42,12), (48,6), (52,2) in the five rows of the README.

### Period 54

Use coordinates (parity, residue mod 27) and write A,B for the two subsets of Z/27, of sizes a,b. Translation exchanges the parities, so take a≥b. The alternating character has squared magnitude (a−b)² = Σ_s (−1)^s C(s). If j of the t low shifts are even, the right side is k−(λ+1)+t−2j. The half-period shift has even overlap, because its matches occur in antipodal pairs. In both cases the half-period must be high. The 26 nonzero even shifts form 13 opposite pairs. For k=21, j=0,2,4 and only j=4 gives a square, hence (a,b)=(12,9). For k=27, at most 26 odd shifts can be low, so 14≤j≤26, even. The squares 53−2j in range are 25,9,1, giving (16,11),(15,12),(14,13).

For parity-preserving shifts the overlaps are C_A(h)+C_B(h), h=1,…,13 and their negatives. The number of low entries on this half-list is
13(λ+1)−binom(a,2)−binom(b,2). Enumerate each possible placement. For A take one representative modulo all translations and all 18 unit multipliers of Z/27. Each multiplier lifts to a unit of Z/54 by CRT, acting on both rows. Translation by an even residue can realize any common translation mod 27. For B initially take one representative modulo translations alone, then restore all 27 rotations relative to A. This uses multipliers as equivalences of the search problem. No assumption of a multiplier fixing the sought set is necessary.

The implementation walks every integer mask of each weight in increasing order by the next-combination bit formula. On first visiting an unmarked mask it emits it and marks its entire allowed orbit. It looks up the required complementary 13-entry profile for B using 4-bit fields. Every viable B has exactly the required key: B has weight at most 13, and an A whose profile is part of a solution cannot exceed the target in any digit. The A digits fit too: with a≤16, overlap 16 would require a weight-16 set invariant under a nonidentity rotation of order divisible by 3, impossible. Any arithmetic borrow from an incompatible target can only generate extra work, which the explicit per-lag check discards. For each retained pair, at relative rotation s replace B by B+s. For every parity-exchanging shift the overlap is |A∩(B+h)|+|A∩(B−h)|. Test h=0,…,13, which exhausts the possibilities by evenness in h. Together the checks cover all 53 nonzero shifts. An integer overlap at one of the two levels everywhere forces the prescribed multiplicities by the sum identity.

### Independent period-54 exclusion at weight 21

All four low shifts are even. In particular every parity-exchanging shift has overlap 8. Now fix the **smaller** row B of size 9. For each h=1,…,13, the dot product of A with the vector 1_(B+h)+1_(B−h) vanishes over F₂. The shift h=0 separately requires |A∩B|=4. Enumerate B by permuting nine ones and eighteen zeros, and keep the minimum over translations and unit multipliers. For each B, reduce the 13 equations to reduced row echelon form. Assign one free variable at a time to obtain a basis of possible A. Run through every sum of basis vectors in binary reflected Gray order. Discard the zero vector (wrong weight), retain weight 12 and intersection size four, then form the ordinary 54-bit mask and check its population split and all 53 shifted overlaps directly. This implementation shares neither the profile matching nor the generator used by the first exclusion.

| Binary rank | Number of smaller-row representatives |
|---:|---:|
| 1 | 1 |
| 3 | 1 |
| 4 | 1 |
| 9 | 45 |
| 10 | 115 |
| 12 | 2,399 |
| 13 | 7,146 |

The ranks account for 9,708 representatives and 314,834,944 vectors including the zero vector of each kernel. There are zero solutions.

### Period 55

Let H contain the high shifts. H is a union of 6, 3 or 1 opposite pairs at weights 24, 25 or 26. Enumerate all such subsets of the 27 inverse pairs, retaining H when its unsigned 55-bit mask is least under unit multiplication. Work in the binary group algebra F₂[X]/(X⁵⁵−1). For the support polynomial F of a solution, the coefficients of F(X)F(X⁻¹) are the prescribed overlap parities P. Thus evaluate at roots of unity before enumerating any lifts. All coordinates below are computed exactly.

Take K=F₂[g]/(g²⁰+g³+1), Q=2²⁰−1, z=g^(Q/55). The program verifies that g traverses all Q distinct nonzero residues and returns to 1. This also certifies the quotient is a field. The Frobenius orbits of characters of Z/55 have sizes 1,4,10,20,20: 2 has orders 4,10,20 modulo 5,11,55, and −1 is outside ⟨2⟩ modulo 55 (its exponent would be 2 mod 4 and 5 mod 10). Representatives have orders 1,5,11,55,55, the last two being z and z⁻¹. Fourier inversion holds since 55 is odd. Normalization by 1/55 is 1 in K.

The trivial Fourier coordinate is the parity of k. Its inverse contributes the all-constant mask with that bit. Each small nontrivial orbit of order d=5 or 11 has as inverse components precisely the repetitions of an even-parity d-bit block: those masks vanish at the trivial and other-order characters, and their dimension is d−1. Enumerate such blocks b, keeping those whose b(z_d)b(z_d⁻¹) equals P(z_d), z_d=g^(Q/d). Repetition has factor 55/d=1 in characteristic two at order d. A block and its rotations yield the same norm. A single translation can independently choose both small-block rotations by CRT, leaving H unchanged. Thus one rotation representative for each of the two small blocks suffices, **provided that both primitive characters still run through all allowed values**.

For the two primitive coordinates u=F(z), w=F(z⁻¹), the sole norm constraint is uw=P(z)=T, since P is reciprocal and Frobenius gives the other conjugates. For T≠0 iterate g^i with 0≤i<Q and w=g^(log(T)−i). For T=0 enumerate (0,0), (g^i,0) and (0,g^i). The inverse transform for the orbit of z has coefficient Tr(K/F₂)(u z^(−j)) at position j. The orbit of z⁻¹ gives its reflected counterpart with w. The code precomputes these linear maps on a binary basis and combines them by XOR. It XORs the two primitive pieces and the three lower-order pieces, then tests the exact population and every overlap h=1,…,27 against the specified H. Inverse symmetry supplies the remaining shifts. Thus every possible mask has an affine image in the tested cover, including cases with vanishing Fourier coordinates. The final exclusion depends on the executed integer search.

# 2. Circular statistics of six gaps

Take x=(4,6,5,2,0,1) and y_j=x_{−j}=(4,1,0,2,5,6), with subscripts modulo six. Their entries are permutations. Their unique 4 occurs at index zero in both, but their next entries differ. Thus no rotation identifies them.

Write w=x−3=(1,3,2,−1,−3,−2). It satisfies w_{j+2}=w_{j+1}−w_j cyclically. With ζ=exp(πi/3), the two characteristic roots are ζ and its conjugate; hence w_j=cζ^j+conj(c)ζ^(−j). Reflection swaps the two coefficients. Expand a product of d≤5 shifted entries of x and sum over the six possible origins. Each factor contributes 3, a positive frequency or a negative frequency. In a surviving term the excess of positive over negative frequencies is divisible by six. Its absolute value is at most five, so it is zero. The coefficient therefore depends on c only through |c|². Phases from the offsets stay fixed when c is conjugated. This proves equality of every statistic through degree five, with arbitrary repeated offsets.

For each integer m≥1, concatenate the six blocks 1 followed by m+x_j zeros, or the six blocks with m+y_j zeros. These are cyclically distinct six-one strings of common length N=6m+24. Lemma 33 for z=5 gives Ω(m⁶/log⁶m)=Ω(N⁶/log⁶N) traces for success 2/3 at fixed deletion probability 0<p<1 along this family. This matches the exponent in the constant-sparse upper bound. The probabilistic transfer uses the published lemma. [Burudgunte–Valiant–Wang, §5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.30/LIPIcs.ITCS.2026.30.html)

Deng–Moody §5 also prints P₁=Q₁(3X+1), P₂=Q₂(3X+1) with Q₁=(X+1)(X²+X+1)(2X²+5) and Q₂=(X+1)(X²+X+1)(2X²+X+4). In ascending powers these give q₁=(5,10,12,9,4,2) and q₂=(4,9,12,10,5,2). They satisfy q₂(j)=q₁(4−j). The unique 12 forces any identifying rotation to fix index 2, and the words differ. Subtracting their common mean 7 gives first harmonics, so the preceding argument applies. This identifies a qualifying permutation pair directly in published formulas. The paper's displayed weights in (5.1) come after multiplication by the common factor. [Deng–Moody, §5, pp. 494–495](https://doi.org/10.4153/CMB-2011-106-5)

# 3. Census at period 32

Represent each bracelet by its least unsigned 32-bit mask under all rotations and reflections. The binary necklace recursion extends the current word with the bit one period back, retaining the period, or increases that bit from 0 to 1 and starts a new candidate period. At length 32 it emits candidates whose period divides 32 and whose population equals the requested weight. The code verifies rotation minimality, discards any candidate having a smaller reflected rotation, and requires the remaining masks to be strictly increasing. Hence it cannot count a bracelet twice.

Completeness can be checked independently of the necklace generator. For each of the 64 dihedral permutations compute its cycle lengths d₁,…,d_s. Its fixed k-subsets are counted by the coefficient of X^k in ∏(1+X^dᵢ). By Burnside the sum divided by 64 counts bracelets. The verifier compares that integer to the number of representatives in each output row. Since the emitted masks are distinct canonical representatives, equality implies coverage.

At fixed k, store C(h) at h=1,…,16, using 5 bits per entry and three unsigned 32-bit chunks. C(h)≤16 in the enumerated rows, including at the antipode, so the key is injective on profiles. Sorting and counting runs of equal keys gives the exact fiber counts. Negation supplies h=17,…,31, and k gives C(0). Complementation commutes with the dihedral action and adds 32−2k to each overlap, so h(32,32−k,r)=h(32,k,r).
