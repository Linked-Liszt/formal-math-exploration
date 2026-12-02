# Proofs for A8

## 1. Binary spatial Radon bases

Write N for the number of labelled points. Over the two-element field every pair is a line. The row belonging to xy is the rational vector with ones at x and y. In its kernel a function must change sign across every edge. A connected bipartite component therefore has a one-dimensional kernel (this includes an isolated point). On a component with an odd cycle the sign change around the cycle forces zero, which propagates to every vertex. This proof works over any field of characteristic different from two.

Every injective family contains a row basis. Hence inclusion-minimal injective families have N rows, and every injective family with N rows is minimal. In a full-rank graph each component has a cycle, hence at least as many edges as vertices. Equality of the global counts forces equality in every component. Removing a spanning tree leaves one edge, so there is exactly one cycle, and it must be odd. Conversely these conditions kill the kernel on every component. This recovers Grinberg's criterion.

**Closed sum.** Let r_k be the number of cycles of length k, for odd k≥3, and put m=Σ k r_k. Sum over all nonnegative multiplicities with 1≤m≤N. Then

    A(N) = Σ N! / ((N-m)! ∏ (2k)^{r_k} r_k!) · F(N,m),
    F(N,m) = m N^{N-m-1}  for m<N,     F(N,N)=1.

To see the first factor, order m chosen labels, cut them into blocks at the prescribed lengths in increasing length order, and divide by rotations, reversals and permutations of equal-length blocks. The remaining edges are precisely a spanning forest rooted at the m cycle vertices with one root per tree. For completeness, contract the m prescribed roots to one distinguished vertex *. Keep each edge's original endpoint when expanding *. A tree on the N−m other labels and * lifts in m^{deg(*)} ways, since its incident edges choose roots independently. A forest contracts to a tree and these operations are inverse. For N>m the Prüfer word has length N−m−1 and deg(*) is one plus the number of occurrences of *. Summing the weights of all words gives m((N−m)+m)^{N−m−1}. For m=N the forest is empty. This proves the sum without a recursion or empirical parameters.

Equivalently, with T=z exp(T) the rooted labelled tree series,
A(N)=N![z^N] exp(Σ_{k odd≥3} T^k/(2k))=N![z^N] exp(−T/2)((1+T)/(1−T))^{1/4}.
Each vertex of a cycle carries a rooted tree, and exponentiation takes a set of connected components. In particular Lagrange inversion gives the single coefficient

    A(N) = (N−1)!/2 · [t^{N−1}] e^{(N−1/2)t} ((1+t)/(1−t))^{1/4} t²/(1−t²).

The verifier also computes c(v), the one-cycle summands at N=v, and forms
A(0)=1, A(N)=Σ_{v≥3} binom(N−1,v−1)c(v)A(N−v). The component containing the least label distinguishes the first factor.

**Brute-force coverage.** On 4 and 8 points the verifier traverses increasing lists of distinct edges, dropping a branch immediately when a row is dependent. It uses ordinary incremental elimination modulo three, which has the same final full-rank criterion by the kernel proof. On 16 points a literal loop has 31,044,058,215,401,404,845 subsets. Instead the verifier branches on every rank-increasing next edge, with exact multiplicities aggregated by the kernel of the current rows. This exhaustive search does not use unicyclic counts, rooted forest counts, or cycle types.

An unforced component is specified by the sizes (a,b) of the two classes on which a free parameter occurs with opposite signs. A forced component has t entries equal to zero. A new edge raises rank precisely when its equation is nonzero on the old kernel. Within a free component there are binom(a,2)+binom(b,2) such edges, all forcing it to zero. Between free components (a,b),(c,d), there are ac+bd ways to identify the two parameters with opposite signs, and ad+bc ways with equal signs. Between forced and free components there are t(a+b) ways, forcing the free component. All remaining edges vanish on the kernel. Sorting the class sizes and component list therefore preserves every continuation count. A previously selected edge can never increase rank again. Every basis has exactly N! increasing-rank insertion orders, so division by N! yields the count. This proves completeness of the symmetry-compressed brute force.

## 2. Hexagon identity

Use the uppercase labels of the right-hand drawing and the lowercase labels of the left. In this section a *coupling* of distinct terminals is minus the corresponding Laplacian entry. Let s=α+β, t=ijk s. Replace only the last monomial of γ, changing ghijkℓq to ghjkℓq (delete i). The proof below uses ordinary l for ℓ. It proves conditional response equivalence for every positive input with positive transformed conductances.

**A two-vertex calculation.** The two hidden vertices of a half-hexagon have a connecting edge of weight v. They have separate ports attached by weights r₁,r₂. Their other neighbours belong to the common boundary (mid-left, hub, mid-right). Put their conductances to that boundary in the columns of a 3×2 matrix B. Let w=Bᵀ1 and

    M = [[w₁+r₁+v, −v], [−v, w₂+r₂+v]],   Δ=det M.

Port conductance matrix D=diag(r₁,r₂). Apart from direct boundary edges, off-diagonal couplings after eliminating this pair are entries of B M⁻¹ Bᵀ, B M⁻¹ D, and D M⁻¹ D. The two halves contribute additively because their interiors have no connecting edges.

For a scalar λ define ρ=1/(1+λΔ), u=1+λ adj(M) w (the first 1 in the vector formula denotes the all-ones vector), U=diag(u). Make these changes:

    B' = B U,    D' = ρ D U,    v' = ρ u₁u₂ v.

The hidden Laplacian becomes M'=ρ U M U. Off diagonal this follows from v'. For diagonal entry i, divide by ρuᵢ. The required equation is
wᵢ/ρ + rᵢ + uⱼv = uᵢ Mᵢᵢ, which follows from M(u−1)=(1/ρ−1)w. The inverse hence shows that the mixed shared-boundary/port couplings are invariant. The indirect port-pair coupling is multiplied by ρ. It is restored by adding the direct edge increment ρλr₁r₂v, since its old value was r₁r₂v/Δ. The shared-boundary coupling matrix gains λ B adj(M) Bᵀ before correcting direct edges.

**Specialization.** Each row below lists the two columns of B, the two port weights, the join, and the parameters.

| Half | B columns, order mid-left/hub/mid-right | (r₁,r₂); v | λ | ρ |
|---|---|---|---|---|
| bottom | (h,b,0), (0,a,l) | (n,m); g | −q/s | s/(gmn) |
| top | (i,d,0), (0,e,k) | (o,p); j | ghlq/t | t/(t+γ+δ) |

In the bottom block, s−gmn=qΔ. With x=α+(b+h)mq, y=α+(a+l)nq, the bottom u is (y/s,x/s). In the top block γ+δ=ghlqΔ; the extra i in print breaks this equality. In particular the repaired γ equals ghlq times ((d+i+j)(e+k+j)−j²). Put U₀=γ+(d+i)ghlpq, V₀=γ+(e+k)ghloq. The top u is (1+U₀/t,1+V₀/t). These six polynomial equalities follow by multiplying the displayed 2×2 matrices and are also checked in Lean.

Substitution gives A,B,H,L from the bottom B', G from v', and N,M from D'. The top B' gives D,E,I,K, its v' gives J, and its D' gives O,P. The direct port increments are −q below and ghjlopq/(t+γ+δ) above, giving precisely Q above.

For the three common terminals the mid-left to mid-right increment sums to zero: its two terms are −q hgl/s and (ghlq/t)ijk. For the other two pairs one subtracts the computed increments from c and f. Writing Mᵀᵒᵖ and Mᵇᵒᵗ for the two hidden blocks, the resulting direct weights are

    C = c + (q/s)h[b Mᵇᵒᵗ₂₂ + ag] − (ghlq/t)i[d Mᵀᵒᵖ₂₂ + ej],
    F = f + (q/s)l[a Mᵇᵒᵗ₁₁ + bg] − (ghlq/t)k[e Mᵀᵒᵖ₁₁ + dj].

Expanding gives exactly the printed C and F. This accounts for all 17 output conductances. All off-diagonal entries agree, including every pair involving the hub. The diagonal entries follow from zero row sums, which elimination preserves since constant potential generates zero current. The positivity hypothesis ensures valid electrical networks. Reflection of the drawing interchanges the directions in which the same local equivalence can be used.

## 3. Real heterogeneous cyclic moments

Take the unnormalized DFT of each real signal as (u,z,conj z). Write E for the two-point distribution over components. Applying the DFT separately in every tensor index is invertible and averaging shifts retains just frequency tuples with sum zero. In degrees one to three these give precisely

    Eu, Eu², Eu³, E|z|², E(u|z|²), E z³   (the last is complex),

together with permutations and conjugates. Indeed the triples are 000,012,111,222 up to permutation. This is seven real coordinates.

Put m_r=Eu^r, m₀=1. If the two u's are distinct, m₂−m₁²=w₁w₂(u₁−u₂)²>0. Their annihilating quadratic X²−sX+p satisfies m₂−sm₁+p=0 and m₃−sm₂+pm₁=0. Thus s=(m₃−m₁m₂)/(m₂−m₁²), p=sm₁−m₂. Sorting its roots removes exchange symmetry. The weights follow from m₀,m₁, and the squared magnitudes |zⱼ|² follow from E|z|²,E(u|z|²) by the same two-point linear system with columns wⱼ(1,uⱼ). In particular every real solution has these same means, weights and radii.

Let P=w₁ z₁³, Q=w₂ z₂³ and S=P+Q. The only unknown P lies on circles with centres 0,S and radii |P|,|Q|. Provided Im(P conj Q)≠0 they intersect transversely in exactly two points. Explicitly Re(P conj S)=(|S|²+|P|²−|Q|²)/2 and the second point is S conj(P)/conj(S), reflection about the line through 0 and S. Each determines Q and the roots of each component cube differ exactly by cyclic shifts. Each root and its conjugate give a real inverse Fourier transform when used in the paired frequency slots. Thus the two intersections give exactly two inequivalent real orbits. Neither exchanging components nor reflecting both signals is an extra identification after mean ordering, except for the permitted component exchange already removed.

The excluded conditions u₁=u₂ or Im(z₁³ conj(z₂³))=0 are polynomial zero sets in real coordinates. For the fixture in README, take ω²+ω+1=0 and z=x₀+x₁ω+x₂ω². Its cubes are 1−18ω and 152+144ω, with nonzero real-plane determinant since 1·144−(−18)·152≠0. The means differ. This makes the open set nonempty and dense, also relative to positive weights. It proves the count generically and supplies a rational fixture inside the asserted open set.

For context the smaller equality cases K=2,p=1 and 2 give one generic class by the same quadratic for the means. At p=2 the alternating mode is real, with square recovered componentwise from its second and mean-weighted third moments. Its two signs are the two shifts. These are paper deductions.

## 4. Complex phase retrieval control

For M=2 lift x to the Hermitian matrix X=xx*. Every measured intensity for frame vector φ equals φ*Xφ. Use coordinates (X₁₁,X₂₂,Re X₁₂,Im X₁₂). For φ=e₁,e₂,e₁+e₂,e₁+i e₂ the four real measurement rows are (1,0,0,0),(0,1,0,0),(1,1,2,0),(1,1,0,−2). Their determinant is −4. Thus X is uniquely determined, and so is x modulo phase, including the zero signal. The determinant is polynomial in all real and imaginary frame coordinates; being nonzero at this frame certifies a nonempty real Zariski-open set of injective frames. Replacing the last vector by e₁−e₂ makes every frame vector real, so (1,i) and (1,−i) collide and are inequivalent. This is the singular control.
