# A content formula for the finite Radon normal operator

**Paper proof submitted for independent verification.** Work over the complex numbers and write $G_a=\mathrm{GL}_a(\mathbb F_q)$. A single incidence step is the Joyal–Street braiding on parabolically induced representations. The double crossing of two blocks is the full twist of their combined cuspidal factors divided by the twists internal to the two blocks. This identifies the action even on a constituent of induction that occurs more than once.

## Statement

**Convention (added after review, 2026-11-26).** For every cuspidal $\rho$, including those of rank at least two, the one-row partition $(m)$ labels the constituent of smallest degree of $\rho^{*m}$, that is, degrees are given by the hook formula with the factor $q^{d_\rho n(\alpha_\rho)}$. Formula (1) is false under the transposed labelling; see `CROSSCHECK.md`.

Use Green's parametrization of irreducible representations. A label $\alpha$ assigns a partition $\alpha_\rho$ to each cuspidal irreducible $\rho$ of $G_{d_\rho}$, with $\sum_\rho d_\rho|\alpha_\rho|=a$ for an irreducible $\pi_\alpha$ of $G_a$. Unlisted partitions are empty. Use the convention in which a single row on the trivial $G_1$ character labels the trivial representation. Put

$$
 C(\alpha)=\sum_\rho d_\rho\,c(\alpha_\rho),\qquad
 c(\tau)=\sum_{(i,j)\in\tau}(j-i).
$$

For a composition $(a_1,\ldots,a_b)$ put $s=\sum_{i<j}a_i a_j$. Choose an irreducible $\pi_{\alpha_i}$ of each $G_{a_i}$. Write $L_{\boldsymbol\alpha}^{\nu}$ for the multiplicity of $\pi_\nu$ in their parabolic induction product. Equivalently it is the product, over cuspidal labels, of the corresponding iterated Littlewood–Richardson coefficients. Write $D_\alpha=\dim\pi_\alpha$.

**Claim.** Each tuple with $L_{\boldsymbol\alpha}^{\nu}>0$ contributes the following eigenvalue and multiplicity. Add multiplicities whenever eigenvalues coincide.

$$
 \boxed{\quad q^{s+C(\nu)-\sum_i C(\alpha_i)}
 \quad\text{with weight}\quad
 D_\nu L_{\boldsymbol\alpha}^{\nu}\prod_i D_{\alpha_i}.\quad} \tag{1}
$$

These weights account for the entire spectrum on $\mathbb C[G_n/U]$. The exponents are integers. They are nonnegative because a rational eigenvalue of an integer matrix is an algebraic integer. The constant row sum $q^{2s}$ bounds the exponents above by $2s$.

## 1. The incidence step retains the frames

For a representation $X$ of $G_a$, write $X(A)$ for its transport to an $a$-dimensional space $A$ along isomorphisms. The parabolic induction product has the model

$$
 (X*Y)(E)=\bigoplus_{\dim A=a} X(A)\otimes Y(E/A).
$$

The Joyal–Street braiding $B_{X,Y}:X*Y\to Y*X$ sums over complements $H$ of $A$. Its term in the $H$-summand swaps factors, using the inverse of $H\to E/A$ and the map $A\to E/H$. Each term has coefficient one. With invariant Hermitian metrics on the factors and orthogonal direct sums, the fiber maps are unitary and the two directions use inverse maps. Consequently $B_{Y,X}=B_{X,Y}^*$. This complement formula and the braid and hexagon identities are the first external input. [Joyal–Street (1995)](https://doi.org/10.1006/jabr.1995.1278), [Street, §§2.8–2.9, including the matrix on complements](https://arxiv.org/abs/1201.2991).

Take $X(A)=\mathbb C[\mathrm{Iso}(\mathbb F_q^a,A)]$ and likewise for $Y$. These are regular representations. A basis element of $X*Y$ is a subspace framed by an ordered basis, with another ordered basis in its quotient. The standard element has stabilizer exactly $U=U_{(a,b)}$. Choosing a complement lifts the quotient basis uniquely. Thus the one-way map sends $gU$ to the sum of the $guV$, $u\in U$, with $V=U^{\mathsf T}$. The codomain labels the same two standard coordinate spaces in reverse block order. The reverse map sends $hV$ to the sum of $hvU$, $v\in V$. Their composite gives (7.2) of the posing paper with coefficient one per ordered pair. [Motorin–Yamashita, (3.1) and (7.2)](https://arxiv.org/html/2606.18002v2#S7).

For several factors, let $\Delta$ denote the positive braid reversing their order. It crosses every pair once. On an iterated product of regular representations its input is a flag with a frame on every successive quotient. Its terms are precisely the splittings of that flag into an ordered direct sum, with quotient frames lifted, read out as a reverse flag. To see the bijection, first cross the last factor with the entire preceding product, choosing a complement to the penultimate space. Then reverse the preceding factors in that space, transported to the quotient by the complement. Induction gives one choice per splitting. The opposite flag and the original flag recover each summand as the intersection of the corresponding prefix and suffix spaces. At the standard input the splittings are parametrized by $u\in U$. Reversing again therefore gives the Radon normal operator. The return reversal can use the outward crossings in reverse order, since both expressions are positive reduced lifts of the longest permutation. In particular the full twist $F=\Delta^2$ is positive definite, being $\Delta^*\Delta$ with invertible $\Delta$. This positivity argument also applies to words of arbitrary representations.

## 2. Squared singular values at a single cuspidal crossing

The diagonal block at $A$ of $B^*B$ in the subspace model is $q^{ab}I$. There are $q^{ab}$ complements, and for each complement the two fiber maps on the return to $A$ cancel. For $X=Y$ of positive rank, $B=B^*$ has trace zero because a subspace is never complementary to itself.

Two facts from Green theory suffice here. The induction of two distinct cuspidals is irreducible. Two copies of the same rank-$d$ cuspidal induce the sum of its row $(2)$ and column $(1,1)$ constituents, each once. The column degree is $q^d$ times the row degree. The last ratio follows from the hook formula since the shapes have the same hooks and the column has one extra power of $q^d$. [Green (1955)](https://doi.org/10.1090/S0002-9947-1955-0072878-2), [characteristic map and degree formula, §2](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/intersection-theorems-for-finite-general-linear-groups/5007627D69D7EEC667D102463ECA0A9C).

For distinct cuspidals, Schur's lemma and the diagonal trace give $B^*B=q^{ab}I$. For equal cuspidals let $x,y$ be the real scalars of $B$ on row and column. With $t=q^d$ and $h=q^{d^2}$, dividing both traces by the row degree gives

$$
 x+ty=0,\qquad x^2+ty^2=(1+t)h.
$$

Hence $x^2=ht$ and $y^2=h/t$. This determines which shape gets the larger squared singular value without choosing a sign convention for a braid generator.

## 3. The full twist on a word of cuspidals

Let $W=\rho_1*\cdots *\rho_\ell$ have strand ranks $r_i=d_{\rho_i}$. Write $m_\rho$ for the number of times color $\rho$ occurs. We need the full twist to be scalar on the **whole** $\pi_\nu$-isotypic summand, including its multiplicity space. This follows from the Joyal–Street presentation of the endomorphisms of a cuspidal word. Here is a direct dimension-and-support proof of that step. [Joyal–Street](https://doi.org/10.1006/jabr.1995.1278), [Street, §2.9](https://arxiv.org/abs/1201.2991).

Choose a direct sum $E=\bigoplus_{i=1}^{\ell}E_i$, with $\dim E_i=r_i$, standard prefix flag $A$, and stabilizer $P_A$. For a permutation $w$ of these labeled summands, let $A^w$ be the prefix flag in the new order. Let $N(w)$ be the sum of $r_i r_j$ over pairs whose order changes. Fix a reduced sequence of adjacent swaps from $A$'s order to $w$'s order. Starting at $A$, the total number of paths through flags allowed by the elementary incidence operators is $q^{N(w)}$. Indeed, at each swap one chooses a complement in the corresponding two-step subquotient, and each inverted pair crosses once.

There is a path to $A^w$ which at each step uses the coordinate summands as complements. The orbit of $A^w$ under $P_A$ has exactly $q^{N(w)}$ elements. To see this, compare $P_A$ with $P_A\cap P_{A^w}$. Both have the same invertible diagonal blocks. In the intersection, the off-diagonal block for each inverted pair must vanish, and all the other upper blocks remain arbitrary. Applying $P_A$ to the coordinate path gives at least one path to every flag of this orbit. The path and orbit counts coincide, so each such endpoint has exactly one path and there are no others. Its fiber map is an isomorphism, being a composite of transports and factor swaps.

Each permutation preserving the color word consequently gives an endomorphism of $W$ by its positive braid lift. These maps are linearly independent. For the fixed source $A$ their supports are disjoint: the dimensions of intersections of prefixes of $A$ and $A^w$ record which source block occurs in which target position (the successive double differences form a weighted permutation matrix). There are $\prod_\rho m_\rho!$ such permutations.

On the other hand, Green's characteristic map gives multiplicity $D=\prod_\rho f^{\nu_\rho}$ for $\pi_\nu$ in $W$, with $|\nu_\rho|=m_\rho$, since $s_{(1)}^m=\sum_{\tau\vdash m} f^\tau s_\tau$. Here $f^\tau$ counts standard tableaux of shape $\tau$. Thus $\dim\mathrm{End}_{G_n}(W)=\sum_\nu D^2=\prod_\rho m_\rho!$, using $\sum_{\tau\vdash m}(f^\tau)^2=m!$. The independent braid endomorphisms are a basis. The full twist commutes with all of them by centrality in the braid group, so it lies in the center of $\mathrm{End}_{G_n}(W)$. On each isotypic summand it is a scalar.

Fix such a summand and put $D=\dim\mathrm{Hom}_{G_n}(\pi_\nu,W)$. Compute the determinant of the full twist on this $D$-dimensional multiplicity space. Give Hom the inner product from the normalized trace of $f^*g$. Each crossing is an isomorphism to the multiplicity space for the permuted word. Absolute determinants in orthonormal bases multiply even though these intermediate spaces differ.

* For two different colors the squared absolute determinant contributes $q^{r_i r_j D}$ for their crossing in the outward reversal.
* For equal colors of rank $d$, let $D_+$ and $D_-$ be the multiplicities through the intermediate row and column constituents of that pair. Here $D_++D_-=D$. Tensoring the two-strand decomposition with the other factors by parabolic induction preserves orthogonal direct sums. Section 2 thus gives squared absolute determinant $q^{d^2D+d(D_+-D_-)}$.

These squared determinants of the outward steps give the determinant of $\Delta^*\Delta$. To evaluate the correction, put $\tau=\nu_\rho$ and $m=m_\rho\ge2$. Green's characteristic map gives $|\tau|=m$ and $D=\prod_\sigma f^{\nu_\sigma}$, where $f^\tau$ counts standard tableaux of shape $\tau$. Resolving the chosen pair first replaces $s_{(1)}^m$ in that color by $s_{(2)}s_{(1)}^{m-2}$ or $s_{(1,1)}s_{(1)}^{m-2}$. The other colors multiply both multiplicities by the same factor. By the symmetric-group branching rule, the two coefficients of $s_\tau$ count tableaux whose first two boxes form a row or column, respectively. Equivalently they are the multiplicities of the trivial and sign representations on restriction of the Specht representation $[\tau]$ to $S_2$. This argument applies to every occurrence of such a pair, regardless of its position in the word.

It follows that $(D_+-D_-)/D=\chi^\tau((12))/f^\tau$. The sum of all transpositions acts on $[\tau]$ by $c(\tau)$, because it is the sum of the Young–Jucys–Murphy elements, whose diagonal entries on a tableau are its box contents. Taking its trace gives

$$
 \binom m2(D_+-D_-)=D\,c(\tau).
$$

For $m=0,1$ the correction is zero. [Okounkov–Vershik, Young–Jucys–Murphy elements and contents](https://arxiv.org/abs/math/0503040).

Every unordered pair crosses once going out. Combining the determinants gives $q^{D(\sum_{i<j}r_i r_j+C(\nu))}$. Taking the positive $D$-th root of this determinant gives the central scalar

$$
 F_W|_{\nu}=q^{\sum_{i<j}r_i r_j+C(\nu)}I. \tag{2}
$$

## 4. Grouping strands into the prescribed blocks

Realize each $\pi_{\alpha_i}$ as a direct summand of a word $W_i$ of its cuspidals. This realization exists by Green's characteristic map. In the braid group the full twist of the concatenation is the full twist on the blocks, drawn with parallel strands in each block, times the product of the internal full twists. To verify the identity, factor the positive reversal of the individual strands into internal reversals followed by reversal of the blocks. This is a reduced lift of the longest permutation, since every pair crosses exactly once. Factor the return reversal in the opposite order and slide the internal reversals along the blocks using naturality. This yields

$$
 F_{W_1\cdots W_b}
  =F_{\mathrm{blocks}}\circ(F_{W_1}*\cdots*F_{W_b}).
$$

Naturality also gives the block operator on $\pi_{\alpha_1}*\cdots*\pi_{\alpha_b}$ by restriction to the chosen summands. On its $\nu$-isotypic part, divide (2) for the whole word by (2) for each internal word. The remaining pair weight is $\sum_{i<j} a_i a_j=s$, since each block rank is the sum of its strand ranks. The residual content is $C(\nu)-\sum_i C(\alpha_i)$. This proves the eigenvalue in (1). For the full decorated flag, decomposing each regular representation contributes $D_{\alpha_i}$ copies of $\pi_{\alpha_i}$. The $\nu$-isotypic piece of one such induction has dimension $L_{\boldsymbol\alpha}^{\nu}D_\nu$, proving the stated weight.

## Normalization checks

For two trivial block representations of ranks $k\le n-k$, Pieri's rule gives shapes $(n-j,j)$, $0\le j\le k$. Formula (1) gives exponent $2k(n-k)-j(n-j+1)$. Substituting $t=k-j$ recovers Proposition 7.9, including the constant eigenfunction at $j=0$. The full calculation also includes cuspidal and other nontrivial Levi types. [Motorin–Yamashita, §7.3](https://arxiv.org/html/2606.18002v2#S7.SS3).

The independent incidence computation and the character formula agree on every multiplicity in the tested range in NOTES.md. Check.lean verifies the consequence of the two real trace equations in §2 and the class-sum trace step in §3 conditional on its scalar action. The representation-theoretic inputs and the identifications of operators above require mathematical review.
