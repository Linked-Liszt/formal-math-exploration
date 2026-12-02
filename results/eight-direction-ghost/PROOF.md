# A candidate proof that eight lattice directions require twelve points per colour

**UNVERIFIED pending coordinator review.** Lemmas 1–7 prove the eight-direction claim. Its finite arithmetic consists of 85 pairs of matrices over the three-element field, or eight pairs up to a change of variables. Lemmas 8–10 are separate computer-assisted extensions for nine and ten directions.

## 1. Moments and the signed pairing

Let the two colours have size $n>0$, let $S$ be their disjoint union, and write $L(f)=\sum_F f-\sum_G f$. Let $V_j$ be the space of real polynomials of total degree at most $j$, $E_j$ its restriction to $S$, and $r_j=\dim E_j$. On $\mathbb R^S$ set $[u,w]=L(uw)$, with pointwise multiplication. This is a nondegenerate form of signature $(n,n)$.

For direction $v_i=(a_i,b_i)$, equal histograms imply $M_k(-b_i,a_i)=0$, where $M_k(U,V)=L((Ux+Vy)^k)$. Consequently $P_m=\prod_i(a_iU+b_iV)$ divides every $M_k$ as a rational binary form. In particular $L(V_{m-1})=0$, by comparing coefficients. More generally, whenever $L(V_s)=0$, $E_i$ is orthogonal to $E_j$ for $i+j\le s$. For $2j\le s$, a polynomial of degree at most $j$ that vanishes on one colour vanishes on all sites, by applying $L$ to its square. Thus $r_j\le n$.

If $2j+1\le s$, then $r_j\le n-1$. Indeed choose an exposed hull vertex $p$, interchange the colours if necessary to have $p\in F$, and let an affine linear $l$ vanish at $p$ and be strictly positive elsewhere on $S$. Surjectivity onto the functions on $F$ would give $q\in V_j$ equal to 1 at $p$ and zero on the rest of $F$. Applying $L$ to $l q^2$ forces $q=0$ on $G$, contrary to $L(q^2)=0$. **[M2]** The square identity identifies the kernel of restriction to $F$ with that of restriction to $S$, so this failure of surjectivity bounds $r_j$. These are the moment and positivity arguments in the seven-direction treatment, §§2 and 4. [Earlier notes](../seven-direction-ghost/NOTES.md)

## 2. The matrix of the first possibly nonzero moment

For a degree-$k$ form $A$, set $h_j=[U^j V^{k-j}]A/\binom{k}{j}$ and $H_d(A)=(h_{i+j})_{0\le i\le k-d,\ 0\le j\le d}$. If all moments of degree below $k$ vanish, the following hold.

1. If $q\in V_d$ vanishes on $S$ and has degree exactly $d$, its top coefficients give a nonzero kernel vector of $H_d(M_k)$. Multiply $q$ by each monomial of degree $k-d$ and apply $L$. All terms below degree $k$ disappear.
2. If $k=2t$, then $\operatorname{rank} H_t(M_k)\le 2(n-r_{t-1})$. Indeed $E_{t-1}$ is totally isotropic and $E_t\subset E_{t-1}^{\perp}$. The signed pairing on $E_t$ factors through $E_{t-1}^{\perp}/E_{t-1}$ of dimension $2n-2r_{t-1}$. Its pullback to the homogeneous monomials of degree $t$ has matrix $H_t(M_k)$.

The ranks are invariant under invertible rational linear substitutions and nonzero scalar multiplication. Explicitly, $A$ specifies a linear functional on homogeneous degree-$k$ monomials by the values $h_j$. Evaluation of this functional on products of forms of degrees $d$ and $k-d$ is the displayed matrix. The binomial normalization identifies substitution on $A$ with the dual change of variables for that functional (equivalently use homogeneous differential operators applied to $A$, divided by $k!$). Both monomial bases change invertibly.

## 3. A balanced reduction for split forms

For $m\ge2$ distinct rational linear factors, choose primitive integer coefficient vectors $v_i$. For a prime $p$ one may make a rational invertible change such that at most $\lfloor m/2\rfloor$ primitive vectors lie in any class of $\mathbb P^1(\mathbb F_p)$. The proof is the descent of the earlier §3 with prime $p$. Move a class of size $b>m/2$ to $a=0\pmod p$ by a unimodular change (a shear or a swap and shear suffices). Now multiply the second coordinate of all vectors by $p$, and divide the vectors in that class by $p$ to make them primitive. The sum of $p$-adic valuations of the pairwise determinants changes by $\binom m2-b(m-1)<0$. It is a nonnegative integer.

We also use the descent for $m=10,11$ with at most one pair of proportional factors. Omit that pair from the sum. Its formal contribution to the change would have been $1-2e$, with $e=1$ if the repeated direction belongs to the heavy class and 0 otherwise. The actual change is therefore at most $\binom m2-b(m-1)+1<0$ for the indicated $m$. All moves preserve the ranks in Lemma 2.

## 4. The octic rank lemma

For a product $P_8$ of eight distinct rational linear factors,
$\operatorname{rank}H_3(P_8)=4$ and $\operatorname{rank}H_4(P_8)\ge4$.

Apply Lemma 3 at $p=3$. **[M4]** Rescale the transformed product to the product of the balanced primitive integer representatives before reduction. This removes its possibly nonunit rational scalar without changing either rational rank. The entries $h_j$ have denominators prime to 3, since the eight-degree binomial row is $1,8,28,56,70,56,28,8,1$. Reduce $280H_d$ modulo 3. Up to a common unit the reduced form is a product of $U,U+V,U+2V,V$ with respective multiplicities $c_i\le4$ summing to eight. The following table gives the strings $280h_0,\ldots,280h_8$ modulo 3 for the listed assignments, and ranks by row reduction. The four residue classes can be freely permuted: the action of $\mathrm{PGL}_2(\mathbb F_3)$ on four points is faithful (three fixed points imply identity) and the group has order 24. The same change-of-bases argument as in Lemma 2 applies here since all the binomials are units (or lift the variable change to a matrix of determinant a 3-adic unit).

| Multiplicities | Entries | $H_3$ | $H_4$ |
|---|---|---:|---:|
| 4,4,0,0 | 000012021 | 4 | 5 |
| 4,3,1,0 | 000022011 | 4 | 5 |
| 4,2,2,0 | 000010101 | 4 | 5 |
| 4,2,1,1 | 000021120 | 4 | 5 |
| 3,3,2,0 | 000212121 | 4 | 4 |
| 3,3,1,1 | 000110220 | 4 | 4 |
| 3,2,2,1 | 000202020 | 4 | 4 |
| 2,2,2,2 | 001010100 | 4 | 4 |

For an alternative check, the default verifier multiplies the factors for all 85 ordered profiles and reduces both matrices directly. A nonzero minor over the residue field is nonzero over the rationals.

## 5. Common components and exceptional sites

The hull has at least $2m$ vertices. It spans the plane since a site needs a partner along each measured direction. Both supporting lines parallel to each direction carry at least one site of each colour and hence give two edges.

If all but $e>0$ sites lie on a real polynomial $B=0$ of degree $b$, and $b+e-1\le s$ with $L(V_s)=0$, there can be no exceptional sites. To isolate one, multiply $B$ by $e-1$ affine line equations, one through each other exceptional site, each avoiding the selected site. The signed sum of this polynomial consists of a single nonzero term.

For $m\ge8$, no conic contains $S$. A real line or union of two real lines has at most four hull vertices. For a real conic $B$ without a real line component, each measured line through a site meets the conic in exactly two distinct sites, since it has an opposite-colour site. As in the seven-direction §5, the homogeneous quadratic part $B_2(v)$ must be nonzero, and the affine map
$$p\longmapsto p-\frac{\nabla B(p)\cdot v}{B_2(v)}v$$
exchanges each site with its partner. Its linear part acts as minus one on $v$ and identity modulo $v$, so these are distinct orientation-reversing symmetries. For completeness, the affine group preserving the spanning finite set acts faithfully on it, fixes its centroid, and has rational linear parts because the sites are rational. Averaging an inner product makes its linear representation orthogonal. Its rotation subgroup is cyclic, with generator of rational trace equal to a sum of roots of unity, hence an integer of absolute value at most two. The possible orders are $1,2,3,4,6$. The orientation-reversing coset has at most six elements, a contradiction. [Earlier conic argument](../seven-direction-ghost/NOTES.md)

We use affine plane Bézout over $\mathbb C$: for two degree-at-most-$t$ polynomials with gcd $B$ of degree $b$, at most $(t-b)^2$ common zeros lie off $B=0$. Divide by the gcd and homogenize to actual degrees; there is no common component at infinity. A constant residual has no zeros. A normalized gcd of real polynomials is real by conjugation. For a vector space of at least two independent polynomials, two real members can be chosen with gcd equal to the gcd of the entire space: fix a nonzero member and avoid, in the choice of the second, the finitely many proper linear subspaces defined by excess divisibility by any irreducible factor of the first. This also allows avoidance of the span of the first. Multiplicities are included by using the first power beyond that present in the common gcd.

## 6. Quartics through the support

Suppose $m\ge8$, $|S|>16$, and $L(V_7)=0$. Two independent quartics (degree at most four) through $S$ force a cubic through $S$. Four independent quartics through $S$ are impossible.

Choose the pair as in Lemma 5. Gcd degree zero would give at most 16 sites. Degree one gives at most nine off a line, thus at most eleven hull vertices. Degree two gives at most four off a conic; the exceptional-site argument with $s=7$ puts every site on that conic, which Lemma 5 excludes. Degree three gives at most one off a cubic, which similarly forces a cubic through all sites. Independent quartics cannot have gcd degree four. Finally multiples of a fixed cubic in $V_4$ have dimension three, so a four-dimensional space cannot have gcd degree three either.

## 7. Eight directions

**[M1]** We can see $n\ge9$ internally. Otherwise $r_3\le n-1\le7$, giving at least three independent cubics through $S$. Choose two independent members. A constant gcd allows at most nine sites, whereas Lemma 5 gives at least sixteen hull vertices. A linear gcd leaves at most four sites off its line, giving at most six vertices. A quadratic gcd leaves at most one exception, eliminated by Lemma 5, forcing a forbidden conic. A cubic gcd would make the two cubics proportional. Suppose $n\le11$. Lemma 1 gives $L(V_7)=0$, $M_8=\lambda P_8$ and $r_3\le n-1$. If $r_3<10=\dim V_3$, a nonzero polynomial of degree at most three vanishes on $S$. **[M3, exact-degree convention]** For a nonzero relation of degree $d\le3$, multiplication by $x^{3-d}$ gives a relation of degree exactly three, as required by Lemma 2(1). By Lemmas 2(1) and 4, $\lambda=0$.

In the remaining case $r_3=10$, Lemma 2(2) gives $\operatorname{rank}H_4(M_8)\le2(n-10)\le2$. Lemma 4 again gives $\lambda=0$. Thus in both cases $L(V_8)=0$. All quartics vanishing on one colour vanish on both, so at least $15-n\ge4$ independent quartics vanish on $S$. Lemma 6 excludes this since $2n\ge18$. The published twelve-point example therefore attains the candidate minimum. This proof uses no bounded coordinate search and does not assume the project's seven-direction minimum. [Published lower bound](https://arxiv.org/html/1406.0781v3#S2) · [Published example, Fig. 12(c)](https://arxiv.org/html/1809.06141#S8.SS1)

## 8. Finite rank lemmas for the extensions

The additional rank bounds are listed below. A split degree-$k$ form in this table has rational factors, distinct except for at most one double factor in degrees 10 and 11. In the last row the ten linear factors are distinct, and the remaining quadratic is arbitrary, nonzero and rational. Scaling any form by a nonzero rational is immaterial.

| Degree and form | Required lower bounds | Maximum modulus used |
|---|---|---|
| 9 split | $H_4:5$ | 16 |
| 10 split | $H_3:4,\ H_4:5,\ H_5:5$ | 32 |
| 11 split | $H_3:4$ | 2 |
| 12, ten linear factors times a quadratic | $H_3:4$ | 16 |

Here is the exhaustive proof procedure, implemented in the standalone verifier with the flag `--extensions`.

1. Balance the linear factors at 2 by Lemma 3 (only the ten specified ones in the last row). Permute the three residue classes to put their counts in descending order. Fix one actual factor in each occupied class to its target $U,U+V,V$, respectively, up to nonzero scalars. To justify this normalization, representatives of two different classes form a basis over the rationals with odd determinant after primitive scaling. In this basis a representative of a third class has both coefficients 2-adic units. Diagonal unit rescaling fixes its projective position as well. Composing source and target basis changes gives a rational transformation invertible modulo 2. The same argument with just two representatives needs no third vector. All other factors remain primitive after unit normalization in these coordinates. This explains the fixed first factor in each occupied class.
2. At modulus $2^l$, the other individual factors have all possible residues $U+tV$ for even or odd $t$ in the first or second class, or $tU+V$ for even $t$ in the third class. Iterate multiplication over these lists, retaining distinct coefficient tuples. This overincludes all lifts, including coinciding factors. In degree twelve, independently scale the transformed quadratic to primitive coefficients and normalize its first odd coefficient to one. Enumerate every such triple of residues and multiply.
3. Multiply the matrix entries by $\operatorname{lcm}_{j}\binom{k}{j}$ before reduction. Pivot on a unit, eliminate the pivot column and delete its row and column. Each unit pivot certifies one rational rank for **every** lift: the exact Schur complement over rationals with odd denominators reduces to the computed one. If there is no unit, every entry of the exact remaining matrix is divisible by 2 in this local ring. Divide all entries and the modulus by 2 and continue. If the modulus reaches one, only the pivots already counted are certified. This provides a lower bound without treating the residue ring as a field.
4. Refine the modulus for the coefficient tuples whose bounds are still insufficient. All tuples certified at a coarser precision keep their bounds. The verifier enumerates normalized products afresh at each precision, comparing their coefficient residues and normalized quadratic residues to the previous failures. At the tabulated precision all remaining tuples pass. The number of linear-factor profiles in the four rows is respectively 3, 5, 4, 5. The log data and checks are described in [NOTES.md](NOTES.md). This proves the finite claims conditionally on the reproducible arithmetic.

## 9. Nine directions

Suppose $n\le14$. By Lemma 7 and deletion of a direction, $n\ge12$. Since $L(V_8)=0$, the quartic evaluation rank is at most $n<15$, giving a quartic through $S$ (raise its degree to exactly four if necessary). The degree-nine moment is a multiple of $P_9$. Lemmas 2(1) and 8 force it to vanish. Now the vertex argument gives $r_4\le n-1\le13$. Two independent quartics through $S$ force a cubic by Lemma 6.

We record the evaluation ranks on such a cubic $B$. For $j=5,6$ and $|S|>3j$, whenever $L(V_8)=0$ and $m\ge8$, every member of $V_j$ vanishing on $S\subset\{B=0\}$ is a multiple of $B$. Indeed a smaller gcd between it and $B$ of degree zero gives at most $3j$ sites. Gcd degree one yields at most $2(j-1)$ sites off a line and at most $2(j-1)+2\le12$ vertices. Gcd degree two yields at most $j-2\le4$ off a conic, ruled out by Lemma 5. A lower-degree containing curve was already excluded. Hence $r_j=\dim V_j-\dim V_{j-3}=3j$.

With lower moments now zero, $M_{10}$ is $P_9$ times a rational linear form or zero. A nonzero one contradicts the cubic relation and the degree-ten $H_3$ rank in Lemma 8, including the possible double factor. Thus $L(V_{10})=0$ and $15=r_5\le n$, a contradiction. The resulting candidate interval is $[15,18]$.

## 10. Ten directions

Suppose $n\le17$; Lemma 9 gives $n\ge15$. We have $L(V_9)=0$. We first show $M_{10}=0$. If $r_4<15$, choose a quartic through $S$ and use full column rank of $H_4(P_{10})$ in Lemma 8. If $r_4=15$, Lemma 2(2) bounds the middle rank by $2(n-15)\le4$, whereas $H_5(P_{10})$ has rank at least five. In either case the multiplier of $P_{10}$ is zero.

At least $21-n\ge4$ independent quintics now vanish on $S$ by the square identity. Choose a pair realizing their common gcd as in Lemma 5. Gcd degree at least four is impossible because the multiples of a quartic in $V_5$ have dimension three. Degree zero gives at most 25 sites. Degree one leaves at most 16 off a line and thus at most 18 hull vertices, fewer than 20. Degree two leaves at most nine off a conic; Lemma 5 applies since $2+9-1=10$. Degree three leaves at most four exceptional sites and Lemma 5 puts all sites on the cubic. This is the only remaining case.

The possible next moment $M_{11}$ is $P_{10}$ times a rational linear form. If nonzero, its $H_3$ has full column rank by Lemma 8, contradicting the containing cubic by Lemma 2(1). The next possible moment $M_{12}$ is $P_{10}$ times a rational quadratic. The last row of Lemma 8 and the same cubic relation force this moment to vanish too. Consequently $18=r_6\le n$ by the cubic evaluation count in Lemma 9 and the square identity. This contradiction gives the candidate interval $[18,20]$. The verified size-18 and size-20 upper examples for nine and ten directions, respectively, are the published products identified in the [thesis, Table 3.1](https://mediatum.ub.tum.de/doc/1453778/882647.pdf).
