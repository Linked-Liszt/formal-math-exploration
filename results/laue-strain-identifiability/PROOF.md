# Exact identifiability from indexed Laue lines

Work in reciprocal lattice coordinates. If the physical map is $F$ and the known reference basis is $B_0$, write $A=FB_0$. Right multiplication by $B_0^{-1}$ recovers $F$ once $A$ is known. Parallelism here means membership in a line and includes zero, so singular trial maps also belong to the linear solution space $V$. For invertible candidates, a scalar relating two solutions must be nonzero. Unsigned lines leave its sign free. A positive-determinant convention selects one sign in dimension three.

## T2. Which degrees of freedom survive?

Choose a maximal independent family of observed vectors $b_1,\ldots,b_r$ and extend it to a basis of the ambient space. Write $T=A^{-1}X$. Each used basis vector is an eigenvector of $T$, with eigenvalue $s_j$. For any observed $v=\sum c_j b_j$, the condition $Tv=t v$ says precisely $s_j=t$ for each $j$ with $c_j\ne0$. Join two used indices when some observed vector has both coefficients nonzero. There is one independent real scalar per connected component. The images of the remaining $3-r$ basis vectors are arbitrary vectors in three-space. These parameters construct every solution and are unique. In particular, with $C$ the number of components,

$$\dim V=C+3(3-r).$$

This also specifies the identifiable restriction. On the span of each component, $X$ agrees with a scalar times $A$. The graph needs only the input indices. Changing multiplicities, signs or nonzero lengths leaves the answer invariant. The Lean equivalence in the dimension proof parametrizes the unused columns directly as images under $X$.

| Observed projective directions | $r$ | $C$ | $\dim V$ |
|---|---:|---:|---:|
| None | 0 | 0 | 9 |
| One line, any multiplicity | 1 | 1 | 7 |
| Two distinct lines | 2 | 2 | 5 |
| At least three distinct lines in one zone | 2 | 1 | 4 |
| Three independent lines | 3 | 3 | 3 |
| At least three distinct lines in one zone, plus one off-zone line, possibly repeated | 3 | 2 | 2 |
| A frame among the observations | 3 | 1 | 1 |

## T1. Necessary and sufficient frame condition

Four spots form a projective frame exactly when three form a basis and the fourth has three nonzero coordinates in it. Indeed replacing basis vector $j$ by the fourth multiplies the basis determinant by its $j$-th coefficient. The fourth spot therefore forces all three eigenvalues to agree. This gives $V=\mathbb R A$.

Conversely, dimension one forces $r=3$ and a connected support graph. A spot of full support already completes the chosen basis to a frame. Otherwise a connected graph on three vertices contains two edges sharing a vertex. Relabel coordinates so two spots are $x=(a,b,0)$ and $y=(c,0,d)$ with $abcd\ne0$. The observed vectors $x,b_2,b_3$ are a basis. In this basis $y$ has coordinates $(c/a,-bc/a,d)$, all nonzero. Thus the configuration still contains a frame. This step matters when *no single spot* completes the initially chosen basis. In a degenerate configuration an independent solution $Y$ also gives nonscalar invertible alternatives $A+\epsilon Y$ for all sufficiently small nonzero real $\epsilon$, by continuity of determinant.

## T3. Rational recovery and orientation ambiguity

Let $M$ be the relative map in lattice coordinates. Take integer frame columns $h_1,h_2,h_3,h_4$ with $Mh_j=\lambda_j k_j$, where the $k_j$ are integral and all $\lambda_j$ are nonzero. The first three columns on each side give invertible rational matrices $B$ and $K$. Put $c=B^{-1}h_4$, $d=K^{-1}k_4$. Both coefficient vectors are rational. Comparison in the $K$ basis gives $c_i\lambda_i=\lambda_4 d_i$, and all $c_i$ are nonzero. Hence
$$M=\lambda_4 K\operatorname{diag}(d_i/c_i) B^{-1}.$$

The Lean proof uses an equivalent descent argument. Choose a nonzero entry of $M$ and a rational-linear functional $f:\mathbb R\to\mathbb Q$ taking that entry to one. Applying $f$ entrywise produces a nonzero rational matrix $Q$. Integer input and output indices imply $Qh_j=f(\lambda_j)k_j$ for each observation. T1 applied to $M$ forces $Q=tM$ with $t\ne0$.

Clearing denominators and choosing the sign gives $\alpha M$ integral for some $\alpha>0$. Conversely this integrality sends every lattice direction to a lattice direction. For physical orientations $g,g'$ and a reciprocal basis $B_0$, use $M=B_0^{-1}g'^{-1}gB_0$. Then $\alpha M$ integral says precisely $\alpha g'^{-1}g\Gamma\subseteq\Gamma$. This identifies the alternatives for observations containing a frame with the similarity rotations of the reference lattice. The cubic argument below uses orthogonality in Cartesian cubic coordinates.

Write a proper rotation as $M=cQ$. From the first column norm, $c^2 q=1$ for a nonzero rational $q=\sum_i Q_{i1}^2$. From the determinant, $c^3\det Q=1$. Consequently $c=q/\det Q$ is rational. Orthogonality alone gives the square relation, while the odd dimension supplies the needed odd power. The 45-degree rotation about the third axis sends every integer line in the first two coordinates to an integer line and fixes the third axis. Its entries include $1/\sqrt 2$, and the observed zone plus the axis contains no frame.

## T4. Harmonic order and an energy measurement

Let $p$ be the primitive integer index of the measured line. Bézout gives an integral $u$ with $u\cdot p=1$. For any integral $k=tp$, $t=u\cdot k$ is an integer. After absorbing the Friedel sign, the possible indices are $np$ with $n=1,2,\dots$. A specified integer index $h$ is divisible as a vector by $n$ exactly when $n$ divides every coordinate, equivalently the content $\gcd_i |h_i|$. For a specified $h$ and a **primitive** base index the order is the entire content. A primitive line alone imposes no upper bound or divisor list on the unknown order.

Choose the positive scale branch and a reference solution $A_0$. Given the measured reciprocal length $L>0$, put $d=L/\|A_0p\|$. The candidate deformation at order $n$ is $(d/n)A_0$. Every such choice gives the same measured length since $n(d/n)=d$. A length measurement alone also preserves the overall sign if both signs are admitted.

For a closed positive prior $[a,b]$, the exact feasible orders are the positive integers in $[d/b,d/a]$. Exactly one feasible integer is necessary and sufficient for unique positive scale. With an order ceiling $N+1$ and $N\ge1$, the uniform sufficient condition is $b/a<(N+1)/N$. Indeed if $m<n\le N+1$, then $n/m\ge (m+1)/m\ge(N+1)/N$, whereas the ratio of any two admitted scales is at most $b/a$. Equality at the window boundary can admit the two orders $N$ and $N+1$ by taking $d=bN=a(N+1)$. Without an order ceiling no fixed ratio above one gives a uniform uniqueness guarantee.

## Conditioning bound (paper only, unformalized)

Use Euclidean unit input and measured output directions $p_i,q_i$ of four indexed spots, with $Ap_i=a_iq_i$. Allow either sign for the unit representatives. Equip matrices with the Frobenius norm. The observable linear residual has blocks
$$L_i(X)=(I-q_iq_i^T)Xp_i.$$
Its block norm equals the corresponding cross-product residual norm. Let $\delta_p$ and $\delta_q$ be the minimum absolute triple determinants of the four unit input and output columns respectively. Set $K_p=\sqrt3/\delta_p$, $K_q=\sqrt3/\delta_q$. Then
$$\sigma_{\min}\big(L|_{(\mathbb RA)^\perp}\big)
\ \ge\ \left[K_p\left(1+K_q\sqrt{1+K_p^2}/\delta_p\right)\right]^{-1}.$$
Extra measured unit directions add squared residuals and preserve this lower bound.

To see this, put $B=[p_1,p_2,p_3]$, $D=[q_1,q_2,q_3]$, and $c=B^{-1}p_4$. The rows of each inverse are cross products of two unit columns divided by the determinant. Thus the spectral inverse norms are bounded by $K_p,K_q$ respectively. Cramer's rule and $|\det B|\le1$ give $\min |c_i|\ge\delta_p$, and $\|c\|\le K_p$.

Write $Xp_i=\lambda_iq_i+e_i$, with $e_i=L_i(X)$, and $E=[e_1,e_2,e_3]$. Choose $t=\lambda_4/a_4$. Evaluating $X-tA$ on $p_4=Bc$ gives
$$D\operatorname{diag}(c)(\lambda_{1:3}-t a_{1:3})=e_4-Ec.$$
With $r=\|L(X)\|$, Cauchy–Schwarz bounds the right side by $r\sqrt{1+\|c\|^2}$. Since each $q_i$ has length one, $\|D\operatorname{diag}(z)\|_F=\|z\|_2$. Now use
$$(X-tA)B=E+D\operatorname{diag}(\lambda_{1:3}-t a_{1:3})$$
and multiply by $B^{-1}$ to bound the distance to $\mathbb RA$ by $r$ times the displayed denominator. This proves the singular-value bound. It applies to the stated linear residual in exact geometry. The Jacobian of $Ap_i/\|Ap_i\|$ additionally weights each block by $1/\|Ap_i\|$.

The optional numerical check forms the projected residual matrix and compares its second-smallest singular value with the bound. Across 240 seeded random, near-zone and anisotropically deformed frames, the observed value divided by the bound ranged from 17.84 to approximately $5.17\times10^{13}$. The inequality can be very conservative near degeneracy.
