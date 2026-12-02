# Proof of Clarke's Conjecture 8.7

Let $P$ and $G=\{e,\sigma\}$ be as in Clarke §§2.1–2.2. We prove that effectiveness of $\varphi_P$ implies effectiveness of $\varphi_{mP}$ for every integer $m\ge1$. [Conjecture 8.7](https://arxiv.org/html/2610.17988#S8.SS3)

## Character evaluations

Write $L$ for the rank-$n+1$ homogeneous lattice and $h:L\to\mathbb Z$ for its primitive invariant height. The $n$-dimensional polytope lies at height one. Put $X_j=jP\cap L$, with $X_0=\{0\}$. In the complex representation ring $R(G)$ the defining identity is
$$
\varphi_P(t)=D(t)\sum_{j\ge0}[\mathbb C X_j]t^j,\qquad
D(t)=\sum_{i=0}^{n+1}(-t)^i[\textstyle\bigwedge^i(L\otimes\mathbb C)].
$$
The character of $\mathbb C X_j$ counts fixed points, since in the lattice-point basis its matrix permutes basis vectors. Write $T_P=\sum_j |X_j|t^j$ and $F_P=\sum_j |X_j^\sigma|t^j$. Let $p,q$ be the respective dimensions of the $+1,-1$ eigenspaces on $L\otimes\mathbb C$, so $p+q=n+1$. Evaluating the exterior-power sum at $g$ gives $\det(I-tg)$ by expanding over subsets of an eigenbasis. Thus Clarke's equation (1) gives
$$
a_P:=\varphi_P(e)=(1-t)^{p+q}T_P,\qquad
b_P:=\varphi_P(\sigma)=(1-t)^p(1+t)^q F_P .
$$
Every coefficient of $\varphi_P$ lies in $R(G)$. Writing it as $u\mathbf1+v\operatorname{sgn}$ gives the two evaluations $u+v,u-v$, with $u,v\in\mathbb Z$. Thus effectiveness ($u,v\ge0$ in every degree) is equivalent to $|[t^j]b_P|\le[t^j]a_P$ for all $j$, including those beyond the degree of $a_P$. This is Proposition 2.5. The same argument will apply to $mP$, where integrality of the two multiplicities again follows from the representation-ring definition. Since $a_P=h_P^*$ has degree at most $n$, effectiveness forces both multiplicities to vanish for $j>n$. Polynomiality is a consequence here. [Clarke, §§2.1–2.2](https://arxiv.org/html/2610.17988#S2)

## Which lattice does the dilate count?

Realize $mP$ in $L^{(m)}=h^{-1}(m\mathbb Z)$ with primitive height $h/m$. This invariant sublattice contains the vertices of $mP$ at new height one. Its degree-$k$ slice is exactly the *whole* old height-$mk$ slice. In affine coordinates, if the original action at height one is $x\mapsto Ax+c$, then at new height one it is $x\mapsto Ax+mc$. This follows by writing a lattice point as a height-zero vector plus an integral multiple of a chosen height-one origin. At new height $k$ the translation is $kmc$.

The sets $k(mP)\cap L^{(m)}$ and $(km)P\cap L$ coincide: the real dilates agree and every point of the latter has height $mk$. The group acts on both by the same linear map on the original homogeneous space, so their fixed subsets coincide as well. This includes degree zero. Since $L^{(m)}$ has finite index in $L$, inclusion induces an equivariant isomorphism after tensoring with $\mathbb C$. Hence both determinant polynomials are unchanged for every $m$. This explains the subsequence and denominator conventions used in the proof of Clarke's Proposition 6.5. [Clarke, §6.2](https://arxiv.org/html/2610.17988#S6.SS2)

## Extraction for odd dilates

Work in $\mathbb Z[[t]]$. Define $E_m(C)=\sum_{k\ge0}[t^{mk}]C\,t^k$. The slice equality gives $T_{mP}=E_m(T_P)$ and $F_{mP}=E_m(F_P)$. For arbitrary series $C,B$,
$$
 E_m(C(t^m)B(t))=C(t)E_m(B(t)).
$$
Indeed both coefficients of $t^k$ are $\sum_{j=0}^k C_j B_{m(k-j)}$, since in the product on the left $C(t^m)$ contributes only in degrees $mj$. In particular, for either denominator evaluation $D_g$ and corresponding counting series $B_g$, the dilated numerator evaluation is $E_m(D_g(t^m) B_g(t))$.

Set $S_m(t)=\sum_{r=0}^{m-1}t^r$. Telescoping gives $(1-t)S_m(t)=1-t^m$. Replacing $t$ by $-t$ gives $(1+t)S_m(-t)=1+t^m$ when $m$ is odd. Raising the first identity to $p$ and the second to $q$ gives
$$
 (1-t^m)^p(1+t^m)^q
 =(1-t)^p(1+t)^q S_m(t)^p S_m(-t)^q .
$$
For the identity evaluation only the first geometric sum is needed. Substitution into the extraction formula now yields
$$
 a_{mP}=E_m(a_P S_m(t)^{p+q}),\qquad
 b_{mP}=E_m(b_P S_m(t)^p S_m(-t)^q).
$$

For series $A,B$ write $B\preceq A$ when $|B_j|\le A_j$ for every $j$. If also $D\preceq C$, the triangle inequality gives
$$
 |t^k|\le\sum_{i=0}^k |B_i|\,|D_{k-i}|
 \le\sum_{i=0}^k A_i C_{k-i}=t^k.
$$
Effectiveness gives $b_P\preceq a_P$. Each of $S_m(t), S_m(-t)$ is dominated by $S_m(t)$, since their coefficient magnitudes are one below degree $m$ and zero thereafter. Apply the product inequality $p+q$ times, then take degree $mk$ for each $k\ge0$. The two displayed identities give $|[t^k]b_{mP}|\le[t^k]a_{mP}$. Proposition 2.5 proves effectiveness, also for $m=1$.

## Even dilates

Take $m$ even and express the height-one affine lattice in coordinates $M\cong\mathbb Z^n$. Since $|G|=2$ divides $m$, Stapledon's Theorem 1.5 gives a $G$-invariant regular triangulation of $P$ with vertices in $(1/m)M$. Scaling by $m$ gives a regular lattice triangulation of $mP$ invariant under the induced action, by the affine formula above. Theorem 1.4, implication (1) to (4), gives effectiveness for $mP$ without a hypothesis on $\varphi_P$. These quoted results supply the corrected proof of Clarke's reference [23], Corollary 7.14, as stated in Clarke §6.2 and in Stapledon's erratum. This completes the proof for all positive integers. [Stapledon, Theorems 1.4–1.5 and erratum](https://arxiv.org/html/2311.17273v3)
