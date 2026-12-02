# Degree five without genericity

Attempt by **claude-opus-5-5 at xhigh effort**, 2026-11-29 (proving-run queue of 2026-11-28,
"Opus trial 3"). Everything below is unverified until the coordinator has re-checked it. The
algebraic theorem is kernel-checked in [Check5.lean](Check5.lean). The analytic bridge from signals to
polynomials is the one in [PROOF.md](PROOF.md) (BGJ Lemmas 2.1–2.2 and Remark 2.3) and is not repeated.

## Statement

For a complex polynomial $P$ write $P^*(w)=\overline{P(\bar w)}$ and

$$K_P(z,w)=\sum_{m\ge 0}\frac{P^{(m)}(z)\,P^{*(m)}(w)}{m!},\qquad M_P(z,w)=K_P(z,w)\,K_P(-z,-w).$$

The algebraic problem of Bonami–Garrigós–Jaming (BGJ, arXiv math/0509031, eq. (14)) asks whether
$M_P=M_Q$ forces $Q=cP$ or $Q=c\check P$, with $|c|=1$. Here $\check P(z)=(-1)^{\deg P}P(-z)$. After
BGJ's Remark 2.3, both polynomials may be taken monic.

**Normalisation in odd degree.** For $\deg P=5$, $\check P(z)=-P(-z)$ is monic. A sign does not
change the data, since $K_{-F}=K_F$. So $M_P=K_P\,K_{P(-X)}$, and this product is the definition
of `magnitude5` in Lean. The trivial partners of a monic quintic are $P$ and $-P(-X)$.

**Theorem (Lean: `Bueckner5.quinticUniqueness`).** If $P,Q$ are monic of degree five and
$M_P=M_Q$, then $Q=P$ or $Q=-P(-X)$. No hypothesis is made on the roots: repeated roots, zero roots
and pairs of opposite roots are all allowed.

With the bridge in PROOF.md, this gives the following. Every Hermite function $p(t)e^{-t^2/2}$
with $\deg p=5$ has only trivial ambiguity partners. Together with PROOF.md, this covers every
Hermite function of degree at most five.

## 1. The top column and the split

The $w^{10}$ coefficient of $M_P$ is $\bar p_5\,\overline{(P(-X))_5}\,P\,P(-X)=-P\,P(-X)$. Hence
$P\,P(-X)=Q\,Q(-X)$ (`leadingProduct`). Matching roots with multiplicity, as in the quartic run
(`splitSigns`), gives monic $A$, $B$ with

$$P=AB,\qquad Q=A\check B .$$

The split is trivial exactly when $A=\check A$ (then $Q=\check P$) or $B=\check B$ (then $Q=P$). The
nontrivial degree pairs are $1+4$, $2+3$, $3+2$ and $4+1$.

## 2. The second informative column

Let $a,b$ be the subleading coefficients of $A,B$. Put $U=A'\check A-A\check A'$ and
$V=B'\check B-B\check B'$. The $w^{8}$ coefficient of $M_P-M_Q$ is $-E$, where

$$E=5\,UV+2\bar a\,A\check A\,V+2\bar b\,B\check B\,U .\tag{1}$$

This is BGJ (20) with $n=5$ (Lean: `splitEdge`; [verify5.py](verify5.py) part 2 checks all four
splits symbolically). Its $z^{8}$ coefficient is $-4(a\bar b+b\bar a)$, so

$$\bar a\,b+\bar b\,a=0. \tag{2}$$

## 3. The split 1 + 4

Take $A=z+a$. Then $U=-2a$ and $A\check A=z^2-a^2$, and (1) becomes
$[\bar a(z^2-a^2)-5a]\,V=2a\bar b\,B\check B$. This is the hypothesis of `singleOrbit`, proved in
the quartic run for every positive degree parameter $n$. That lemma gives $b=0$ when $a\ne0$. Then
$V=0$, and for a quartic with $b=0$ the coefficient of $z^4$ in $V=-2d(3z^4+cz^2-e)$ gives $d=0$.
So $B=\check B$. Lean: `linearQuartic`.

## 4. The split 2 + 3

Let $A=z^2+az+c$, so $U=-2a(z^2-c)$ and $A\check A=(z^2+c)^2-a^2z^2$. Put $t=z^2$ and

$$Z(t)=\bar a\big((t+c)^2-a^2t\big)-5a(t-c).$$

Then (1) is $E=2\,[\,V\,Z(z^2)-2a\bar b(z^2-c)B\check B\,]$, that is,

$$V\,Z(z^2)=2a\bar b\,(z^2-c)\,B\check B .\tag{3}$$

The roots of $A$ are never used. Only the root pattern of $B=(z-x)(z-y)(z-u)$ matters, with
$b=-(x+y+u)$. Assume $a\ne0$; otherwise $A=\check A$. Relation (2) is read off from the top
coefficient of (3).

**$b=0$.** The right side of (3) vanishes. $Z\ne0$, because its $t^2$ coefficient is $\bar a$. So
$V=0$. With $u=-x-y$, the identity $V(1)-V(0)=6xyu$ gives $xyu=0$. Then
$B-\check B=-2(x+y+u)z^2-2xyu=0$.

**$b\ne0$.** We show that every root pattern either contradicts $a\ne0$ or is impossible.

*(i) An opposite pair, $u=-y$.* Then $B=(z-x)(z^2-y^2)$ with $x\neq0$, since $b=-x$. A factor
$\Pi$ with $\Pi=\check\Pi$ contributes $\Pi^2$ to both $V$ and $B\check B$. In general, for
$B=(z-w)^{j+1}\Pi$:

$$V=2(j+1)w\,\Pi^2(z^2-w^2)^j,\qquad B\check B=\Pi^2(z^2-w^2)^{j+1}.$$

Cancelling $\Pi^2(z^2-w^2)^j$ in (3) and using $(j+1)w=-b$ turns (3) into
$[\bar b(z^2-(b/(j+1))^2)-5b]\,U=2b\bar a\,A\check A$. This is the hypothesis of `singleOrbit` with
the roles of $A$ and $B$ exchanged, and it gives $a=0$. Lean: `orbitQuad`, `caseOpp`.

*(ii) A zero root, $u=0$, with $x,y\ne0$ and $x\ne-y$.* If $x=y$, then $B=(z-x)^2z$ is an orbit of
multiplicity two times $\Pi=z$, and (i) applies. Otherwise $V=2(x+y)z^2(z^2-xy)$, and by (2)
equation (3) becomes

$$(t-xy)\,Z(t)=\bar a\,(t-c)(t-x^2)(t-y^2).$$

At $t=xy$ the right side must vanish. Since $xy-x^2=x(y-x)\ne0$ and $xy-y^2\ne0$, this forces
$c=xy$. At $t=0$ we get $-xy(\bar a c^2+5ac)=-\bar a c^3$, so $5ac^2=0$. Hence $c=0$ and $xy=0$,
a contradiction. Lean: `zeroPair`.

*(iii) A triple root.* $B=(z-x)^3$ is an orbit of multiplicity three, handled by (i).

*(iv) A double root, $B=(z-r)^2(z-s)$, with $r,s\ne0$ and $r\ne\pm s$.* This is the one pattern
in which positivity of the degree is essential (see the remark at the end). Put $w=2r+s=-b\ne0$
and $v=r+2s$. Then

$$V=2(z^2-r^2)\,(wt-rsv),\qquad B\check B=(t-r^2)^2(t-s^2).$$

Cancelling $(t-r^2)$, (3) becomes $(wt-rsv)\,Z(t)=a\bar b\,(t-c)(t-r^2)(t-s^2)$. At $t=r^2$ and
$t=s^2$ the linear factor equals $2r(r^2-s^2)$ and $s(s^2-r^2)$ respectively, and both are nonzero.
So $Z(r^2)=Z(s^2)=0$ and $Z(t)=\bar a(t-r^2)(t-s^2)$, which means

$$\bar a(r^2+s^2+2c-a^2)=5a,\qquad \bar a(r^2s^2-c^2)=5ac .$$

Cancelling $(t-r^2)(t-s^2)$ and using $a\bar b=-\bar a b=\bar a w$ (from (2)) gives the third relation,
$rs\,v=w\,c$.

*Real normalisation.* Let $N=|w|^2$ and $A_0=|a|^2$. Relation (2) gives $aN=-\bar a w^2$ and
$a^2N=-A_0w^2$. Multiplying the two relations above by $N$ and cancelling $\bar a$:

$$N(r^2+s^2+2c)+(A_0+5)w^2=0,\qquad N(r^2s^2-c^2)+5cw^2=0,\qquad rs\,v=wc .$$

Use $9rs=(2w-v)(2v-w)$. Eliminating $c$ (multiply the second relation by $w^2$, use the third,
and cancel $rs\ne0$) gives

$$N(2v-w)(v-2w)(w^2-v^2)=45\,v w^3,\tag{T1}$$

and then the first relation gives

$$2N\,(3v^4-10v^3w+6v^2w^2-w^4)=9A_0\,vw^3.\tag{T2}$$

*Elimination.* Put $M=(A_0+N)/5>0$. Then $\mathrm{T2}-M\cdot\mathrm{T1}$ is the identity

$$N\,(v-2w)\,\big(6v^3-8v^2w-4vw^2+w^3+M(2v-w)(v^2-w^2)\big)=0 .$$

Since $v-2w=-3r\ne0$, the ratio $\xi=v/w$ is a root of

$$c_M(\xi)=6\xi^3-8\xi^2-4\xi+1+M(2\xi-1)(\xi^2-1).$$

The values $c_M(-1)=-9$, $c_M(0)=1+M$, $c_M(1/2)=-9/4$, $c_M(1)=-5$ and $c_M(2)=9+9M$ give a real root
in each of $(-1,0)$, $(0,1/2)$ and $(1,2)$. These are all three roots of the real cubic, so $\xi=\rho$
is real and lies in one of these intervals. Lean: `cubicRoots`, which obtains the roots by the
intermediate value theorem and then uses the Lagrange identity
$K\prod(\xi-r_i)\cdot\mathrm{Vandermonde}=\ldots$.

*Signs.* Dividing T1 and T2 by $w^4$:

$$N(2\rho-1)(\rho-2)(1-\rho^2)=45\rho,\qquad 2N(3\rho^4-10\rho^3+6\rho^2-1)=9A_0\rho .$$

- On $(-1,0)$ the left side of the first relation is positive and the right side is negative.
- On $(0,\tfrac12)$, $3\rho^4<3/16$ and $6\rho^2-10\rho^3=0.32-10(\rho-0.4)^2(\rho+0.2)\le0.32$. So the
  quartic is negative, while $9A_0\rho>0$.
- On $(1,2)$, $3\rho^2-10\rho+6=3(\rho-1)(\rho-2)-\rho<0$. So the quartic is below $-1$, while
  $9A_0\rho>0$.

Each case is a contradiction. Lean: `realContra`, `doubleRoot`.

*(v) Three simple roots with pairwise distinct nonzero squares.* At $z=x$, (3) reads
$B'(x)\check B(x)\,Z(x^2)=0$, with $B'(x)\check B(x)=(x-y)(x-u)\cdot2x(x+y)(x+u)\ne0$. Hence
$Z(x^2)=Z(y^2)=Z(u^2)=0$. A quadratic in $t$ with leading coefficient $\bar a\neq0$ cannot have
three distinct roots, by the divided-difference identity
$\sum Z(t_i)(t_j-t_k)=-\bar a\prod(t_i-t_j)$. Lean: `threeOrbits`.

Cases (i)–(v) exhaust all cubics (Lean: `cubicCore`). The order of the case split is: opposite
pair, then zero root, then equalities among nonzero roots, with permutations of $x,y,u$ handled by
the symmetry of (3). Lean: `quadCubic`.

## 5. The splits 3 + 2 and 4 + 1

Replace $Q$ by its reflection. If $P=AB$ and $Q=A\check B$, then $-Q(-X)=\check A B$, and
$M_{-Q(-X)}=M_Q$. So $(P,\check A B)$ is a split with the roles of $A$ and $B$ exchanged, and a
$3+2$ or $4+1$ split becomes a $2+3$ or $1+4$ split. Lean: `swapRoles`, `classify`.

## Remark: why the sign of the degree is essential in case (iv)

The relations of case (iv) are holomorphic once the two real constraints ($\lambda/a^2>0$ with
$\lambda=5a/\bar a$, and $b^2/a^2<0$) are imposed. With the degree $5$ replaced by a negative
parameter $n$, they have genuine solutions in which $\bar a$ and $\bar b$ are true conjugates. For
example, at the normalisation $a=1$ there is a one-parameter family with $B$'s roots purely
imaginary, and isolated complex solutions such as $n\approx-2.26$ and $n\approx-0.77$. These were
found by numerical search and are not used in any proof. So no purely algebraic certificate (one
that treats conjugates as independent variables) can exclude case (iv) from the second coefficient
alone; the argument must use $n>0$. This is why the double-root pattern is the hard case, and it is
exactly the kind of degenerate configuration excluded by BGJ's genericity assumption.

## Formal and computational coverage

- Lean, [Check5.lean](Check5.lean), standalone (`import Mathlib`), checked with
  `./capped.sh -m 8G lake env lean ../results/bueckner-hermite/Check5.lean` from `lean/`. It took
  about 10 s on 2026-11-29. Axioms of `leadingProduct`, `residue`, `singleOrbit`, `quadCubic`,
  `linearQuartic` and `quinticUniqueness`: `propext`, `Classical.choice`, `Quot.sound`.
- The definition `ambiguity5` (six columns) equals the derivative sum for every polynomial of degree
  at most five, with symbolic coefficients and conjugates. This is [verify5.py](verify5.py) part 1;
  it is computed, not proved in Lean.
- [verify5.py](verify5.py) part 4 compares the full bivariate data, exactly, for every multiset of five
  roots drawn from eight Gaussian integers (including $0$, $\pm1$, $\pm i$) under every sign mask.
  10,283 distinct labelled candidates were tested. Exactly the 1,578 trivial ones have equal data.
