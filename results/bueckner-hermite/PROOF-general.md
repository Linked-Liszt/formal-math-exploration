# The second coefficient in every degree

Attempt by **claude-opus-5-5 at xhigh effort**, 2026-11-29. These are paper proofs, unverified
until the coordinator re-checks them. What is formalized is marked **[Lean]**. Computer checks are
marked **[computed]** and point to [verify5.py](verify5.py).

**Notation.** $P=AB$ and $Q=A\check B$ are monic, of degree $n$, with $\check F(z)=(-1)^{\deg F}F(-z)$.
$a$ and $b$ are the subleading coefficients of $A$ and $B$. Put $U=A'\check A-A\check A'$,
$V=B'\check B-B\check B'$, and $t=z^2$. As in BGJ (arXiv math/0509031, §2.3) and
[PROOF.md](PROOF.md), equality of the data gives, from the columns $w^{2n}$ and $w^{2n-2}$:

$$P\check P=Q\check Q,\qquad nUV+2\bar a\,A\check A\,V+2\bar b\,B\check B\,U=0\quad(1),\qquad
\bar ab+a\bar b=0\quad(2).$$

Identity (1) is the $w^{2n-2}$ column. **[computed]** It was checked symbolically for all splits of
degrees $\le5$, and exactly on random degenerate splits of degrees 6–8 (parts 2 and 6).
**[Lean]** In degrees 4 and 5 it is derived from the data with no extra hypotheses (Check.lean,
Check5.lean). In every degree $N\ge2$, CheckGeneral.lean derives it from the finite-sum
definition (`secondColumn_of_magnitude`), *given* the elementary top-three-coefficient facts of
the four products and the reflection relations. Those facts, and relation (2), are proved on
paper, not in Lean.

## 1. Net data and the moment form

For a monic $F$ with roots $\varphi_i$ (with multiplicity), put

$$\Phi_F(t)=\sum_i\frac{\varphi_i}{t-\varphi_i^2}.$$

Since the roots of $\check F$ are the $-\varphi_i$,

$$\frac{F'}{F}-\frac{\check F'}{\check F}=\sum_i\Big(\frac1{z-\varphi_i}-\frac1{z+\varphi_i}\Big)
=2\,\Phi_F(z^2),\qquad\text{so}\qquad U=2A\check A\,\Phi_A(t),\quad V=2B\check B\,\Phi_B(t).$$

Group the roots by square class $\tau=s^2\neq0$, and let $c_\tau=m_F(s)-m_F(-s)$ be the **net
count**. Then $\Phi_F=\sum_\tau c_\tau s/(t-\tau)$. A pair $\{s,-s\}$ inside one factor contributes
nothing, and neither does a zero root. Both also cancel from the subleading coefficient
$-\sum\varphi_i$.

Dividing (1) by $4A\check AB\check B$ gives

$$n\,\Phi_A\Phi_B+\bar a\,\Phi_B+\bar b\,\Phi_A=0 .\tag{G1}$$

This is equivalent to (1). **It depends on $A,B$ only through their net data** (classes, net counts,
and $a,b$), and on the degree only through the number $n$. Expanding at $t=\infty$, with
$M_F(w)=\sum_{j\ge0}p_{2j+1}(F)\,w^{j+1}$ the generating series of odd power sums, (G1) is the
power-series identity $nM_AM_B+\bar aM_B+\bar bM_A=0$.

*Consequences.*

- **Padding.** Multiplying $A$ or $B$ by a reflection-invariant factor (zeros, opposite pairs)
  multiplies $E$ in (1) by its square and leaves (G1) unchanged. **[computed]** part 6.
- **Scaling.** $(\text{roots},n)\mapsto(\lambda\cdot\text{roots},\lambda^2n)$ with $\lambda>0$
  preserves (G1). So whether a net pattern can satisfy (G1) does not depend on the value of $n>0$,
  only on its sign.

## 2. Structure theorem: where genericity entered, and how to remove it

Let $\mathcal T_A$ be the set of classes with $c_\tau\ne0$, and $k_A=|\mathcal T_A|$. Write
$\Phi_A=\tilde U_A/T_A$ with $T_A=\prod_{\tau\in\mathcal T_A}(t-\tau)$. The residue of $\Phi_A$ at
each $\tau\in\mathcal T_A$ is $c_\tau s\neq0$, so **$\tilde U_A$ and $T_A$ are always coprime.**
This is the quartic run's residue lemma (`residue`, Check.lean) in all degrees: the residue of
$B'/B-\check B'/\check B$ at $s$ is $m_B(s)-m_B(-s)$.

**Theorem G2.** Assume (G1).

1. If $a=0$, then $A=\check A$ or $B=\check B$. The same holds if $b=0$.
2. If $ab\ne0$, then
   - $k_A=k_B=:k\ge1$;
   - the class sets $\mathcal T_A$ and $\mathcal T_B$ are disjoint;
   - (2) holds;
   - $n\tilde U_A=\bar a\,(T_B-T_A)$ and $n\tilde U_B=\bar b\,(T_A-T_B)$; hence also
     $\bar b\,\tilde U_A+\bar a\,\tilde U_B=0$.

*Proof.* Part 1: if $a=0$, then (G1) reads $\Phi_A(n\Phi_B+\bar b)=0$. If $\Phi_A=0$, then $U=0$,
so $A/\check A$ is constant and $A=\check A$. Otherwise $n\Phi_B\equiv-\bar b$; since
$\Phi_B\to0$ at infinity, $b=0$ and $\Phi_B=0$, so $B=\check B$.

Part 2: (G1) is $(n\Phi_A+\bar a)(n\Phi_B+\bar b)=\bar a\bar b$, that is,
$(n\tilde U_A+\bar aT_A)(n\tilde U_B+\bar bT_B)=\bar a\bar b\,T_AT_B$. Coprimality gives
$T_A\mid n\tilde U_B+\bar bT_B$, a polynomial of degree $k_B$ with leading coefficient
$\bar b\neq0$. So $k_A\le k_B$, and by symmetry the two are equal, which forces the two displayed
identities. A common class $\tau$ would give $\tilde U_A(\tau)=0$, which is impossible. Comparing
the coefficients of $t^{k-1}$ gives $a/\bar a=-b/\bar b$, which is (2). $\square$

**Where BGJ needed genericity.** BGJ prove Theorem 2.4 for "generic" $P$: simple roots, none
shared with $\check P$. They use that $A\check A$ is coprime with $\{A',A\}_-=U$, and that
$A\check A$ and $B\check B$ have no common zero. Each fails exactly at a degeneracy:

| degeneracy | common factor |
|---|---|
| root of multiplicity $c$ | $(z^2-s^2)^{c-1}$ divides both |
| opposite pair in a factor | $z^2-s^2$ |
| zero root | $z^2$ |
| root of $A$ opposite or equal to a root of $B$ | breaks the second condition |

Under genericity $k_A=\deg A$ and $k_B=\deg B$, so their divisibility step gives
$\deg A=\deg B$ and "a contradiction when $n$ is odd". Theorem G2 is that argument after passing
to net data, where the coprimality always holds. **The parity conclusion does not survive**:
$k_A=k_B$ no longer forces $\deg A=\deg B$, because zero roots, pairs and multiplicities change
the degree without changing $k$. This is why degree five needed a real proof (PROOF-degree5.md).

## 3. One square class: impossible in every degree

**Theorem G3.** If $ab\ne0$ and $k=1$, then (G1) fails for every $n>0$.

*Proof.* Let $A$ have net data $c\cdot\{s\}$ and $B$ have net data $d\cdot\{u\}$, so $a=-cs$ and
$b=-du$. G2 gives $nc s=\bar a(s^2-u^2)$, that is, $u^2=s^2+na/\bar a$. Insert $s=-a/c$ and
$u=-b/d$, multiply by $\bar a/a$, and use $(\bar a/a)b^2=-|b|^2$, which follows from (2). The result
is

$$n+\frac{|a|^2}{c^2}+\frac{|b|^2}{d^2}=0,$$

which is impossible. **[computed]** part 7. $\square$

**[Lean]** CheckGeneral.lean, `orbitGeneral` and `orbitTrivial`: for **every** degree parameter
$n>0$, every multiplicity $j+1$, every reflection-invariant cofactor $\Pi$, and every other factor
$B$ with the same leading coefficient as its partner $D$: if `SecondColumn` holds and (2) holds,
then $b=0$ and $B=D$. The proof goes through `singleOrbit` (residues) and a new lemma `wrZero`
($B'D-BD'=0$ with equal leading coefficients implies $B=D$). All three theorems use the axioms
`propext`, `Classical.choice` and `Quot.sound` only.

**Corollary G4.** *In every degree, a polynomial whose roots take at most three distinct nonzero
squares has only trivial partners.*

*Proof.* A nontrivial partner gives a nontrivial split. By G2, $ab\ne0$ and $k_A=k_B=k\ge1$ with
$\mathcal T_A\cap\mathcal T_B=\emptyset$. Both sets consist of squares of roots of $P$, so
$2k\le3$, hence $k=1$, which G3 excludes. $\square$

## 4. Two square classes with a simple side: impossible in every degree

Let $k=2$, with $A$-net $\{c_1\cdot s_1,c_2\cdot s_2\}$ and $B$-net $\{d_1\cdot u_1,d_2\cdot u_2\}$.
From G2, $\tilde U_A=-a(t-P_A)$ with $P_A=-s_1s_2(c_2s_1+c_1s_2)/a$, and similarly for $B$. The
relations of G2 become:

$$P_A=P_B=:P,\qquad T_B(t)=T_A(t)-\lambda(t-P),\qquad\lambda=na/\bar a .$$

Rotate so that $a>0$; then $\lambda=n$ and $b\in i\mathbb R$. Scale so that $a=1$. With the shape
variables $\rho=s_2/s_1$ and $\theta=u_2/u_1$, define

$$e_c(\rho)=\frac{\rho(c_2+c_1\rho)}{(c_1+c_2\rho)^3},\qquad
J_c(\rho)=-\frac{c_1c_2(1-\rho^2)^2}{\rho(c_2+c_1\rho)^2},\qquad
L_c(\rho)=\frac{(c_2^2-c_1^2)(1-\rho^2)}{(c_2+c_1\rho)^2}.$$

These are $P/a^2$, $T(P)/P^2$, and $T'(P)/P-T(P)/P^2$. **[computed]** part 8. The relations are
equivalent to three conditions:

- $J_c(\rho)=J_d(\theta)$, which says $T_A(P)=T_B(P)$;
- $b^2/a^2=e_c(\rho)/e_d(\theta)<0$, which is (2);
- $n=e_c(\rho)\big(L_c(\rho)-L_d(\theta)\big)>0$, which is $T_A'(P)-T_B'(P)=n$.

**Theorem G5.** *If one side has weights $(1,1)$, there is no solution with $n>0$, whatever the
weights $(d_1,d_2)$ of the other side.*

*Proof.* By the symmetry $Q\leftrightarrow\check Q$, assume the $A$-side has weights $(1,1)$. Then
$L_c=0$ and $e_c=1/(4-J_c)$ **[computed]**, so the $A$-side drops out. With

$$\tilde N=4\theta(d_2+d_1\theta)^2+d_1d_2(1-\theta^2)^2,\qquad \tilde D=(d_2+d_1\theta)(d_1+d_2\theta)^3,$$

the conditions become $\tilde N/\tilde D<0$ and $(d_2^2-d_1^2)\,\theta(1-\theta^2)/\tilde N<0$.
Both are real. $P\neq0$ excludes $\tilde D=0$.

*Equal weights.* If $d_1=d_2$, the second expression is $0$, so $n=0$.

*Unequal weights.* Otherwise relabel so that $d_1>d_2$ and put $\Delta=d_1^2-d_2^2$. Then
$\theta(1-\theta^2)=-s\tilde D$ and $\tilde N=-t\tilde D$ with $s,t>0$. Consequently $\theta$ is a
root of

$$C_M(\theta)=d_2^2\tilde N-\tilde D+M\theta(\theta^2-1)
=\Delta\big(d_2^2\theta^3-3d_1d_2\theta^2-(d_1^2+4d_2^2)\theta-d_1d_2\big)+M\theta(\theta^2-1),$$

with $M=d_2^2t/s+1/s>0$. This cubic has the following signs:

- $C_M(-d_1/d_2)=-3\Delta^2d_1/d_2-M\Delta d_1/d_2^3<0$;
- $C_M(-d_2/d_1)=(\Delta d_2/d_1^3)(d_2^2\Delta+M)>0$;
- $C_M(0)=-\Delta d_1d_2<0$;
- leading coefficient $\Delta d_2^2+M>0$.

So it has three real roots, and $\theta$ is real. For real $\theta$:

- If $\theta>0$, then $\tilde N,\tilde D>0$.
- If $\theta=-x<0$, the first condition needs $x<d_2/d_1$ or $1<x<d_1/d_2$.
  - On the first range, $\tilde D>0$ but $\tilde N(-x)>0$. With $x=\varepsilon y$,
    $\varepsilon=d_2/d_1$ and $y\in(0,1)$, the value $\tilde N(-x)$ is a positive multiple of
    $(1-\varepsilon^2)(1-\varepsilon^2y^4)+\varepsilon^2(1-y)^4$.
  - On the second range, $\tilde D<0$ but $\tilde N(-x)<0$. Here
    $\tilde N(-x)=d_1d_2(x-1)^4-4x(d_1-d_2)(d_1x^2-d_2)$, and $d_2(x-1)<d_1-d_2$,
    $(x-1)^2<4x(x+1)$, $d_1x^2-d_2>d_1(x^2-1)$.

**[computed]** part 8 checks every polynomial identity used here; the inequalities are elementary.
$\square$

For $(d_1,d_2)=(2,1)$ this is the double-root case of degree five, proved in Lean. Lean uses the
Möbius-equivalent variable $\xi=(1+2\theta)/(2+\theta)$ and the cubic
$6\xi^3-8\xi^2-4\xi+1+M(2\xi-1)(\xi^2-1)$.

## 5. Consequences and the second-coefficient conjecture

**Corollary G6 (paper).**

1. Every polynomial of degree $\le5$ has only trivial partners. Degree 5 is also proved in Lean.
2. In degree 6 the conjecture reduces to one weight pattern:
   - generic polynomials are covered by BGJ Theorem 2.4;
   - a non-generic sextic has at most 5 distinct nonzero root squares, so every nontrivial split
     has $k=2$;
   - G5 excludes every pattern with a $(1,1)$ side;
   - what remains is weights $(2,1)$ on both sides with no padding, that is,
     $P=(z-s_1)^2(z-s_2)(z-u_1)^2(z-u_2)$ against $Q=(z-s_1)^2(z-s_2)(z+u_1)^2(z+u_2)$.
3. In degree 7 the open patterns are:
   - $k=2$ with both net weights $\ge3$: $(2,1;2,1)$ plus a zero root, $(2,1;3,1)$,
     $(2,1;2,2)$ and their relabellings;
   - $k=3$: $(1,1,1;1,1,1)$ plus a zero root, and $(1,1,1;2,1,1)$.

   Generic septics are covered by BGJ.

More generally: a polynomial whose roots take at most five distinct nonzero squares has only
trivial partners, unless a split exists in which both sides have total net weight $\ge3$.

**Second-coefficient conjecture.** For every net configuration with $ab\ne0$, (G1) has no solution
with $n>0$. Equivalently, the coefficients $w^{2n}$ and $w^{2n-2}$ alone exclude every nontrivial
partner. This statement **implies Bueckner's conjecture** in all degrees. It would make BGJ's
"second step" (the bivariate factorisation) unnecessary even in the generic case.

Evidence:

- G3 and G5 prove it for $k=1$ and for $k=2$ with a simple side.
- Lean proves every pattern that occurs in degree 5.
- The numerical searches of §6 found no counterexample.

A reformulation that may help is in terms of the even rational function
$X(z)=1+\tfrac{n}{2\bar a}(A'/A-\check A'/\check A)$, after rotating to $a>0$. Then:

- $X$ has simple poles with **real** residues, whose ratios are the multiplicities;
- $1/X=1+\tfrac{n}{2\bar b}(B'/B-\check B'/\check B)$ has **purely imaginary** residues;
- $X=1-n/z^2+O(z^{-4})$.

The conjecture says that such an $X$ forces $n<0$.

**All-ones patterns.** When every net count is 1, as for polynomials with simple roots, where
opposite pairs and zeros are allowed, the $k=2$ relations have no solution even for $n<0$: they
give $P_A=s_1s_2=u_1u_2=P_B$ and $\lambda P=0$. Numerically the same holds for $k=3$. If the
all-ones case were proved for every $k$, Bueckner's conjecture would follow **for every polynomial
with simple roots**, including those with a zero root or opposite pairs. That hypothesis is
strictly weaker than BGJ's genericity.

## 6. Searches for a strange partner

**Exact [computed], verify5.py parts 4 and 5.**

- Degree 5, full data: every multiset of 5 roots from 8 Gaussian integers, every sign mask;
  10,283 distinct candidates. Exactly the 1,578 trivial ones have equal data.
- Degrees 6, 7, 8: roots from $\{0,\pm1,i,1+i,2\}$, which gives repeated roots, zeros and opposite
  pairs. There were 7,007, 16,445 and 35,750 distinct candidates. Not one nontrivial candidate
  passes the $w^{2n-2}$ column. That column is computed directly from the ambiguity polynomials,
  without using the reduction.

**Numerical (floating point, evidence only).** The scripts are in `.scratch/bueckner-hermite/opus3/`.

- $k=2$, `reduced3.py`: all 756 ordered weight patterns with weights $\le6$, 80 Newton starts
  each. 720 patterns have genuine real solutions, all with $n<0$; 36 patterns have none. No
  solution has $n>0$.
- $k=3$, `reduced2.py`, least squares with $a=1$ and $n$ free:
  - $(1,1,1;1,1,1)$: no solution at all, in 300 starts (and in 2,100 earlier starts with
    $n=\pm1$ fixed);
  - $(1,1,1;2,1,1)$ and $(2,1,1;1,1,1)$: no solution in 150 starts each.
  - The runs for $(1,1,1;3,1,1)$, $(1,1,1;2,2,1)$, $(2,1,1;2,1,1)$ and $(2,1,1;1,2,1)$ were
    stopped before finishing, to free the compute slot for Lean; they gave no result.
  - For $k=3$ I have no positive control showing that the solver finds solutions when they exist.
    Treat these runs as weak evidence.

## 7. What stops the general case

1. **Two classes with both sides non-simple**, for example the degree-6 pattern $(2,1;2,1)$. The
   $A$-side no longer collapses: $e_c$ is not a function of $J_c$. The problem becomes a
   two-variable semi-algebraic system, and I did not find the analogue of the real-rootedness
   trick.
2. **Three or more classes.** No proof. Already the all-ones case with $k=3$ (degree 6, generic) is
   covered by BGJ only through their bivariate second step, not through the second coefficient.
3. **Formalization.** The column formulas and the reduction from `magnitude` to `SecondColumn`
   are in Lean for every degree. Three pieces are still on paper:
   - the elementary coefficient facts for products of monic polynomials and their reflections;
   - relation (2);
   - the root bookkeeping that puts a $k=1$ configuration into the form used by `orbitTrivial`.

   With these, G3 and G4 would be fully formal in every degree. G2, G5 and G6 are not
   formalized.
