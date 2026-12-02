# S12: proofs

Notation follows `lean/XrayMath/Powder/` (frozen) and `lean/XrayMath/PowderS12/` (this run).

- Rows: $f=\mathtt{s12a}=4x^2+6y^2+7z^2+3yz+2xz+3xy$, $g=\mathtt{s12b}=4x^2+4y^2+6z^2-3xz-2xy$.
- Superlattice forms (third run, `Shells12.lean`): $\mathrm{SA}(u,v,w)=u^2+3N(v,w)$ with
  $N(v,w)=v^2-vw+2w^2$, and $\mathrm{SB}(u,v,w)=u^2+3v^2+4w^2-3vw-uw$, so that
  $4\,\mathrm{SB}=U^2+3G(V,w)$ with $U=2u-w$, $V=2v-w$, $G(V,w)=V^2+4w^2$.
- A vector $(u,v,w)$ is *off-line* if not both $v,w$ are divisible by 3.
- Binary tests (`S12Binary.lean`): $A(n)$: $n=u^2+3N(v,w)$ with $3\nmid N(v,w)$;
  $B(n)$: $4n=U^2+3G(V,w)$ with $U\equiv V\equiv w \pmod 2$ and $3\nmid G(V,w)$.

**Facts used from the third run (kernel-checked there, re-used unchanged).**

- (F1) `s12_binary_units_proved`: for $n\equiv1\pmod 3$, $f$ represents $n$ iff $A(n)$, and $g$
  represents $n$ iff $B(n)$.
- (F2) `s12_unit_planes_proved`: for $n\equiv 1\pmod 3$, $f$ (resp. $g$) represents $n$ iff SA
  (resp. SB) has an off-line vector of norm $n$.
- (F3) `s12_super_units_proved`: SA and SB represent every positive $n\equiv1\pmod3$.
- (F4) `s12_sameLines_of_binary_agreement`: if $A(n)\Leftrightarrow B(n)$ for all $n>1$,
  $n\equiv1\pmod3$, $n\not\equiv0,4\pmod{16}$, $25\nmid n$, $49\nmid n$, then
  $\mathrm{SameLines}(f,g)$.

Everything in sections 1 to 4 below is formalized and kernel-checked (module and theorem names in
brackets). Section 5 is an assessment, not a proof.

## 1. Identities

**Lemma 1 (scaling)** [`binaryA_scale`, `binaryB_scale`]. If $3\nmid k$ then $A(n)\Rightarrow A(k^2n)$
and $B(n)\Rightarrow B(k^2n)$.

*Proof.* Multiply the witness by $k$: $k^2n=(ku)^2+3N(kv,kw)$ and $N(kv,kw)=k^2N(v,w)$; likewise
$4k^2n=(kU)^2+3G(kV,kw)$, parities are preserved, and $3\nmid k^2N$, $3\nmid k^2G$. $\square$

**Lemma 2 (squaring)** [`binaryA_sq`, `binaryB_sq`]. If $s\equiv1\pmod3$ then $A(s)\Rightarrow A(s^2)$
and $B(s)\Rightarrow B(s^2)$.

*Proof.* (A) From $s=a^2+3N(b,c)$:
$$s^2=(a^2-3N(b,c))^2+3N(2ab,2ac),\qquad N(2ab,2ac)=4a^2N(b,c).$$
Since $s\equiv1$, $3\nmid a$, so $3\nmid 4a^2N(b,c)$.
(B) From $4s=U^2+3G$, $G=G(V,w)$, put $U'=2s-3G$, $V'=UV$, $w'=Uw$. Then $G(V',w')=U^2G$ and
$$U'^2+3U^2G=(2s-3G)^2+3(4s-3G)G=4s^2 .$$
Parity: with $U=2a-w$, $V=2b-w$ one has $U'+w'=2(s-6b^2+6bw-8w^2+aw)$ and
$V'+w'=U(V+w)=2Ub$. Finally $U^2\equiv4s\equiv1$ so $3\nmid U$ and $3\nmid U^2G$. $\square$

**Lemma 3 (halving)** [`binaryA_half_sq`]. If $2s\equiv1\pmod3$ then $A(2s)\Rightarrow A(s^2)$.

*Proof.* From $2s=a^2+3N(b,c)$: $s^2=(s-3N(b,c))^2+3N(ab,ac)$, because
$(s-3N)^2+3a^2N=s^2+3N(a^2+3N-2s)$. Here $3\nmid a$ since $a^2\equiv 2s\equiv1$. $\square$

The analogue of Lemma 3 for $B$ needs a witness of $B(2s)$ with $U$ even (then the same algebra
works); such a witness is missing for $s=29$ (`verify.py`, section 4), which is why the
prime-square hypothesis below is stated for $B(p^2)$ itself.

## 2. Reduction to the squarefree core

Let

- $\mathrm{SF}$: both $f$ and $g$ represent every squarefree $n\equiv1\pmod3$ with $n>1$
  [`S12SquarefreeCore`];
- $\mathrm{PS}$: $g$ represents $p^2$ for every prime $p\equiv2\pmod3$, $p>5$ [`S12PrimeSquareCore`];
- $\mathrm{UU}$: both represent every $n\equiv1\pmod3$, $n>1$ [`S12UnitUniversality`].

**Theorem 1** [`reduction_proved : ReductionTarget`]. $\mathrm{SF}\wedge\mathrm{PS}\Rightarrow\mathrm{UU}$.

*Proof.* By (F1) work with $A,B$. Strong induction on $n>1$, $n\equiv1\pmod3$. If $n$ is squarefree,
use SF. Otherwise $p^2\mid n$ for a prime $p$; $p\ne3$ since $3\nmid n$, so $p^2\equiv1$ and
$n=p^2m$ with $m\equiv1\pmod3$, $m\ge1$.

- $m>1$: $A(m)\wedge B(m)$ by induction ($m<n$), then Lemma 1 with $k=p$.
- $m=1$, $p\equiv1\pmod3$: $A(p)\wedge B(p)$ by induction, then Lemma 2.
- $m=1$, $p\equiv2\pmod3$: $p=2$, $p=5$ are explicit ($4=1+3\cdot1$, $16=2^2+3\cdot4$;
  $25=1+3\cdot8$, $100=2^2+3\cdot32$). For $p>5$: $2p<p^2$, $2p\equiv1\pmod 3$, so $A(2p)$ by
  induction and Lemma 3 gives $A(p^2)$; $B(p^2)$ is PS. $\square$

**Theorem 2** [`universality_proved : UniversalityTarget`]. $\mathrm{UU}\Rightarrow\mathrm{SameLines}(f,g)$.

*Proof.* UU and (F1) give $A(n)$ and $B(n)$, hence $A(n)\Leftrightarrow B(n)$, on the whole residual
set of (F4). $\square$

**Corollaries** [`s12_target_of_cores`, `s12_sameLines_of_cores`, `binary_agreement_of_cores`]:
$\mathrm{SF}\wedge\mathrm{PS}\Rightarrow \mathrm{SameLines}(\mathtt{s12a},\mathtt{s12b})$, and SF ∧ PS
implies the single hypothesis isolated by the third run.

So a minimal $n>1$, $n\equiv1\pmod3$, missed by either row is squarefree, or is $p^2$ with
$p\equiv2\pmod3$ prime and missed by $g$.

## 3. Square closure (unconditional)

**Theorem 3** [`squareClosure_proved : SquareClosureTarget`]. Let $s\equiv m\equiv1\pmod3$, $m>0$.
If $f$ represents $s$ then $f$ represents $s^2m$; the same for $g$.

*Proof.* Write $q$ for SA (resp. SB) and $B(x,y)=q(x+y)-q(x)-q(y)$. By (F2) there is an off-line
$x$ with $q(x)=s$; by (F3) some $y$ (not necessarily off-line) with $q(y)=m$.

- If $y$ is off-line, $sy$ is off-line ($3\nmid s$) and $q(sy)=s^2m$.
- Otherwise put $z=B(x,y)\,x-s\,y$. For every quadratic form
  $q(Bx-sy)=B^2q(x)-sB\cdot B+s^2q(y)=s^2q(y)$ [`reflect_eval`]. Modulo 3, $y\equiv(y_u,0,0)$, so
  $(z_v,z_w)\equiv B(x,y)(x_v,x_w)$. For SA, $B(x,y)\equiv 2x_uy_u$ with $x_u^2\equiv s\equiv1$ and
  $y_u^2\equiv m\equiv 1$. For SB, $B(x,y)\equiv(2x_u-x_w)y_u$ with $(2x_u-x_w)^2\equiv4s\equiv1$ and
  $4y_u^2\equiv4m$. In both cases $3\nmid B(x,y)$, and $x$ is off-line, so $z$ is off-line.
  (Lean checks the residue statement for all $3^4$ residue tuples by `decide`.)

By (F2) again, $f$ (resp. $g$) represents $s^2m$. $\square$

## 4. Unconditional corollaries [`Shells.lean`]

- `s12_eisenstein_family`: if $3\nmid a$ and $3\nmid b$ then both rows represent $a^2+3b^2$
  (witnesses $(a,b,0)$ for $A$ and $(2a,2b,0)$ for $B$). This covers, for example, every prime
  $p\equiv1\pmod 3$ that is not of the form $x^2+27y^2$.
- `s12_prime_square_shells`: both rows represent every positive $n\equiv1\pmod3$ divisible by $p^2$
  for $p\in\{7,13,19,31,37,43,61,67,73,79,97\}$ (Theorem 3 with one explicit witness per row and
  prime). Together with the third run's shells (16 | n with $n/16$ arbitrary, $n\equiv4\pmod{16}$,
  $25\mid n$, $49\mid n$) the S12 equality is unconditional on these progressions.

## 5. Why the cores remain open (assessment; partly computational; not a proof)

1. **Neither genus is regular; the two rows are the lucky classes.** The genus of $f$ is
   $\{f, A_1, A_2\}$ with $A_1=x^2+6y^2+24z^2-3yz=x^2+3(2y^2-yz+8z^2)$, $A_2=(1,7,22,-5,-1,1)$, and
   $|O(f)|=2$, $|O(A_1)|=|O(A_2)|=4$; the genus of $g$ is $\{g,B_1\}$, $B_1=(1,4,22,-2,-1,1)$, with
   $|O(g)|=2$, $|O(B_1)|=4$ (class lists from the third run's exhaustive enumeration; automorphism
   counts recomputed here). The genus of each represents every positive $n\equiv1\pmod 3$ (F3 plus
   the third run's family lifts). Up to 30,000 the companions miss
   $A_1$: 13, 19, 61, 115, 130, 139, 178; $A_2$: 10, 55, 106, 166, 274, 319;
   $B_1$: 7, 13, 37, 58, 301, 445, 697; $f$ and $g$ miss only 1. Up to 20,000, eleven $n$ (largest
   586) are represented by $f$ by a single pair $\pm x$ only, and three (7, 25, 31) by $g$; the
   margin is thin only for small $n$.
2. **Theta series.** $\theta_f=E+$ (a cusp form in the 2-dimensional span of class differences),
   $\theta_g=E'+\tfrac13(\theta_g-\theta_{B_1})$. The $p$-neighbour matrices (computed; classes
   identified by theta series among the listed genus members) have non-constant eigenvalues
   $\{2,-1\}$ at $p=2$, $\{1,-2\}$ at 5, $\{4,4\}$ at 11, $\{-2,-2\}$ at 13 for the genus of $f$, and
   $3,-1,-3,-4,0,2,-6,6,5,2,-6,-10$ at $p=5,7,\dots,43$ for the genus of $g$. These do not look like
   CM forms (only one zero among twelve primes). By Waldspurger/Kohnen–Zagier the cusp coefficients
   at squarefree $n$ are governed by central $L$-values of twists of weight-2 newforms, the main term
   by a class number of discriminant about $-63n$ (resp. $-9n$). Duke–Schulze-Pillot then gives
   representation of all *sufficiently large* $n\equiv1\pmod3$ by each row (one spinor genus per
   genus, third run), but ineffectively (Siegel's bound). We know no unconditional method that turns
   this into all $n>1$; under GRH it would become a finite, large computation. This is our reading
   of the literature, not a theorem proved here.
3. **No finite family of transfers can prove SF.** For $n\equiv1\pmod 3$, $7\nmid n$, the orthogonal
   complement of a norm-$n$ vector is anisotropic at 3 (the space is anisotropic there) and, for the
   genus of $f$, at 7 (discriminant of odd 7-adic valuation). At an odd prime $p\nmid 42$ it is
   isotropic iff $(-7n/p)=1$ for the genus of $f$, iff $(-n/p)=1$ for the genus of $g$. By the
   second run's argument (unit-norm vector splits off; in an anisotropic binary space the integral
   lattice is the set of vectors of integral norm), a rational isometry between classes that takes
   such a vector to an integral vector is integral at every odd prime where the complement is
   anisotropic. Hence, for any finite set of odd denominator primes, CRT gives squarefree $n$ in
   every progression for which only automorphisms and 2-power denominators remain. At 2 the
   complement is isotropic iff $n\in\mathbb Q_2^{\times2}$ for $f$ and iff $-n\in\mathbb Q_2^{\times2}$
   for $g$, so for odd $n$ never for both; otherwise the 2-adic lattices of the genus containing the
   vector form a finite set, and the classes reachable by 2-power denominators are fixed by finitely
   many residues (the 2-neighbour matrix of the genus of $f$ is $[[2,0,1],[0,2,1],[2,1,0]]$, rows and
   columns ordered $f,A_1,A_2$). The third run's dyadic covers leave exactly such residues open. A
   proof would therefore have to choose primes depending on $n$ and control which classes their
   neighbours fall in, which is the equidistribution problem of item 2.
4. **No transfer between the two rows.** The determinants of $2G$ are $1134$ and $648$, ratio $7/4$,
   not a square (pass-2 audit), so no rational linear map takes one row to the other. Rationally,
   7·SA and SB are both similar to the trace-zero part of the quaternion algebra ramified at
   $\{3,\infty\}$; any correspondence would have to be nonlinear.
