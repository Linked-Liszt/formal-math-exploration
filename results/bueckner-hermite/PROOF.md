# Uniqueness through degree four

Write \(\check F(z)=(-1)^{\deg F}F(-z)\) for monic reflection and \(F^*(w)=\overline{F(\bar w)}\) for coefficient conjugation. For any monic complex polynomial \(P\) of degree \(n\le4\), put
\[
 K_P(z,w)=\sum_{j=0}^n P^{(j)}(z)(P^*)^{(j)}(w)/j!,\qquad
 M_P=K_P K_{\check P}.
\]
**Theorem.** If \(P,Q\) are monic of degree \(n\le4\) and \(M_P=M_Q\), then \(Q=P\) or \(Q=\check P\). Each of these choices works since \(K_{\check P}(z,w)=K_P(-z,-w)\).

## From the measured magnitude to the polynomial

Use \(A(u)(x,y)=\int u(t)\overline{u(t-x)}e^{iyt}\,dt\). By BGJ Lemma 2.1, an arbitrary partner of \(p(t)e^{-t^2/2}\) can be brought to the form \(q(t)e^{-t^2/2}\) of the same degree by time and frequency translations. This is an analytic input from the published paper. [Bonami–Garrigós–Jaming, §2.1](https://arxiv.org/html/math/0509031#S2.SS1)

Here is a derivation of the polynomial identity fixing the normalizations. Generate the physicists’ Hermite polynomials with \(e^{2ts-s^2}=\sum H_j(t)s^j/j!\). In the two inputs to the integral insert separate real generating parameters \(s,r\). Completing the square in \(t\) gives
\[
 \sqrt\pi\,e^{-(x^2+y^2)/4+ixy/2}
 \exp\big((x+iy)s+(-x+iy)r+2sr\big).
\]
Set \(z=(x+iy)/\sqrt2,\ w=-\bar z\). Coefficient extraction shows that, after removing the common prefactor, the ambiguity polynomial is \(K_P(z,w)\), where the linear Bargmann change of basis sends \(H_j\mapsto 2^{j/2}Z^j\) and \(P=\mathcal Bp\). The factor \(2sr\) in the exponent gives the matched derivative orders with coefficient \(1/j!\). The conjugate of \(K_P(z,-\bar z)\) is \(K_P(-z,\bar z)\). Thus equality of magnitudes gives \(M_P=M_Q\) on this slice. It holds identically because substituting \((z,w)=(s+it,-s+it)\) is an invertible complex-linear substitution and a polynomial vanishing on all real \((s,t)\) is zero. These steps also give the converse. The top bidegree fixes the absolute value of the leading coefficient, so a relative constant phase followed by a common rescaling makes both polynomials monic. The Bargmann change preserves parity and degree, so monic reflection returns to signal reflection up to phase. Within the fixed centered polynomial-Gaussian class, a time or frequency shift would make the ratio of two time-domain polynomials proportional to an exponential of a linear function. The logarithmic derivative of that ratio tends to zero at infinity, so the linear exponent has zero slope and both shifts vanish. The zero signal is determined by the datum at the origin. [BGJ Lemma 2.2, Eq. (10), Remark 2.3](https://arxiv.org/html/math/0509031#S2.SS2)

## The two data coefficients

For \(P=z^n+p_1z^{n-1}+p_2z^{n-2}+\cdots\), the three highest coefficients of \(K_P\) in \(w\), starting with the highest, are
\[
 P,\quad \bar p_1P+nP',\quad
 \bar p_2P+(n-1)\bar p_1P'+\tbinom n2 P''.
\]
Use the last expression for \(n\ge2\). The \(w^{2n}\) coefficient of \(M_P\) is \(P\check P\). Equality with \(Q\check Q\) fixes the combined multiplicity of each opposite pair and fixes the multiplicity of zero. Match each root of \(Q\) with an equal or opposite root of \(P\), counting multiplicity. Assign the unchanged roots to \(A\) and the flipped ones to \(B\). With monic factors this gives
\[
 P=AB,\qquad Q=A\check B.
\]
This exhausts the possible partners even when the bivariate polynomial factors in several ways. Every redistribution of its irreducible factors giving another *structural* polynomial \(K_Q\) must give one of these root allocations at the leading edge. Conversely a root allocation is only a candidate until it passes the other coefficient test. Replacing \(Q\) by \(\check Q\) interchanges the roles of the factors. If either factor is constant, the allocation is trivial.

Write \(E=\check A,D=\check B\) and let \(a,b\) be the respective subleading coefficients of \(A,B\). Set \(U=A'E-AE'\) and \(V=B'D-BD'\). The \(w^{2n-2}\) coefficient gives
\[
 n U V+2\bar a\,AEV+2\bar b\,BDU=0. \tag{1}
\]
For details, write \(R=\check P\) and \(T=PR\). The coefficient of the product is
\[
 (2\bar p_2-\bar p_1^2)T+\tbinom n2 T''+nP'R'
       +\bar p_1(PR'-P'R).
\]
The first two terms agree for both signals, since \(2p_2-p_1^2\) is the subleading even coefficient of \(T\). In the difference of the last two terms insert \((P,R)=(AB,ED)\) and \((Q,\check Q)=(AD,EB)\). The result is the negative of (1). For a monic factor of degree \(k\), the coefficient of \(z^{2k-2}\) in its Wronskian with its reflection is \(-2a\), and the higher coefficients vanish. Comparing \(z^{2n-2}\) in (1) yields
\[
 \bar a b+\bar b a=0. \tag{2}
\]
These identities also appear as BGJ (15), (19), (20). The following exclusions use neither the generic-root theorem nor a coprimality assumption. [BGJ §2.3](https://arxiv.org/html/math/0509031#S2.SS3)

## A linear factor against any remaining degree

Choose \(A=z+a\), so \(E=z-a\) and \(U=-2a\). If \(a=0\) the factor is fixed and \(Q=\check P\). Otherwise (1) becomes
\[
 [\bar a(z^2-a^2)-na]V=2a\bar b\,BD.
\]
Put \(s=a\sqrt{1+n/|a|^2}\). Then \(s^2=a^2+na/\bar a\), and (2) gives
\[
 (z^2-s^2)(B'/B-D'/D)=-2b.
\]
At \(s\), the coefficient of \((z-s)^{-1}\) in the logarithmic derivative of a polynomial is its root multiplicity. This follows by factoring out its full power of \(z-s\) and applies at ordinary points with multiplicity zero. Taking the value after cancellation yields
\[
 b=s\big(\operatorname{mult}_s D-\operatorname{mult}_s B\big).
\]
Hence \(b\) is a real multiple of \(a\). Equation (2) says it is perpendicular to \(a\) in the real plane, forcing \(b=0\). Now \(V=0\), since its multiplier is a nonzero polynomial. The rational function \(B/D\) has derivative zero in characteristic zero, so is constant. Monicity gives \(B=D\). Thus \(Q=P\). This argument excludes every nontrivial split having a linear factor, at any total degree.

## Two quadratic factors

Here \(A=z^2+az+c,\ B=z^2+bz+d\). Assume \(ab\ne0\), since otherwise a factor is fixed by reflection. Set \(t=z^2\), and \(H(a,c;t)=(t+c)^2-a^2t\). Direct differentiation gives \(AE=H(a,c;t)\), \(U=-2a(t-c)\), and the analogous formulas for \(B\). Dividing (1) by four gives the polynomial identity
\[
 nab(t-c)(t-d)-\bar a b(t-d)H(a,c;t)-\bar b a(t-c)H(b,d;t)=0. \tag{3}
\]
Here \(n=4\).

* If \(c=d\), cancel \(t-c\). Equation (2) cancels the two terms in \((t+c)^2\). After division by \(ab\) the remaining identity is \(n(t-c)+(|a|^2+|b|^2)t=0\), impossible by its leading coefficient.
* If \(c\ne d\), evaluation at \(c\) and \(d\) forces \(H(a,c;c)=H(b,d;d)=0\). Thus \(c(4c-a^2)=0\). For \(c=0\) we have \(H(a,c;t)=(t-c)(t-a^2)\). For \(c=a^2/4\) we have \(H(a,c;t)=(t-c)(t-a^2/4)\). Write the two cases as \((t-c)(t-u^2a^2)\) with \(u=1\) or \(1/2\), respectively. Use \(v=1\) or \(1/2\) for the second factor. Cancel \((t-c)(t-d)\) in (3) and apply (2). Division by \(ab\) now gives \(n+u^2|a|^2+v^2|b|^2=0\), again impossible.

Consequently \(a=0\) or \(b=0\), giving precisely a trivial partner. Degrees zero and one have only the constant-factor allocation. For degrees two and three every positive split has a linear factor. For degree four the two exclusions above exhaust the list. This proves the theorem.

## Formal and computational coverage

`Check.lean` represents a bivariate polynomial as a polynomial in \(w\) over \(\mathbb C[z]\). Its five-column definition `ambiguity4` is the quartic derivative sum expanded in \(w\). The kernel proof starts at equality of `magnitude4`, derives both data coefficients, matches root multisets with their multiplicities, and discharges both splits. The divided differences in `linearCubic` and `quadraticPair` take the leading coefficient of a cubic in \(t=z^2\) by fixed linear combinations of evaluations. No numerical root finding enters the proof. The residue lemma is a polynomial cancellation followed by evaluation. Degrees below four and the analytic bridge are established above, outside Lean.

`verify.py` compares the direct derivative construction with the entire quartic expansion, and independently checks (1), (2), and the specialized identities in exact polynomial rings. Its separate finite sign-mask search is a regression check.
