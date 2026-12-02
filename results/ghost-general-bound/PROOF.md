# A quadratic lower bound for planar lattice switching components

**Research claim, 2026-11-26. Reviewed by the coordinator and an independent referee, who found no error in Lemmas 1–7 and Theorem 8 ([CROSSCHECK.md](CROSSCHECK.md), README "Coordinator's check"); not formalized.** Lemmas 1–7 and Theorem 8 are a paper argument valid in every degree. No computer certificate enters Theorem 8.

## 1. The first nonzero moment

Let \(F,G\subset\mathbb Q^2\) be nonempty disjoint sets of \(n\) points each. Suppose their full line counts agree in \(m\) distinct rational projective directions \(v_i=(a_i,b_i)\). Clearing a common denominator gives the lattice formulation. Put \(S=F\cup G\), \(L(f)=\sum_F f-\sum_G f\), and
\[
 A_j(U,V)=L((Ux+Vy)^j),\qquad P(U,V)=\prod_{i=1}^m(a_i U+b_i V).
\]
**Lemma 1.** There is a first \(k\) with \(A_k\ne0\). It satisfies \(m\le k\le n\), \(L\) kills all polynomials of degree less than \(k\), and \(A_k=P Q\) for a nonzero rational homogeneous \(Q\) of degree \(k-m\).

**Proof.** Every \(A_j\) vanishes at every \((-b_i,a_i)\), by applying the \(j\)-th power to the common line labels. Distinct linear factors therefore give \(P\mid A_j\), including when \(A_j=0\). Expand in \(U,V\) to recover the individual signed moments. Choose a rational linear projection injective on \(S\), avoiding the finite list of perpendiculars to differences of sites. If \(A_1,\ldots,A_n\) all vanish, the two projected \(n\)-tuples have the same first \(n\) power sums. Newton's identities recursively give the same elementary symmetric functions and hence the same monic root polynomial. Injectivity and disjointness give a contradiction. ∎

## 2. One length inequality for the entire moment ladder

For a degree-\(k\) form \(A=\sum_i\binom{k}{i}h_i U^i V^{k-i}\) put \(H_d(A)=(h_{i+j})_{0\le i\le k-d,\,0\le j\le d}\). Ranks are invariant under invertible rational linear substitutions and nonzero scaling. Indeed the matrix represents the pairing on binary homogeneous differential operators of degrees \(k-d,d\) given by applying their product to \(A\) and dividing by \(k!\). The chain rule changes both bases invertibly.

**Lemma 2 (filtered evaluation).** If \(A=A_k\) is the first nonzero moment, then
\[
 |S|\ \ge\ \sum_{d=0}^{k}\operatorname{rank} H_d(A).
 \tag{1}
\]

**Proof.** Write \(E_d\) for restrictions to \(S\) of bivariate polynomials of total degree at most \(d\), and \(E_{-1}=0\). Homogeneous degree-\(d\) polynomials surject onto \(E_d/E_{d-1}\). A member of the kernel agrees on \(S\) with a polynomial of degree \(<d\). Multiply the difference by each degree-\((k-d)\) monomial and apply \(L\). The lower terms disappear, so its leading coefficient vector belongs to \(\ker H_d(A)\). Thus \(\dim E_d-\dim E_{d-1}\ge\operatorname{rank}H_d(A)\). Sum and use \(\dim E_k\le |S|\). This counts restrictions even when every low-degree relation has a common component. ∎

**Lemma 3 (binary length).** If \(R=\operatorname{rank}H_{\lfloor k/2\rfloor}(A)\) for a nonzero binary form, then the ranks in (1) are exactly \(\min(d+1,k-d+1,R)\). Their sum is \(R(k+2-R)\).

**Proof.** Write \(b_d=\operatorname{rank}H_d\). Transposition gives \(b_d=b_{k-d}\). The kernels are the homogeneous parts of the ideal of operators annihilating \(A\). If a kernel in degree \(d\) has dimension \(e>0\), its \(x\)- and \(y\)-multiples span at least \(e+1\) dimensions in degree \(d+1\). To see this, use an echelon basis ordered by \(x\)-exponent. The union of its \(e\) leading exponents with their translates by one has at least \(e+1\) members. Hence \(b_{d+1}\le b_d\) after the first failure of full column rank, and this persists at each subsequent degree. A strict decline before the middle after such a failure would force a later increase by symmetry. At the first failure the rank can only stay level or drop relative to the preceding full degree. A drop before or at the middle would likewise force a later increase. These observations give the stated sequence, also when there is no failure before the middle. Sum its two ramps and plateau, or count the diagonals of an \(R\)-by-\((k+2-R)\) rectangle. ∎

In particular, to exclude \(n<N\) it suffices, for every possible \(k\ge m\), to show that any nonzero \(P Q\) has \(R(k+2-R)>2(N-1)\), or to use \(k\ge N\). If the degree-\(k\) test passes while every earlier moment vanished, \(A_k=0\) and the identical rule applies in degree \(k+1\). This is the moment ladder without a separate geometric endgame.

## 3. A rank lemma for rational directions

**Lemma 4 (balanced rational coordinates).** For any prime \(p\) and \(m\ge2\) distinct rational projective factors, there is a rational variable change after which the primitive integer representatives have at most \(\lfloor m/2\rfloor\) members in each class of \(\mathbb P^1(\mathbb F_p)\). In particular a largest class has size \(a\) with \(\lceil m/(p+1)\rceil\le a\le\lfloor m/2\rfloor\).

**Proof.** Sum the \(p\)-valuations of the nonzero pairwise determinants of primitive coefficient vectors. Move a class of size \(a>m/2\) to the class with first coordinate zero modulo \(p\) by an integral unimodular change (a shear and coordinate interchange suffice). Apply \((u,v)\mapsto(u,pv)\), dividing precisely that class's vectors by \(p\) to recover primitive vectors. The sum changes by \(\binom m2-a(m-1)<0\). It is a nonnegative integer, so the process terminates. All these changes of coefficient vectors come from invertible rational substitutions. The same conclusion holds for \(m\ge7\) factors with at most one proportional pair if its determinant is omitted. The change in the remaining sum is at most \(\binom m2-a(m-1)+1<0\) in a heavy class. The repeated version will be used only in the finite certificates. ∎

**Lemma 5 (weighted Hankel pivot).** Give \(h_0,\ldots,h_k\in\mathbb Q\) weights \(\nu_p(h_i)+t i\), with \(\nu_p(0)=+\infty\) and \(t\in\mathbb R\). Let \(J\) be the *least* index of minimum weight in a nonzero sequence. For every \(d\),
\[
 \operatorname{rank}H_d\ \ge\ \min(d+1,k-d+1,J+1,k-J+1).
 \tag{2}
\]

**Proof.** For \(s\) equal to the right side choose \(s\) consecutive rows and \(s\) consecutive columns whose starting indices sum to \(J-(s-1)\). This is possible because that sum lies between 0 and \((k-d-s+1)+(d-s+1)\). The antidiagonal entries are all \(h_J\). In a determinant term the sum of the indices of the selected entries is fixed, namely \(sJ\). Every permutation except the antidiagonal uses an index \(<J\), since using only indices \(\ge J\) forces every index to equal \(J\). Thus it has strictly larger total weight, hence strictly larger valuation, than the antidiagonal term. The unique term of minimum valuation cannot cancel. ∎

**Lemma 6 (two classes after weighting).** Let \(A=P Q\) of degree \(k\), where \(P\) has \(m\) distinct rational linear factors and \(Q\ne0\) is any rational homogeneous form of degree \(q=k-m\). In balanced coordinates take a class of size \(a\), moved to \(U\bmod p\). For any \(0<t<1\), a pivot \(J\) as in Lemma 5 satisfies
\[
 J\ge a-\frac{w}{1-t},\qquad k-J\ge m-a-\frac{w}{t},
 \qquad w=\max_{0\le i\le k}\nu_p\binom{k}{i}.
 \tag{3}
\]

**Proof.** First weight the *ordinary* coefficient of \(U^iV^{k-i}\) by its valuation plus \(ti\). For each of the \(a\) primitive factors congruent projectively to \(U\), its unique cheapest term is its \(U\)-term, of weight \(t\). Using \(V\) costs at least \(1-t\) extra. In each other factor its \(V\)-term has weight zero, and using \(U\) costs at least \(t\) extra. Write \(W=at+\min_j(\nu_p([U^jV^{q-j}]Q)+tj)\). All terms of the product have weight at least \(W\). At index \(a+j\) for any minimizing \(j\) of \(Q\), exactly one expansion choice has weight \(W\). It takes all the cheapest terms in \(P\) and that coefficient of \(Q\). It survives addition. At index \(i<a\) every choice costs at least \(W+(1-t)(a-i)\), because at least \(a-i\) members of the class lost their \(U\)-term. At \(i>a+q\) it costs at least \(W+t(i-a-q)\). Valuations of sums preserve these lower bounds. Dividing by the binomial coefficients subtracts between 0 and \(w\) from each weight. Some normalized coefficient still has weight at most \(W\). A minimum must therefore obey (3). No assumption is made about the roots of \(Q\). ∎

**Corollary 7 (uniform rank).** Write \(s_p=\lceil m/(p+1)\rceil\). With \(m\ge2\) and \(A\) as in Lemma 6,
\[
 \operatorname{rank}H_d(A)\ \ge\
 \min\{d+1,k-d+1,\ 1+\max(0,s_p-2w)\}.
 \tag{4}
\]
In particular take \(p=2\), giving \(s_2=\lceil m/3\rceil\). A stronger integer bound from (3) replaces \(\max(0,s_p-2w)\) by the nonnegative part of
\[
 \left\lceil\,m/2-w-\sqrt{(m/2-s_p)^2+w^2}\,\right\rceil .
 \tag{5}
\]
When \(w=0\) this is \(s_p\).

**Proof.** Take a largest class and \(t=1/2\). Both \(a\) and \(m-a\) are at least \(s_p\). Apply (2). For (5), when \(w>0\), maximize the lesser of \(a-w/(1-t)\) and \(m-a-w/t\) over \(0<t<1\). Their unique meeting value is \(m/2-w-\sqrt{(m/2-a)^2+w^2}\), obtained by solving \(w/(a-z)+w/(m-a-z)=1\) for \(z<a\). This value increases as \(a\) runs up to \(m/2\). Replace \(a\) by its lower bound and use integrality of the two pivot distances. ∎

## 4. Universal size theorem

**Theorem 8.** For the lattice ghosts in Lemma 1, for every \(m\ge2\), put
\[
 u=\max\{0,\lceil m/3\rceil-2\lfloor\log_2(m^2)\rfloor\}.
\]
Then
\[
 \boxed{\displaystyle \psi(m)\ge
 \left\lceil\frac{(u+1)(m+1-u)}{2}\right\rceil,\qquad
 \liminf_{m\to\infty}\frac{\psi(m)}{m^2}\ge\frac19 .}
\]
The simple bound can be combined with \(n\ge m\). The exact degree-dependent inequalities (1)–(5) are stronger.

**Proof.** The factorial floor formula writes \(\nu_2\binom{k}{i}\) as a sum, over positive powers of two up to \(k\), of \(\lfloor k/2^j\rfloor-\lfloor i/2^j\rfloor-\lfloor(k-i)/2^j\rfloor\), each either zero or one. If \(k\le m^2\), (4) gives middle rank at least \(u+1\). The function \(r(k+2-r)\) is increasing for \(1\le r\le\lfloor k/2\rfloor+1\). Apply (1) and Lemma 3, then \(k\ge m\). If \(k>m^2\), already \(2n\ge k+1>m^2\ge(u+1)(m+1-u)\) because \((m+2)^2/4\le m^2\) for \(m\ge2\). Finally \(u=m/3-O(\log m)\) as \(m\to\infty\). ∎

The support form of the proof gives \(|S|\ge(u+1)(m+1-u)\) for *any* nonzero finite array on \(\mathbb Q^2\) with nonzero rational weights on its support and zero line sums in the \(m\) directions. Indeed interpolation at a single site by a product of \(|S|-1\) affine linear factors gives \(k\le |S|-1\) in place of the Newton argument. Lemmas 2–7 apply verbatim. This extension counts occupied sites, regardless of the magnitudes of the weights.

Two quantitative refinements are useful for interpreting the constant. First, in the notation of Lemma 6 let \(w_i=\nu_p\binom{k}{i}\) and \(w_*=\min_{a\le i\le a+q}w_i\). The same proof places the pivot in the smaller set
\[
 (1-t)(a-J)_+ + t(J-a-q)_+\ \le\ w_J-w_*.
 \tag{6}
\]
Indeed one ordinary coefficient of weight \(W\) occurs in that interval, with normalized weight at most \(W-w_*\). Here \(x_+=\max(x,0)\). Thus one can minimize \(1+\min(J,k-J)\) over this explicit set, maximize over \(t\), and minimize over possible largest-class counts \(a\). Bounds for different primes combine by taking their maximum. For any resulting middle-rank lower bound \(R_{m,k}\), define \(B_m(k)=\max(k,\lceil R_{m,k}(k+2-R_{m,k})/2\rceil)\). Lemmas 1–3 give the finite formula \(\psi(m)\ge\min_{m\le k\le B_m(m)}B_m(k)\), since larger \(k\) already give \(n>B_m(m)\). One may use (4) or (5) in this formula as well.

Second, for **every \(m\ge1024\)** a sharper closed expression is
\[
 \boxed{\displaystyle \psi(m)\ \ge\ 
 \left\lceil\frac{r(m+2-r)}2\right\rceil,\qquad
 r=\lceil m/3\rceil-\lfloor\log_2m\rfloor .}
 \tag{7}
\]
To prove it set \(s=\lceil m/3\rceil\) and \(h=\lfloor\log_2 m\rfloor\ge10\). If \(m\le k\le2m\) then \(w\le h+1\) at 2. The expression inside the ceiling in (5) is \(s-w-\delta\) with \(0\le\delta\le w^2/(m-2s)<1\). Indeed \(m-2s\ge(m-4)/3\) and \(3(h+1)^2+4<2^h\) at \(h=10\) and thereafter by induction. The middle rank is at least \(1+s-w\ge r\). If \(2m<k\le m^2\), (4) gives rank at least \(m/4\) since \(2w\le4(h+1)\le 2^h/12\le m/12\). The middle-rank length is then at least \((m/4)(7m/4+2)>(m+2)^2/4\), which exceeds or equals the target rectangle. The case \(k>m^2\) was handled above. This proves (7).

## 5. A small uniform rank bound with no logarithmic loss

**Lemma 9.** If \(k\ge m\ge7\) and \(0\ne A\in\mathbb Q[U,V]_k\) has \(m\) distinct rational linear factors, then \(H_2(A)\) has rank three. Thus \(R\ge3\) and \(2n\ge3(k-1)\) if \(A\) is the first moment.

**Proof.** A kernel would give a nonzero rational quadratic differential operator annihilating \(A\). If it has a double factor, make it proportional to \(\partial_z^2\) in linear coordinates. The form is then \(w^{k-1}(\alpha w+\beta z)\), with at most two projective zeros. For distinct factors choose coordinates so the operator is proportional to \(\partial_z\partial_w\). All mixed coefficients vanish, so \(A=\alpha z^k+\beta w^k\). With real factors choose real coordinates and coefficients. There are at most two real projective zeros, by the one-variable power equation. Otherwise the coordinates can be chosen conjugate, \(w=\bar z\), over the imaginary quadratic splitting field \(K\), with nonzero conjugate coefficients. On \(\mathbb P^1(\mathbb Q)\) the ratio \(z/w\) lies in \(K^\times\) and is injective. At a root its \(k\)-th power is fixed. Relative to one such ratio, every other is a \(k\)-th root of unity in \(K\). These form a finite cyclic group. A generator has rational integral trace \(\zeta+\zeta^{-1}\) between \(-2\) and \(2\), giving orders \(1,2,3,4,6\) from the corresponding quadratic equations. There are at most six possible ratios. This excludes the proposed kernel. Lemma 3 gives the length claim. ∎

## 6. Finite degree certificates

**Lemma 10 (local tests).** The two tests below are sufficient to certify full column rank of \(H_d(PQ)\) for the stated rational inputs. Failure to finish either test proves nothing.

**Coordinate normalization.** Balance the specified \(m'\) factors at the chosen prime. For \(k=m+1\) count the rational linear quotient as another specified factor, using the one-repeat version of Lemma 4 with \(m'=k\). Otherwise use \(m'=m\). Order the counts as in the verifier. At 2 all permutations of the three projective classes are induced by linear changes modulo 2. At 3 the analogous action on four classes is faithful (a homography fixing three points is the identity) and has order \(3(3^2-1)=24\), giving all permutations. In each of the first three occupied classes choose one *actual* representative. Two representatives from different classes form a basis with determinant a \(p\)-adic unit. If there is a third, both its coefficients in this basis are units. Diagonal unit rescaling therefore permits the three exact representatives to be sent to any specified triple of representatives in distinct target classes, up to unit factors. With four occupied classes the permutation of the fourth is forced after the other three are set. These changes are rational with determinant a local unit after primitive scaling. We use the local ring of rationals of denominator prime to \(p\).

**Dyadic test.** In these coordinates the exact representatives are \(U,V,U+V\) in decreasing count order, omitting unoccupied classes. Suppose a kernel operator \(C=(c_0,\ldots,c_d)\ne0\) exists. Scale it and the sequence \(h=(h_0,\ldots,h_k)\) independently to local primitive vectors, normalizing the first odd entry of each to one. The exact rank failure equations are
\[
 \sum_{j=0}^d c_j h_{i+j}=0\qquad(0\le i\le k-d).
 \tag{8}
\]
Set \(v_j=\nu_2\binom{k}{j}\), \(\beta=\min_j(v_j+\nu_2(h_j))\). The ordinary coefficients of the normalized form have content valuation \(\beta\), with \(0\le\beta\le\max_j v_j\).

In a chart carrying \(a\) specified factors reducing to the coordinate \(U\), let \(h'_j\) denote its divided coefficients. For \(U,V,U+V\) use respectively the original sequence, its reversal, and
\[
 h'_j=\sum_{i=j}^k(-1)^{i-j}\binom{k-j}{i-j}h_i .
 \tag{9}
\]
The last expression is the substitution \(U\mapsto U-V\), by the binomial identity for choosing \(j\) from \(i\) from \(k\). These integral invertible changes preserve ordinary coefficient content. After dividing out that content, take primitive rational factors and a primitive quotient, which is possible by multiplicativity of primitive content (reduce products modulo 2). Each of the \(a\) factors reduces to \(U\). Any term of \(U\)-degree \(j<a\) selects at least \(a-j\) even \(V\)-coefficients. Consequently
\[
 h'_0=0,\qquad \nu_2(h'_j)\ \ge\ \beta+\max(0,a-j)-v_j .
 \tag{10}
\]
The first equality uses the exact representative in that class.

Start by enumerating all nonzero \(C\bmod 2\), solving the linear equations (8), (10) over \(\mathbb F_2\) for all nonzero \(h\bmod2\). One may use any valid lower bound on \(\beta\) in (10), initially zero. At precision \(2^\ell\), a known lower bound is \(\min_j(v_j+\min(\nu_2(h_j),\ell))\). To lift a pair write \(C'=C+2^\ell D,\ h'=h+2^\ell e\). Modulo \(2^{\ell+1}\) the quadratic term in \(D,e\) disappears for \(\ell\ge1\). Thus (8) gives binary linear equations in the unknown digits, including the carry of the current convolution divided by \(2^\ell\). The chart congruences are linear as well. Fix the new digit of each normalized entry to zero. Solve by binary Gaussian elimination and enumerate every free assignment. Old residues that violate a newly available lower bound in (10) can be discarded immediately.

A refinement enumerates the exact \(\beta\) in its stated finite interval and the nonzero primitive ordinary residue of \(2^{-\beta}A\). For counts \((a,b,c)\) the latter is \(U^aV^b(U+V)^cD\), for every nonzero binary homogeneous \(D\) of degree \(k-m'\). If its \(i\)-th bit is \(e_i\), \(v_i>\beta\) forces \(e_i=0\). For \(v_i\le\beta\) impose \(h_i\equiv 2^{\beta-v_i}e_i\bmod 2^{\beta-v_i+1}\). This is another linear digit constraint. It is valid because the odd part of each binomial is one modulo two. Rank is certified for a profile only if the survivor list is empty, for all branches of any refinement used. All profiles must pass at the same prime.

**Ternary test.** The four residue factors are ordered \(U,U+V,V,U+2V\). At modulus \(3\) or \(9\) enumerate their multiplicities as above. For each class, enumerate products of individual lifts \(U+tV\) with the specified \(t\bmod3\), or \(tU+V\) with \(3\mid t\) for the \(V\) class. In the first three occupied classes, fix the first factor to its exact representative. Retaining distinct product tuples loses no lifts. Enumerate an arbitrary primitive quotient by normalizing its first unit coefficient to one, earlier coefficients being multiples of three. Overall unit scaling is immaterial. Multiply and form the matrix using the integral coefficient weights \(\operatorname{lcm}_i\binom{k}{i}/\binom{k}{j}\). A unit pivot contributes one rank over the rationals for every lift, since its Schur complement commutes with reduction. If every remaining entry is divisible by three, divide them and the modulus by three. Stop at precision one or an empty matrix. Full column rank for every tuple certifies the profile. The same product test at 2 uses the three exact representatives and, in the three listed pure-split profiles, follows only lifts of uncertified tuples. In degree 18 the profile (6,6,6) passes at modulus 32. In degree 19 the profiles (9,6,4) and (9,5,5) pass at modulus 16. A parent with a nonzero rational minor for every lift can be removed at once. Together these arguments prove soundness of the tests. ∎

**Theorem 11 (computer-assisted).** For \(m=7,\ldots,20\), respectively, the lower bounds per colour are
\[
 10,\ 12,\ 15,\ 18,\ 21,\ 24,\ 28,\ 30,\ 36,\ 36,\ 42,\ 48,\ 54,\ 56 .
\]

**Proof conditional only on the finite arithmetic.** For target \(N\), if \(k>\lfloor2(N-1)/3\rfloor+1\), Lemma 9 already excludes \(n<N\). At each remaining \(k\ge m\) take the smallest \(r\ge3\) such that \(r(k+2-r)>2(N-1)\). For \(r>3\) the standalone verifier applies Lemma 10 with \(d=r-1\). Full column rank implies middle rank at least \(r\) by Lemma 3. Lemma 2 gives the contradiction in that degree. Each accepted row is a complete residue certificate, including all nonzero rational quotients of the relevant degree. The program prints the degree, certified rank and successful prime for every nontrivial test. A resource cutoff transfers the entire failed case to another complete test or aborts the verification. ∎

## 7. Rank counterexamples and the reach of the argument

**Lemma 12 (real and rational counterexamples).** Over the reals the middle rank can be two for arbitrarily many distinct linear factors. Even over the rationals the bound \(\operatorname{rank}H_{\lfloor m/2\rfloor}(P)\ge\lceil m/2\rceil\) fails in every degree \(m=6(2s+1)\), \(s\ge0\).

**Proof.** The restriction of \(\mathrm{Re}(V+iU)^m\) to the unit circle is a cosine of frequency \(m\), hence there are \(m\) distinct real projective zeros. Its expression as a sum of two conjugate powers gives rank at most two, and its first three divided coefficients \(1,0,-1\) give a nonzero two-by-two minor for \(1\le d<m\).

For the rational assertion act on rational coefficient vectors by \(T(u,v)=(-3v,u+3v)\). Its eigenvalues are \((3\pm\sqrt{-3})/2\), whose ratio has order six. No nonidentity projective power has a rational eigenline (its eigenlines are those of \(T\)). Choose \(2s+1\) distinct rational orbits of size six, possible since there are infinitely many rational directions. Use their product as \(P\). In eigen-coordinates over \(\mathbb C\) each orbit product is a scalar times \(z^6-\gamma w^6\), by multiplying the linear factors with coefficient ratios differing by sixth roots of unity. Thus all nonzero entries occur at indices \(j\equiv0\bmod6\). Ranks are unchanged by the coordinate extension and substitution. Put \(d=m/2=6s+3\). In the middle matrix columns of residue 1 have entries only in rows of residue 5, and columns of residue 2 only in rows of residue 4. Each of those two column groups has \(s+1\) columns for \(s\) rows. They give two independent kernel vectors, so rank is at most \(d-1\). ∎

**Lemma 13 (ceiling for the length test).** Using (1) and only ranks of the first nonzero moment cannot force a general lower bound larger than \(\lceil\lfloor(m+2)^2/4\rfloor/2\rceil\) in a case admitting \(k=m\). In particular this test alone stops at 15 and 18 for nine and ten directions.

**Proof.** The largest possible sum of the ranks in degree \(m\) is \(\sum_d\min(d+1,m-d+1)=\lfloor(m+2)^2/4\rfloor\). The known 9- and 10-direction binary products actually have \(k=m\) and full possible rank sum, as checked on the sites. More generally multiply \(1-X^{s_i a_i}Y^{s_i b_i}\) over the given directions, choosing positive integers \(s_i\) inductively so that each new translate of the preceding finite support is disjoint from it. This gives a binary ghost. Substituting \(X=e^{tU},\,Y=e^{tV}\) shows that its degree-\(m\) term is a nonzero scalar times \(P\). The ceiling concerns the numerical implication (1). Equality in (1), higher homogeneous terms, the binary weights, and incidences can impose additional conditions. ∎

## 8. Upper bounds and a sharper conditional lower bound

**Lemma 14 (binary witnesses and a logarithmic version of the grid upper bound).** The direction-vector lists in the verifier give the upper column of the README. For every \(m\ge1\), there also exist binary ghosts with \(n=O(m^3\log^2(2m))\).

**Proof.** For each finite list, expand \(\prod_i(1-X^{a_i}Y^{b_i})\) as a Laurent polynomial with integral coefficients. Each factor gives zero line sums in its direction since the two translates match on every parallel line. Its coefficients represent binary sites exactly when every nonzero coefficient is \(+1\) or \(-1\). The verifier checks that property, distinct directions, both site counts and every line histogram directly.

For the asymptotic claim use the grid pigeonhole argument of Alpers–Larman, keeping logarithms. Set \(H=\lceil2\sqrt m\rceil\). At least \(H^2/4\) ordered pairs in \([1,H]^2\) are coprime, since the number having a common divisor \(>1\) is at most \(H^2\sum_{j\ge2}j^{-2}\le3H^2/4\) by summing the \(j=2\) term and an integral. Distinct coprime pairs here have distinct directions. Choose \(m\) of them, put \(l=\lceil\log_2(2m)\rceil\) and \(N=64mHl\). In an \(N\)-by-\(N\) square each direction has at most \(2HN+1\) possible labels and counts in \([0,N]\). The number of datasets is at most \((N+1)^{m(2HN+1)}<2^{N^2}\). Indeed \(H\le3m\), \(N+1\le195m^2 l\), so \(\log_2(N+1)\le11l\); also \(2HN+1\le3HN\). Two of the binary subsets therefore have the same data. Cancel their common points to get \(2n\le N^2\). Since \(H=O(\sqrt m)\), this yields the stated bound. This argument constructs no matching quadratic family. [Alpers–Larman, Section 3](https://arxiv.org/html/1406.0781v3#S3) ∎

**Proposition 15 (conditional).** Suppose there exists a nonnegative function \(\epsilon(m)\to0\) such that for every \(m\le k\le13m/12\), every nonzero rational form \(P_mQ_{k-m}\) with \(m\) distinct rational linear factors has middle rank at least \((1/2-\epsilon(m))m\). Then \(\liminf\psi(m)/m^2\ge1/8\).

**Proof.** In the stated window, Lemmas 2 and 3 give \(2n\ge(1/4-o(1))m^2\), using \(k\ge m\) and monotonicity in the lower rank. For \(13m/12<k\le m^2\), (4) gives \(R\ge m/3-O(\log m)\). Evaluating the rectangle bound at the least allowed \(k\) gives leading constant \((1/3)(13/12-1/3)=1/4\) for \(2n\). For \(k>m^2\) use Lemma 1. The assumption is unproved. Lemma 12 allows a bounded rank deficit in this hypothesis. ∎

**Corollary 16 (rational directions and unrestricted site coordinates).** The binary lower bounds also hold for real sites when one real invertible linear change takes all the measured directions to rational directions. Under this direction hypothesis the support bounds in Theorem 8 hold for arbitrary nonzero real site weights with zero measured line sums. These give at least \( (u+1)(m+1-u) \) occupied sites for all \(m\ge2\), and at least \(r(m+2-r)\) for \(m\ge1024\) with \(r\) from (7).

**Proof.** Apply the change. In each direction choose a perfect matching between colours along the occupied lines. The conditions that each matched difference be parallel to that rational direction form a homogeneous rational linear system in the site coordinates. Its rational solution space is dense in its real solution space, by Gaussian elimination. Choose a rational solution sufficiently close to the original to preserve distinctness of the finitely many sites. All matchings persist, hence so do all the line counts. Clear denominators and apply the lattice bound.

For weighted sites, impose all the incidences within each occupied line by requiring differences to be parallel to the prescribed direction. Again this is a rational linear system after the change of coordinates. A nearby rational solution preserves site distinctness and the nonincidences among the original lines in each direction. The equations for the weights, one zero sum per occupied line, have integer coefficients. Choose a rational solution close enough to preserve every nonzero weight. Apply the support form of Theorem 8. Its refinement (7) uses only the support inequality (1) for \(k\le m^2\) and \(|S|\ge k+1\) thereafter, both valid in the weighted case. ∎


## 9. Equality and the endpoints at nine and ten directions

**Lemma 17 (equality forces a complete intersection and fixes the weights).** Suppose a nonzero functional on a finite set \(S\) of rational sites has nonzero weights \(\lambda_z\) at every site, its first nonzero moment has degree \(k\ge1\) and middle rank \(r\), and \(|S|=r(k+2-r)\). Write \(s=k+2-r\). The ideal of all polynomials vanishing on \(S\) is generated by two polynomials \(f,g\) of degrees \(r,s\) whose leading forms are relatively prime. At the sites their Jacobian determinants \(J(z)=f_x(z)g_y(z)-f_y(z)g_x(z)\) are nonzero and \(\lambda_z J(z)\) is independent of \(z\).

**Proof.** Use \(D=\mathbb Q[X,Y]\) for the homogeneous differential operators in Lemma 2. Let \(I\) be the homogeneous ideal annihilating \(A_k\), and \(B=D/I\). The rank in each degree is \(\dim B_d\). The homogeneous ideal of leading terms of the polynomials vanishing on \(S\) lies inside \(I\), by the kernel argument in Lemma 2 for \(d\le k\), and trivially for \(d>k\). Equality of the lengths forces equality of dimensions in every degree through \(k\), with \(E_k=\mathbb Q^S\). In higher degrees every leading form is attainable by subtracting a polynomial of degree at most \(k\) agreeing on \(S\). Thus the two homogeneous ideals coincide.

Here is an elementary argument that \(I\) has two generators. On the finite-dimensional spaces consider the complex
\[
 0\longrightarrow B\xrightarrow{c\mapsto(-Yc,Xc)}
 B^2\xrightarrow{(a,b)\mapsto Xa+Yb} B\longrightarrow0 .
\]
Its last quotient has dimension one. Its first kernel also has dimension one. Indeed \(B_k\) has dimension one and both variables kill it. A nonzero homogeneous class in degree \(d<k\) differentiates \(A_k\) to a nonzero positive-degree form, so some further first derivative is nonzero. The alternating dimension sum of the complex is zero, so its middle homology has dimension two. This homology identifies with \(I/(X,Y)I\) by lifting a middle cycle to \(\tilde a,\tilde b\in D\) and sending it to \(X\tilde a+Y\tilde b\). The map is onto since \(I\) has zero constant part. If the result belongs to \((X,Y)I\), subtract corresponding elements of \(I\) from the lifts to get an exact polynomial relation \(Xa+Yb=0\). All such relations are multiples of \((-Y,X)\), proving injectivity.

Lift a homogeneous basis of \(I/(X,Y)I\) to two generators of \(I\), by induction on degree. Their leading degrees are obtained as follows. The least degree of a nonzero element is \(r\) by Lemma 3. The two generators have no common factor since \(I\) contains \(X^{k+1},Y^{k+1}\). For relatively prime forms of degrees \(r,t\), their only polynomial relations are multiples of the relation given by the two forms themselves in reversed order and with opposite signs. Counting dimensions in each degree gives Hilbert series \((1-z^r)(1-z^t)/(1-z)^2\) for the quotient and hence length \(rt\). Lemma 3 now gives \(t=s\).

Lift the two homogeneous generators to \(f,g\) vanishing on \(S\). Their leading terms generate the leading ideal. Subtract multiples of \(f,g\) to cancel the leading term of any vanishing polynomial, then induct on degree. This proves that \(f,g\) generate the full vanishing ideal. For each site \(w=(u,v)\), choose a polynomial equal to one at \(w\) and zero at every other site, using a product of affine linear factors. Its products with \(x-u,y-v\) lie in the vanishing ideal and have independent gradients at \(w\). Therefore the gradients of \(f,g\) at \(w\) span both coordinates and \(J(w)\ne0\).

For any polynomial \(h\) put
\[
 D_xh=\frac{h(x,y)-h(u,y)}{x-u},\qquad
 D_yh=\frac{h(u,y)-h(u,v)}{y-v}.
\]
These are polynomials jointly in the two sites' coordinates, of total degree at most \(\deg h-1\). Form the determinant \(T(z,w)\) of the two rows \((D_xf,D_yf),(D_xg,D_yg)\). When \(z,w\) are distinct sites the matrix kills \(z-w\) and the determinant vanishes. On the diagonal \(T(w,w)=J(w)\). Its joint total degree is at most \(r+s-2=k\), so its part of degree \(k\) in \(z\) is independent of \(w\). Applying the signed functional in \(z\) therefore gives the same value for every \(w\). That value is precisely \(\lambda_w J(w)\). ∎

**Corollary 18 (necessary endpoint geometry, computer-assisted).** Any nine-direction lattice ghost with 15 points per colour has first moment in degree nine and is the complete intersection of a quintic and a sextic, with a common nonzero Jacobian value on one colour and its negative on the other. Any ten-direction ghost with 18 points per colour has first moment in degree ten. It either has the same Jacobian property for two sextics, or all its sites lie on a unique quintic up to scalar multiplication.

**Proof.** For \(m=9\), degree ten has \(R\ge4\) by Theorem 11's certificate. In degree eleven the extra certificate for nine specified factors and \(d=3\) gives \(R\ge4\). The rank rectangles then have at least 32 and 36 sites respectively. For \(k\ge12\), Lemma 9 gives at least 33. Thus \(k=9\), where \(R=5\) by Theorem 11 and \(2n=30=5\cdot6\). Apply Lemma 17.

For \(m=10\), degree eleven has eleven rational factors with at most one repeat. The dyadic certificate for \(k=11,d=4\) includes that case and gives \(R\ge5\). Degree twelve has \(R\ge4\) by Theorem 11, and the extra certificate for ten specified factors at \(k=13,d=3\) gives \(R\ge4\). Each length exceeds 36. Lemma 9 excludes every \(k\ge14\). In degree ten Theorem 11 gives \(5\le R\le6\). At \(R=6\) apply Lemma 17 to \(36=6^2\).

At \(R=5\), every evaluation in degrees through four has the full dimension, by Lemmas 2–3, giving \(\dim E_4=15\). If no quintic vanished, \(\dim E_5=21\). On the 36-dimensional evaluation space use the nondegenerate pairing \(\langle a,b\rangle=\sum_z\lambda_z a(z)b(z)\). The annihilation through degree nine gives \(E_5\subset E_4^\perp\), hence equality by the dimensions. The induced self-pairing of \(E_5/E_4\) is then nondegenerate. Degree-five monomials give a basis of this six-dimensional quotient and their pairing matrix is \(H_5(A_{10})\), of rank only five. This contradiction gives a quintic. The rank bound in degree five also gives \(\dim E_5\ge15+5=20\), so precisely one independent quintic vanishes. The certificates and tests of the signed Jacobian on the six-, seven- and eight-direction equality examples are included in the standalone verifier. ∎
