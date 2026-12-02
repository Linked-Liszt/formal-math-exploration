# Planar two-site crystals from their per-site radial counts

**Scope.** Section II.A places the motif “within one fundamental cell” of the chosen lattice and defines the minimum by “the minimum value of $n$ for inequivalent isospectral crystals”. Section III searches over two presentations with a common basis size. The paper describes the usual one-site presentation of a Bravais lattice and refers to non-Bravais examples with larger bases. Its definition also permits a Bravais lattice to use any index-two sublattice and two coset representatives. Thus the literal definition calls for the mixed comparison as well. The identical basis vectors imposed in the numerical search are a separate restriction. [Wang and Torquato, §§II.A, III, checked 2026-11-26](https://arxiv.org/html/2502.02819v1).

**Theorem.** For a planar lattice $L$ and $v$ with $2v\notin L$, the set $L\cup(v+L)$ is determined up to Euclidean isometry among all two-site presentations by its squared-distance counts from zero. Inversion about $v/2$ exchanges its sites, so these are per-site counts. A Bravais lattice cannot have these same counts. Explicitly, the data at every real $t\ge0$ are
$$N(t)=\#\{x\in L:|x|^2=t\}+\#\{x\in L:|x+v|^2=t\}.$$
Including the center adds the same value at zero for each presentation.

Here a two-site presentation has two distinct cosets. If a translation outside $L$ preserves their union, it must swap them. Its class is then both $v$ and $-v$ modulo $L$, forcing $2v\in L$. Conversely, if $2v\in L$ the union is the lattice $L+\mathbb Z v$. These alternatives exhaust the possible presentations. In particular a Bravais competitor in the mixed comparison has the density of the entire pattern, twice the density of its constituent $L$.

**Changes from NOTES.** Lemmas 1–2 give the convergence and minimum arguments. Lemmas 3–7 supply the primitive multiple argument, strict bounds, endpoint shell bookkeeping and reciprocal-only interpretation of the exceptional comparison. Lemma 8 uses fresh symbols and fixes a real phase representative. Lemmas 9–10 supply the mixed comparison, including the unit-shell tie omitted by a literal “second shell” argument. All shell indices below are **squared** Euclidean lengths.

### Lemma 1. Shifted Gaussian inversion and density

Write $L=B\mathbb Z^2$, $D=|\det B|$, $\Lambda=B^{-T}\mathbb Z^2$, and $\phi(q)=2\pi q\cdot v$ modulo $2\pi$. For $u>0$, periodize $e^{-\pi u|x|^2}$ over $L$. Integrating over a basis parallelogram and unfolding gives its Fourier coefficient at $q\in\Lambda$ as $e^{-\pi |q|^2/u}/(uD)$ by the product of two one-dimensional Gaussian transforms. Both periodization and Fourier expansion converge absolutely and uniformly on the parallelogram: an invertible matrix bounds the norm of its image below by a positive multiple of the input norm, and bounded shifts preserve this estimate outside a finite ball with a smaller multiple. Fourier uniqueness gives equality everywhere by continuity. Evaluate at zero and at $v$, and pair $q,-q$. Thus the transform of $N(t)$ with kernel $e^{-\pi u t}$ is $(uD)^{-1}\sum_t W(t)e^{-\pi t/u}$, where
$$W(t)=\sum_{q\in\Lambda,\ |q|^2=t}(1+\cos\phi(q)).$$
For a Bravais presentation with one site use just the zero evaluation. Multiplying by $u$ and taking $u\downarrow0$ leaves the zero coefficient by dominated convergence. This gives density $2/D$ for two sites and $1/D$ for one. Equal counts imply equal densities. In particular the mixed comparison has $D_M=D/2$ and uses $W_M(t)=2\#\{q\in M^*:|q|^2=t\}$ with the common prefactor $1/(uD)$.

### Lemma 2. Coefficient uniqueness

Suppose two exponential series on nonnegative real exponents agree for every positive parameter and converge absolutely there. Suppose their joint support is finite in every bounded interval. If any coefficient differs, the disagreements up to any one disagreement form a nonempty finite set with least member $r$, also the global least. Subtract, multiply by $e^{sr}$ and let $s\to\infty$. The terms above $r$ tend to zero, dominated for $s\ge1$ by $e^r$ times the absolute series at 1. The difference at $r$ must vanish. Lattice shell supports satisfy the finiteness condition by the norm bound in Lemma 1. Hence the two reciprocal weight functions agree.

### Lemma 3. Normal forms at the first visible shell

An antipodal pair at phase $X$ weighs $2(1+\cos X)$ and vanishes exactly at $X=\pi$. The phases on a basis cannot both be multiples of $\pi$, since pairing with a dual basis tests membership of $2v$ in $L$. Rescale both reciprocal planes by the same length factor to put their first positive visible shell at 1. It exists since a vector and its double cannot both be extinct. Write $k>0$ for the rescaled two-site reciprocal covolume, common in a genuine comparison by Lemma 1.

If any primitive unit vector is visible, choose one horizontally (P). Otherwise write a visible unit vector as $mp$ with $p$ primitive and $m\ge2$. Then $p$ is shorter and extinct, so $2p$ is visible and $4/m^2\ge1$, forcing $m=2$ (D). A primitive vector extends to a basis by Bézout on its integer coordinates. Change the second vector by a horizontal multiple and reflect axes to obtain the following bases, with row number $j$ and horizontal coefficient $i$.

| Case | First vector | Second vector | Shear |
|---|---|---|---|
| P | $(1,0)$ | $(s,k)$ | $0\le s\le1/2$ |
| D | $(1/2,0)$ | $(z,2k)$ | $0\le z\le1/4$ |

In D the phases are $\pi,Y$ with $Y\notin\{0,\pi\}$. Every row-one vector is visible. Its minimum $h=4k^2+z^2$ exceeds 1 since these vectors are primitive. Thus $k^2>15/64$ strictly, and $16k^2>h$ excludes higher rows from this minimum. The horizontal weights are 4 precisely at positive integer squares. After their subtraction the first positive index gives $h$, hence $z$. This proves D–D rigidity of the lattice.

### Lemma 4. P–P rigidity of the lattice

For $k^2>1/3$ all off-axis pairs in $[k^2,k^2+1]$ have $|j|=1$. The vectors $(0,1),(-1,1)$ lie there, and simultaneous extinction would force phases $0,\pi$ on the basis. Any observed non-square there is therefore off-axis and gives $s$ as the distance of $\sqrt{t-k^2}$ from the nearest integer. If only squares occur there, the visible row-one vector must occur at the unique positive square in the interval. It gives the same rule.

For $k^2\le1/3$ the second basis vector has squared norm $k^2+s^2<1$ and phase $\pi$. The horizontal phase $X$ is neither 0 nor $\pi$. Pairs $(-1,1)$ and $(0,2)$ have respective indices and weights
$$E=k^2+(1-s)^2,\quad 2(1-\cos X),\qquad F=4(k^2+s^2),\quad 4.$$
Both indices are at least 1. Thus $s\le1-\sqrt{2/3}<1/5$, $k^2\ge2s-s^2$, $k^2\ge1/4-s^2>1/8$. Through $k^2+1$, rows $|j|\ge3$ are excluded by $9k^2>k^2+1$. On $|j|=2$ all but the stated pair have squared norm at least $4k^2+(1-2s)^2>k^2+1$ by $k^2\ge2s-s^2$ (use $k>0$ at $s=0$). On row one the next index beyond the two nearest vectors is $k^2+(1+s)^2$, equal to the upper endpoint only for $s=0$, when it ties $E$.

If $s_1<s_2$, then $E_2<E_1$ and $F_1<F_2$. If $E_2>1$, there is no integer square in $(1,4/3]$. Lattice 1 must supply $F_1=E_2$, weight 4, and lattice 2 has only its $E_2$ pair there, of weight less than 4. If $E_2=1$, then $F_2>F_1\ge1$, and lattice 2 weighs exactly 4 there. Lattice 1 weighs a number strictly between 0 and 4 plus either 0 or 4. Both comparisons contradict equality.

### Lemma 5. A partially occupied unit shell

In P suppose $k^2>15/64$, $W(1)=4$, and $X\ne0$ on the horizontal unit $p$. Visibility excludes $X=\pi$, so other pairs must contribute. Rows $|j|\ge3$ overshoot. On row 2 an even $i$ gives a double of a shorter extinct vector and adds 4, too much. An odd $i$ requires $|i+2s|<1/4$ and $k^2\le1/4$, hence $s>3/8$. Both nearest row-one vectors are then shorter than one, so their phases both equal $\pi$, forcing $X=0$. The extra pairs therefore have row one. Only $b,b-p$ can be units (the next horizontal displacement is at least 1). If both are units, the three unit-pair weights sum to 4, giving
$$0=1+\cos X+\cos Y+\cos(Y-X)=4\cos(X/2)\cos(Y/2)\cos((Y-X)/2).$$
One pair is extinct. In all cases there is precisely one other visible pair; choose its sign $q$ so $\phi(p+q)=\pi$, possible since $\cos\phi(q)=-\cos X$. The vectors $p,q$ form a basis. Put $r=p+q$, $C=|r|^2$. In the basis $p,r$, since $p\cdot r=C/2$, the form and character are
$$Q(i,j)=(1-C/4)i^2+C(j+i/2)^2,\qquad iX+j\pi,\qquad k^2=C-C^2/4.$$
The pairs $(0,2),(2,-1)$ have respective indices $4C,4-C$ and positive weights $4,2(1-\cos2X)$. Both are distinct from the two visible unit pairs and must exceed 1, so $1/4<C<3$.

### Lemma 6. Low shells in the new basis

For $1/4\le C<1$, after subtracting weight 4 at 1 from the two pairs $(1,0),(1,-1)$, the first remaining positive shell is $d=\min(4C,1+2C)$. Indeed $|i|\ge2$ gives at least $4-C>1+2C$, $i=0$ first contributes at $4C$, and for $i=1$ the next pairs $(1,1),(1,-2)$ at $1+2C$ have opposite cosines and total weight 4. Both are visible since $X\notin\{0,\pi\}$. At a tie both contributions count. At $C=1$, those last two pairs and $(2,-1)$ give weight strictly greater than 4 at 3.

### Lemma 7. P and D cannot agree

D has $W(1)=4$. In P if $X=0$, every row-one vector is visible, so $k^2+s^2\ge1$ and $k^2\ge3/4$. The horizontal rows have identical weights, yet P contributes off-axis at $k^2+s^2<4k^2\le h$. Otherwise use Lemma 5. In D below $h=4C-C^2+z^2$ only integer squares are visible, and $(1,4)$ contains none.

For $1<C<3$, the visible index $4-C\in(1,3)$ is below $h$ because $h-(4-C)=(C-1)(4-C)+z^2>0$. For $C=1$, D contributes nothing at 3 unless $z=0$, when a single pair weighs less than 4. Apply Lemma 6. For $1/4<C<1$, $1<h<4C<4$ since $z^2\le1/16<C^2$. The first positive shell after 1 forces $h=1+2C$ by Lemma 6. Its P weight is 4. If $z<1/4$ the D minimum is a single pair of weight less than 4. If $z=1/4$, the equation has only $C=3/4$ in this interval. P then contributes at $4-C=13/4$. D has horizontal integer squares, row-one indices $5/2+i(i+1)/4$ (the product is even), and other rows at least $39/4$. It misses $13/4$. These shell comparisons concern reciprocal space only.

### Lemma 8. Fixed-lattice recovery of the offset, including half-lattice offsets

Undo the common length rescaling used in the shape comparison, transporting the characters with their vectors. After aligning the lattices subtract one per reciprocal vector to obtain each shell's cosine sum. Choose a shortest primitive $a$, extend to a basis and reduce $b$ horizontally as in Lemma 3. Thus $A=|a|^2$, $B=2a\cdot b$, $H=|b|^2$ satisfy $0\le B\le A\le H$. Write $U,V$ for the phases. The form is $A(i+Bj/(2A))^2+(H-B^2/(4A))j^2$.

* If $A<H,B<A$, the first shell gives $\cos U$. At $H$ subtract all horizontal terms, known from $\cos U$ by the multiple-angle recurrence. Only $\pm b$ remain. For $B=0$ independent sign changes are lattice symmetries. For $0<B<A$, use $H+A-B$ to isolate $\pm(b-a)$ after horizontal subtraction. Indeed rows $|j|\ge2$ give $4H-B^2/A>H+A-B$, and the three nearest displacements in row one give $H,H+A-B,H+A+B$ in order. The three cosines determine the sine product by the difference formula, hence both angles up to simultaneous inversion, including a vanishing sine.
* If $A<H,B=A$, fix an actual real $U\in[0,\pi]$ by inversion from its first-shell cosine. At $H$ horizontal subtraction leaves $2[\cos V+\cos(V-U)]=4\cos(U/2)\cos(V-U/2)$. For $U<\pi$ the ambiguity $V\mapsto U-V$ comes from $b\mapsto a-b$ fixing $a$. For $U=\pi$, parity makes all odd rows cancel under $i\mapsto-i-j$. The least $|j|=2$ index $4H-A$ has only $\pm(-1,2)$ there after horizontal subtraction and odd-row cancellation, by the completed square. Higher even rows exceed it. This recovers $\cos(2V-U)$. Inversion and the preceding reflection realize $V\mapsto -V$ and $V\mapsto\pi-V$, generating all solutions.
* If $A=H,0<B<A$, at $A$ recover the sum of the cosines and at $2A\pm B$ recover $\cos(U\pm V)$. A coordinate of magnitude at least 2 forces index at least $4A-B^2/A>3A$ by completing either square. The addition formulas give the cosine product and the sine product. Thus the unordered cosines and relative signs are fixed. Swap and inversion preserve the form.
* If $A=H,B=0$, the first and diagonal shells give the sum and product of the cosines. Swap and either sign change preserve the square.
* If $A=H=B$, the unit directions up to sign are $a,b-a,-b$, an equilateral triple with sum zero. At $3A$ the vectors are its six ordered differences: solving $(2i+j)^2+3j^2=12$ gives $(1,1),(-2,1),(-1,2)$ and their negatives. At $A$ the same equation with right side 4 gives the stated triple up to sign. Let $Z$ sum the three unit complex phase factors. These two shells give $2\Re Z$ and $|Z|^2-3$. They fix $Z$ up to conjugation. The factors have product one, hence are exactly the roots with multiplicity of $T^3-ZT^2+\bar ZT-1$. Every permutation preserves the equal-length, equal-angle triple and acts by a lattice symmetry since any two generate. Conjugation is inversion.

Thus after an orthogonal change the two characters agree on a reciprocal basis, which says the offsets differ by a direct lattice vector. Orthogonal maps commute with taking dual lattices. This proves the genuine–genuine conclusion by Lemmas 3–7.

### Lemma 9. A Bravais comparison forces an index-two reciprocal sublattice

By Lemma 1 the normalized Bravais dual has area $2k$ and shortest vector $e=(1,0)$. Extend and reduce as before to $f=(\sigma,2k)$, $0\le\sigma\le1/2$. Since $|f|^2\ge1$, $4k^2\ge3/4$. Its first off-axis index is $m=4k^2+\sigma^2$ (higher rows have squared height at least $16k^2>m$). Its positive horizontal weights are 4 at integer squares. Subtract that entire row on both sides of an alleged equality.

In D the residual minimum is $h$, so $m=h$ and $\sigma=z$. For $z<1/4$ the D residual pair has weight strictly between 0 and 4, impossible for the Bravais residual. At $z=1/4$ the two D pairs sum to 4, and the Bravais dual is generated by twice the D primitive horizontal and its second basis vector. It is therefore an index-two sublattice.

In P with $k^2>1/4$, $m>1$ and $W(1)=4$. If $X=0$, the horizontal rows coincide and $k^2+s^2<4k^2$ supplies a visible residual too early. Otherwise Lemma 5 applies. For $1<C<3$ the non-square $4-C$ lies below $4k^2$; for $C=1$ the Bravais weight at 3 is zero or 4 according as $\sigma>0$ or $\sigma=0$. Both cases are impossible as in Lemma 7.

In P with $k^2\le1/4$, use the small-area estimates of Lemma 4. At 1 the horizontal pair alone has weight strictly between 0 and 4. The $(0,2)$ pair, if present, adds 4. Divisibility by 4 therefore requires $E=1$. Here $s>0$ since $s=0$ would force $k=0$. Set $p=(1,0)$ in physical coordinates and $r=b$, so $q=b-p$ is unit, $r$ has phase $\pi$, and $C=|r|^2=2s$ since $E=1$. This gives exactly the form of Lemma 5, now with $1/4\le C<1$ because $4C=F\ge1$ and $s<1/5$.

In either remaining P branch $1/4\le C<1$. Align $p=e$ and orient $r=(C/2,k)$. Lemma 6 computes the residual minimum $d$ after removing weight 4 at 1. Removing the entire positive horizontal Bravais row gives the same first index because $d<4$, the next integer square. This also works when $d=1$, where subtraction leaves positive mass at 1 itself. Consequently
$$4k^2+\sigma^2=d=\min(4C,1+2C)=4k^2+\min(C^2,(1-C)^2).$$
Hence $\sigma$ is the distance of $C$ to the nearest integer. Reducing $2r=(C,2k)$ by multiples of $p$ and reflecting horizontally if needed proves that the Bravais dual is isometric to $\langle p,2r\rangle$, of index two. This calculation includes the tie at $C=1/2$ without a uniqueness assumption on the minimizing pair.

### Lemma 10. Completion and the planar lower bound

Undo the common rescaling and align the index-two sublattice from Lemma 9. Dualizing yields $L\subset M$ with index two (basis inclusion transposes on dualizing and preserves the absolute determinant). Thus $M=L\cup(w+L)$ with $w\notin L$ and $2w\in L$. On this common $L$ its character gives precisely the weights of Lemma 1: it is $+1$ on $M^*$ and $-1$ elsewhere in $L^*$ as a complex phase factor. Lemma 8 forces $v$ to be a lattice symmetry of $w$ modulo $L$, contradicting $2v\notin L$.

Finally two Bravais lattices with the same direct counts have equal area by Lemma 1. Align a shortest vector of common length $a$, subtract its horizontal row and read the first remaining squared norm. In a reduced basis $(a,0),(s,h)$, $0\le s\le a/2$, the height $h$ is area divided by $a$ and $h^2\ge3a^2/4$ by shortestness. Thus $4h^2>h^2+s^2$, and the first remaining squared norm fixes $s$. This disposes of the one-site case as well as two Bravais presentations. Together these conclusions give the planar lower bound $n_{\min}(2)\ge3$ on paper.
