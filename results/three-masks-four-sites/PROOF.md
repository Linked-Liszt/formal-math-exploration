# Three masks on four cyclic sites

Use indices modulo $N$. The following are **multiplicative** probes. At shift $s$ the mask is $d_s[n]=p[n-s]$. In the inner-product Gabor convention the generator is $g=\bar p$.

| $N$ | $p$ | shifts | frequencies per shift |
|---|---|---|---|
| 4 | $(1,1,i,1+i)$ | 0,1,2 | 0,1,2,3 |
| 5 | $(1,1+i,2-i,i,-1+2i)$ | 0,1,2,3 | 0 through 4 |
| 6 | $(1,1+i,2-i,i,-1+2i,1-2i)$ | 0,1,2,3 | 0 through 5 |

For each row the labelled intensities determine every complex object up to a single unimodular scalar.

## From Fourier intensities to independent lag equations

Put $\omega=\exp(2\pi i/N)$. The linear extension of a measurement to an arbitrary complex matrix $H$ is
$$
 A_{sk}(H)=\sum_{r,j}d_s[r]\overline{d_s[j]}\,H_{rj}\,\omega^{-k(r-j)}.
$$
At $H=xx^*$ this is exactly the measured squared modulus. Fourier inversion in $k$ makes vanishing of all $A_{sk}$ equivalent to
$$
  \sum_j p[j+l-s]\overline{p[j-s]}\,H_{j+l,j}=0
  \qquad (s\in S,\ l\in\mathbb Z/N).
$$
Each lag has its own $|S|\times N$ matrix over the Gaussian integers. The verifier selects a nonzero maximal column minor for each and uses Cramer's rule, scaling each free variable by the pivot determinant. This parametrizes the entire complex kernel with $N(N-|S|)$ independent coordinates. In particular, the four-site kernel has complex dimension four. Since the measurement equations respect conjugate transpose, its Hermitian part has real dimension four.

## Four-site certificate

Write $a=H_{33}, b=H_{03}/17, c=H_{13}, d=H_{23}/5$. The four lag vectors, each listed in order of the column index $j=0,1,2,3$, are
$$
\begin{aligned}
  &(1,1,-4,1)a,\\
  &(-26-19i,35+4i,6+7i,17)b,\\
  &(1+2i,-1,-1+2i,1)c,\\
  &(6+7i,-17-4i,14+13i,5)d.
\end{aligned}
$$
If $H$ has rank at most two, every $3\times3$ minor is zero. In Check.lean the equations M00 through M33 are the expanded minors, indexed by the four increasing triples of rows and columns in lexicographic order. Z0 through Z3 express each of $a^4,b^4,c^4,d^4$ as an explicit Gaussian-rational linear combination of products of one coordinate and one minor. These identities imply the sum of squares $|a^4|^2+|b^4|^2+|c^4|^2+|d^4|^2$ vanishes. Thus $H=0$. The proof applies to all complex matrices and in particular excludes every nonzero Hermitian matrix with at most one eigenvalue of either sign, counted with multiplicity.

## Independent determinant and sum-of-squares certificate for all three probes

Let $z$ be the vector of free coordinates from Cramer's rule. Write $M_D(z)$ for the column of *all* monomials of degree $D$ in these coordinates. Form the cubics given by all three-row, three-column determinants. Multiply each cubic by all monomials of degree $D-3$. The resulting coefficient rows form a matrix acting on $M_D(z)$. Assign each variable the weight of its lag modulo $N$. In any minor each determinant term has weight equal to the sum of its row indices minus the sum of its column indices. The matrix therefore splits into blocks by total weight, including after monomial multiplication.

For each block the verifier selects as many rows as columns and computes the square determinant by fraction-free elimination **in the Gaussian integers**. A reduction modulo 101 chooses candidate rows quickly. The final test requires every actual Gaussian determinant to be nonzero and checks every division for zero remainder.

| $N$ | number of variables | $D$ | orders of invertible blocks in weight order |
|---|---:|---:|---|
| 4 | 4 | 5 | 14, 14, 14, 14 |
| 5 | 5 | 3 | 7, 7, 7, 7, 7 |
| 6 | 12 | 3 | 62, 60, 60, 62, 60, 60 |

Here is the positivity argument that turns those determinants into an emptiness certificate. For a selected square block $B$, let $m$ be its monomial column and $f=Bm$ its selected products of minors. The adjugate identity gives the polynomial sum-of-squares identity
$$
  |\det B|^2\sum_j |m_j|^2=\sum_j |(\operatorname{adj}(B)f)_j|^2 .
$$
Each squared modulus is the sum of the squares of the real and imaginary parts. At rank at most two the right side is zero. Since $|\det B|^2>0$, every monomial in this block vanishes. Every pure power $z_i^D$ belongs to one block, forcing $z=0$. This covers the entire projective rank-two locus without choosing an affine chart or sampling real points.

If two objects give the same data, $xx^*-yy^*$ is in this kernel and has rank at most two. Hence $xx^*=yy^*$. If $y=0$, so is $x$. Otherwise choose $y_j\ne0$. The diagonal gives $|x_j|=|y_j|$, and comparison of column $j$ gives $x=(\overline{y_j}/\overline{x_j})y$. This also proves uniformity for objects with zeros.

## Counting complete exposures

Two exposures on four sites yield eight scalar rank-one measurements, below eleven. Thus **three is the minimum both for arbitrary masks and for positions of one translated probe**. Three exposures on five sites yield fifteen, below sixteen, so the corresponding two minima there are four. On six sites the witness gives four exposures. Three would give eighteen. The step excluding eighteen uses the spinor obstruction in Minwook Kim's classification manuscript. With only the earlier Wang–Xu bound, the six-site minimum is bounded between three and four. The source statements and publication distinctions are in NOTES.md.

## FPR-04 partial result — a family of ten hyperplanes that always fails

Consider the six-dimensional real space $V$ of homogeneous binary quintics. Give it any inner product of the form $\langle f,g\rangle=L(fg)$, where $L$ is linear on binary decics and $L(f^2)>0$ for every nonzero quintic. This includes polynomial least squares with positive weights at six or more distinct real projective nodes. The product assumption restricts the metric. Choose any ten distinct real projective nodes and take the ten hyperplanes of quintics vanishing at the respective nodes. **These hyperplanes never retrieve phase.** This rules out this continuous family, leaving general ten-hyperplane configurations undecided.

To see this, fix nonzero representatives $t_j\in\mathbb R^2$ of the nodes. Let $e_1,\dots,e_6$ be an orthonormal basis, $q(t)=\sum_i e_i(t)^2>0$ for $t\ne0$, and $K_t=\sum_i e_i(t)e_i$ the evaluation representer. Then $L(q)=6$ and $\|K_t\|^2=q(t)$. For the orthogonal projection $P_j$ onto the $j$-th hyperplane,
$$
  \langle P_j f,g\rangle=L(fg)- f(t_j)g(t_j)/q(t_j).
$$
It suffices to produce nonzero $f,g$ annihilating all these bilinear forms, since $f+g$ and $f-g$ then have equal projected norms and are distinct up to sign.

Let $T$ be a product of ten real linear forms, one vanishing at each node. If $L(T)=0$, group five factors into $f$ and the rest into $g$. Otherwise put $R=q-5T/L(T)$. Then $L(R)=1$ and $R(t_j)=q(t_j)>0$. Suppose $R$ were everywhere nonnegative. Every nonnegative real binary decic is a sum of two squares of real quintics. Its real linear factors have even multiplicity, and selecting one factor from each pair of nonreal conjugates writes it as a positive constant times $h\bar h$. Hence $R=f_1^2+f_2^2$, with $\sum_i\|f_i\|^2=1$. Cauchy–Schwarz gives $R(t)\le q(t)$. Equality at each node forces each nonzero $f_i$ to be proportional to every $K_{t_j}$, which is impossible. Two distinct evaluation functionals are linearly independent because a quintic can vanish at one node and be nonzero at the other.

Consequently $R$ changes sign, so it has at least two real linear factors counted with multiplicity because there is a sign-changing root and the number of real factors is even. Factor $R$ into two real quintics $f,g$. Give one real factor to each, pair the remaining real linear factors, and distribute two quadratic factors to each side. Absorb the scalar into one factor. Now $L(fg)=1$ and $f(t_j)g(t_j)=q(t_j)$. All ten bilinear forms vanish as claimed. This argument is a paper proof.
