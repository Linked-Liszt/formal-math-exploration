# A product counterexample

Write $R(z)=\sum_i R_i z^i$ for a row polynomial. For $|z|=1$, the Fourier coefficients of $|R(z)|^2$ are its aperiodic autocorrelations. A length-$n$ binary pair with squared moduli summing identically to $2n$ is therefore aperiodic Golay. Periodization gives the required cyclic condition, since the cyclic correlation at $0<s<n$ is the sum of the aperiodic correlations at $s$ and $n-s$.

## Build the rows from ten signs

Use these rows in increasing index order.

```text
U = + + − − + + + − + −
V = + + + + + − + − − +
```

Their aperiodic autocorrelations at shifts 1 through 9 are
$(-1,-2,-3,2,1,0,1,0,-1)$ and its negative. Thus $|U|^2+|V|^2=20$ on the unit circle. Their endpoint vectors are $(U(1),V(1))=(2,4)$ and $(U(-1),V(-1))=(4,2)$.

Put $P=(U+V)/2, Q=(U-V)/2$. Exactly one of $P_i,Q_i$ is nonzero at each index and that entry is a sign. Let $C,D$ be the outer rows, also chosen as $U,V$. Write $R^*(w)=w^{m-1}R(w^{-1})$ for reversal of a row of length $m$. With $w=z^{10}$, form
\[
 E=P(z)C(w)+Q(z)D(w),\qquad
 F=P(z)D^*(w)-Q(z)C^*(w).
\]
These are binary rows of length 100, in ten blocks of ten. For $|z|=1$, both reversed polynomials carry the same phase times the complex conjugate. Expansion cancels the cross terms and gives
\[
 |E|^2+|F|^2=(|P|^2+|Q|^2)(|C|^2+|D|^2)=10\cdot20.
\]
This is the Turyn product identity. For an outer periodic Golay pair the same calculation at product-length roots of unity works because $w$ is an outer-length root. [Đoković and Kotsireas, periodic multiplication](https://arxiv.org/abs/1409.5969)

At both endpoints $w=1$. Thus $(P,Q)=(3,-1)$ at $+1$ and $(3,1)$ at $-1$. The endpoint calculation is
\[
 (E,F)(1)=(3\cdot2-4,\,3\cdot4+2)=(2,14),\qquad
 (E,F)(-1)=(3\cdot2+4,\,3\cdot4-2)=(10,10).
\]
The construction gives the two literal rows in the certificate.

## Exclude equivalence to both normal forms

For each two-entry row $(x,y)$, let $s=x+y$ and $t=x-y$. In the first normal form the two $t$ values are $-a,-b$. In the second they are $b,a$. In each case the multiset of absolute $t$ values equals the multiset of absolute $s$ values. A row swap permutes the entries of each multiset. Shifting or reversing one binary row exchanges its two parity classes or preserves them. A unit decimation has odd multiplier and preserves parity. Negating a row preserves its two absolute values. Simultaneously negating the odd-index entries exchanges the two multisets. Thus the truth of their equality is invariant even under the operation that can change both row sums. The displayed pair has unequal multisets, so its compression is equivalent to neither form. [Equivalence generators, §2.1 and normal forms, §7](https://cs.uwaterloo.ca/~cbright/reports/periodic-golay-pairs.pdf)

Conversely, if the multisets agree, use independent one-place shifts to choose signs of the $t$ values. A row-wise match can be put into the first form by choosing $t=(-a,-b)$. A crossed match can be put into the second by choosing $t=(b,a)$. Recovering each row as $((s+t)/2,(s-t)/2)$ gives exactly the stated forms.

## Further lengths

From the aperiodic pair $(E,F)$ of even length $n$, concatenate to obtain $(E\Vert F,E\Vert(-F))$. The squared-modulus sum doubles, since the two polynomials are $E(z)\pm z^n F(z)$. At both endpoints the map on values is $H(x,y)=(x+y,x-y)$. At length 200 the two vectors are $(16,-12)$ and $(20,0)$. Since $H^2=2I$, every length $100\cdot2^k$ for $k\ge0$ inherits one of these two failures up to scaling (from length 100 for even $k$, length 200 for odd $k$).

Length 260 also follows from the same product: take the same inner $U,V$ and any length-26 Golay pair for the outer rows. Its row sums can be normalized by signs and order to $(4,6)$, the unique representation of 52 up to these operations. Substituting gives $(6,22)$ and $(18,14)$. This last argument uses the published existence of the length-26 seed. Only the length-100 certificate is formalized here. [Length-26 Golay seeds](https://doi.org/10.1002/jcd.20222)
