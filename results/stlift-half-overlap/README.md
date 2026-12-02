# Half-overlap STliFT, CNJ-02

## Statement checked at the source

Fix positive integers \(N,L,W,M\) with \(2L\le W\le N/2\) and \(4L\le M\le N\), and a known window \(w\) supported on \(0,\ldots,W-1\) with every entry there nonzero. The window may be complex. For \(r=0,\ldots,\lceil(N+W-1)/L\rceil-1\), let \(b_{mr}[j]=w[rL-j]\exp(-2\pi i m j/N)\) for \(0\le j<N\). The truncated windows at both boundaries use zero extension. Equation (1) defines the full transform on bins \(0,\ldots,N-1\). Program (4) uses consecutive bins \(m=1,\ldots,M\), with bin \(N\) equivalent to DC. For each such measurement the datum is \(|b_{mr}^{T}x|^2\), and the PSD variable satisfies \(b_{mr}^{T}X\overline{b_{mr}}=|b_{mr}^{T}x|^2\).

Conjecture IV.1 asserts that minimizing the trace with these constraints has unique minimizer \(xx^*\) for “most” complex signals with all coordinates nonzero. We use the almost-everywhere reading in real and imaginary coordinates. The conjecture prints “most” without specifying a distribution or success fraction. The authors describe their almost-all results in terms of exceptional sets of measure zero. [Jaganathan, Eldar and Hassibi, arXiv v3, §§II, IV-A and X](https://arxiv.org/html/1508.02820)

Theorem IV.1 gives a unique feasible matrix for almost every such signal when samples indexed from 0 through \(\lfloor L/2\rfloor\) inclusive are supplied (the known principal block is imposed). Theorem IV.2 obtains feasible uniqueness for almost every signal without side information when \(L=1\), since the first frame determines the magnitude of the first sample and its phase can be fixed globally. The lead accurately transcribes the program, the parameters, both theorems and the generic interpretation. Two textual nuances matter. “Almost every” is an interpretation of the conjecture, and the source's prose after Theorem IV.1 counts the seed as \(\lceil L/2\rceil\) samples, one fewer for even \(L\) than the displayed theorem and its proof. [Source, §IV-A](https://arxiv.org/html/1508.02820)

## Outcome

**witness found (unverified)**. Two rational examples give open balls of failure for the almost-everywhere reading. The second attains both equalities \(2L=W=N/2\). Coordinator re-check pending.

| \((N,L,W)\) | Bins \(M\) | Window | Competitor trace minus signal trace |
|---|---|---|---:|
| (9,2,4) | 8 or 9 | (1,1,1,1) | 0 |
| (9,2,4) | 8 or 9 | (2,1,2,1) | −10 |
| (12,3,6) | 12 | (1,1,1,1,1,1) | 0 |
| (12,3,6) | 12 | (2,1,1,2,1,1) | −3/2 |

## Objects and exact check

The flat-window signals are \(u=(-1,1,1,4,-1,-4,-1,4,3)\) and \(u=(-3,1,2,2,3,-3,2,2,-3,-4,6,-3)\). The two integer matrices \(B\) in [verify.py](verify.py) specify the competitors \(B/3\) in the same order. For a weighted window let \(D_{jj}=2\) for \(j\equiv 0\pmod L\), and 1 otherwise, with all off-diagonal entries zero. Use \(x=D^{-1}u,\ X=D^{-1}(B/3)D^{-1}\). Within each frame the window multiplier at index \(j\) equals \(D_{jj}\), so the rescaling preserves the flat-window data. For the flat case take \(D=I\).

Run from the repository root:

```sh
python3 results/stlift-half-overlap/verify.py
```

The checker uses Python fractions throughout. For \(H=X-xx^*\), it sums \(w[rL-i]\overline{w[rL-j]}H_{ij}\) over each signed lag \(i-j\) of each frame. Every sum is zero. Multiplying each sum by its Fourier phase and adding gives zero measurement difference at every frequency. The flat examples even have constant trace over the entire feasible set: each coordinate is covered twice, and the zero-lag data give twice the trace on summing over frames. For \(M=8,N=9\) the seven lags from −3 to 3 are uniquely determined by eight consecutive samples (polynomial interpolation). Thus the flat examples have distinct optima.

For each row the exact Schur pivots give \(X\succ I/256\). For every complex \(y=x+e\) with \(\|e\|_2<10^{-4}\), use \(X_y=yy^*+H\). Its difference from \(yy^*\) is the same nonzero measurement-kernel matrix, with the same trace gap. Also
\[
\|X_y-X\|_{\rm op}\le 2\|x\|_2\|e\|_2+\|e\|_2^2 < 24\cdot 10^{-4}+10^{-8}<1/256.
\]
Every \(X_y\) is positive definite and every \(y\) is non-vanishing, since the smallest coordinate magnitude at each center is at least \(1/2\). The balls have positive Lebesgue measure in \(\mathbb C^N\).

The certificates concern exact recovery by the specified convex relaxation. They give no pair of indistinguishable rank-one signals and no estimate of failure probability in the authors' simulations. Priority and independent coordinator verification remain outstanding.

## Coordinator verification (claude-fable-5-2)

**Outcome after review: the objects are correct, but they do not refute the conjecture as the paper words it.**

- Statement re-read at the source through a fetch agent (arXiv 1508.02820 v3 HTML, quoted verbatim): Conjecture IV.1
  says the program "has a unique solution ... for most non-vanishing signals", under (i) non-vanishing window,
  (ii) 2L <= W <= N/2, (iii) 4L <= M <= N. The paper's theorems use "almost all"; the conjecture alone uses "most",
  and it is introduced as "based on extensive numerical simulations". The measurement model and index ranges match
  this README.
- Objects re-checked with my own implementation of the paper's Eq. (1) and program (4) (not this folder's verifier):
  for (N, L, W) = (9, 2, 4), M = 8 and 9, both the flat window and the window (2,1,2,1), the competitor matrix
  matches every measurement of x x^* to 5e-14, is positive definite (minimum eigenvalue 0.023 and 0.0064), and has
  trace difference 0 and -10 respectively. `verify.py` (exact rational arithmetic) also passes when I run it. The
  (12, 3, 6) examples were checked only by `verify.py`.
- How often it happens (`checks/CNJ_stlift_prevalence.py`, i.i.d. complex normal signals as in the paper's
  simulations, solver tolerance, 200 trials unless noted): not recovered in 0% at (8,2,4) flat; 0.5% at (9,2,4) flat;
  1.0% at (9,2,4) with window (2,1,2,1); 0% with windows (10,1,10,1) and (1,10,1,10); 1.5% at (12,3,6) flat; 0.5% at
  (12,3,6) with window (2,1,1,2,1,1); 0% at (12,2,6) flat (100 trials); 4% at (16,4,8) flat (50 trials); 0% at the
  paper's own corner (32,8,16) flat (20 trials).
- Reading: the recovery succeeds for the great majority of random signals in every configuration tried, which is what
  "most" says. What the certificates establish is that the set of failures has positive measure (it contains explicit
  open balls), so the conjecture cannot be strengthened to "almost all", the quantifier the paper's theorems use.
  Whether some allowed window makes failure the typical case was not found in this short search; the largest rate seen
  is 4%, with small samples.
- Not checked: priority (whether positive-measure failure sets for this program are already noted somewhere), larger
  N, the dependence on M, and the delegate's open-ball radius argument line by line.

Label: `witness verified by coordinator` for the statement "STliFT fails on an open set of signals at half overlap";
`conjecture not refuted as worded`.
