> Lean proves four-site injectivity. Optimality uses a separate measurement lower bound, and excluding three exposures on six sites remains manuscript-dependent. [Independent cross-check](CROSSCHECK.md)

proved in Lean

# Three masks and three probe positions are optimal on four cyclic sites

The single multiplicative probe **(1, 1, i, 1+i)** determines every complex four-site object up to global phase at cyclic shifts 0, 1, 2. In the measurement order `s=0,1,2` the three masks are

```text
(1,   1,   i,   1+i)
(1+i, 1,   1,   i  )
(i,   1+i, 1,   1  )
```

At each shift record the squared modulus of the ordinary four-point Fourier transform at all four frequencies. Two shifts or two freely chosen masks yield only eight scalar intensities, below the unrestricted minimum of eleven. The new result is the sharp **structured** count and the explicit scan attaining it. Bartusel lists dimension four as undecided immediately after Examples 4.2.8. Bojarovska–Flinth's Theorem 2.2 gives a sufficient condition with every shift present. Huang–Kim's Theorem 1.2 and Corollary 1.3 settle the unrestricted scalar count. Sources checked 2026-11-29. [Bartusel, §4.2](https://publications.rwth-aachen.de/record/983400/files/983400.pdf) · [Bojarovska–Flinth](https://arxiv.org/html/1503.05800) · [Huang–Kim v3](https://arxiv.org/html/2607.27719v3)

| Cyclic sites | Multiplicative probe | Positions | Minimum for masks and positions |
|---|---|---|---|
| 4 | (1, 1, i, 1+i) | 0–2 | 3 |
| 5 | (1, 1+i, 2−i, i, −1+2i) | 0–3 | 4 |
| 6 | (1, 1+i, 2−i, i, −1+2i, 1−2i) | 0–3 | 4 using Kim's manuscript lower bound |

The five-site minimum also follows from the witness and Bartusel's Theorem 4.2.7. The six-site construction stands independently of the lower bound. Wang–Xu give a scalar lower bound of 18, which leaves three shifts possible. The additional exclusion of 18 rank-one measurements appears in §7 of Kim's classification manuscript. We checked the statement and its specialization, with no independent verification of its topology. [Wang–Xu, Theorem 5.2](https://arxiv.org/pdf/1605.08034) · [Kim, spinor obstruction](https://github.com/rkka02/phase-retrieval-4d-5/blob/main/paper/main.tex)

## Replay

Run from the repository root. The Python check takes about two seconds, uses the standard library, and evaluates determinants over the Gaussian integers. It excludes every nonzero complex matrix of rank at most two in all three lifted kernels.

```sh
lean/capped.sh -m 6G python3 results/three-masks-four-sites/verify.py
cd lean
./capped.sh -m 12G lake env lean ../results/three-masks-four-sites/Check.lean
```

The standalone Lean file checks the four-site kernel theorem and uniform recovery from squared Fourier magnitudes. Both `FourSite.lag_kernel` and `FourSite.phase_retrieval` print only `propext`, `Classical.choice`, and `Quot.sound`. The external measurement lower bounds enter on paper. The five- and six-site upper bounds have exact Python certificates. Coordinator review is pending.

For a calibrated periodic four-site experiment, the same probe can be moved by one site twice to obtain the three exposures. Objects may contain zeros. The result concerns noiseless identifiability and supplies no reconstruction algorithm or noise constant.

The ten-hyperplane problem in real dimension six remains unresolved here. The final section of PROOF.md excludes a continuous family of designs using evaluations of real quintics with a positive moment inner product.

## Independent cross-check checks

1. Match the multiplicative mask and Gabor conjugation conventions, the cyclic shift direction, and all four labelled detector bins to the Lean definitions.
2. Rebuild the lag matrices, their kernel parametrizations, and the square determinants. Inspect the sum-of-squares argument that covers every nonzero kernel coordinate vector.
3. Check the source and scope of each scalar lower bound, especially the six-site use of Kim's later spinor obstruction.
