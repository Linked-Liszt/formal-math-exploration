> The original periodic sampling theorem retains its spacing and count qualification. The stronger thesis restatement fails. Four-readout sufficiency in blind deconvolution was known, and the two disputed completion numbers were later checked in the journal. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# Signal recovery first tests

## 1. Critical uniform sinc sampling

Two different positive K-spike trains give exactly the same 2K readings **for every K≥1**. In units of one period, put unit weights at j/K+1/(4K) or at j/K−1/(4K), j=0,…,K−1. With the 2008 normalization all readings are K/(2K+1). With one extra tick the two trains separate, and every signal in the model is uniquely determined. Thus 2K+1 is the sharp uniform minimum for this fixed passband and full-period clock.

Vetterli–Marziliano–Blu (2002), §III-A, Theorem 1, assumes a periodic stream with distinct nodes, bandwidth B≥2K/τ, and N≥2M+1 for M=⌊Bτ/2⌋. Blu et al. (2008), (2)–(10), assume Bτ odd and T=τ/N; the boundary test fixes Bτ=2K+1. Both guarantees survive. Kusuma's 2006 thesis, Theorem 2.1, gives the stronger N≥2K restatement; its DFT step fails on the full-period clock because +K and −K alias. For this instrument model, budget an extra readout beyond the innovation count. [Original theorem](https://bigwww.epfl.ch/publications/vetterli0201.pdf) · [Tutorial](https://bigwww.epfl.ch/publications/blu0801.pdf) · [Thesis restatement](https://www.vivekgoyal.org/documents/Kusuma_PhDThesis2006.pdf)

## 2. Eight phase readings in complex dimension three

The exact minimum is **eight** for uniform recovery up to positive real scale, including zeros. Chen–Ng v3, (3.1), Proposition 1 and Theorems 3–4, give 6≤m_all(3)≤9 and ask for tighter bounds in §8. Every finite frame has the same uniform injectivity verdict in the oriented-phase and intensity experiments, with their respective scale ambiguities. The eight-row integer certificate has a one-dimensional Hermitian kernel with generator of determinant 12. Every frame with at most seven rows fails. The older unoriented phase characterization and the intensity minimum at three are due to Bandeira et al.; the transfer handles orientation and unequal zero patterns. A designer can use an injective intensity frame for noiseless phase-only identification. [Chen–Ng](https://arxiv.org/pdf/2109.04365v3) · [Bandeira et al., Theorems 5, 11–12](https://arxiv.org/pdf/1302.4618)

## 3. Three and four blind-deconvolution readings

For three dictionary columns, exactly two active signal coefficients and two nonzero gains on disjoint bands covering the frequencies, **three readings give three generic scaling orbits; four give one**. This holds at both four-row splits, against every rival with at most two nonzero entries. For each fixed true pair it holds for almost all complex dictionaries. Li–Lee–Bresler v1, Theorem 4.3 and Corollary 4.5, give five sufficient and three necessary here; neither asserts uniqueness at three or failure at four. A fourth band-calibrated reading removes the generic wrong-support choices under these assumptions. [Source, §§II and IV](https://arxiv.org/pdf/1505.03399v1)

## 4a. Circulant observation patterns

Bernstein–Blekherman–Sinn v2, Conjectures 1.5/5.6, predict n−⌊√(n(n−l))⌋ for the generic complex completion rank of G(n,l). The equality holds for all 45 pairs 1≤l<n≤10. In particular **G(9,5) has rank three**, certified by a 45×45 Jacobian determinant congruent to 74 mod 101. Kang separately claims an all-orders proof with Lean; the finite certificates here were obtained independently. Real typical ranks and uniqueness of individual completions are separate questions. [BBS §5.3](https://arxiv.org/pdf/1802.09513v2) · [Kang preprint](https://mathdb.com/abs/2611.00161)

## 4b. Nine missing diagonal entries

The complex generic counts **4 and 44 in Dressler–Krone v2 should be 2 and 42**. Example 2.6 states four at order four. The paragraph after Question 3.15 predicts 44 at nine from experiments. Aluffi had already computed both degrees exactly. The four-by-four positive control has two conjugate nonreal completions. The sixteen nine-by-nine seed arrays had 8–18 real rank-six completions each. An additional explicit integer array has **exactly two real and forty nonreal completions**, throughout a neighborhood. Its off-diagonals and exact rational isolation certificate are in [diagonal-fibre.json](diagonal-fibre.json). A zero-real chamber, the issue in Question 3.15, remains unresolved here. [Dressler–Krone, Example 2.6 and Question 3.15](https://arxiv.org/pdf/2010.09777v2) · [Aluffi, Example 4.10](https://www.math.fsu.edu/~aluffi/papers/2014Doporl.pdf)

## Reproduction and scope

[PROOF.md](PROOF.md) gives the arguments, full coverage, and the link between the finite checks and the scientific models. [NOTES.md](NOTES.md) records the source versions, later literature, searches and arithmetic runs. The standalone Lean file checks the first two sinc combs, the frame kernel and determinant, the three-support collision, binary circulant pivots, both degree evaluations, the four-by-four obstruction, and all 42 branch boxes at nine. Fourier identifiability, genericity, contraction, and persistence are proved on paper. All results await independent referee review. From the repository root, run the following jobs sequentially.

```sh
lean/capped.sh -m 6G python3 results/signal-recovery-first-tests/verify.py
(cd lean && ./capped.sh -m 6G lake env lean -j1 ../results/signal-recovery-first-tests/Check.lean)
```

The default verifier needs only Python's standard library and took 1.82 seconds here. The standalone Lean check took 37 seconds under the 6G job cap. To reproduce the original 16 eliminations, use msolve 0.9.4 and the following command from the repository root. Each characteristic-zero calculation observes all 7-minors and checks the complementary pivot chart; each modular test uses the saturated nine Schur equations. The Python script also counts real roots of the reconstructed univariate polynomial by Sturm.

```sh
lean/capped.sh -m 6G env PYTHONDONTWRITEBYTECODE=1 python3 results/signal-recovery-first-tests/diagonal_scan.py msolve .scratch/signal-recovery-first-tests/scan
```

## Independent cross-check priorities

1. Check the sampling count and window normalization against the typeset Theorem 1 and the 2008 erratum, then distinguish the wording of Kusuma's restatement.
2. Audit the oriented-phase transfer at zero rows, the seven-row lower bound, and the quantifier over dictionaries in the two-band argument.
3. Rebuild the circulant Jacobian directly from its index convention. Check the sign of every bordered Schur minor against the given array, the complex-disc contraction bounds, and the use of generic degree to exclude extra or escaping roots.

## Journal version checked (coordinator)
The source check used the version of record (Linear Algebra Appl. 710 (2025) 165-182, doi 10.1016/j.laa.2025.01.026,
accepted 20 January 2025; lit/papers/dressler2025multiple.pdf, not committed) and arXiv v2
(lit/papers/dressler2025multiple-arxiv.pdf). Read directly in the journal text:
- Example 2.6: the 4 x 4 off-diagonal pattern has "generally 4 completions over the complex numbers", and all 4
  completions of the Bernstein-Blekherman-Sinn example are said to be non-real.
- The paragraph after Question 3.15: the count for G(9,1)^c at corank 3 is "probably 44 (compared to 4 generic
  completions of G(4,1)^c to corank 2)".
Both passages are word for word the same as in arXiv v2, so the referee's caveat "journal wording NOT verified"
(CROSSCHECK.md) is closed: the published counts are 4 and 44, against 2 and 42 found here. The 44 is offered by the
authors as experimental and "probably"; the 4 is stated as fact. Question 3.15 itself is not decided by this.
