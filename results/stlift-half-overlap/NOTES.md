# STliFT attempt

## Source and prior-resolution checks

Read the arXiv v3 HTML at equations (1) and (4), Conjecture IV.1, Theorems IV.1–2 and the adjacent discussion. The full signal and window have finite support. The signal origin is index 0, the first frame contains only that index, and the last frame can also be shorter than the window. These boundary frames enter every calculation. The source's measured uniqueness theorem III.1 concerns rank-one signals. The step or seed assumptions in the lifted guarantees IV.1–2 exclude the unseeded examples here. [Posing paper](https://arxiv.org/html/1508.02820)

I searched the web for “STliFT conjecture” with resolved/counterexample/proof, for STliFT with “conjecture” and the authors' names, for citing work using the title and semidefinite/Gabor/counterexample, and for later STFT papers by the authors. Jaganathan's thesis repeats the conjecture in Chapter 5. Bendory, Eldar and Boumal study nonconvex recovery. The citing work by Jaming and Rathmair uses a continuous Gaussian transform. The sampled-STFT nonuniqueness papers returned by the search concern functions on Euclidean space. I found no prior settlement for this finite zero-extended SDP. This was a targeted search of citing and later papers. I did not independently repeat the lead author's OpenAlex census. [Thesis](https://thesis.caltech.edu/9814/1/Kishore_Jaganathan_2016_Thesis.pdf) · [Nonconvex recovery](https://arxiv.org/abs/1607.08218) · [Continuous Gaussian SDP](https://doi.org/10.1007/s10208-024-09683-6) · [Sampled-STFT nonuniqueness](https://doi.org/10.1137/22M1510224)

Case-insensitive local searches of both requested catalogue files under `.scratch/sc/` (CONTENTS.md and README.md) for STliFT, 1508.02820, short.time fourier, Gabor phase retrieval, ptychograph and phase retrieval returned no hits. A web search for STliFT/STFT phase retrieval with GitHub, Lean and formal-conjectures returned a finite cyclic ambiguity classification. It addresses a different model and rank criterion. [Lean repository](https://github.com/holdonyb/weyl-stft-paper)

## Numerical search

For full-frequency data I imposed all short-time autocorrelation equalities. I solved the trace minimization and a second SDP maximizing \(t\) subject also to \(X\succeq tI\) and \(\operatorname{tr}X\le\|x\|^2\). The latter detects a positive-definite competitor even when all feasible matrices have the same trace. Failure of this test alone says nothing about singular competitors. CLARABEL with CVXPY used absolute and relative gap and feasibility tolerances of \(10^{-8}\), with a 200-iteration limit. A positive margin above \(10^{-4}\) triggered exact reconstruction.

| \((N,L,W,M)\) | Window | Trials and signals | First margin above threshold |
|---|---|---|---|
| (4,1,2,4) | flat | 1 complex | none |
| (8,2,4,8) | flat | 6 complex, 50 real | none |
| (8,2,4,8) | (1,2,1,2) | 50 real | none |
| (8,2,4,8) | (1,1/20,i,2) | 5 complex | none |
| (9,2,4,9) | flat | 57 real | trial 57, \(t\approx0.195020\) |
| (12,3,6,12) | flat | 12 real | trial 12, \(t\approx0.621139\) |

The first setting is the smallest allowed, and \(N=8\) is the smallest with \(L>1\). Trials used NumPy default_rng(2408), initialized afresh for each of the three runs (through N=8, N=9, N=12). Real coordinates were discrete uniform integers from −6 to 6, replacing zero by 1. Complex trials added independent imaginary integers from −6 to 6. The complex runs used Hermitian variables. For real signals and windows I used real symmetric variables. A real competitor suffices, and conjugate averaging also preserves feasibility and a strictly positive margin for full-frequency real data. An initial CVXPY real-variable setup failed to canonicalize a redundant real-part operator. Counts above refer to the corrected run. These small numerical controls establish no uniqueness theorem.

## Rational reconstruction and scope

For each hit I used the upper triangle of the numerical difference \(H=X-uu^T\). Each signed-lag constraint in a flat frame is an integer linear equation. After row-reducing the nonnegative-lag system over the rationals, I rounded the free coordinates of \(dH\) and solved the pivot coordinates exactly. I tried denominators 1, 2, 3 in order. The first positive-definite reconstruction occurred at 3 in both cases. The matrices stored in the verifier are \(3uu^T+3H\) after this reconstruction. At N=9 the leading principal determinants of that integer matrix are 3, 5, 5, 143, 332, 1160, 758, 891, 198. The final checker tests the stronger shifted positive-definiteness condition directly.

Rescaling by residue class gives a strict trace improvement in each geometry. Exact verification includes every frame and lag for both the original and rescaled pairs, all permissible choices of M in those geometries, and the explicit complex perturbation radius. The open-ball argument supplies the generic obstruction even though both centers used in discovery are real. This attempt did not measure the prevalence of failure, prove the smallest possible failure size, or formalize the argument in Lean.
