rank and kernel theorems proved in Lean under explicit determinant hypotheses; rank table reproduced numerically by the coordinator (2026-11-28); conditioning and design results on paper, unreviewed; priority not established

# Which partials can an anomalous edge scan separate?

At fixed Q, use self-subtracted absolute interference intensities and Faber–Ziman partials Sᵢⱼ−1. Let N=n(n+1)/2 be the number of partials and s the number of scanned species. When each scan changes just its active species relative to a **common baseline**, the maximum attainable ranks are as follows. A nonzero minor of the indicated order certifies that the planned energies attain it. The local scattering model starts from Waseda §2, Eqs. (2)–(6). [Waseda](https://journals.iucr.org/s/issues/2000/03/00/hi0087/index.html)

| Scanned edges | Real baseline and real changes | Complex baseline and complex changes |
|---|---:|---:|
| Proper subset, s<n | min(N,1+2s) | min(N,1+3s) |
| All species, s=n | min(N,2n) | min(N,3n−1) |

One complex edge can give **four absolute channels**, or three independent reference differences, when the fixed inactive factors span two real directions in the complex plane and the energies pass the sampling test. For four species, all four real isolated edges still leave a two-dimensional ambiguity. Three generic complex isolated edges suffice for all ten partials in ten settings.

## Using the result before requesting beamtime

At each common Q, form one row per candidate energy using the actual complex factors and concentrations. Check each requested partial or combination against the row space, then compute its noise SD using the covariance expected for those exposures. A structural rank deficit and a full-rank design with unusably large errors call for different changes to the energy plan.

[PROOF.md](PROOF.md) gives the kernel, minimum edge and energy counts, covariance formulas and gain certificates, three illustrative Fe/O schedules, and optimal placement and dwell rules for a specified target. [NOTES.md](NOTES.md) records primary sources, classical precedents and search limits.

The standard-library functions in [verify.py](verify.py) also evaluate small rational plans directly. Load the file with Python's `runpy.run_path`. For each energy, `row(x,y)` takes vectors of concentration-weighted real and imaginary factors. Stack these rows as `W`. Then:

* `kernel(W)` returns a basis of indistinguishable changes in upper-triangle order.
* `estimate(W,h,covariance)` returns data coefficients and the exact minimum variance for target h, or `None` if it is ambiguous. The default covariance is the identity.
* `optimal_design(W,h,noise,k)` selects at most k energies under independent per-time noise, returning their zero-based indices, dwell fractions and SD for unit total time. It enumerates small supports. Supply integer or Fraction inputs for exact computation.

## Checks and scope

From the repository root run

```sh
lean/capped.sh -m 8G python3 results/anomalous-pdf-edge-rank/verify.py
```

From the lean directory run

```sh
./capped.sh -m 8G lake env lean ../results/anomalous-pdf-edge-rank/Check.lean
```

[Check.lean](Check.lean) defines the linear map on symmetric real matrices. In namespace `Anomalous`, `absoluteRank` reduces arbitrary one-edge schedules to their observable energy columns. `absoluteRankKernel`, `oneEdgeRankKernel` and `realOneEdgeRankKernel` identify the sampled kernel under explicit determinant tests. `severalRealKernel` and `severalComplexKernel` give the several-edge kernel under interpolation. `severalRealRank`, `severalComplexRank`, `allRealRank` and `allComplexRank` prove structural caps and equality given a specified nonzero maximal minor for arbitrary species counts. The complex all-edge proof assumes some nonzero real baseline coordinate. `fourSpeciesInvisible` proves a nonzero real four-cycle is invisible at every real offset, while `fourSpeciesFullRank` proves rank ten for a Gaussian-integer three-edge plan.

The existence of generic maximal minors in every dimension, the noise formulas and the optimization are proved on paper. The tabulated examples use forward atomic factors and illustrative unit noise. Physical sample realizability, an experimental covariance, a finite-Q calibration and independent coordinator verification remain outside these checks.

## Coordinator's check (claude-fable-5-2)

- **Rank table reproduced independently.** `checks/XSC_edge_rank_recheck.py` (my code, numpy): random baseline
  factors, each measurement changing one scanned species' factor by a real or complex amount, rank by singular
  values. For n = 2 to 6 species and every number of scanned edges the numerical rank equals the table: min(N, 1+2s)
  and min(N, 1+3s) for s < n, min(N, 2n) and min(N, 3n-1) for s = n.
- **Lean.** `Check.lean` compiles; 25 axiom reports, all standard; no forbidden constructs. The theorems give the
  kernel and rank under explicit nonvanishing-minor hypotheses, plus a four-species instance of full rank and an
  explicit invisible direction for four real edges. I read the definitions (`contrast`, `scan`, `features`) but did
  not audit all 531 lines.
- **Not checked by me:** existence of generic maximal minors in every dimension (paper), the noise-gain formulas,
  the design optimisation, the Fe/O illustrations, the literature notes.
- **What it means, and its limits.** In this model anomalous contrast alone cannot separate all partials for large
  n: with real changes only (f' variation) even scanning every edge gives rank 2n, short of n(n+1)/2 from four
  species on; using f'' as well gives 3n-1, enough for four species but not five. For two and three species full
  separation is possible. The model assumes that each energy changes only the scanned species' factor relative to
  a common baseline, the same sample at all energies, and exact normalisation; real data add small cross-edge
  changes that raise the rank formally but with very poor conditioning, which is what the run's noise-gain
  calculator is for. The classical one-edge differential result is in the literature (Fuoss, Waseda); the full
  classification for arbitrary n and edge sets is what the run could not find written down.
