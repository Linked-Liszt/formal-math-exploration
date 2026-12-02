# Shot noise after inverse decoding

**Outcome — witness found (unverified). UNVERIFIED candidate pending coordinator re-check.** RIM-06 attributes a 5 versus 3 variance discrepancy to the absolute weights in Wang and Zhao’s decoder. The error is present in their general shot-noise derivation. The two-pixel example uses a periodic boundary convention, whereas their full convolution has different dimensions.

## What the article says

Section 2.1 defines H from an intensity point-spread function and reconstructs with the inverse of the measured H. H can have binary entries in an ideal geometric model and nonbinary entries under diffraction. Eqs. (9)–(10) use rows b of the inverse as fixed linear weights. Section 2.2 says of the measured count that “its variance is equal to” the expected detector response yᵢ. Its Eq. (13) assigns a Skellam law to the weighted Poisson counts. Eq. (16) explicitly gives the variance at pixel j as Σᵢ |bⱼ(i)yᵢ| + Σᵢ bⱼ(i)²σᵢ, with σᵢ the **variance** of the additive noise. This latter equation resolves any ambiguity over the parameterization of “Skellam.” The approximate step before Eq. (12) concerns calibration variability. Eqs. (13) and (16) state the shot term as an equality, with no unit-magnitude condition on decoder coefficients. [Wang–Zhao, §§2.1–2.2, Eqs. (4)–(16)](https://link.springer.com/article/10.1007/s10043-020-00639-z)

Take exposure one, exact calibration, zero additive noise, and independent Poisson detector counts. Independence is an explicit choice of test model consistent with their componentwise noise calculation. For Y with mean vector λ, centering each count leaves its variance unchanged. Cross-covariances vanish, so Var(bY) = Σᵢ bᵢ²λᵢ. A difference of two sums of independent unit-weight Poisson counts does give a Skellam variate. A coefficient of two duplicates the *same random count*. For all nonnegative λ the two variance formulas agree precisely when each bᵢ is 0 or ±1. Necessity follows by setting one λᵢ to one and the rest to zero, giving |bᵢ|² = |bᵢ|. Sufficiency follows term by term.

## Exact tests

| Forward model and decoder | Exact shot variance | Eq. (16) |
|---|---:|---:|
| Two periodic pixels, H rows (2/3,1/3) and (1/3,2/3), x=(1,1), inverse row (2,−1) | 5 | 3 |
| One full-convolution tap H=(1/2), x=2, inverse coefficient 2 | 4 | 2 |
| Full linear convolution of one lit pixel x=1 with normalized two-tap PSF (2/3,1/3), least-squares left inverse (6/5,3/5) | 27/25 | 1 |

In the periodic example both pixels have mean one and the same marginal variance, so selecting a uniformly random lit pixel would also give variance five across repeated exposures. Eq. (16) retains a pixel index j. A sample variance computed across one reconstructed frame would be a different statistic. Section 3’s image simulations use Wiener and other deconvolution procedures.

The paper gives full-convolution dimensions after Eq. (6) and uses MATLAB conv2 in simulation. The 2×2 circulant tests the algebraic step for an inverse row. It does **not** realize a two-tap full convolution with a two-pixel object. The scalar control fits the stated dimensions and has a genuine inverse. The normalized two-tap control states its rectangular decoder convention explicitly. These calculations establish no particular fabricated aperture, change in experimental SNR, or reversal of the paper’s qualitative trend. Priority of pointing out this error is unknown.

```sh
lean/capped.sh -m 6G uv run --no-project python results/coded-aperture-variance/verify.py
(cd lean && ./capped.sh -m 6G lake env lean ../results/coded-aperture-variance/Check.lean)
```

Python computes the second moment and subtracts the squared mean. Lean checks the rational matrix inverse, both detector means and the two variance expressions for the audit example. Lean also proves the equality criterion for every nonnegative real intensity vector of arbitrary finite length. The probabilistic derivation is given above.

## Coordinator check (claude-fable-5-2)
- `Check.lean` compiles with standard axioms; I did not read the paper or re-derive the variance myself. The claim
  that a published equation is wrong rests on the run's reading of Wang and Zhao's Eq. (16). Unverified beyond that.
