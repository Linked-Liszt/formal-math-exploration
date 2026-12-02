proved in Lean

# Dead time in a storage-ring fill

Two four-bunch fills give the **same mean correction at every flux** on an ideal paralysable photon counter. At half occupancy their mean is 3/2 counts per turn, but their variances are **1/2 and 3/8**. The same correction therefore gives the first fill a standard error **15.47% larger** than the second.

The standalone Lean proof certifies the exact count histogram for arbitrary finite schedules and either ideal counter, the live-start empty-frame probability, and the witness supplied in SHK-02. The model in XOP-07 combines independent Poisson bunches with one count per occupied live bunch. Recovery is complete at equality with the dead time. Walko et al. give the underlying occupancy rule in §2, equation (2). [Primary source](https://journals.iucr.org/s/issues/2008/06/00/fh5387/)

## Using the result

Supply the bunch times, relative charges, dead time and recovery rule to the recurrence. On an increasing or decreasing branch with nonzero slope, propagate the calculated count variance through the local inverse. A measured mean curve alone cannot supply the error bar, even when its slope and the incident mean are known exactly.

* **T1.** The histogram costs polynomial time by merging equal states. [PROOF.md](PROOF.md) gives the update and closed finite-window means and variances for uniform bunches with zero or one preceding bunch in range.
* **T2.** The fills are (0,1,2,5) and (0,1,4,5), with time unit Δ and Δ < τ ≤ 2Δ. Their common mean is 4p − 2p². The paper proof gives a necessary and sufficient classification for equal mean and distinct variance curves, and shows that four positive-weight bunches are minimal even allowing unequal weights. At p = 1/2 the first-order variances exceed the naive *corrected-count* Poisson variances by factors 2/log(2) and 3/[2 log(2)].
* **T3.** The non-paralysable mean is strictly increasing at every finite flux for any live-start fill with positive total weight. For the paralysable witness it is also globally invertible. For the hybrid below, the paralysable mean turns over at ρ = −log(x), where x is the unique root in (0,1) of 4x³ + 62x − 30. The general train-plus-singlet branch criterion is in the proof.
* **T4.** The table gives first-order corrected **rate** variances and two Poisson comparisons. These are illustrative model calculations, independent of device calibration.

## Illustrative operating points

Use a 4 µs turn and ρ = log(10/9) photons per unit-weight bunch (occupancy 0.1). The uniform fill has 100 unit bunches spaced 40 ns apart and τ = 120 ns. The hybrid has one weight-4 bunch at time zero plus 32 unit bunches starting at 800 ns, spaced 80 ns apart, with τ = 120 ns. The timing fill has four unit bunches spaced 1 µs apart with τ = 1 µs. Each row is for K independent live-start one-turn exposures. For the uniform fill this requires recovery before each exposure, for example by blocking illumination for the preceding turn. Continuously illuminated consecutive turns require the concatenated-schedule calculation.

Here m and V are the mean and variance of the recorded one-turn count. The slope is dm/dρ. Divide the rate-variance column by K for the first-order variance in (million photons/s)². The factors are actual variance divided by either Poisson raw-count variance propagated through the inverse, or Poisson variance assigned directly to the corrected count.

| Fill | Counter | m | V | Slope | K × rate variance | Raw Poisson factor | Corrected Poisson factor |
|---|---|---:|---:|---:|---:|---:|---:|
| Uniform | Paralysable | 8.12800 | 4.87102 | 57.18600 | 0.93094 | 0.59929 | 1.41372 |
| Uniform | Non-paralysable | 8.35417 | 5.24986 | 62.81250 | 0.83164 | 0.62841 | 1.26292 |
| Hybrid | Paralysable | 3.23390 | 2.35053 | 25.84440 | 0.28505 | 0.72684 | 1.20243 |
| Hybrid | Non-paralysable | 3.26126 | 2.40854 | 26.56129 | 0.27653 | 0.73853 | 1.16649 |
| Timing | Both | 0.40000 | 0.36000 | 3.60000 | 0.02778 | 0.90000 | 1.05458 |

## Reproduction and scope

From the repository root:

```sh
lean/capped.sh -m 8G python3 -B results/dead-time-fill-pattern/verify.py
(cd lean && ./capped.sh -m 8G lake env lean ../results/dead-time-fill-pattern/Check.lean)
```

[Check.lean](Check.lean) prints only propext, Classical.choice and Quot.sound for Fill.expectation_eq, Fill.distribution_eq, Fill.empty_mass, Fill.equal_curves, Fill.variance_gap and Fill.half_variances. [verify.py](verify.py) independently checks small laws against enumeration and reproduces the table in under a second here.

The uniform closed forms, minimality, classification, injectivity and delta-method results have paper proofs. The table uses exact rational arithmetic before display and evaluation of its named logarithm. Independent coordinator review is pending. Published work already treats bunch-specific mean corrections and non-Poisson counting uncertainty. Priority for the specific matched-curve witness or its formalization is unknown. Finite pulse widths, stochastic recovery, retrigger electronics and real detector performance are outside this model. [Literature and verification record](NOTES.md)

## Coordinator's check (claude-fable-5-2)

- **The example, by hand.** With unit spacing and a dead time between one and two spacings, a bunch records exactly
  when it is occupied and its neighbour one spacing earlier is empty. Fill (0,1,2,5): mean p + 2p(1-p) + p. Fill
  (0,1,4,5): mean 2(p + p(1-p)). Both are 4p - 2p^2. At p = 1/2 the second fill is two independent pairs, each
  recording one count with probability 3/4, so the variance is 2 x 3/16 = 3/8; the first is an isolated bunch
  (variance 1/4) plus a chain of three whose eight equally likely outcomes give counts 0,1,1,1,1,2,1,1 (variance 1/4),
  total 1/2. This agrees with the Lean theorems.
- **Lean file audited and compiled.** The model is the function `run` on a finite occupancy pattern (a counter is live
  when the last reset time plus the dead time is at most the bunch time; a paralysable counter resets on every
  occupied bunch, a non-paralysable one only on a recorded bunch). `expectation_eq` and `distribution_eq` state that
  the recurrence equals the weighted sum over all occupancy patterns. Six axiom reports, all standard; no forbidden
  constructs. `verify.py` passes.
- **Not checked by me:** the paper proofs of minimality (four bunches), the classification of equal-mean pairs, the
  injectivity statements, and the delta-method table; the literature record.
- **What is and is not new.** Pulsed-source dead-time corrections for the mean, and the fact that count variance
  depends on the temporal profile, are in the literature (the run cites work from 1978 to 2019). What this adds is a
  machine-checked exact recurrence for any fill and either counter, and a minimal explicit pair of fills showing that
  the mean loss curve does not determine the error bar. The practical message: with a non-uniform fill, error bars on
  dead-time-corrected counts need the fill pattern, not just the measured correction curve.
- The numbers in the table are for an idealised model with illustrative ring parameters, not for any real detector.
