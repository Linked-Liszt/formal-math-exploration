proved in Lean

# A geometry-dependent error bar for indexed white-beam Laue spots

An indexed pattern with bounded angular errors gives a computable upper bound on the error of its fitted reciprocal deformation, up to sign and scale. The same angular precision gives a tenfold larger certified error bar on our near-zone fixture than on our spread fixture. Coordinator review is pending.

Let $b$ be a unit-Frobenius fit and $T_iX=\sqrt{w_i}(I-\hat u_i\hat u_i^T)Xh_i$ for the observed unit line representatives. Set $E^2=\sum_i w_i\|h_i\|^2\sin^2\theta_i$, where $0\le\theta_i\le\pi/2$ bounds the acute error of line $i$. Certify a lower singular-value bound $s>0$ on $b^\perp$. For the true deformation $A$,
$$\sin\angle([A],[b])\le\min\{1,(E+\|Tb\|)/s\}.$$
For an exact unit-sphere minimizer the numerator reduces to $E$. All terms on the right are data or supplied error budgets. This is the observed-geometry problem in XDF-02, following the [exact identifiability result](../laue-strain-identifiability/README.md). The experimental background is the noise and calibration study of [Zhang et al., §§4–6](https://journals.iucr.org/s/issues/2017/04/00/fv5067/index.html).

| Target | Checked result in namespace XrayMath.LaueError |
|---|---|
| T1 | `angular_of_cosine`, `perturbation`, `minimum` convert line tolerances into a bound for an arbitrary fit or a minimizing fit. |
| T2 | `ldl_sound`, `certificate_sound` verify the finite coefficient matrix or its restricted sum-of-squares identity. |
| T3 | `spread`, `near_zone`, `fixture_bars` give $s=1/2,1/20$ and uniform error bars $4\sin\theta,40\sin\theta$, respectively, for $(\pm n,\pm n,1)$ at $n=1,10$. |
| T4 | `component_error` bounds each reference-frame, linearized direct-strain component by $\|K^{ij}\|_F(\delta+\delta^2)$ for a projective sine bound $\delta$ and aligned signs. |

For a minimizing fit and uniform angular cap $\theta$ in radians, put $D^2=\sum_i w_i\|h_i\|^2$. The leading strain term is $D\|K^{ij}\|_F\theta/s$. The proof specifies the reciprocal scale gauge and the component sensitivity $K^{ij}$. On paper it adds the explicit remainder for symmetric direct-lattice strain, gives a rotation-independent bound for normalized direct polar stretch, and derives covariance bounds. A physical absolute lattice scale requires extra information. [Mathematical details](PROOF.md)

## How conservative is it?

Ratios are the upper bound divided by the actual projective sine error. The first two rows use the same 1,200 synthetic patterns. The last row uses 1,200 additional patterns and checks every gap, angular cap, and inequality in rational arithmetic. The designs use eight indexed spots per pattern.

| Fit and angular budget | Median ratio | Worst ratio |
|---|---:|---:|
| SVD minimizer, realized per-spot angle, numerical gap | 4.91 | 22.23 |
| Perturbed SVD fit, realized per-spot angle, numerical gap | 6.51 | 37.07 |
| Rounded fit, fixed common cap, rational certified gap | 15.82 | 63.81 |

The last row includes uncertainty that the first two rows remove by giving the calculation each realized angular error. These ratios describe the seeded simulations. No detector data or confidence-level calibration was used. [Design and reproducibility](NOTES.md)

## Apply the result

Use correctly indexed Miller vectors and calibrated scattering-vector **lines**. Supply angular caps covering centroid uncertainty, calibration and any rounding of those lines. The script returns the complement certificate and, if supplied sine caps, an outward-rounded projective error bar. A bar near one gives little directional information. A small bar can be carried through the component sensitivity before accepting a pixel for strain mapping.

Run the checks from the repository root.

```sh
(cd lean && ./capped.sh -m 16G lake build XrayMath.LaueError.Proved)
lean/capped.sh -m 8G python3 results/laue-strain-error-bound/verify.py
lean/capped.sh -m 8G uv run --with numpy python results/laue-strain-error-bound/verify.py --benchmark
lean/capped.sh -m 8G python3 results/laue-strain-error-bound/verify.py --data pattern.json
```

For the last command, an example input is

```json
{
  "spots": [
    [[1,1,1],[1,1,1],"1/3"], [[1,-1,1],[1,-1,1],"1/3"],
    [[-1,1,1],[-1,1,1],"1/3"], [[-1,-1,1],[-1,-1,1],"1/3"]
  ],
  "fit": [1,0,0,0,1,0,0,0,1],
  "s": "1/2",
  "sin_caps": ["1/1024","1/1024","1/1024","1/1024"]
}
```

Each spot contains $h_i$, an arbitrary nonzero rational representative $q_i$, and $w_i$. The row-major fit may have any nonzero norm. Omitting `s` requests a dyadic lower bound. A specified bound too large for strict LDLᵀ is rejected. The example returns `projective_sine_upper = "1/256"` and zero fit residual. The general-fit formula also covers rounded SVD output. A component error bar additionally needs the reference basis, sign branch and strain convention in the proof.

The [axiom audit](../../lean/XrayMath/LaueError/Proved.lean) reports only `propext`, `Classical.choice` and `Quot.sound` for all nine public results. The Python certificate generator is independently executable. Lean checks the general soundness theorem and the two explicit fixtures. The numerical benchmark, nonlinear strain conversion and covariance argument have separate evidence as described above. Index assignment, uncertain reference cells and the conversion of pixel errors to line-angle caps are inputs to a beamline application.

## Coordinator's check (claude-fable-5-2)

- **Statement files read** (`lean/XrayMath/LaueError/Statement.lean`, `StrainStatement.lean`). They say what the
  table above says: `block` is the part of X h_i perpendicular to the observed line; `gap d B s` is the lower bound
  ||T X|| >= s ||X|| for X orthogonal to the fit B; `Angular` says each true line is within theta_i of the observed
  one; `lineSin` is the sine of the angle between the true and fitted deformation as lines in R^9. I re-derived both
  inequalities by hand (split A = cB + X with X orthogonal to B; ||T A|| is at most the budget because the operator
  norm is at most the Frobenius norm; for a minimising fit T B is orthogonal to T X).
- **Proved theorems carry the target types:** `perturbation : PerturbationTarget`, `minimum : MinimumTarget`,
  `certificate_sound : CertificateTarget`, `spread`, `near_zone`, `component_error : ComponentTarget`.
- **Build and kernel.** Clean rebuild of the seven modules; nine axiom reports, all standard; no forbidden
  constructs; `leanchecker` exit 0 on `XrayMath.LaueError.Proved`; previously checksummed files unchanged
  (`lean/CHECKSUMS.sha256` refreshed with the new modules).
- **Independent numerical test** (`checks/LAU_strain_error_bound_recheck.py`, my own code): 3,000 random patterns
  with 6 to 30 spots and angular noise from 1e-5 to 3e-3 rad, fitted by the smallest singular vector. No violation
  of the bound; with the realised angles the bound is 5.5 times the actual error at the median (2.2 at best, 36 at
  worst), in line with the run's own figure of 4.9.
- **How to read the conservatism.** With true per-spot angles the bar is about five times too wide; with a priori
  angular caps it is about sixteen times too wide (the run's benchmark). It is a guaranteed bar, not an estimate.
  Its practical use is as a flag: the constant s collapses as the spots approach one zone (1/2 for the spread
  example, 1/20 for the near-zone one), which is the degenerate case classified in `lean/XrayMath/Laue`.
- **Not checked by me:** the paper parts (polar-stretch conversion, direct-lattice remainder, the covariance
  extension), and the run's certificate generator beyond running `verify.py`.
- Assumptions a user must supply: correct indexing, and a calibrated bound on each spot's angular error.
