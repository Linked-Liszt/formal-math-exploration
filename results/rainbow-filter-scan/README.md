> The positive-hit and complete-record ambiguities use different scans. The exact angular coverage bracket does not establish detectable dips or experimental strain precision. The floating planner has four boundary or scaling defects. [Independent cross-check](CROSSCHECK.md)

paper proof (unverified)

# How far must a rainbow filter turn, and what does a dip identify?

**A 5.605841° rotation covers 5–25 keV in the ideal diamond model. Every fixed-axis rotation of 0.092 radians (5.2712117°) or less leaves a gap.** Both bounds have short integer-arithmetic checks. Coverage alone does not identify the energy. Two different lattice dilations can give exactly the same complete angular records on two distinct indexed spots, even over repeated revolutions.

## Results

| D3 target | Result and scope |
|---|---|
| Coverage of a proposed scan | Necessary and sufficient interval test. Each allowed Friedel pair sweeps a closed interval in reciprocal energy, including at tangencies and across energy poles. A finite cutoff includes all ideal diamond orders. |
| Minimum length as a function of the window | Closed form in the isolated 111 regime and a finite real-polynomial decision with arbitrarily close matching upper and lower bounds in general. The physical inputs are the energy constant and the window. For 5–25 keV the numerical evaluation obtained here is the explicit bracket above. Its exact optimizer has not been computed. |
| One spot or one grain | Intersect the sets of energies at the observed times, dividing by each spot's nominal energy for the grain problem. For a complete record also reject any candidate predicting an extra time. The minimum number of positive hits is a finite set-cover number after anchoring on the first hit. One can suffice. No universal count guarantees success across the stated class of scans. |
| Sensitivity | On an assigned branch the relative energy slope per radian is −g′/g, where g is the signed beam–reflection projection. For angular uncertainty σ, the leading absolute error in each full Biot strain component is at most σ·|g′/g|·|Uᵢⱼ|, where U is the direct stretch. The proof gives a finite-error remainder and a Green–Lagrange bound. Shape and calibration are held fixed. |
| Formal checks | Lean proves the finite endpoint certificate sufficient for continuous coverage and the equivalence between unique inversion and exclusion of every rival. The physical reduction, design and global bounds have separate paper and arithmetic proofs. |

Complete arguments, inputs, angle signs and degeneracies are in [PROOF.md](PROOF.md).

## Two example scans

Use hc=12.39842 keV Å and cubic diamond D=3.5668 Å, each treated as an exact decimal for this example. All directions below are in the initial diamond frame. These are design examples, independent of any facility.

- **Shorter scan.** Let V=(1000,211,115) and W=(1000,110,110). Start with beam V/|V|. Rotate the plate about (W×V)/|W×V| by the angle between V and W, 5.605840242397°. The beam ends at W/|W| in the rotating frame. Eighteen endpoint intervals cover the window. The global lower bound puts this length within a factor of 1.064 of the optimum. Some intervals touch at a symmetry direction; strictly positive overlap is a separate design requirement.
- **Simple-axis scan.** Start with beam parallel to (11,52,6) and rotate the plate about [00−1] by 2 atan(1/19), or 6.025575008°. Seventeen low-order reflections alone give a chain with strictly overlapping endpoint intervals. All 1,167 kinematically eligible Friedel pairs yield 309 swept intervals intersecting the window. A 7 keV spot has two predicted angles. Observing both permits 7 or 21 keV if further dips might have been missed. The complete record selects 7 keV. At 12 keV the first two of six predicted dips suffice even with missed detections.
- **A grain with an exact ambiguity.** A slightly tilted beam rotating about [831 472 309] isolates two different filter reflections and their third orders. Two indexed sample spots with nominal energies about 5.268645 and 7.840061 keV have identical complete records at reciprocal scales 1 and 3. Each has two distinct dip phases per turn. A separate short-scan example has identical complete records at scales 1 and 1000/1001, both inside a ±1% prior. The scale separation can be made arbitrarily small. The explicit normalized vectors and all competing-reflection exclusions are in the proof.

## Reproduce or use the result

From the repository root:

```sh
export PYTHONDONTWRITEBYTECODE=1
lean/capped.sh -m 6G python3 results/rainbow-filter-scan/verify.py
lean/capped.sh -m 6G python3 results/rainbow-filter-scan/reference/test_rainbow.py
lean/capped.sh -m 6G python3 results/rainbow-filter-scan/simulate.py
(cd lean && ./capped.sh -m 12G lake env lean ../results/rainbow-filter-scan/Check.lean)
```

The independent verifier uses Python 3.14 standard-library integers and fractions, with no planner imports. Its certificates take about three seconds here. The simulation uses mpmath 1.3.0 at 80 decimal digits under Python 3.12.14, solving the quadratic in tan(θ/2) independently of the numerical planner. Fourteen reference tests exercise both inverse-data conventions, multi-spot scale, minimum identifying subsets, empty and continuous signatures, poles, stationary points, invalid input, exact endpoint arithmetic and the solver encoding. Lean 4.37.0-rc1 reports only propext, Classical.choice and Quot.sound for both theorems. Coordinator review is pending.

Use the reference directory on PYTHONPATH, or run Python there:

```python
from math import atan
from rainbow import Scan, DipSet, Interval, scales

s = Scan(window=(5, 25), axis=(0, 0, -1), beam=(11, 52, 6),
         angles=(0, 2*atan(1/19)))
curves = s.bands                   # hkl, energy(t), angle_error(t, sigma)
bands, gaps = s.band_map(), s.gaps()
times = s.dips(7)
possible = s.invert(times)         # point intervals at 7 and 21 keV
complete = s.invert(times, complete=True)
hits = [(7, DipSet(times.angles[:1])), (12, DipSet(s.dips(12).angles[:1]))]
grain = scales(s, hits, Interval(.8, 1.2))   # common reciprocal scale 1
```

For bounded dip-angle uncertainty, `s.invert_angle_intervals([(tmin, tmax), ...])` returns all overlapping energy intervals for positive hits. Each hit may select its own branch and time within its supplied range. If several errors share a calibration offset this gives an outer enclosure. The returned intervals carry both endpoint-inclusion flags. A whole-interval signature represents persistent attenuation. Supply a static predicate through `keep` to restrict filter reflections. The planner uses binary64, a 10⁻¹⁰ rad angle coincidence tolerance and relative energy tolerance 10⁻¹¹. Near a tangency or coincidence, use exact arithmetic before deciding equality. For example, raw binary64 intervals for the shorter design can show spurious gaps of order 10⁻¹⁴ keV. The design certificate uses the exact endpoints. The tolerances express numerical comparisons, not experimental uncertainty.

[exact_inverse.py](reference/exact_inverse.py) independently returns **all** energies for nonempty rational half-angle data, a rational unit axis, rational beam representative and rational window/constants on one finite chart. Its output unit is C times the norm of that representative. It removes observed roots with multiplicity and checks the remaining quadratics over the closed scan. In the simple-axis design, the single angle tan(θ/2)=1/32 gives 283 exact candidates from a positive hit and six using the complete singleton record. [minimum.py](reference/minimum.py) gives rational brackets on tan(Δ*/4); pass rational numbers or decimal strings. The isolated-shell case needs only fractions. The general decision uses Z3 5.4.1, has quadratic-size overlap constraints and can be expensive. No published numerical bound here depends on a solver verdict.

## Statement at the source, reading and corrections

Checked 2026-11-30.

- **Robach et al.** Read the complete open manuscript text, §§1–4, Tables 1–2 and figure captions, from the cached arXiv version. The authors calibrate a four-parameter rotation geometry, predict filter curves and index dips against approximate sample energies. They ask whether another stage would improve the number of *sharp* dips. Their 5° scan yielded 68 detected dips on 32 of 86 Ge spots. The reported scatter near 10⁻⁴ is for a refined data set. Their 5–22 keV window, 300 μm plate, divergence changes and measured widths/depths describe that experiment. The uniform minimum-length and unlabeled-inversion questions are EXP-06/D3's formulation. [Open manuscript](https://arxiv.org/abs/1207.2868) · [Journal record](https://doi.org/10.1107/S0108767313000172)
- **Tardif et al.** Read the open manuscript §§1–4, measurement and constitutive equations, tables and captions. The rainbow measurements are local checks at device centres. The full maps use conventional Laue data plus the free-surface normal-stress condition. Their 5–25 keV energy window motivates the example only. [Open manuscript](https://arxiv.org/abs/1603.06370)
- **Abboud et al.** Read the full open journal article, §§1–5, its procedure, error discussion and detector tables/figures as rendered in HTML/XML. The pnCCD method measures positions and energies, with reference-point calibration. It supplies an independent route to the scale. [Journal article](https://journals.iucr.org/j/issues/2017/03/00/ks5549/)
- **Robach et al. 2011.** Read the publisher summary and the later authors' description of their side-mounted energy-dispersive point detector. The journal full text returned HTTP 401; searches for an open author manuscript found no accessible copy. [Journal article](https://doi.org/10.1107/S002188981102320X)
- **Software and priority.** Inspected the relevant entry points of the authors' LaueTools diamond module, including the angle–energy table, theoretical dip prediction from indexed spots, branch conversion and calibration sensitivity. Skimmed the module outside those routines. Branch planning and sensitivity calculations have prior implementations. Searches for a blind coverage guarantee, optimum, assignment criterion, erratum or Lean proof found no matching result in the sources checked. This is a limited search, and priority is unestablished. See [search log](NOTES.md) and [LaueTools source](https://github.com/BM32ESRF/lauetools/blob/master/LaueTools/Diamond/diamond.py).

Using the **rounded** Table 1 vectors and ±2.5°, the numerical planner gives seven centre-line gaps on [5,22] for campaign 1, six for campaign 2. The first gaps extend from 5 to about 5.5352 and 5.5223 keV, respectively. These are reproductions of the stated geometry at its printed precision. The experimental counts combine sample selection, harmonics, intensity and detection. They cannot validate a worst-energy interval certificate.

## Physical scope

The parity rule in the proof uses an fcc lattice with two identical spherical carbon scatterers per primitive cell. An even 4n+2 reflection with all indices nonzero, including 222, can acquire a weak structure factor from bonding charge. The planner option `include_weak=True` admits *all* such reflections as a conservative superset. The two upper certificates use only ordinary allowed lines. The global lower bound and the two-spot ambiguity also survive this expanded list, checked separately in 12,202 midpoint-and-tangent boxes for the fixed-axis lower bound. The other numerical dip counts in this report use the independent-atom list. [Primary diamond charge-density study](https://doi.org/10.1103/PhysRev.125.819)

Every monochromatic spot in the example window meets an ideal band centre. Converting this into an observable dip requires adequate flux at the sample order, attenuation and contrast, and adequate angular sampling. Robach et al. report 5–50% changes and angular widths spanning 0.0025–0.05° for measured Ge dips, asymmetric profiles and occasional peaks. Those are measured profiles, not per-reflection Darwin widths. No numerical Darwin width, attenuation threshold, beam divergence or thickness model is assumed in the certificates. For prescribed constant energy half-widths one can expand each untrimmed band image on both sides before clipping; include branches centred just outside the window. Angle-dependent continuous edges require their own extrema and visibility domain. Bounds for the minimal length can then change. The unmeasured geometry, dynamical diffraction and sampling preclude a detectability or facility strain-precision claim. [Robach et al., §§2–3](https://arxiv.org/abs/1207.2868)

## For the cross-check

1. Check the Friedel sign, the independent-atom extinction rule, the norm cutoff and the crystal-frame rotation sign.
2. Recreate the endpoint intervals for the 18- and 17-reflection designs. Audit the chamber parametrization, angular radius, rounding directions and termination of the midpoint and tangent exclusions.
3. Check the isolated-shell cap argument, global midpoint extrema, finite overlap predicate and closedness of the feasible range. Audit the two Lean statements against their stated scope.
4. Recompute the competing branches on the small cone. Distinguish sample order from filter order and full signatures from positive hits. Test the rational inverter with a tangent and an extra unobserved root.
5. Re-derive the direct-stretch error from the reciprocal-scale convention. Check the literature corrections and isolate any extra inputs required for an experimental detection threshold.

## After the cross-check (coordinator)
CROSSCHECK.md: confirmed with corrections. Confirmed independently in exact arithmetic: the 5.2712117 degree lower bound
over all fixed-axis scans, the 5.605840243 degree covering design for 5 to 25 keV (shortening it by 1% misses
5.2768072535 keV), the ambiguity examples, the strain derivatives, both Lean theorems. Open after the review:
- Four defects in the floating-point planner reference/rainbow.py (CROSSCHECK.md section 7): a valid tangent observation
  is rejected; contradictory answers at a window endpoint; underflow when the input vectors are scaled by 1e-210; an
  empty prior interval is treated as a point. NOT FIXED. They do not enter the exact certificates. Use
  reference/exact_inverse.py where exactness matters.
- The two-spot complete-record ambiguity is shown for other scans, not for the 5.6 degree design itself.
- Everything is a statement about band-centre crossings in the ideal model. Dip visibility and strain precision need
  attenuation, divergence, line shapes and sampling, none of which is modelled.
- Priority unsettled; the 2011 point-detector paper was not available to the referee.

## Tool fixes after the cross-check

The binary64 planner could split tangencies, disagree at endpoints, underflow on scaled axes and accept empty singleton priors.
The planner now forms direction products over integers and uses python-flint Arb enclosures before rounding energies and angles.
Empty singleton priors yield no feasible scales in either intersection order.
Regression coverage is in [test_cross_check.py](reference/test_cross_check.py).

Directions, window bounds and energy constants use exact rational inputs. For binary64 readings the planner computes both adjacent rounding midpoints separately. The norm cutoff includes the upper observation cell. Constant bands compare the exact squared energy with an exact query or its rounding cell.

For a scan line, the sign of the squared level minus the squared amplitude reduces to the sign of a rational plus a rational multiple of one square root. Integer squaring decides it. Only an in-scan extremum in the reading’s cell can trigger the scan-line tangency warning. Arb evaluates the final angles, with the documented angular coincidence tolerance. An empty scale prior bypasses inversion.

A constant reflection determines a whole-scan hit even when another reflection has an unresolved tangency. On a positive-length scan the whole-record inverse enumerates the stationary lines directly and preserves both a rational energy and its binary64 reading when they differ.

[Seeded spelling and oracle checks](reference/fuzz_spelling.py).

The closed band intervals retain exact energy cuts behind their displayed endpoints. Both dip lookup and the complement returned by the empty-record inverse use those intervals. In the single-line scan for (4,0,8), 100/11 keV gives a dip at zero and lies outside every gap. Rational energy queries use the exact level. Float readings retain the stationary-cell warning. [Regression tests](reference/test_round3.py).

When a constant line admits both its exact rational energy and its binary64 reading, intersecting its reported band preserves the two individual points.
