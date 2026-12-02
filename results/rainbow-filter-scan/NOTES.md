2026-11-30. Started with the D3 brief, EXP-06 and the two earlier Laue strain results. The indexed direction model needs a well-determined projective map and known harmonic orders to leave just one scale. Separate coverage, assignment, completeness of the detected dip list and strain sensitivity.

2026-11-30, source audit. Read the text of Robach et al. from the pre-existing scratch copy of arXiv:1207.2868, including the two geometry tables. Read Tardif et al. from the cached open arXiv HTML transcription. The energy-to-spacing convention throughout this result is d=hc/(2E sin θ). Abboud et al. was available from IUCr and Europe PMC (journal XML); the journal's HTML also renders its figures and tables. Read the LAU survey and the statements and arguments of the two earlier strain results, in particular the projective-frame requirement, the earlier harmonic ambiguity and the separate directional-error budget. Inspected the relevant LaueTools functions in the authors' published Diamond/diamond.py. No changes to that code.

Priority searches on 2026-11-30 combined “rainbow filter”, “rotating diamond”, “blind coverage”, “optimal angular range”, “dip identification”, “ambiguity”, “erratum”, “formalization”, “Lean”, “arXiv” and “LaueTools”. Searched the exact title of the 2011 work with PDF, HAL and manuscript variants. Looked in local Mathlib and the AI-laboratory catalogue for rainbow filter/Batterman. Located a later accuracy-improvement experiment record and software support for identifying dips with an indexed sample. Did not find a matching optimization theorem or pre-existing global exclusion. No exhaustive citation-graph or research-priority determination. Accessed source material using the open article/cached manuscript when available; the 2011 original returned 401.

- Robach et al., original calibration and perspectives: https://arxiv.org/abs/1207.2868 and https://doi.org/10.1107/S0108767313000172
- Tardif et al., subsequent device measurements: https://arxiv.org/abs/1603.06370
- Abboud et al., pnCCD measurements: https://journals.iucr.org/j/issues/2017/03/00/ks5549/
- Earlier point detector: https://doi.org/10.1107/S002188981102320X
- LaueTools branch abacus, dip prediction and sensitivity: https://github.com/BM32ESRF/lauetools/blob/master/LaueTools/Diamond/diamond.py
- Later accuracy work, record only: https://doi.org/10.15151/ESRF-ES-1449233323

Model development. Working in C/E avoids divergent upper band endpoints. A whole-window coverage test based on sampled angles alone misses gaps. Searching orientations with NumPy and endpoint intervals suggested a z-axis design; selecting a chain with a small maximum squared Miller norm gave the 17-reflection certificate. A separate two-endpoint search on a great circle found the shorter design. Normalizing the two endpoint vectors introduces different square roots. Exact *squared energies* eliminate both. This matters because several intervals meet exactly at the symmetric end of the shorter scan. Its printed decimal angle is not its definition. The strict-overlap simple-axis example is less sensitive to this particular endpoint effect.

Lower bounds. A sum-of-slope bound over all allowed reciprocal vectors was much too weak. Passing from a three-dimensional orientation search to the ball containing the entire trajectory permits a two-dimensional chamber exclusion. A coarse sampled lower estimate was optimistic. Generalizing it to dyadic boxes with a rigorous tangent-plus-remainder enclosure succeeded at 0.074 rad; the same relaxation did not exclude all boxes at 0.076 rad. Failure of the relaxation is no feasibility witness. The exact polynomial formulation treats midpoint and axis jointly. General-purpose nonlinear elimination was expensive even on small unconstrained instances. No global solver run for the full 5–25 window is claimed. Z3 tests with fixed geometries check the encoding on positive and negative inputs. Only arithmetic certificates and analytic proofs support the numerical design bounds.

Inverse problem. A naive "two different dips always suffice" argument fails for proportional diamond orders. In generic geometry a complete signature can still resolve that pair via an extra branch. A preliminary cone about [83 47 31] had accidentally coincident centre projections. The released cone about [831 472 309] passes exact all-reflection separation tests. A third filter order creates the ambiguity even with sample orders known. A narrow prior is allowed and can remove these specific competing solutions. In numerical root finding the nearly axial cone amplifies rounding in phase; this motivated an independent rational-time inverter with quadratic root deflation. Its time coordinate is tan(θ/2) on a single chart (no pole in the arc). The reference float solver uses unwrapped radians, including scans that cross several chart boundaries.

Checks. The exact verifier and Lean checker were run independently of the numerical proposal search. 80-digit arithmetic used a half-angle polynomial forward solver instead of the reference phase-shift formula. In the simple design the 7 keV dip pair also lies on a 21 keV harmonic pair, whereas 21 keV predicts additional dips. The first two 12 keV angles eliminate all rivals in the simulation. The scale-only perturbation of a non-diagonal stretch agreed with the calculated derivative for Biot and Green strain. No detector images, empirical false-negative model, dynamical calculation or unpublished beamline data were used.

Physical extinction cross-check, 2026-11-30. The independent-spherical-atom structure factor misses weak bonding-charge peaks such as 222. See https://doi.org/10.1103/PhysRev.125.819 (primary abstract) and the discussion of pseudoforbidden all-indices-nonzero reflections at https://www.colorado.edu/faculty/zunger-matter-by-design/sites/default/files/attached-files/213.pdf . Re-ran the lower bound and separation checks on the superset with all even triples of nonzero indices. Both survive. No intensity is assigned to these extra reflections.

Short-scan narrow-prior check. The harmonic cone example alone leaves open whether the ambiguity is merely an artifact of a very wide dilation prior. Swapping y and z near their symmetry plane preserves the energy ratio for two independent sample indices. Exact quadratic inversion at a rational clock certifies identical complete data at scales 1 and 1000/1001. The proof extends the construction to arbitrarily small scale separations.

Stronger fixed-axis lower bound. Adding the tangent direction of the midpoint beam motion costs a third chart parameter. Enclosing the first derivative by its component along this tangent and the second derivative by the Miller-vector norm excludes 0.092 rad over [5,12], with or without the weak lines. Restricting this calculation to [5,9] did not suffice at 0.092, and its enclosure did not exclude 0.094 on [5,12]. The released verifier starts from the full chart domain for each bound. The simpler 0.074-rad argument remains valid for variable-axis paths with bounded angular length.

- Tool cross-check. Arb enclosures guard the inverse at stationary energies.

- Tool cross-check. Closed scan endpoints use the same rounded geometry in forward and inverse queries.

- Tool cross-check. Integer direction products preserve tiny rescalings.

- Tool cross-check. Empty singleton priors have empty intersections.

- Directions, window bounds and energy constants use exact rational inputs.
- For a scan line, the sign of the squared level minus the squared amplitude reduces to the sign of a rational plus a rational multiple of one square root.
- Checked the union of a stationary line with a tangent neighbour at three scales. A whole-scan dip takes precedence, and its inverse includes the exact rational stationary energy and its rounded reading.

### Round-three reference intake

The closed band intervals retain exact energy cuts behind their displayed endpoints. Both dip lookup and the complement returned by the empty-record inverse use those intervals. In the single-line scan for (4,0,8), 100/11 keV gives a dip at zero and lies outside every gap. Rational energy queries use the exact level. Float readings retain the stationary-cell warning.

Public module functions and public methods declared in the reference library follow. Counts exclude constructors, imports, nested functions and test drivers.

| Module | Before → after | Public API | Helpers made private (previous names) |
|---|---:|---|---|
| `exact_inverse` | 3 → 3 | `has_root`, `extra_root`, `invert` | — |
| `minimum` | 3 → 2 | `bracket`, `feasible` | `bisect` |
| `rainbow` | 33 → 18 | `allowed`, `dot`, `unit`, `cross`, `minimum_hits`, `intersect`, `scales`, `Interval.contains`, `Band.signed`, `Band.energy`, `Band.angle_error`, `Band.swept`, `Band.roots`, `Scan.band_map`, `Scan.gaps`, `Scan.dips`, `Scan.invert_angle_intervals`, `Scan.invert` | `integer_direction`, `input_ball`, `observation_cell`, `surd_sign`, `surd_ball`, `rounded`, `distinct`, `angular`, `equal`, `scan_angles`, `Band.level`, `Band.exact_roots`, `Band.harmonic`, `Band.projection`, `Scan.clipped_intervals` |
| `rationals` | 1 → 1 | `rational` | — |

When a constant line admits both its exact rational energy and its binary64 reading, intersecting its reported band preserves the two individual points.
