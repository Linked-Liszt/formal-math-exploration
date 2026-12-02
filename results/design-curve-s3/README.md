paper proof (unverified)

# A7 — short spherical 3-design curves

**Every closed rectifiable 3-design curve on S³ has length strictly greater than π√17.** This improves the published lower bound 2π√(11/3). The conjectured minimum is 2π√5. The same argument on S⁵ gives (L/2π)²>48/5, improving 73/9. The proof uses the nonnegativity of a squared inner-product difference between positions at a fixed time shift to constrain two Fourier spectra.

King and Mixon, Definition 1 and Conjecture 17 (arXiv v1, checked 2026-11-29), propose that the k coordinate pairs (cos((2j−1)θ),sin((2j−1)θ))/√k, j=1,…,k, over one period are the unique shortest 3-design curve on S^(2k−1) up to isometry and reparameterization. A closed, positive-length rectifiable curve must integrate every real polynomial of degree at most three exactly against normalized spherical probability, with its own normalized arclength as integration weight. Each traversal contributes its length, including repeat visits. The authors report numerical piecewise-geodesic optimizations approaching this curve in small odd dimensions. [Primary source, §§1, 2, 5](https://arxiv.org/html/2607.15386)

The conjecture holds in every k for concatenations of complete rotation orbits through one common point. On S³ all improving nearest-neighbor edge walks on the 16-cell, 24-cell, 600-cell, tesseract and regular 4-simplex are excluded, allowing arbitrary multiplicities. Eight free-polygon optimizations found no shorter candidate. The minimum and uniqueness among unrestricted curves remain open in this run.

For an ideal constant-speed unit-quaternion scan, the lower bound gives a minimum geometric travel budget for exact degree-three averaging. Within programs built from complete rotation orbits based at a common setting, the conjectured single orbit attains the optimum. Translating quaternion arclength into instrument time requires a motor model.

## Reproduce

Read [PROOF.md](PROOF.md) for the analytic argument, orbit theorem and graph reduction. [NOTES.md](NOTES.md) records the status check, numerical searches and algebraic rounding obstruction. From the repository root run the exact standard-library [verifier](verify.py), typically about one second.

```sh
lean/capped.sh -m 6G python3 results/design-curve-s3/verify.py
```

From the lean directory run the standalone [Lean check](Check.lean).

```sh
./capped.sh -m 12G lake env lean ../results/design-curve-s3/Check.lean
```

In namespace DesignCurve, finiteDual proves the finite mass inequality conditional on the analytic energy estimate. s3Certificate and s5Certificate check its rational constants and tail tests. frequencyPacking proves the combinatorial step for orbit minimizers. Each theorem prints only propext, Classical.choice and Quot.sound. The geometric reductions and Fourier identities require paper review. The graph exclusion uses the exact Python enumeration.

## Independent cross-check priorities

1. Re-derive the combined Bessel bound, derivative energies, normalization of the zero frequency and sign of the shifted-square multiplier.
2. Recompute the two rational tables and verify their costs stay nonnegative past frequency 11.
3. Derive the four radial arc defects independently and check reversed half-words, cyclic indices and coverage of all 600-cell starting vertices.
4. Check the common-base hypothesis and the use of positivity to rule out cubic resonances separately on every orbit.
