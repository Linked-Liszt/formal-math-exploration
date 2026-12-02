no witness in searched range

# Nine-direction ghosts

**The unrestricted interval remains 15 ≤ ψ(9) ≤ 18.** A computer-assisted result gives **18 exactly** for the following construction: start with any six-view ghost of six points per colour and take three translation differences in arbitrary new, mutually nonparallel lattice directions. The known 18-point example attains the minimum. A separate paper argument gives **at least 18** for every nine-view ghost whose combined support has sixfold dihedral symmetry. Both results await independent review.

For ψ(m), choose m pairwise nonparallel lattice directions and two different finite lattice sets of the same size with identical counts on every parallel line in each direction. Minimize the positive size per colour over both the directions and the sets. Common sites can be removed. Alpers–Larman state this definition in §1 and the published lower bound in Theorem 2.2. Alpers–Tijdeman give planar geometric examples in §2 and the moment implication in Theorem 8. [Alpers–Larman](https://arxiv.org/html/1406.0781v3) · [Alpers–Tijdeman](https://doi.org/10.1016/j.jnt.2006.07.001)

## What the endpoint would require

- At every target size the two colours must occupy each residue cell equally often modulo each of 2, 3, 5 and 7. This gives a coordinate test before trying any line-count matchings.
- At 15 sites per colour the signed **tenth homogeneous moment about the common centroid vanishes**. This follows from the prior quintic–sextic complete-intersection result and holds for arbitrary directions and sites.
- With a 60-degree rotation of the support, the 30 sites must form five alternating hexagons, all at different radii and all at different orientations modulo 60 degrees. These statements use rational affine coordinates in which the rotation is Euclidean. A reflection normalizing the rotation rules this out. Orbit counts alone exclude sizes 16 and 17 under that rotation.
- For ten directions the unrestricted interval remains **18 ≤ ψ(10) ≤ 20**. Starting from the specific seven-factor, ten-point-per-colour seed in the proof, the minimum after three arbitrary new translation differences is exactly **20**.

The auxiliary three-dimensional problem has a sharp paper bound of **24** per colour for nine directions spanning space. It gives a finite search reduction in the plane: every pure nine-binomial product improving 18 has a rationally equivalent realization with all step coordinates bounded by 907 in absolute value. The direct search exhausted step height four, including nonprimitive steps.

For binary tomography, three successive differences of translated optimal six-view phantoms cannot produce a nine-view ambiguity smaller than the existing 18-point example. A search for a smaller ambiguity can omit this entire construction, regardless of the translation distances. Other seed sizes and other ways of combining patterns are still relevant.

## Verification

The standalone Python program uses integer arithmetic. Allow about two minutes on one core. It checks the published controls, the coordinate-unbounded construction exclusions via finite reduction, and the direct searches over all step vectors of height at most four, the bounded parity-mask searches and the 3D upper control. The Lean file checks the finite combinatorial lemmas and determinant bound. The proof of the geometric reductions and the Python search are outside the Lean certificate. [Proof and coverage argument](PROOF.md) · [Counts and literature check](NOTES.md) · [Exact verifier](verify.py) · [Lean checks](Check.lean)

From the repository root run

```sh
lean/capped.sh -m 6G python3 results/nine-direction-ghost/verify.py
(cd lean && ./capped.sh -m 12G lake env lean ../results/nine-direction-ghost/Check.lean)
```

## Independent cross-check checks

1. Re-derive the rank-three collision lemma, in particular that separating the copies into layers preserves all binary cancellations.
2. Check the conic classification of six-view seeds and the denominator-32 reduction for the one-parameter orbit. Replay the enumeration without cached chunks.
3. Audit the triangle sign contradiction for three coaxial hexagons and the zero-trace argument identifying the centroid in the tenth-moment identity.
