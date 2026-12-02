> The quotient grids are affinely equivalent. The slice-size quantifier needs qualification, and the positive control bypasses two symmetry filters. A replacement control passed. [Independent cross-check](CROSSCHECK.md)

paper proof (unverified)

# Three excluded spectral cardinalities in the 13-point prime grid

**Run E3, 2026-11-30.** In F₁₃³ there is no spectral set of size **39, 104 or 117**, subject to independent referee review of the reductions and generators. Combined with the earlier reviewed result, **52 and 78 are the only remaining cardinalities** for spectral sets that fail to tile. At size 39, even three specified rows of a compulsory planar projection give inconsistent frequency differences. At 104 and 117, plane-pencil counts force ten vanishing moments, incompatible with the cardinality. [Complete proofs](PROOF.md) · [Earlier referee report](../fuglede-finite-groups/CROSSCHECK.md)

For nonempty E,B of the same size, the source definition asks whether the characters indexed by B form an orthogonal basis on E. At a prime p this means that every nonzero difference of B has exactly the same number of dot products in each residue class on E. A square orthogonal Fourier sampling matrix on the 13³ periodic grid therefore cannot have any of the three orders above. The reference tool checks a proposed pair and reports the exact usable normal directions of the support. [Definition and reductions](https://arxiv.org/html/1902.02936) · [Tool](reference/spectral.py)

## Results by target

| Target | Result |
|---|---|
| 2p for all odd primes | Unresolved. For p≥13 the secant directions of **each** member must have at least six points on some projective line. At p≥5 four per line already suffices for a contradiction by factoring a union of translated doubletons. Neither member can be centrally symmetric at any odd prime. The previous all-prime upper bound still applies. |
| Local descent for 2p | At 31 an ordinary **62-site Boolean quotient** of maximum line size six has exactly the six good slopes of a six-cap. Thus even adding projection injectivity to the single-pencil test fails to give the needed bound. The proof lists the sites in two Cartesian products and two singletons. |
| 39 | Entire cardinality excluded. Every candidate first forces a projection with seven or eight uniform slopes and a plane with at least eight sites. Reciprocal projections must then have perpendicular axes and both have the same Boolean quotient Q. The final 22-site height instance is UNSAT. The reciprocal three-full-layer obstruction applies more generally at size 3p for p>3 when the displayed dual graph hypotheses hold. |
| 52 | Both members are reciprocal four-layer graphs, or both have plane height ≤10 and at most nine uniform normals per pencil. On each member at least one pencil has at most seven. Neither alternative was exhausted. |
| 78 | An eleven-normal pencil gives a Boolean triangular projection or six full lines. Both members are layered if either has a six-secant or a direction pencil of size ≤4. Outside this case both have line bound five, every secant pencil has size ≥5, and each member has a uniform pencil of size ≤7. Central symmetry is excluded. |
| 104, 117 | The known layer alternative covers these cardinalities. In any orientation, a first planar slice lemma forces line bound three, and a second forces eight uniform normals on every pencil. A degree-ten curve cannot contain this set of directions. The ensuing profile contradiction excludes all layer configurations. |

## What closes 39

1. All 462 normalized masks for a ten-point slice with at most eight slopes fail. A cubic line-count argument plus the three-layer unitary obstruction gives maximum plane height nine and maximum uniform pencil size eight.
2. An upper pencil bound of six would force seven parallel triples of a common step. Their projected centers belong to a unique affine orbit of seven-caps with equal parallel chords. Its thirteen possible lifts give pencils with twelve directions. Thus a seven- or eight-normal projection exists on both sides.
3. All five seven-slope mask orbits at height seven fail. At eight slopes and height nine, four mask orbits fail and the fifth yields one affine orbit Q. The table generator independently checks every admissible coefficient extension from line samples. The monomial enumeration produces the same residual. Q has one heavy line direction. A heavy plane on one side forces Q on the other; the heavy lines in that copy force Q back along an annihilating axis.
4. In coordinates respecting those axes, slopes within a horizontal row must lie in an explicit eight-element set. Its two eight-site rows have three admissible anchored height lists each. Three pairings pass the global direction bound, and none extends over the specified six-site row with any of its thirteen offsets. An independent height CNF confirms this last exclusion. No size-39 three-dimensional branch remains. [Exact lift](lifts.py) · [Height CNF](certify_lift.py)

## Reproduction

Run from the repository root with Python assertions enabled. The first checks take seconds. Replaying the full certificate collection takes several minutes. Scratch and memory use are bounded as in the run brief.

```bash
D=results/fuglede-three-dim
S="$PWD/.scratch/fuglede-three-dim"
mkdir -p "$S"
: # Set up the solver tools on PATH before running.
lean/capped.sh -m 6G env TMPDIR="$S" python -B "$D/verify.py"
lean/capped.sh -m 6G env TMPDIR="$S" python -B "$D/triples.py"
lean/capped.sh -m 6G env TMPDIR="$S" python -B "$D/lifts.py"
lean/capped.sh -m 6G env TMPDIR="$S" python -B -m unittest discover -s "$D/reference"
lean/capped.sh -m 6G env TMPDIR="$S" python -B "$D/certify.py"
lean/capped.sh -m 6G env TMPDIR="$S" python -B "$D/certify_triples.py"
lean/capped.sh -m 6G env TMPDIR="$S" OPENBLAS_NUM_THREADS=1 python -B "$D/certify_profiles.py"
lean/capped.sh -m 6G env TMPDIR="$S" python -B "$D/certify_lift.py"
(cd lean && ./capped.sh -m 12G env TMPDIR="$S" lake env lean ../results/fuglede-three-dim/Check.lean)
```

Each certificate script takes `--regenerate` to rerun Kissat. The manifests record SHA-256 of each DIMACS input and uncompressed DRAT, the drat-trim verdict and the independent CaDiCaL verdict. Zip files store individual XZ-compressed proofs for the small planar instances. The combined evidence for 1,387 refutations is below 10 MB. In the table formulation, the solver certifies existence of a path through the generated coefficient domains. The mathematical equivalence and the generation of complete domains require inspection as well as DRAT replay. Certificate manifests and logs · [Research log and read depth](NOTES.md)

The GAP orbit audit can be run with `lean/capped.sh -m 6G gap -q "$D/masks.g"`. It independently covers all 3,432 seven-masks and 3,003 eight-masks.

The Python API is `analyze(p, d, E, B=None)`. For files containing JSON arrays of coordinate arrays, run `python3 "$D/reference/spectral.py" 13 3 E.json B.json`. Omit the last file to search for a spectrum. With both sets it checks the pair by exact equidistribution. With only E it applies proved necessary conditions and, if needed, exhausts a translated clique search. Search cost can grow exponentially. The tests cover a tiling graph, the published order-26 pair in dimension four, a perturbed spectrum, modular duplicates and rejected cardinalities. [Implementation](reference/spectral.py) · [Tests](reference/test_spectral.py)

Lean kernel-checked `FugledeE3.sparsePencil`, `pencilBound`, `smallLine`, `tenObstruction` and `poleCollision`. The incidence identities and the factor-line estimate are hypotheses of the arithmetic theorem. The geometric and finite-model arguments are paper/computer-assisted results. [Lean file](Check.lean)

## Frontier and reading

Checked 2026-11-30. Aten et al. Theorem 1.1 and Theorem 9.2 cover tile ⇒ spectral for prime three-space, the tiling cardinalities in the reverse direction, and p=3. Fallon–Mayeli–Villano Theorem 1 covers 5 and 7; Birklbauer also covers 5 computationally. Ferguson–Iosevich Theorems 9.5 and 14.1 cover size 22 and the full equivalence at 11 in an **October 2026 preprint**. The earlier repository referee reproduced the 22 computation. No peer-reviewed version of the 11 result was located here. The 26 exclusion at 13 is the earlier repository proof, accepted as input for this run. [Aten et al.](https://arxiv.org/abs/1509.01090) · [Fallon–Mayeli–Villano](https://arxiv.org/abs/1902.02936) · [Birklbauer](https://arxiv.org/abs/1902.01916) · [11-preprint](https://arxiv.org/abs/2610.30712)

In F₁₃³ the general reductions leave mp, 2≤m≤12, beyond the tiling sizes. Malikiosis Theorem 1.4 excludes m=10,11,12. The self-conjugate-prime determinant obstruction at m=5,7 and the reviewed size-26 proof remove 65,91 and 26. This run removes m=3,8,9. Spectral ⇒ tile at 13 would follow if the two sizes m=4,6 were excluded. A witness at either size would refute it because its cardinality does not divide 13³. [Malikiosis](https://doi.org/10.1007/s43670-023-00078-2) · [Prior determinant and size-26 arguments](../fuglede-finite-groups/PROOF.md)

I read the source arguments used here for projection, incidence, layers, triple lifts and moments, including the cached full-text versions and the authors' 11-prime lift code. I skimmed the other cardinality classifications and did not independently replay the original 11-preprint's full computation, the earlier 26 proof, or unrelated binary and cyclic classifications. The 2025–26 web/arXiv-indexed search for prime-field Fuglede, rank-three log-Hadamard matrices, F₁₃³ and the target sizes found no prior resolution of these targets. No priority claim beyond this search. [Rank-three question and dimension-four construction](https://arxiv.org/html/1901.08734) · [Recent prime-field result](https://arxiv.org/abs/2610.30712)

## cross-check priorities

1. Check the two reciprocal axes and the affine chart calculation before reviewing SAT. In particular, independent quotient coordinates can change the scale of the pairing; the height shear in the proof absorbs it.
2. Rebuild the mask, equal-chord and row-profile domains independently. Audit the table-CNF children, its first two cyclic rotations, and the test that blocks only affine images of Q. Perturb one terminal pattern in the height test.
3. Check the signed-gap collision count for the all-prime five-direction theorem, the cubic/zero residue distinction at 39, and both uses of duality in the large-size bootstrap.
4. Recheck source status and novelty independently. None of these E3 results has yet received the coordinator's referee verdict.

## Tool fixes after the cross-check

The old tiled-graph control pinned single-row domains. The new control builds the full catalogue at the graph’s actual height and applies the least cyclic rotation on both centered profiles.
A terminal orbit check requires the two solvers to find a translate of the planted graph.
Regression coverage is in [test_cross_check.py](reference/test_cross_check.py).

The planted control uses the graph’s mask, height, mean, and terminal translation class. The additional discovery test specifies mass 13 and six good directions, tries increasing heights and projective mask representatives, and allows every admissible terminal grid. Each search uses the unrestricted evaluation catalogue, both least-rotation restrictions, coefficient descent and grid inversion. Both SAT solvers accept the first feasible formula. The test embeds the recovered graphs at height zero and searches the full frequency grid using exact residues. The mass-three exclusion and its separate three-dimensional lift have negative replays.

[Positive discovery controls](reference/test_discovery.py) · [Seeded spelling and oracle checks](reference/fuzz_spelling.py).

The public spectral entry point normalizes the dimension, modulus and points before computing projective directions or testing candidates.
