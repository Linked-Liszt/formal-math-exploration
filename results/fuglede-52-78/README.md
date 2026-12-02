> All 2,464 traces replayed. The height-eight manifest comparison fails with the documented command and the submitted lift control bypasses the projection census. [Independent cross-check](CROSSCHECK.md)

paper proof (unverified)

# The last two Fuglede cardinalities in F₁₃³

A nonempty set E is spectral if its characters indexed by a set B form an orthogonal basis of functions on E. At prime p and size mp, this asks for every nonzero difference of B to take each field value exactly m times on E. The target is the reverse implication of finite-field Fuglede at p=13. Neither 52 nor 78 divides 13³, so a spectral set of either size would fail to tile. [Definition and dimension-three problem](https://arxiv.org/html/1902.02936)

| Size | Outcome of this run |
|---:|---|
| 78 | **Excluded, pending independent review.** Six-layered members are impossible. Both members would have to have a twelve-site plane. Its reciprocal projection has three or four exceptional line directions. Three projections of the same small planar slices exclude the first case. The second forces six different projections of thirteen six-site slices; their abscissas cannot agree. |
| 52 | **Excluded, pending independent review.** One member must project injectively onto one of 47 planar grids. In each grid, slopes along parallel rows lie in one of seven normalized nine-subsets. No lift of any of the 329 cases obeys both the four-on-a-line bound and the nine-directions-per-pencil bound. |

Together with the earlier reviewed repository results and the published cardinality reductions, these exclusions give **every nonempty spectral set in F₁₃³ tiles**. The converse is published. The new exclusions are computer-assisted paper proofs awaiting independent review. The full size-by-size argument, including the terminal orders 1 and 2197, is in [PROOF §14](PROOF.md#14-the-complete-dimension-three-implication).

The two structural arguments available beyond thirteen are the common-collinear-triple criterion for reciprocal graph layers, and the conditional centroid obstruction for parallel saturated lines whenever each pair forces a full-line product projection. In particular, at every odd prime p≥5 and order p(p−1)/2 there are at most two parallel lines of (p−1)/2 sites in any direction. For reciprocal four-layer graphs the common-triple argument works at every prime p>3. Their hypotheses and the finite inputs specific to thirteen are stated in the proof. These are restrictions on an exactly orthogonal finite Fourier sampling matrix; this run establishes no noise or continuum guarantee. [Proof and finite case tree](PROOF.md)

## Status of the dimension-three chain

For the prime 13, Aten et al. prove tile implies spectral in dimension three. Their prime-field cardinality and subspace results handle the tiling orders 1,13,169,2197 and reduce the reverse direction to 13m with 2≤m≤12. Malikiosis's published strict interval 169−12√13<|E|<169 eliminates m=10,11,12. The classical cyclotomic determinant obstruction removes m=5,7. The repository's reviewed arguments remove m=2,3,8,9. Their two reports are internal independent reviews, distinct from journal publication. This run removes m=4 and m=6, subject to review. The October 2026 result at p=11 is a preprint and is background for the projection method; the exclusion above needs none of its size-specific computational claims. [Aten et al.](https://arxiv.org/abs/1509.01090) · [Malikiosis](https://doi.org/10.1007/s43670-023-00078-2) · [26 and determinant audit](../fuglede-finite-groups/CROSSCHECK.md) · [39, 104 and 117 audit](../fuglede-three-dim/CROSSCHECK.md) · [11-preprint](https://arxiv.org/abs/2610.30712)

## Reproduction

From the repository root, use the installed project tools. All pure Python theorem checks use integers and finite lists. The direct geometry checks and certificate suites run on one worker. The 52-point projection census and the complete DRAT replays each take several minutes. The checked CNFs cover **1,980** planar masks, **five** final simultaneous-projection instances at 78, **150** supplementary four-row lift instances at 52 and **329** final 52-point cases. There are **2,464** checked UNSAT traces in total. The independent size-52 audit agrees on the actual 2,800 quotient grids. A triangle-based enumeration independently recovers the five size-78 signature tables, and separately reconstructed grids yield all 260 words and both triangular contradictions. The human reductions and the construction of exhaustive catalogs remain referee obligations.

```sh
: # Set up the solver tools on PATH before running.
D=results/fuglede-52-78
F2_SCRATCH="$PWD/.scratch/fuglede-52-78"
mkdir -p "$F2_SCRATCH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" python -B "$D/verify.py"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" python -B "$D/audit_quotients.py"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" python -B "$D/audit_join78.py"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" python -B "$D/census52.py" "$F2_SCRATCH/rebuild52"
diff -r "$D/census" "$F2_SCRATCH/rebuild52"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" python -B "$D/audit_orbits52.py"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" python -B "$D/audit_census52.py"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" gap -q "$D/orbits.g"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" python -B "$D/certify.py"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" python -B "$D/certify_join.py"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" python -B "$D/height8.py"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" python -B "$D/certify_height8.py"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" g++ -std=c++20 -O3 -march=native "$D/lift52.cpp" -o "$F2_SCRATCH/lift52"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" python -B "$D/instances52.py" "$F2_SCRATCH/lift52"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" g++ -std=c++20 -O3 "$D/clauses52.cpp" -o "$F2_SCRATCH/clauses52"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" python -B "$D/certify_final52.py" "$F2_SCRATCH/clauses52"
lean/capped.sh -m 6G env TMPDIR="$F2_SCRATCH" python -B -m unittest discover -s "$D/reference"
(cd lean && ./capped.sh -m 12G env TMPDIR="$F2_SCRATCH" lake env lean ../results/fuglede-52-78/Check.lean)
```

Kissat 4.0.4 generated the DRAT files. Each generator checks with drat-trim and a separate CaDiCaL 3.1 solve. The manifests give hashes of the exact CNFs and uncompressed proofs, and the archives contain every compressed proof. The complete results folder is under 48 MB (decimal). Use `--create` to generate archives in a fresh result copy (the slice generator skips completed checkpoints). The four Lean theorems, `FugledeF2.threeWeights`, `FugledeF2.separateParallelLines`, `FugledeF2.disjointLineImages` and `FugledeF2.anchorTwoRows`, cover the Vandermonde implication, separation by a common functional, the disjoint-image count and simultaneous two-row anchoring. All passed the standalone kernel check with only the three standard axioms. Both cardinality exclusions use the paper reductions and exact finite computations outside Lean. [Lean](Check.lean) · Traces · [Verifier](verify.py)

The copied reference tool accepts `p d E.json [B.json]`. With two inputs it checks actual differences by integer dot-product counts. With one input it reports obstructions or searches for a compatible clique. It now implements both new cardinality exclusions and the intermediate 52-point restrictions. Its controls include a tiling Fourier graph, the published order-26 example in dimension four, a perturbed basis, a four-layer input and duplicate coordinates. [Tool](reference/spectral.py) · [Tests](reference/test_spectral.py)

## Reading and priority

The prior results, proofs, referee corrections and generators supplied the background. I used the cached primary full texts for the prime-field definitions and plane bounds of Fallon–Mayeli–Villano §3, the blocking-set and interval arguments in Malikiosis §§4–6, and the projection, moment and four-layer proofs in Ferguson–Iosevich §§8 and 11. I read the arguments used here, including the prior referee's proper quantifier for the largest slice, independent reciprocal charts, and coverage of positive tests. I consulted the Daskalov–Wassermann table and its 38-site example, cross-checked the interval in Braun’s Table 1 and checked Tao's exact prime uncertainty theorem. The proof gives its own minor argument. I skimmed the other prime-specific classifications, Aten et al.'s wider results and the old reference-code controls. I did not audit the full binary and p=11 appendices, the original de Launey paper, or the complete original arc-classification literature. I did not rerun the exclusions at 26, 39, 104 or 117. [Prime uncertainty](https://arxiv.org/abs/math/0308286) · [Arc table](https://epub.uni-bayreuth.de/3394/1/arcs_in_PG_2_13.pdf)

Searches of 2025–26 arXiv-indexed listings, the open web, Lean references and the local lab catalogue used Fuglede, finite vector spaces, rank/dimension three, prime 13, and orders 52 and 78. I located no existing decision of either order. Results for binary spaces, square-free cyclic groups and the 52-site *planar* special-direction question concern different statements. AI-laboratory and preprint claims are unverified here. [Recent prime-field result](https://arxiv.org/abs/2610.30712) · [AI special-direction listing](https://aixiv.online/problems/adriaensen-szonyi-weiner-question-on-sets-with-exactly-k-special-directions)

## For the cross-check

1. Check the common-triple quantifier and the three shears in §3; four block unitaries alone would not give this result.
2. Audit the conditional centroid for three parallel six-secants and its common functional on the *same* pair.
3. Independently enumerate the L=3,4 Boolean quotients including lifts 0→13, the low-height multiset test and the six-abscissa eligibility table.
4. Check that rich normals in opposite spaces annihilate one another exactly where required, that the three marked charts share their time, and that row-centering leaves two fixed nonzero coefficients.
5. Rebuild the six-mask tables from planar sites. Check the eight abscissa labels, 260 words, coordinate ordering and six distinct axes, then replay every certificate. The DRAT verifies consistency of the supplied tables and does not prove their mathematical completeness.
6. Check the moment bound for small pencils at 52, including distinct forced factor lines for parallel-quartet groups. Rebuild the 47 Boolean classes from intercept samples, verify the affine stabilizers in GAP, and check the short Boolean dichotomy in §13 independently of §11.
7. Check the action on the *pair* for the seven enlarged slope masks and the two anchored rows. Compare both direction representations, the sampled positive control and all 329 final DRATs. Check every cardinality and the distinction between external publication, internal review and this submission in §14.

## Tool fixes after the cross-check

The height-eight replay now compares JSON arrays on both sides and reports a manifest mismatch on corruption.
Four translated copies of a planted graph give a mass-52 input to the production projection census. The control recovers the marked mass-one graph, runs the centered profile search and affine reduction, and tries canonical masks before decoding a SAT lift. Both searches use restricted input catalogues.
The 78-point local control reconstructs planted cylindrical projections and runs the production signature, word and join filters at the six-axis threshold.
Regression coverage is in [test_cross_check.py](reference/test_cross_check.py), [test_lift_control.py](reference/test_lift_control.py), [test_join_control.py](reference/test_join_control.py).

The 52 control supplies the vertical mask, plant-derived profile catalogues and the marked translation class. Centering, descent, congruences, inversion and affine classification run on those inputs. The six-six-one chart then goes through production masks, row anchors, slope and pencil tests, SAT decoding and the distinct-abscissas spectral check. The direct lift tests the same chart separately. Exhausting this plant’s degree-eleven coefficient catalogue would visit 13¹² tuples. The actual size-52 census uses different masks of smaller degree.

The 78 control tests signatures on a chosen six-slope mask, reconstructs all 1,716 residue-zero six-line cylinders using one exceptional slope, and runs sectioning, affine tagging, reindexing, DFS and the incidence CNF at six axes. The constant tags leave the indexing permutation untested. The adapted one-slope catalogue runs independently of the planted slice. Production exceptional-mask iteration, coefficient and moment enumeration, rich-line exclusions, and a complete spectral lift lie outside that control.

A second join control uses the unrestricted production word catalogue and all five production signature masks. The DFS finds a two-axis partial join and exhausts thresholds three through five. Kissat and CaDiCaL accept the two-axis formula. The six-axis production formula remains a separate negative replay.

The additional size-13 public-API control supplies only a nonlinear graph, searches unrestricted frequencies and checks all 78 pair differences by direct residue counts. It is a positive for the spectral decision in its own right. The size-52 and size-78 exclusion pipelines have no positive spectral pair at their production cardinalities.

[Seeded spelling and oracle checks](reference/fuzz_spelling.py).

The spectral entry point reduces grid coordinates and parameters to integers before computing directions or running the clique search. The height checks use the same integer conversion.
