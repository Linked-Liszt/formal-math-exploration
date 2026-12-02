> Three fixed phase anchors give almost-sure uniqueness, with exceptional masks even when six phases are supplied. The downstream probability corrections preserve the independent calibrated two-mask result. [Independent cross-check](CROSSCHECK.md)

paper proof (unverified)

# Which phase measurements remove the twin of a randomly illuminated object?

**Two known nonzero phase pixels p,q suffice almost surely exactly when the point reflection through their midpoint places some of the true support outside the allowed region. Three distinct known nonzero phase pixels always suffice.** This is a fixed-object theorem for one calibrated object-plane mask, a support of affine rank at least two, and an oversampled, noiseless, labelled Fourier pattern. It gives a direct placement rule for phase fiducials. On a full rectangular support choose two pixels whose midpoint differs from the box center. The object magnitudes can all be equal.

Fannjiang's journal Theorem 3(i) asserts almost-sure uniqueness up to phase under a two-point countable phase prior. Theorem 4(i) gives failure probability at most the number of box pixels times the fractional sector width to the floor of half the nonzero count. The earlier repository referee established failures of both. This run gives the geometry test, exact sector probabilities and their downstream consequences. It uses the paper's fixed-object irreducibility theorem and grid (4), with 2L−1 frequencies for an axis of length L. [Journal reprint](https://doi.org/10.1088/0266-5611/28/7/075008) · [Earlier referee report](../modulator-uniqueness/CROSSCHECK.md)

## Results

* **Countable priors.** Each anchor must be nonzero in a competitor. It may have its own countable set of allowed phases containing the true phase. With zero or one anchor, enumerate translations and point inversions that fit and cover the anchor. Uniqueness holds iff the identity is the only candidate. With two anchors only their exchanged pair can survive. Requiring an exact known support filters placements further. The zero-versus-one failure probabilities hold for independent continuously distributed phases, also with independent positive random amplitudes. The proof also treats unspecified phase sites as a finite union.
* **Sector priors.** Zeros can be admitted on constrained sites. Under independent uniform mask phases, group the nonzero constrained phases of each inversion by exchanged pair or fixed point. A translation gives one group per pixel. For width w<1/2 in turns, each group contributes an arc length ℓ=w−d, where d is the circular distance of the two object phases (zero for a single phase). A negative length rules out the placement. Otherwise the probability that k≥1 groups admit one common rotation is the sum over i of the product of every length except ℓᵢ. An empty group list always passes. For larger widths, including antipodal phases, the proof gives exact finite evaluation and a sharp phase-independent bound. Tight true support extents leave only the centered inversion, even for sparsely occupied boxes.
* **All placements and widths.** Theorem C gives an exact joint probability by partitioning the original mask-phase cube. Two different placement events can coincide. A 2×4 example gives total 3/4 from three alternatives of probability 1/2 each. The faster almost-sure decision test only needs the geometry and the within-group offsets. The software also supports a tight-sector prior requiring *every competitor* to attain both endpoints, and an exact joint calculation for independent uniform mask subarcs. Arbitrary independent atomless laws enter through their mass on explicitly defined cells.
* **The tight 2×2 witness.** At sector width π/4 its failure probability is **exactly 1/8**, including when every competitor must attain both endpoints. Changing only the four true phases can give 0 or 1/4 with an ordinary sector prior. No correction based solely on the width and number of nonzero pixels can be exact for every object. The proof gives a usable all-pixel upper bound at any sparsity and conditions under which the printed number still bounds failure.
* **Mechanism.** Fixing a phase at an anchor chooses a rotation that depends on the mask. At its exchanged partner the mask contributes the very same random phase sum. Under a sector prior the admissible rotation is an intersection of randomly shifted arcs, one per independent group. The printed proof estimates containment for a rotation chosen in advance.
* **Downstream.** The numerical estimate fails in the three requested restatements. The sector-feasible twin is itself an ER and a DR fixed point in the respective coordinates. The notes give the corrected probability event, distinguish local convergence, identify a further restatement in Fannjiang–Liao (2013) Proposition 2, and trace the single-projection estimate through the 3D tomography results. A separate uncertain-mask witness violates both main quantitative theorems of the 2013 paper. For δ=1/16 its event has probability 1/8 for an admissible calibration and 1/12 with independent uniform calibration errors. Two **exactly calibrated**, independent phase masks retain almost-sure uniqueness. [Proofs and witnesses](PROOF.md) · [Theorem-by-theorem source audit](NOTES.md)

The mathematical classification and volume formula are paper proofs awaiting independent review. No conjectural step or floating-point inference enters the reported probabilities. Rank-one supports, pure sign masks, noise, stability and arbitrary mask errors require other analyses. The treatment of projection tomography states explicitly which prior applies to a projected array and which would have to hold throughout the continuous interpolant. The simultaneous many-direction tomography claim was not independently resolved.

## Exact checks

| Box | Rank ≥2 supports | Nonzero phase-anchor subsets across supports | Nonidentity placement matrices | Sector restrictions checked |
|---|---:|---:|---:|---:|
| 2×2 | 5 | 48 | 5 | 144 |
| 2×3 | 40 | 640 | 60 | 2,496 |
| 3×2 | 40 | 640 | 60 | 2,496 |
| 3×3 | 458 | 19,456 | 818 | 74,880 |
| 2×2×2 | 219 | 6,432 | 279 | 21,024 |

The alternative enumerator maps one source anchor to every possible target. It constructs actual integer mask exponents and certifies rank by elimination modulo 3. The support counts also follow by deleting the empty, singleton, pair and collinear triple sets from the box power set (there are eight collinear triples on 3×3). The last column tests every occupied subset for every placement at widths 1/4, 1/2 and 3/4 using one endpoint-labelled object per width. An independent anchor and open-arc test checks the grouped positivity formula. Separately, 1,024 exact angular-cell checks cover every binary endpoint assignment and every subset on the full 2×2 square at four widths. These checks validate the character and sector arguments. They do not enumerate continuous-valued objects or independently prove generic irreducibility.

Two independent Gröbner eliminations use the full autocorrelation equations on a square. For masked entries (1,2,3,4i), requiring the top two phases to be zero and the first value positive gives a singleton. For masked entries (1,2i,3,0), requiring the first pixel occupied gives a singleton modulo global phase. Other tests compare full Laurent intensities in symbolic masks, check exact cyclotomic lags for an amplitude-and-phase translate, exercise wide sectors, and reject rank-one input. All passed. The standalone Lean checks are **Illumination.twinLag** (every lag, arbitrary finite support), **Illumination.exchange** (common rotation on an exchanged pair), **Illumination.triangle** (unit-scalar uniqueness from the isolated lag equations), and **Illumination.adjacentSquare** (the positive-anchor full-square example from four complex lags). The standalone file compiled under Lean 4.37.0-rc1. The axioms printed are subsets of propext, Classical.choice and Quot.sound. The probabilistic theorems are outside the Lean file.

From the repository root, using the existing toolchain and no installation:

```sh
scratch="$PWD/.scratch/random-illumination-corrected"
mkdir -p "$scratch"
lean/capped.sh -m 6G env TMPDIR="$scratch" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 \
  python3 results/random-illumination-corrected/verify.py
(cd lean && ./capped.sh -m 12G env TMPDIR="$scratch" LEAN_NUM_THREADS=2 \
  lake env lean ../results/random-illumination-corrected/Check.lean)
```

The Python replay, including 12 reference tests, finished in 1.23 seconds locally with SymPy 1.14.0. The reference uses exact fractions for radii and phases in turns, and SymPy for lattice bases and independent checks. Joint volume integration can grow exponentially; the yes/no tests do not perform that integration. [Verifier](verify.py) · [Lean](Check.lean) · [API and tests](reference/test_illumination.py)

From this result directory:

```python
from fractions import Fraction as Q
from reference.illumination import phase_unique, sector_unique, partner
from reference.joint import failure_probability

shape = (2, 2)
pixels = [(0,0), (0,1), (1,0), (1,1)]
f = dict(zip(pixels, [(1,0), (3,0), (4,0), (2,Q(1,8))]))
mask = dict(zip(pixels, [(1,0), (1,Q(1,11)), (1,0), (1,0)]))
assert phase_unique(shape, f, pixels[:2])
assert not sector_unique(shape, f, pixels, 0, Q(1,8))
assert failure_probability(shape, f, pixels, 0, Q(1,8)) == Q(1,8)
g = partner(shape, f, mask, pixels, sector=(0,Q(1,8)))
assert g[pixels[0]] == (2,0)
```

Object keys are occupied coordinates. By default competitors may occupy the whole box; pass exact_support=True to supply the same support as an additional prior. For sectors, require_nonzero=True overrides zero admission and tight=True enforces endpoint attainment. partner returns a constructed inequivalent object or None if no translated/reflected candidate passes for that mask. On exceptional reducible masks there can be further factor flips. For the countable-prior decision no list is needed. For an actual mask the constructor defaults to the true singleton phases and accepts explicit finite allowed lists. This also constructs the almost-sure surviving exchanged pair for any larger countable lists containing the true phases. Arbitrary infinite membership predicates are not decidable from a list prefix.

## Sources, reading depth and priority

On 2026-11-30 I read the supplied earlier report, its proof and review, and the lead including its addendum. The lead's initial transfer statement predates the referee correction. For the primary 2012 journal reprint I read the grid and definitions, Theorems 1–6, their ambiguity and phase-prior arguments, and the irreducibility appendix. I used the full journal text already extracted locally. Numerical reconstruction exhibits were skimmed. In the later papers I read the statements, cited proofs and dependency passages itemized in NOTES, including Fannjiang–Liao's ER Appendix B, both uncertain-mask uniqueness appendices, the Chen–Fannjiang fixed-point proof, the survey's source attribution, and the tomography one-projection and phase-alignment argument. I used the typeset Chen–Fannjiang proof and checked the deposited manuscript text through NCBI BioC. I read the published ER and object-projection MATLAB functions. I did not reproduce the imaging simulations or read the full numerical sections, unrelated convergence proofs, all software, or every citing article. The publisher version of the 3D tomography article was not independently compared line by line against the author's journal-version file. ER code · Projection code

Priority searches used the original title and author with “two-point”, “sector”, “exchange”, “conjugate inversion”, “phase-uncertain mask”, “correction”, “erratum”, “counterexample”, and “Lean formalization”, as well as fixed-point, survey and tomography citation searches. The local mathlib and AI-lab catalogue search found no matching formalization. The random-circle spacing formula itself is classical. No published correction with these phase-anchor and sector criteria surfaced in the bounded searches. This is not a priority claim. [Original paper](https://arxiv.org/abs/1110.5097) · [Circle-covering literature](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Covering-the-circle-by-random-arcs.pdf)

## cross-check checklist

1. Re-derive the two-site converse with unequal true phases, a loose box, zeros, and equal magnitudes. Check both the rank hypothesis and the placement of the whole support.
2. Verify short-arc intersections, two pinned rotations, antipodal offsets, and the distinction between endpoint tightness of the true object and a constraint on each competitor.
3. Rebuild the joint character matrices for the 2×4 controls (7/8 and 3/4). Check the integer basis and the simplex splitting with zero normals, boundary coincidences, and a nonuniform mask law.
4. Compare published fixed-point proofs and tie conventions. Check the uncertain-mask calibration, the deterministic second-mask nondegeneracy, and the independent-error calculation. Check the quantifier on (56) in the tomography application.
5. Replay Python and Lean and confirm the formal theorem scopes. The sector volumes, uncertain-mask bounds and downstream interpretations need a mathematical referee.

## Tool fixes after the cross-check

Wide-sector bin enumeration could overflow on large denominators. An incomplete mask-law map could succeed on one branch and fail on another.
Wide sectors now use the closed-semicircle shortcut or exact integration over relative orbit centers. Supplied mask laws must cover every pixel before any placement is tested.
Regression coverage is in [test_cross_check.py](reference/test_cross_check.py).

Every supplied mask law is converted to an exact rational start and length before placement, including laws on inactive pixels. Error messages identify the pixel. Phase, radius, width and affine-volume inputs use rational arithmetic, including binary64 values at their stored rational value.

[Seeded spelling and oracle checks](reference/fuzz_spelling.py).

Rational mask starts and lengths accept FLINT integers and fractions. Coordinate keys and dimensions are converted before looking up phases or constructing placements. [Regression tests](reference/test_round3.py).
