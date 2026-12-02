> The twelve-bin uniform threshold is for almost every plate. The separate Fannjiang probability counterexample has failure at least 1/8 against a printed bound of 1/16. The algebraic-input solver can crash. [Independent cross-check](CROSSCHECK.md)

paper proof (unverified)

# When does one downstream plate determine a complex wave?

**Four consecutive complex object pixels can be recovered from one exposure through a binary phase plate.** In the discrete Fresnel relay below, use twelve plate pixels with phases encoded by `002022220020` (0 means 0, 2 means π), and read all twelve intensities. The certificate covers every object, including objects with zeros. Eight bins already suffice for almost every object and almost every continuously sampled phase plate. Twelve is the first bin count at which almost every phase plate works for *every* four-site object. Five sites need exactly sixteen bins for uniform recovery, attained by the binary Fresnel word `0020222200202202`.

The source question comes from Zhang et al. Their three-plane iteration demodulates and propagates candidate waves back to the support. Supplementary Note 1 argues that the ordinary twin and shifted copies spread outside it. The question here is whether two different supported objects can give *exactly* the same labelled data. Iteration speed and convergence are separate questions. Sources checked 2026-11-30. [Zhang et al.](https://doi.org/10.1038/ncomms13367) · [Supplementary Note 1](https://static-content.springer.com/esm/art%3A10.1038%2Fncomms13367/MediaObjects/41467_2016_BFncomms13367_MOESM1233_ESM.pdf)

## Thresholds

Let F be the unitary negative-exponential DFT on n cyclic sites. Record |F* diag(d) F x|² at n labelled bins; taking F instead of F* on output permutes the bins. The support consists of s **known consecutive sites**. For the even-grid Fresnel examples replace the first F by P_jk=exp(πi(j−k)²/n)/√n. This factors as CFC for a diagonal chirp C. The generic phase-plate counts transfer unchanged. A specified binary plate must be checked with the actual chirp included.

| s | Generic object, generic phase plate | Every object, generic phase plate | First uniform ratio n/s |
|---|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 5 | 5 | 5/2 |
| 3 | 6 | 8 | 8/3 |
| 4 | 8 | 12 | 3 |
| 5 | 10 | 16 | 16/5 |
| any s≥6 | **2s**, sharp | n≥s²+1 suffices; additional finite certificates below | exact threshold not derived in general |

For generic amplitude-and-phase plates the generic-object threshold is **2s for every s≥2**, including four bins for two sites. The two-site uniform threshold then also drops to four. The phase-only four-bin failure concerns adjacent sites; antipodal sites can succeed on the same grid. At two sites with a binary Fourier-plane phase plate, seven is the smallest possible grid. All binary words at n=4,5,6 fail, and the dimension bound covers n<4.

The quotient by phase has 2s−1 real parameters including scale. At equality with the measurement count the normalized compact domain maps into Euclidean space of the same dimension with degree zero. Proving sufficiency one bin above that count requires a structured-frame argument. We isolate a reduced, singleton fiber in the complexified rank-one problem by assigning detector zeros to two factors. A contiguous Fourier minor is irreducible and distinguishes one assignment. The borderline n=2s requires a separate complement-minor argument. Within the full phase torus “generic” excludes a proper real algebraic subset. At n=8 through 11 and s=4, open sets of bad plates preclude an almost-every-plate uniform guarantee. Individual eleven-bin uniform designs remain undecided here. [Complete proofs](PROOF.md)

## Plates, conditioning and the smallest 2-D grids

In the following words each digit e denotes i^e, in increasing plate index. All uniform results use exact algebraic certificates. The normalized lower gain is the infimum of ||I(x)−I(y)||₂/||xx*−yy*||_F over inequivalent objects.

| Geometry and support | Uniform single plate | Conditioning |
|---|---|---|
| Fourier, 2 of 4 adjacent | Specify impulse response h=(1,1,i,0)/3, d=DFT(h) with unnormalized forward DFT | Sharp gain √((7−√41)/2)/9 |
| Fourier, 2 of 5 adjacent | `00011` | Sharp gain 0.16030219920896133640 numerically |
| Fourier, 2 of 7 adjacent | binary `0002022` | Sharp gain 0.14285714285714285714 numerically |
| Fourier, 3 of 8 | `12302110` | Nonzero by compactness |
| Fourier, 4 of 12 | `211032132133` | Nonzero by compactness |
| Fourier, 4 of 16 | binary `0220200020000202` | Nonzero by compactness |
| Fresnel, 4 of 12 | binary `002022220020` | Rigorous global lower gain >5.66×10⁻¹², conservative |
| Fresnel, 4 of 16 | binary `2202222220020020` | Full-lift lower gain ≈0.01084925986600234913 |
| Fresnel, 5 of 16 | binary `0020222200202202` | Nonzero by compactness |
| Fourier, 5 of 16 | `3302332321121021` | Nonzero by compactness |
| Fourier, 5 of 25 and 6 of 36 | Four-phase words in reference/certificates.py | Full-lift lower gains ≈0.005845668626 and 0.000001355987 |

The five-site result uses a graded quotient calculation. Through degree seven the dimensions at the sixteen-bin design are 1,9,45,65,45,9,1,0. Singular independently returns affine dimension zero and length 175. The odd-degree lower bound rules out fifteen or fewer measurements for **any** frame in dimension five. Separate witnesses cover every grid size from 16 to 25, followed by the general bound. At six sites the same method certifies 23 and 24 bins. [Independent checker](reference/quotient.py) · [Singular generator](five.py) · [Conca et al., Proposition 5.4](https://arxiv.org/pdf/1312.0158)

For arbitrary s, the separated-interference construction has a **sharp** lower gain of 2/[8(s−1)]² and uses 4Σ_(l=1)^(s−1)(s+l) bins. Its passive plate is the unnormalized DFT of the returned kernel. It gives a direct way to trade detector area for an exactly specified gain. The compact twelve-bin gain bound combines a pivot inverse and the inverse of a degree-five minor coefficient matrix using rigorous ball arithmetic. It does not quantify photon noise, and its sharp value is unknown. [Design generator](reference/designs.py) · [Interval conditioning certificate](conditioning.py)

On the 2×2 product Fourier grid *every* phase-only plate fails for any two-site support. Amplitude freedom suffices, e.g. take the product Fourier transform of h=(1,0,1,1+i)/4 in the unnormalized convention for support {0,1}. Symmetry covers other two-site supports. On 2×3 use t=(1,2,−10,−3,5,4) and d_j=(1+it_j)/(1−it_j). This one plate retrieves all objects on each of the 15 **known** two-site supports and generic objects on each of the 20 known three-site supports; every three-site support has some ambiguous objects. Larger supports on either grid fail the generic lower bound, and one-site supports succeed for any phase plate. On 2×4, word `33023323` works uniformly on the triangle {0,1,4}; on 4×4, `3302332321121021` works uniformly on the square {0,1,4,5}. Indices are zero-based and row-major. These are square cyclic detector results. A detector zero-padding the modulator aperture is a different experiment.

## What transfers, and what survives a shift

- For a **finite, zero-padded** plate and an individual propagated field of affine support rank ≥2 and full bounding box, random phases give irreducibility. The remaining twin survives precisely if its de-masked field lies in the propagated support subspace. Grouping the coordinates into reflection orbits gives a fixed-object, almost-sure necessary and sufficient test in the proof. For a specific realized plate, the factor-flip and subspace test gives the entire polynomial fiber, even when reducible.
- An amplitude aperture with distinct nonzero ordered differences recovers each off-diagonal product of the transmitted field. It works uniformly precisely when the sampled propagator is injective and its range contains at most one coordinate axis. For consecutive support, s+1 suitably placed open holes suffice and are minimal among these apertures. A separate two-basis difference criterion gives the all-size uniform bound for continuous phase distributions.
- In the ideal continuous Fourier relay, a finite grating can encode lateral shears and both interference quadratures in disjoint parts of the detector. The exact ambiguity is a phase function constant along measured nonzero overlaps. A finite set of shears retrieves any field nonzero almost everywhere on its known box. A countable grating with an unbounded detector retrieves every compactly supported L² field in the prescribed box. These are constructed Fourier relays. Ordinary finite-aperture continuous CMI with one arbitrary plate remains outside these theorems.
- An unknown cyclic plate translation gives exactly the union of the registered fibers multiplied by the corresponding phase ramps. In a continuous Fourier relay this holds for every real transverse shift. Even a uniformly injective registered plate therefore loses the ramp when its position is unknown. For translation-invariant Fresnel propagation followed by a far-field readout, a joint physical translation of object and plate is invisible whenever the translated object fits the support.
- In a periodic discrete Fresnel model a nonzero self-imaging distance can make P the identity. Then a reflected twin fits the same symmetric box for every nonvanishing plate, even with complete aperiodic Fourier magnitudes. A distance-uniform interpretation of the proposed lead fails. Independent Bernoulli masks also assign positive probability to constant plates; an almost-sure conclusion cannot ignore those draws.

## Source audit and priority

1. **Fannjiang.** Read the definitions, factor ambiguity, proofs of Theorems 2–6 including the irreducibility appendix of the arXiv paper; checked Theorem 3 and its proof against the journal reprint. The probability in Theorem 2 is over the mask for a *fixed* input. Theorem 4 is a high-probability sector result; tightness is an extra condition for fixing the global phase. **Theorem 3(i) as printed has a counterexample.** On a 2×2 box constrain the two opposite corners of (1,3,4,2) to have phase zero. For every phase mask, its de-masked reflected twin can have those corner values 2 and 1, respectively. The two random phase factors coincide at exchanged points. We give the exact identity and a three-location repair under the same phase-mask setting. No claim is made against all-pixel real or positivity priors. [Journal reprint, Thm 3](https://doi.org/10.1088/0266-5611/28/7/075008) · [arXiv](https://arxiv.org/abs/1110.5097)
2. **Fannjiang–Liao and Chen–Fannjiang.** Read the ER fixed-point hypotheses and convergence propositions, including the factor and projection arguments in the Fannjiang–Liao appendices. Their fixed-point conclusion requires zero padding after modulus projection; the reported small oversampling experiments do not prove generic downstream injectivity. Checked the later Douglas–Rachford paper's Proposition 2.1 and use in Theorem 4.2; skimmed its local convergence analysis. Its one-pattern result uses a sector, and the unconstrained case uses a second pattern. [Fannjiang–Liao](https://arxiv.org/abs/1206.1001) · [Chen–Fannjiang](https://pmc.ncbi.nlm.nih.gov/articles/PMC5869012/)
3. **Maretzke.** Read Theorem 1, the physical specialization, the Fresnel-factor independence proof and the entire proof reducing equality of intensities to the vanishing cross term. The known nonzero reference and nonreal quadratic exponent separate entire functions of exponential type. A homogeneous exit-wave model lacks that calibrated additive term. [Maretzke, Theorem 1 and §§2–4](https://arxiv.org/abs/1409.4794)
4. **CMI experiments.** Read Zhang et al.'s model, methods and the complete ambiguity discussion in Supplementary Note 1; skimmed the experimental figures. Its backpropagated-support illustration gives no quantified exclusion of a twin on a specified subspace. In Ulvestad et al., read the calibration, extended-object reconstruction and methods; the calibration experiment and the extended-object simulation are different results. The authors name MATLAB files; a filename search and the arXiv source endpoint did not yield that code. Zhang et al. offer data on request. No experimental data or code were obtained or audited. Later work includes modulator refinement and calibrated Bragg experiments. [Zhang et al.](https://doi.org/10.1038/ncomms13367) · [Ulvestad et al.](https://arxiv.org/abs/1808.00115) · [Wang et al.](https://doi.org/10.1364/OE.434111) · [Bragg CMI of highly strained nanocrystals](https://doi.org/10.1103/8vrs-hjqm)
5. **Closest structured prior.** Qu–Zhang–Eldar–Wright already study the zero-padded object's magnitude after cyclic convolution. Read their measurement model, distribution and Theorem 3.1; did not audit the concentration inequalities. A Gaussian convolution kernel corresponds to an amplitude-and-phase spectral multiplier. Their fixed-signal recovery probability and polylogarithmic sampling assumptions differ from a sharp finite generic degree or uniform phase-plate certificate. Király–Ehler and Conca et al. give the algebraic background for unrestricted frames. The present argument verifies the restricted circulant family itself. [Qu et al.](https://arxiv.org/abs/1712.00716) · [Király–Ehler](https://arxiv.org/abs/1402.4053) · [Conca et al.](https://doi.org/10.1016/j.acha.2014.06.005)
6. **Search limits.** Searched combinations of “coherent modulation imaging uniqueness”, “convolutional phase retrieval minimal measurements generic circulant”, “phase-only circulant injectivity”, and Fannjiang “two-point” with “symmetric”, “counterexample” and “corrigendum”. Checked formalization search results, local mathlib and the AI-labs catalogue. Found related STFT/WDD and arbitrary-frame work; no duplicate of the split-zero threshold or printed two-point correction surfaced in this search. This is a priority check without an exhaustive citation census. Read the related three-mask and scan-criterion result reports and inspected their lag/minor methods. [Related scan work](../ptychography-scan-criterion/README.md) · [Three masks](../three-masks-four-sites/README.md)

## Replay and software

From the repository root:

```sh
: # Set up the solver tools on PATH before running.
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 lean/capped.sh -m 6G python results/modulator-uniqueness/verify.py
cd lean
./capped.sh -m 12G lake env lean ../results/modulator-uniqueness/Check.lean
```

The Python replay takes about 25 seconds on the shared host and includes exact symbolic identities, all small binary exclusions, finite-field determinant certificates (with a characteristic-zero lifting argument), an independent rigorous interval calculation, tested ambiguity pairs and an 80-decimal simulation. The largest split-fiber replay is s=10,n=20. Tool versions here were SymPy 1.14.0, python-flint 0.9.0, Z3 5.4.1, SciPy 1.18.1 and mpmath 1.3.0. Numerical local Newton solves illustrate measurements; no uniqueness claim rests on those solves. Lean checks `Modulator.twin`, `Modulator.exchanged`, and the exact two-bin downstream example `Modulator.twoSiteAmbiguity`; each prints only propext, Classical.choice and Quot.sound. The general threshold and the interval/algebraic certificates are outside the Lean formalization. [Verifier](verify.py) · [Lean file](Check.lean) · [Running notes](NOTES.md)

In a Python process started in this results directory:

```python
from reference.recovery import analyze, partner
plate = [1 if e == '0' else -1 for e in '002022220020']
r = analyze(12, range(4), 'fresnel', 'inverse_fourier', plate)
assert r.uniform and r.generic
```

`analyze(grid,support,P,Q,plate)` also accepts exact algebraic matrices and a rectangular detector matrix Q. The named relay uses zero-based flattened grid coordinates. Results distinguish generic and uniform verdicts and return a witness pair in support order when constructed. `partner(...,x)` tests a specified input by real algebraic feasibility. The certified transverse pairs are returned as rigorous enclosures of an isolated algebraic pair; `reference.transverse.check(n,digits)` refines them. The symbolic and modular paths use SymPy; the optional algebraic feasibility fallback uses Z3, and transverse enclosures use Arb. A solver timeout yields an undecided field. Algebraic simplification costs are additional to the solver timeout. [Reference implementation](reference/recovery.py) · [Tests](reference/test_recovery.py)

## Independent cross-check checks

1. Re-derive the special projective fiber, its differential, and the passage from one reduced fiber to a generic *actual* object. Check complementary rows **and columns** at n=2s.
2. Check the 16-bin five-site graded quotient against Singular and the unrestricted odd-degree lower bound. Rebuild the n=12 physical binary Fresnel matrix, including chirp, DFT signs and normalization. Verify the 56-column interval certificate and its lower-bound inequality.
3. Check the four-bin Laurent identities and the transverse boxes at n=8–11. The latter exclude an almost-every-plate guarantee; they give no universal eleven-bin impossibility.
4. Compare the exchanged-corner example with the literal wording of published Theorem 3(i). Check both original and alternative phases at the prescribed locations for an arbitrary mask.
5. Check the distinction between cyclic and aperiodic autocorrelations, reflection-orbit independence, the infinite-detector assumptions in the continuous construction, and the support action of a translated plate.

## Tool fixes after the cross-check

SymPy’s expression isolator raised name errors on exact trigonometric and indexed-root transmissions.
The real solver now identifies the specified conjugate among the minimal polynomial’s isolated real roots before passing its rational bounds to Z3.
Regression coverage is in [test_cross_check.py](reference/test_cross_check.py).

Plate, propagation, object, pinhole and frame entries use canonical algebraic real and imaginary parts. Rational components stay rational and minimal polynomials with isolated roots identify irrational components. At an isolated pencil root, polynomial divisibility or coprimality also decides a pivot without computing a second minimal polynomial for the Schur complement. A solver timeout retains its documented unknown result.

[Seeded spelling and oracle checks](reference/fuzz_spelling.py).

The Hermitian lift uses the normalized real and imaginary parts of its entries. A one-entry frame at a nonreal indexed cubic root now gives a positive certificate. Grid dimensions, shifts and lane counts accept exact integer expressions. [Regression tests](reference/test_round3.py).

For a sum of square roots of pairwise coprime positive nonsquare integers, with rational coefficients of the same sign, the scalar converter takes successive quadratic norms and selects the extremal real root. The seven-radical reviewer case has degree 128.
