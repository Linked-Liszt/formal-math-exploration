> The two-pixel example is a torus wraparound. Of 12,608 inputs passing the augmented scan screen, 1,472 newly become unique. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# Four exact first tests for coherent X-ray imaging

A two-pixel object suffices to break the oversampling-ratio inference. A pinhole of amplitude two permits a constructive binary decoder even with no blank columns. Five sites suffice for positive twins on a known asymmetric support. In the blind strip test, one interleaved visit resolves every input whose measured frames are pairwise distinct.

[PROOF.md](PROOF.md) gives the arguments, including the reduction that classifies all five-site geometries. [NOTES.md](NOTES.md) gives every detector layout, pinhole placement, minimal support class and blind fibre histogram. All counts use exact arithmetic. The paper arguments and interpretation await independent review. The models assume ideal intensity data; the results establish neither experimental stability nor convergence of an iterative solver.

## 1. Does an oversampling ratio above two preserve uniqueness?

Miao et al., in the review section “The Principle of the Oversampling Method,” explain the ratio as an equation count and explicitly acknowledge its insufficiency for uniqueness. Miao, Kirz and Sayre §1 give the familiar sufficient-information interpretation for an empty region larger than the unknown region. Miao, Sayre and Chapman §2, Eq. (4), define the ratio as total pixels divided by unknown pixels and discuss dependence of the equations. Here every pixel in the bounding window is unknown, including those whose recovered value is zero. The rigorous comparison is Hayes §IV-B, especially Theorem 8 and its proof: for a finitely supported real sequence, a tensor grid with at least 2Nᵢ−1 distinct samples in each dimension recovers full magnitude information. Uniqueness up to trivial associates requires a further factorization condition, for example at most one nonsymmetric irreducible factor. [Review, pp. 160–161](https://www.physics.ucla.edu/research/imaging/Publications/pdf/arbbs_2004_33.pdf) · [Tutorial, p. 1312](https://doi.org/10.1107/S0907444900008970) · [1998 original](https://doi.org/10.1364/JOSAA.15.001662) · [Hayes](https://doi.org/10.1109/TASSP.1982.1163863)

We compared all 70,160 labelled binary images across the four requested boxes and 41 layouts. In a 3×3 box all 512 images are unique from full data up to translation and central inversion. Exactly 64 acquire rivals on a 4×5 detector, including 44 with full 3×3 extent. Both diagonals occupy opposite corners of the box. Each is the sole binary object in its registered full-data fibre, yet folding the signed lags modulo (4,5) makes the two fibres coincide. On the closest tested ratio above two, a 5×5 detector with a 3×4 window (25/12), 835 of 4,096 images acquire rivals. For a square object on a square detector, 3,418 of 65,444 eligible 4×4 images lose uniqueness on a 6×6 grid.

The stronger universal statement has a sharp boundary. For h,w≥2 and detectors at least as large as the window, **every** fully unique binary image keeps its uniqueness exactly when p≥2h−1 and q≥2w−1. Below either bound, some two-point image fails. Even if both rivals must fill the box, the same boundary is sharp: two occupied pixels suffice when p=2h−2 or q=2w−2, and exactly three are needed at every other underpadded layout. This tests uniform preservation on a fixed grid, independently of whether a typical specimen reconstructs.

The usual rule calls for more than two detector samples per unknown object pixel. Two lit pixels on opposite corners of a 3×3 box already give a rival on a 4×5 detector, where the ratio is 20/9.

## 2. How close can a registered pinhole sit?

Mustafi and Latychevskaia §2.2 and §2.3.1, Fig. 1 and Eq. (11), give L>1.5D for a point reference to keep the sideband clear of the object autocorrelation in their geometry. Barmherzig et al. §2.2, Eq. (2.13), prove linear inversion for adjacent n×n object and known reference blocks, an m×m intensity grid with m≥4n−1, and nonzero outer reference entry R(n−1,n−1). In our discrete binary model the design lag sets become disjoint at g=w−1 blank columns. We use all lags when they overlap. [Review](https://www.mdpi.com/2304-6732/10/2/153) · [Referenced deconvolution](https://arxiv.org/html/1901.06453v2#S2.SS2)

All 108,416 object–placement–strength cases agree with an exact boundary independent of box size. With unit reference, the least injective gap is w−1 for every row tested. The smallest collision has two object pixels in a 2×2 window, with pinhole (2,0): the alternatives are {(0,1),(1,1)} and {(0,1),(1,0)}. With amplitude two the least gap is zero for every row, including the two-column overlap at g=w−3. The proof gives a decoder at any known positive amplitude α≠1. It reads lag coefficients starting at the longest one. At each step the two unknown bits contribute one of 0, 1, α and 1+α, so both bits can be read without cropping. Python recovered every amplitude-two input in the census this way.

The usual standoff rule keeps the object copy separate so it can be read directly from one transform. For binary objects at least two rows high, every overlap admits twins at unit reference amplitude, while every other positive reference amplitude recovers every object even with no gap.

## 3. What does an asymmetric support rule out?

Fannjiang and Strohmer §§2.2 and 3 describe support, positivity and ambiguity in phase retrieval. A practical statement of the asymmetric-support prescription appears in *Blind deconvolution and phase retrieval*, ch. 5 §5.7, Fig. 5.33, for iteration stagnating between an object and its reflection. Fienup §2, Fig. 1(a), describes the stronger Fiddy–Brames–Dainty sufficient geometry: support in the depicted rectangle plus its specified isolated off-corner site A, with both A and the rectangle's designated corner B nonzero. The Eisenstein criterion forces irreducibility and uniqueness up to trivial associates. The claim tested here adds universal uniqueness to the elementary observation that central inversion moves an asymmetric support. [Review](https://doi.org/10.1017/S0962492920000069) · [Ch. 5 §5.7](https://ir.canterbury.ac.nz/server/api/core/bitstreams/004f352f-784c-4366-8fa9-05eba7a0c931/content) · [Original criterion](https://doi.org/10.1364/OL.8.000096) · [Fienup §2](https://doi.org/10.1364/JOSA.73.001421)

The direct test covers every support through size five in the 3×4 box and every assignment from {1,2,3} on each eligible support. Of 780 eligible five-site placements, 76 admit rivals. These represent **20 classes** up to translation and central inversion, each with exactly two ambiguous assignments and one colliding pair. An example, written row by row with a dot for a known zero, is

```text
1 3 2       2 3 1
1 2 .       2 1 .
```

The minimum of five holds for arbitrary positive real weights and without a box bound. The computer-assisted classification finds only the shape {0,u,2u,v,v+u} up to translation, with u,v independent. In that order write the amplitudes (a,b,c,d,e). A second positive assignment exists exactly when d≠e and b=ae/d+cd/e. It is unique and equals (ae/d,a+c,cd/e,e,d). This criterion gives a test for any chosen weights on the five-site geometry.

The usual asymmetric-support rule removes the inverted copy of the object. The smallest positive planar counterexample to uniqueness has five sites, with the two rows of weights shown above.

## 4. Does one extra visit repair a blind 60 percent raster?

The JOM review *From Grain Boundaries to Single Defects*, “Ptychographic CDI / Basic Principle and Method,” describes roughly 60% overlap for adequate reconstruction. *Strategies for high-throughput focused-beam ptychography* §2 before Eq. (9) uses the linear convention 1−step/diameter. Bunk et al. report reconstruction quality in PIE experiments and simulations. Fannjiang's rigorous comparison is a different model: §5, Theorem 5.5 in the preprint, assumes a nowhere-zero object on a two-dimensional torus, the block-phase relations, the perturbed scan (40), inequalities (80)–(82), and the gcd condition (83) in each axis. The remaining ambiguities there are scaling and affine phase. [Review](https://doi.org/10.1007/s11837-013-0702-4) · [Beamline design rule](https://journals.iucr.org/s/issues/2017/05/00/fv5071/) · [Bunk et al.](https://doi.org/10.1016/j.ultramic.2007.08.003) · [Perturbed-raster theorem](https://arxiv.org/pdf/1810.00852)

We tested all 16,384 labelled positive length-nine object and length-five probe pairs from {1,2} on all four scans. Visits {0,2,4} have 60% linear overlap. There are 2,176 inputs with rivals having different exit waves, including 1,440 inputs with three distinct measured patterns. On adding visit 1 or visit 3, the same 49 doubletons remain. One is the reciprocal scaling of constant arrays. The other 48 consist exactly of the four period-dividing-two objects paired with each of the 12 unordered nonpalindromic probe/reverse-probe pairs. Measuring all five visits gives the same partition. Among pairwise-distinct measured frames, either one-visit augmentation has 12,608 inputs and every one is unique.

The usual rule recommends about 60 percent overlap for robust reconstruction. In this blind strip test one extra odd visit leaves exactly the global scaling pair and reversals of nonpalindromic probes on constant or alternating objects.

## Reproduce

From the project root, run the two commands sequentially. The first uses the standard library and takes about five seconds on the test machine. Add `--witnesses-only` for a short check of the four examples.

```sh
lean/capped.sh -m 6G python3 results/imaging-rules-first-tests/verify.py
(cd lean && ./capped.sh -m 6G lake env lean -j 2 ../results/imaging-rules-first-tests/Check.lean)
```

[Check.lean](Check.lean) proves `oversamplingWitness`, `diagonalFullFibres`, `pinholeBoundary`, `binaryReferenceInjective`, `asymmetricWitness`, `blindDistinctFrames` and `blindResidual` in namespace `ImagingRules`. The file formalizes the lag certificates and the arbitrary-length induction for every positive real reference amplitude other than one. The Fourier interpretation, geometric classification, projection from the rectangle to an interval and large census counts use the paper argument or Python. All seven axiom reports contain only the allowed foundations.

## Independent cross-check priorities

1. Reproduce the 64 lost images on the 4×5 detector, distinguishing tight source from tight rival.
2. Check the longest-lag normalization and the middle bit of the pinhole decoder.
3. Audit the span-of-coincidences reduction, especially the five-site double-spacing case and the rational weight formula.
4. Independently recover the 49 augmented-scan doubletons from raw labelled lag vectors.
