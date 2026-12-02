> Iwasaki described wavelength-independent Friedel equality. Four-site minimality is model-specific, and the rank reversal compares replacement grids in a discrete model. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# Five exact tests of diffraction and tomography rules

A four-site crystal can lose every Bijvoet difference. A 12-pixel disc can lose injectivity when a three-view scan is replaced by a four-view scan. A seven-pixel object has a distinct twin even with arbitrarily fine Fourier sampling. These are noiseless, single-object examples with fixed measurement conventions. The two optional tests also yielded witnesses.

[PROOF.md](PROOF.md) gives the arguments and coverage. [NOTES.md](NOTES.md) records literature, access limitations and checks as of 2026-11-30. The counts are exhaustive computations pending independent review. [Check.lean](Check.lean) certifies the finite headline witnesses. The geometry-to-matrix and Fourier arguments are on paper. Only condition numbers use floating point.

## 1. Bijvoet differences and absolute structure

Pecharsky and Zavalij, §2.12.2, give the familiar statement that anomalous scatterers in a noncentrosymmetric crystal violate Friedel's law. International Tables A, ch. 1.6 §1.6.5.1.2, interpret a low observed-to-expected ratio statistically. Iwasaki explicitly identified structures with a centrosymmetric diffraction pattern despite anomalous dispersion in 1974. The existence of the exception is established crystallography. [Textbook](https://doi.org/10.1007/b106242) · [International Tables](https://onlinelibrary.wiley.com/iucr/itc/Ac/ch1o6v0001/) · [Iwasaki](https://doi.org/10.1107/S0567739474000386)

Take nonempty disjoint species on the periodic square grid, equal site factors within each species, equal factors at opposite reflections, and nonzero relative imaginary contrast at each non-self-opposite character. For a single untwinned kinematic structure, all differences vanish exactly when the histogram of displacements from B to A is even. One can take A anomalous and B real. The four-site minimum is attained on the quarter grid, in units of one quarter of a cell edge:

| Species | Sites |
|---|---|
| A | (0,0), (0,2) |
| B | (0,1), (2,0) |

All four cross displacements occur once, at (0,1), (0,3), (2,0), (2,2). No inversion preserves both colours. **Four is a global occupancy minimum** under these two-species assumptions, by the singleton argument. In a square plane this particular decoration has a mirror. With triclinic translations the same four fractional sites give a genuinely chiral three-dimensional crystal in P1. In the square-plane census the first example without even a glide reflection has five sites, A = {(0,1),(2,3)}, B = {(0,0),(0,2),(1,0)}. Simply repeating a flat motif normal to its plane would retain a mirror.

| Grid | Occupancies exhausted | Exceptional labelled colourings | First occupancy and count |
|---|---|---:|---|
| 2×2 | 2–4 | 0 | none |
| 3×3 | 2–9 | 288 | 9, all 288 |
| 4×4 | 2–16 | 465,120 | 4, count 384 |
| 5×5 | 2–8 | 4,000 | 7, all 4,000 |

The first test on 3×3 and 4×4 through six sites and on 5×5 through five sites found respectively 0, 9,984 and 0 exceptional cells. [cells.csv](cells.csv) is the classification, one representative per translation and square-point-group orbit, colours distinguished. Bit index is row times grid width plus column. It gives counts by species occupancy, uncoloured inversion symmetry, orientation-reversing symmetry of the decorated square torus, joint periods, and labelled orbit size. Sum the last column for labelled counts. The 384 four-site colourings form six orbits of 64.

The usual rule says that an anomalous species in a crystal without an inversion centre gives unequal Friedel pairs. Four occupied sites already allow every pair to be equal, even in an untwinned chiral crystal.

## 2. Crowther's view count and exact CT rank

Crowther, DeRosier and Klug §6.2 estimate the number of uniformly spaced views needed to sample a Fourier radius with spacing set by object diameter. Jacobsen §1 Eq. (1) and §2 Eq. (3) give the derivation for projection data, diameter D and target full period d. Kak and Slaney ch. 5 §5.1 discuss sampling and aliasing. Finite system-matrix invertibility and stability are already distinguished in the CT literature. [Jacobsen](https://pmc.ncbi.nlm.nih.gov/articles/PMC6410570/) · [Crowther et al.](https://doi.org/10.1098/rspa.1970.0119) · [Kak–Slaney](https://www.slaney.org/pct/pct-toc.html) · [Jørgensen, Sidky and Pan](https://arxiv.org/abs/1109.0629)

Every object is constant on unit square pixels. “Disc” retains entire pixels with centres within radius N/2, giving 4, 9, 12 pixels for N = 2, 3, 4. The square model retains all N². Uniform angles are πj/m, starting at zero. Strip data integrate over width-one detector bins. Line data sample at bin centres. The bin offset δ is measured in pitches. Axis-aligned lines on a seam take the higher-index pixel, including both outer boundaries of the full grid. The square has circumscribing diameter N√2, and d = 2 corresponds to unit pitch.

**First injective view count and numerical condition at that count and the following count.** Each cell is “views (κ here → κ at next m)”. κ is the spectral condition number of the unweighted physical matrix. Infinity marks an exactly singular matrix. Both registrations 1/4 and 3/4 are covered by the middle column.

| Support | Projector | δ = 0 | δ = 1/4 or 3/4 | δ = 1/2 |
|---|---|---|---|---|
| 2×2, both | strip | 3 (2.54 → 2.46) | 3 (3.15 → 3.50) | 3 (10.7 → 11.2) |
| 2×2, both | line | 3 (3.07 → 1.79) | 3 (2.39 → 2.61) | 3 (7.92 → 15.8) |
| 3×3, both | strip | 3 (12.9 → 6.77) | 3 (45.7 → 16.2) | 3 (3146 → 43.8) |
| 3×3, both | line | 3 (39.5 → 6.76) | 3 (29.4 → 16.5) | 4 (7.11 → 10.2) |
| 4×4 square | strip | 5 (128 → 115) | 5 (115 → 126) | 5 (1249 → ∞) |
| 4×4 square | line | 5 (16.6 → 167) | 5 (32.0 → 14.1) | 5 (92.3 → 23.8) |
| 4×4 disc | strip | 5 (9.33 → 8.64) | 3 (209 → ∞) | 5 (294 → 296) |
| 4×4 disc | line | 5 (10.4 → 8.43) | 5 (16.0 → 10.1) | 5 (47.7 → 14.3) |

[tomography.csv](tomography.csv) gives all 480 exact ranks, m = 1,…,10, all offsets, a nonzero minor and a whole kernel basis for each matrix. On the disc with quarter-bin strips, the ranks are 4, 7, 12, 11, 12, 12, 12, 12, 12, 12. The four-view null image in row order is (blanks lie outside the disc):

```text
     1 -1
 -1  0  0  1
  1  0  0 -1
    -1  1
```

The four-view null image is a known type of switching component. Its row, column and both diagonal sums vanish, so even continuous detector coverage at those four angles misses it. [Hajdu–Tijdeman, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/disctom8.pdf)

The angular grids at successive m are rebuilt. Keeping the existing rays and appending a view cannot lower rank. At square half-offset the analogous dip is from 16 at five views to 15 at six. Across the tested counts, stable full rank in the sense of *every subsequent tested m* starts at seven there and at five on the quarter-bin disc. No claim of noise tolerance or attainable resolution follows from a nonzero minor.

Crowther's rule says that resolving a period d across a diameter D takes about πD/d uniformly spaced views. On the smallest tested grid three views determine all four pixels, and on the 12-pixel disc at quarter-bin offset three strip views determine every pixel while four leave an exact ambiguity.

## 3. How often binary Fourier images have a twin

Bendory, Beinert and Eldar §3.6, Theorems 3.21–3.22 and Corollary 3.23, give the measure-zero result for continuous coefficients and full autocorrelation. Hayes classifies the solutions by choices of reciprocal polynomial factors, and Hayes–McClellan establish generic irreducibility in several variables. Integer homometry and examples of homometric polyominoes are well known. A recent CDI methods paper also illustrates the stronger, deterministic reading of oversampling. [Survey](https://arxiv.org/pdf/1705.09590) · [Hayes](https://doi.org/10.1109/TASSP.1982.1163863) · [Rosenblatt–Seymour](https://doi.org/10.1137/0603035) · [Grimm–Baake](https://oro.open.ac.uk/14992/1/hps.pdf) · [SPRING](https://www.nature.com/articles/s41524-025-01661-y)

Each entry counts **labelled input images** with at least one inequivalent binary rival in the same allowed box. Divide by the second column for a uniform-bitmap probability. Unpadded means every frequency of the h×w DFT, with torus shifts and inversion trivial. Oversampled means at least (2h−1)×(2w−1) Cartesian Fourier samples over one period, with ordinary shifts and inversion trivial. Detector axes are fixed. Mirrors and quarter turns are tested as rivals when outside the stated orbit.

| Box | All images | Unpadded ambiguous | Oversampled ambiguous |
|---|---:|---:|---:|
| 2×2 | 16 | 0 | 0 |
| 2×3 | 64 | 0 | 0 |
| 2×4 | 256 | 0 | 0 |
| 2×5 | 1,024 | 100 | 0 |
| 2×6 | 4,096 | 600 | 0 |
| 2×7 | 16,384 | 3,864 | 28 |
| 2×8 | 65,536 | 23,040 | 152 |
| 2×9 | 262,144 | 97,128 | 496 |
| 2×10 | 1,048,576 | 444,180 | 1,496 |
| 3×3 | 512 | 0 | 0 |
| 3×4 | 4,096 | 864 | 0 |
| 3×5 | 32,768 | 4,770 | 36 |
| 3×6 | 262,144 | 126,360 | 212 |
| 3×7 | 2,097,152 | 388,878 | 1,084 |
| 4×4 | 65,536 | 25,408 | 92 |
| 4×5 | 1,048,576 | 409,300 | 776 |

The nine named boxes account for 1,152,848 images per sampling convention. The extended 16 boxes account for 4,908,880. [images.csv](images.csv) splits each count by occupancy, tight extent, affine dimension two, and number of inequivalent orbits in its fibre. A restricted rate uses the labelled denominator for the same restriction. A rival may be anywhere in the specified box. For the torus, tightness and affine dimension describe the displayed input, so translates can contribute to different denominator strata.

In the original nine boxes, 3×5 is the first ambiguous oversampled box by area, with 36 inputs, all at occupancy nine. The extension finds 28 on 2×7, of which eight have seven ones and twenty have nine. The minimum occupancy across all extended boxes is six, first reached on 4×4 with eight six-site inputs. For example, the two rows below are one seven-site pair. Equal signed-difference multisets prove equality on the entire continuous frequency plane.

```text
1101001        1001011
1100010        1000110
```

The usual rule says that almost every two-dimensional object is determined by its oversampled Fourier magnitudes up to the familiar symmetries. Among genuinely two-dimensional rectangular boxes ordered by area, the first binary twins appear on 2×5 without padding and on 2×7 with full oversampling.

## 4a. What a thresholded Patterson map loses

Nakasako et al., “Phase-retrieval algorithm”, describe estimating a support constraint from the autocorrelation. For positive objects its nonzero lags are exactly the occupied differences. Fienup, Crimmins and Holsztynski discuss multiple solutions and special recoverable cases, including the continuous centrally symmetric convex solution A/2 for a symmetric convex difference body A, Eq. (16). General nonuniqueness of support-from-support is known. [Review](https://pmc.ncbi.nlm.nih.gov/articles/PMC7242594/) · [Original](https://doi.org/10.1364/JOSA.72.000610)

In the union of the 4×4 and 3×5 box families there are 1,192 two-dimensional lattice-convex shapes up to translations and central inversion. The data consisting of occupancy and nonzero lags give 1,110 fibres. In 74 fibres the full count vector distinguishes shapes. The minimum box is 3×3 and the minimum occupancy anywhere in this range is seven. Rows show the witness; lag (0,2) occurs twice on the left and once on the right. [support.csv](support.csv)

```text
111       110
111       111
010       110
```

The usual rule says that the nonzero region of a Patterson map helps estimate the object's support. Two seven-site convex lattice shapes on 3×3 have the same occupancy and the same nonzero region, and counting one horizontal displacement distinguishes them.

## 4b. Sampled Tuy plane score and cone-beam rank

The axial CT review §2 states the plane-intersection criterion. Tuy §1, conditions (i)–(iii), and §2 prove inversion for a bounded exterior continuous source curve with a transverse intersection for every object point and plane normal, complete ray data and regularity on the density. Wu et al. §2 discuss finite angular completeness figures of merit. We tested the specified worst squared sine over eight voxel centres and thirteen unoriented normals. This is a sampled angle score for a discrete source set. [Review](https://doi.org/10.1002/mp.13095) · [Tuy](https://engineering.purdue.edu/~bouman/ece637/notes/pdf2/Tuy-1983.pdf) · [Wu et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC10246836/)

All 4,095 nonempty source subsets and both detectors are in [cone.csv](cone.csv). The 2×2 detector gives 4,008 full-rank scans; all 4,095 see every voxel. The 3×3 gives 3,951 full-rank scans; in every case its rank equals its number of seen voxels. Changing detectors changes full-rank status for 163 subsets, including 53 for which both see all eight voxels. Across the 69 observed (source count, score) combinations, five contain both rank-deficient and full-rank 2×2 scans.

With the 2×2 detector, sources (4,0,0) and (0,4,0) have rank six. Replace (4,0,0) by (4,3,0) and the rank is eight. Both scores are exactly 32/51 and both scans see every voxel. For a same-source example, the opposite axial pair ±(4,0,0) scores 49/51 and gives ranks four and eight on the two detectors. No one-source scan reaches rank eight in this family.

The usual rule says that every plane through the object must meet the source path for Tuy's complete-data construction. Two views already give the same sampled plane score and different answers to whether all eight voxel values can be recovered.

## Reproduction and cross-check checks

From the repository root, run the following commands. The short verifier uses only Python's standard library. The full comparison also runs without NumPy unless numerical conditioning is requested with `--conditioning`. The short check took 0.11 seconds here. Reproducing all tables with conditioning took about 48 seconds and 586 MiB peak resident memory.

```sh
lean/capped.sh -m 6G python3 -B results/diffraction-rules-first-tests/verify.py
lean/capped.sh -m 6G python3 -B results/diffraction-rules-first-tests/reproduce.py .scratch/diffraction-rules-first-tests/replay
(cd lean && ./capped.sh -m 6G env LEAN_NUM_THREADS=1 lake env lean -j1 ../results/diffraction-rules-first-tests/Check.lean)
```

**Independent referee priorities**

1. Check detector registration, boundary rays, and the sign and scaling of the strip-area formula. Reconstruct the 12×12 minor and the four-view null image.
2. Check the primitive translation lattice in the chiral realization and the singleton lower bound. Distinguish square-plane mirrors from three-dimensional crystal symmetries.
3. Recount labelled binary inputs, particularly the periodized equivalence and its orbit-dependent tightness. Check the 2×7 reciprocal factor and all smaller genuinely planar rectangles.
4. Check the hull test and the coordinate ordering in the cone-beam score and ray matrices. Audit the limits of the source claims before making any priority claim.
