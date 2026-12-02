> The independent-set argument needs the published erratum, whose additional hypothesis holds. The historical distance-test implementation cannot be inferred from the printed condition. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# Inverse problems, first exact tests

## 1. Barrett et al., Conjecture 5.5

**The published conjecture fails on exactly one graph up to isomorphism through eight vertices.** For n≥3 and at most n−2 missing edges it predicts q=3 when the missing-edge graph is a double star plus one isolate, and q=2 otherwise. On K₅ with the edges of a triangle removed, q=3. The three independent vertices would require three nonzero mutually orthogonal vectors in a two-dimensional space. The lower bound has been in the literature since at least 2013, and the exact value follows from Fallat–Mojallal's 2022 complete-split theorem. The priority search found no published notice connecting this value to Conjecture 5.5. [Conjecture, journal p. 160](https://journals.uwyo.edu/index.php/ela/article/download/9443/7389/28681) · [Earlier obstruction, Theorem 4.4](https://journals.uwyo.edu/index.php/ela/article/download/1293/1293/) · [Complete-split theorem](https://doi.org/10.1016/j.laa.2022.02.001)

The corrected statement for **3≤n≤8** adds triangle plus two isolates to the list of exceptions. The published bipartite results and 49 exact rational certificates cover all other cases. The same correction at arbitrary order is conjectural. PROOF.md also derives an arbitrary-order sufficient case from Nguyen's preprint lemmas. A network with this five-vertex coupling pattern requires at least three spectral levels under any real symmetric choice of allowed couplings.

## 2. Bandeira et al., Conjecture 4.17

For one homogeneous signal with S≥2 Fourier shells, F≥2 angular band limit, uniform rotations and equatorial projections, the conjecture predicts generic recovery up to a finite list of orbits with moments through degree three. The paper proves the positive result for 2≤F≤6 and reports floating-point evidence through F=10 for S=2. Our two-shell exact ranks for F=6,7,8,9,10,11,12 are **93, 123, 157, 195, 237, 283, 333**. Each equals the dimension modulo rotations. The nonzero minors at F=7 and 11 have determinants 51009 and 45631 modulo 65537. This establishes the generic list guarantee through F=12, extending to more shells by Proposition 4.15. List size and noise stability remain undetermined. [Primary source, revised §4.6](https://arxiv.org/html/1712.10163#S4.SS6)

## 3. Boutin–Kemper, §2 grid experiment

On the **6×6 grid, 8,594 of 58,905** four-site sets (14.59%) have a noncongruent real planar competitor. Equation (1.5) literally fails on **35,583** (60.41%). Screening out every repeated length as in the authors' reported control gives **41,441** failures (70.35%). Among the 21,920 sets with six distinct lengths, both failure tests and true ambiguity select the same 4,456 sets (20.33%). PROOF.md gives the full results for every grid side from four through seven. These fractions weight input subsets equally and allow competitors anywhere in the plane. Theorem 1.3 assumes at least five sites. [Authors' §2 and test (1.5)](https://graphics.stanford.edu/courses/cs468-08-fall/pdf/BK.pdf)

## 4a. Dulio–Gardner–Peri, §2.6

For seven lattice centers with no three collinear and specimens avoiding every line joining two centers, there are **no collisions on 6×6 or 7×7**, even among arbitrary binary sets. Both centers and specimens must lie in the stated square. The full-plane question remains open in this work. The chapter's four-center Figure 2.1 control was replayed. The six-center dodecagon coordinates were unavailable for a direct replay. [2007 chapter](https://re.public.polimi.it/handle/11311/551780)

## 4b. Fallat–Mojallal, eight-vertex table, row 10

**q(01001001)=4**, by a paper exclusion and an explicit integer realization with spectrum {−2,0,2,7}. In any three-level realization of a universal vertex bordering two leaves and a nonempty graph, the middle eigenvectors vanish at the universal vertex. The outer border of row 10 would require a fully nonzero middle eigenvector at the inner border. The proof covers an infinite family, and includes the published three-level bordering control for row 17. [Original table](https://arxiv.org/abs/2110.10143) · [Row 17, Example 3.2](https://arxiv.org/html/2609.10623#S3)

## Reproduction

From the result directory, run the first command with standard Python 3. The full replay took about 65 seconds and 190 MiB on this machine. It needs NumPy and the adjacent scripts and certificate files. Use ordinary Python with assertions enabled. From the repository root the final command checks the standalone Lean file.

```sh
../../lean/capped.sh -m 6G python3 -B verify.py
../../lean/capped.sh -m 6G env OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B verify.py --all
(cd lean && ./capped.sh -m 6G lake env lean -j2 ../results/inverse-problems-first-tests/Check.lean)
```

[PROOF.md](PROOF.md) contains the arguments, certificate interpretation and exact coverage. [NOTES.md](NOTES.md) records source versions and priority checks. [Check.lean](Check.lean) proves FirstTests.atLeastThree, splitWitness, missingCount and missingNotBipartite for item 1 and repeatedPass for the literal grid-test control. All five print only propext, Classical.choice and Quot.sound. The other claims have exact Python checks or paper proofs as indicated above. Coordinator review is pending.

## First independent checks

1. Compare the complement bar and exception in the journal statement to the Lean support predicate, then verify the rational contraction bound in the 49 positive boxes.
2. Derive the equatorial weight and Haar integration independently before replaying the ranks.
3. Distinguish (1.5) from the repeated-length screen, and allow off-grid real competitors.
4. Check the two nested leaf arguments and the support-pruning rule for seven point sources.
