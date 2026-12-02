> The tomography counts depend on the detector window. The single-axis optimum holds at all sizes, the masked counterexample works for every mask, and the Gaussian exception can already diverge at the detector. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# D9 · Proof gaps in discrete CT, masked phase recovery and spherical orbit recovery

Independent referee review is pending. All three primary tickets have exact witnesses. For the shell paper both constant-shell main theorems admit replacement proofs. For CT the optimal count is established through side 26. For the masked two-view theorem the repair is a necessary-and-sufficient test on the signal and geometry.

## 1. PRF-01 and PRF-02 · Gap confirmed for the defined full projections

Fannjiang's Theorem 5.5 asserts that a joint complex projection determines the volume, up to a prescribed common phase, iff each nonzero transverse frequency sees at least n distinct longitudinal evaluation nodes. The abstract asserts necessity of n views. Section 3 defines the detector on all (2n−1)² intercepts. Its transverse band values are coupled because each longitudinal layer has only n² voxel coefficients. Failure of one longitudinal Vandermonde test does not imply failure of the coupled system. Side two already disproves necessity of (52); side three is the first to disprove the numerical n-view bound. [2022 paper](https://arxiv.org/abs/2112.14726)

| Cube side n | Minimum full-field views |
|---|---:|
| 1 | 1 |
| 2–6 | 2 |
| 7–10 | 3 |
| 11–14 | 4 |
| 15–18 | 5 |
| 19–22 | 6 |
| 23–26 | 7 |

Each upper bound uses one coordinate chart and real slopes of magnitude <1. Each lower bound permits all three charts. The physical detector matrices for the six original designs have ranks 8, 27, 64, 125, 216 and 343, calculated independently of the lead's slice-matrix elimination. For example, slopes (−1/4,1/4) and (−1/2,1/4) determine the 216 complex voxel values at n=6. The general lower bound counts one shared DC; at n=2 two tensor-product layer images necessarily intersect. **Conjecture:** for n≥3 the minimum always equals ceil((n²+n+1)/(4n)). A finite decision procedure for arbitrary n and a proof of the sufficient direction of (52) are in PROOF.md. **All-size theorem for a grid-aligned rotation axis.** If every direction has the form (1,a,0), the exact minimum is ceil((n+1)/2) for every n≥2. For example, at n=6 this geometry requires four views; two oblique views in the preceding design suffice. The proof constructs rational slopes for which a determinant has a unique leading block decomposition, with a Vandermonde factor for each layer. This gives the same all-size upper bound in the unrestricted problem. The count measures noiseless identifiability. Conditioning for these designs has not been estimated.

The related Theorems 5.1 and 5.8 concern *coded intensities*. At n=2 the lead's two integer volumes give projections differing by signs (+,−,+), satisfy (52) for the two designated x-views, and have three noncollinear supports. This holds for every shared mask. A second exact sign pair uses strictly interior slopes (1/2,1/4). The corrected phase-only criterion is a nullspace intersected with the phase torus; an injective complex projection design still needs phase synchronization. For n=2 the tilted projection spills outside the central square. Section 4's assertion of central support conflicts with the actual projection definition. If central support is imposed as an independent admissibility requirement, this particular three-view witness falls outside it. The axial witness below fits even that smaller window.

## 2. PRF-06 · Gap confirmed for almost-sure inverse uniqueness

Theorem 7.2 adds nonzero DC to the earlier reduction and allows two nonparallel snapshots with prescribed translations. Its alternatives are recovery of both unshifted projections up to the same phase or equality of the original shifted snapshots. At side three use the x and y axes with zero translations. Both cross-shaped projections have central column ones at z=±1; their central horizontal rows are (2,1,2) and (1,1,3). Their volume DC is 7. For every mask, both reflected exit waves unmask to a consistent pair of axial projections. Almost surely the candidate differs by more than a common phase. The competitor depends on the mask. Appendix D separates two coefficients with the *same* unordered-pair mask character. [Follow-up paper](https://arxiv.org/abs/2208.04798)

For centered axial twins with the same prefactor, the complete difference subspace consists of odd functions of u supported on z=0. For full-support axial snapshots this also classifies **all** exceptions, even allowing different branch phases. The exceptional locus has complex codimension (n−1)(2n−1)/2 in volume space, so generic axial volumes satisfy the repaired claim. For arbitrary directions, translations, twin choices and relative phases, PROOF.md gives the complete exceptional locus as a finite union of explicit Laurent-coefficient tests. The decisive equation is equality of two outer products in the cokernel of the joint projection matrix. It eliminates both the unknown volume and relative phase. The reference implementation enumerates admissible branches for prescribed registrations and lifts a compatible pair at a fixed mask. Its exact coefficient comparisons assume normalized arithmetic, as for the rational and Gaussian-rational examples here; the criterion for general geometry is stated on paper. A control with an antisymmetric perturbation on a noncentral fiber passes volume consistency and loses the twin. The two-view pair also falls under Corollary 7.3. The later Theorem 10.1 uses only a sufficient field condition. The proof of the later n+1 coded Theorem 10.4 invokes that pairwise corollary; whether its extra views restore uniqueness remains undecided here.

## 3. PRF-03 · Proposition gap confirmed; both main theorems repaired on paper

In Proposition 4.1 the degree-three star rows have exact generic rank min(R,n)+min(R,dim H₂)−1. At n=3,R=4 the rank is six. One extra shell pair suffices generically, and all pairs have rank seven. At n=4,R=9 the corresponding ranks are 12 and 16. Binary-form monomial products and an independent rational Cartesian harmonic projection give the same three-dimensional result. The two row families share a factor in each arm and a product at their intersection. Also, the source uses pairs (1,j) at equal degrees, while the lead's old checker uses diagonal pairs. [Revised preprint, Proposition 4.1 and Theorems 2.1–2.2](https://arxiv.org/abs/2508.02674v2)

For SO(3), specialize the three shells in lower band i to binary monomials of exponents 0,i,2i. All shell pairs together then contain every exponent in the target band. This proves the three-shell result at every bandlimit, including its base cases. For n≥4, split the variables into two groups in the quotient by the radial quadratic. Assign the pure basis monomials in each group to shells. Every target monomial factors into two available lower-band monomials, and the published multiplicity bound covers the construction. This gives the stronger sufficient bound T_(L−1) in PROOF.md, for example 3L−1 shells in dimension five. Nonzero minors give generic real recovery. The authors' reconstruction code already loops over all shell pairs. Neither proof claims a condition number or covers projected cryo-EM data. [Authors' matrix assembly](https://github.com/krshay/orbit-recovery-for-spherical-functions/blob/bc4614312da7070c177fd357c3fa50f818a3aee8/code/construct_linear_system.m)

## Optional tickets

- **PRF-04 · Gap confirmed as printed.** A whole wrap at the origin survives every direction. Theorem 8.1 bounds adjacent differences only for f. With all slopes the integer origin spikes form exactly the ambiguity group. A single specified central value removes it. The finite-scheme repair in PROOF.md states the needed within-chart control explicitly. [Theorem 8.1](https://arxiv.org/abs/2208.04798)
- **PRF-05 · Scope qualification.** The lead would misread the preceding divergent-beam derivation if it claimed a counterexample there. On the literal unrestricted Gaussian reading of Corollary 2 there is an exact exception at Im α₀=1/2. On this hyperplane opposite imaginary perturbations of a real-even normalized reference have identical intensities. Off it, Theorem 1 applies. [Maretzke, Corollary 2 and preceding Gaussian calculation](https://arxiv.org/abs/1409.4794)

## Reproduction and source coverage

From the repository root, with the pinned tools environment:

    lean/capped.sh -m 6G python3 results/proof-gap-audits/verify.py
    lean/capped.sh -m 6G python3 results/proof-gap-audits/verify.py --through 26
    lean/capped.sh -m 6G python3 results/proof-gap-audits/reference/test_reference.py
    (cd lean && ./capped.sh -m 12G lake env lean -j1 ../results/proof-gap-audits/Check.lean)

The standalone Lean arithmetic checks use the following statements.

| Ticket | Kernel-checked statement | Mathematical bridge in PROOF.md |
|---|---|---|
| PRF-01 | `Padded.small_two`, `RankThree.injective`, `Padded.four`, `Padded.five`, `Cert.rightInverse6`, `Cert.rightInverse7` and digit bounds | Finite-field elimination or inverse, lifted by a cyclotomic specialization |
| PRF-02 | `ProofGap.three_signs` | Three labelled spatial projection identities imply equal masked intensities |
| PRF-06 | `Axial.reflected_margins`, `Axial.original_margins`, `Axial.sum_seven`, `Axial.unequal`, `ProofGap.twin_exit` and `ProofGap.twin_distinct` | Realizability of axial marginals, equality of Fourier intensities, almost-sure phase exclusion |
| PRF-03 | `ProofGap.cubic_example` and `BandDesign.covers` | Rank of monomial rows and the all-band SO(3) spanning argument |
| Optional | `ProofGap.central_wrap` and `opposite_quadratures` | Voxel response and normalized detector field, respectively |

The general uniqueness and orbit-recovery proofs are paper arguments. Lean checks the specified finite witnesses and the SO(3) exponent covering. For sides 8–26 the certificates use FLINT only. The quick check includes the six original CT matrices, the sign pair, 64 exact Gaussian-unit mask experiments with every aperiodic autocorrelation lag, symbolic enumeration for the axial witness and control, and the independent harmonic rank tests. The extended run builds dense matrices up to 18,207 × 17,576. Allow roughly fifteen to twenty minutes for the full range on the shared machine. At n=27 the dense matrix and elimination copy alone exceed 6 GiB. Another implementation could go further. The rank certificates use python-flint 0.9.0; SymPy 1.14.0 supplies rational and symbolic arithmetic. The reference count procedure is finite but intended for small inputs. Full case proofs, lift and implementation assumptions are in PROOF.md.

Read on 2026-11-30 from the cached original TeX: the first paper's projection definitions, the full Theorem 5.1 proof and Example 5.4 through Theorem 5.8; the later paper's discrete projection and snapshot definitions, weak-phase pair theorem, Appendix D and Theorem 8.1 proof; the shell paper's harmonic setup, Proposition 4.1 proof and both main theorem proofs; Maretzke's Gaussian specialization, Corollary 2 proof and Theorem 1 injectivity argument. Cross-checked both CT theorem wordings and the later footnote against the author's full manuscripts. Read the shell code's matrix-construction routine in full. Skimmed the numerical implementation discussion, and compared the earlier lead scripts and survey. A cropped n×n detector has a different row bound: m<n cannot determine an unrestricted n³ array from such crops. The published typeset CT text could not be independently retrieved at its DOI. The audit uses the linked arXiv wordings and the [2022 author manuscript](https://arxiv.org/abs/2112.14726) and [2024 author manuscript](https://arxiv.org/abs/2208.04798). The source papers' cited irreducibility and harmonic decomposition results are inputs, not independently formalized here.

Priority searches on 2026-11-30 combined the paper titles with correction, erratum, common line, necessary views, curvature, rank, monomials and Lean formalization. The later Fannjiang paper explicitly acknowledges the earlier zero-DC omission. The shell v2 retains the rank proposition. No matching repair surfaced in this limited search or the local lab/Lean catalogue. Priority is unverified. [First CT article](https://doi.org/10.1088/1361-6420/ac77b0) · [Later CT article](https://arxiv.org/abs/2208.04798) · [Shell version history](https://arxiv.org/abs/2508.02674)

## cross-check checklist

1. Compare the detector domain, central-support sentence and cropped DFT in the first paper. Rebuild one certificate in characteristic zero, check the n=2 tensor intersection, and inspect the leading Vandermonde blocks and axis alignment in the all-size scan proof.
2. Track the fixed-object/random-mask quantifiers, small-window support and permissible translations in Theorem 7.2. Check range consistency and the zero-vector case of the outer-product criterion.
3. Verify quotient multiplication against the stated harmonic projection, the equal-degree shell indices, and both all-bandlimit constructions, including the shell-budget inequalities.
4. Keep the finite and all-angle unwrapping statements distinct. Check the Gaussian detector-plane sign convention and the assumed complex transmission class.

## Tool fixes after the cross-check

Expansion alone rejected a unit multiplier expressed with sine and cosine.
Regression coverage is in [test_cross_check.py](reference/test_cross_check.py).

The fixed-mask fitter normalizes projection and snapshot entries to embedded algebraic scalars. It checks the relative multiplier’s norm and each constraint in exact arithmetic before solving for a volume. Real components use rational values or the identified real root of a minimal polynomial. For generic masks, a Laurent identity requires every algebraic coefficient of its numerator to vanish. Support, axial marginals and elimination pivots use the same scalar policy.

[Seeded spelling and oracle checks](reference/fuzz_spelling.py).

The fixed-mask fit accepts the indexed nonreal roots of a cubic. Axis scans, slope-table lookup and shell construction normalize sizes and degrees before arithmetic, indexing or random sampling. [Regression tests](reference/test_round3.py).

For a sum of square roots of pairwise coprime positive nonsquare integers, with rational coefficients of the same sign, the scalar converter takes successive quadratic norms and selects the extremal real root. The seven-radical reviewer case has degree 128.
