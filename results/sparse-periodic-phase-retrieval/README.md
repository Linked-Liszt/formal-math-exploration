> Minimality at (10,5) requires more folded differences than sites. Credit the earlier (8,4) example outside this hypothesis. The complex minimum depends on topology and some auxiliary seeds have only a positive sum. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# 1. Sparse periodic phase retrieval

**The first real failure is N=10, k=5.** On sites {0,1,2,5,7}, in that order, the positive integer weights **(2,4,6,8,10)** and **(5,4,3,11,7)** have identical periodic autocorrelations. The second vector has a weight of 5, so even a signed permutation cannot relate them. A support-preserving involution gives this ambiguity on a nonempty Zariski open set. The same five-site construction works at **every even N≥10**, including arbitrarily low density.

**The literal complex conjecture first fails at N=6, k=3.** On {0,1,3}, the weights (3,10,4i) and (6,5,8i) illustrate an ambiguity on a holomorphically Zariski-dense, measure-zero set. Section 4.3.1 defines genericity using polynomials over the coefficient field itself. Under the commonly used alternative of generic real and imaginary parts, the first complex failure is (10,5). The complete complex column below uses this latter convention. [Proof of the distinction](PROOF.md#first-failure-for-the-sources-literal-complex-zariski-topology)

For a k-site support S, let D be its set of distinct differences modulo sign, including zero. The source conjectures that if |D|>k, a generic signal on S is determined among k-sparse signals by its squared Fourier magnitudes. The symmetries are shifts, global sign and reflection over the reals, or shifts, global phase and conjugate reflection over the complexes. The test here allows every competitor of sparsity at most k. Preprint Conjectures 9 and 13 fail; Conjecture 10 on competing supports passes every equal-size eligible pair through N=12 in the real model. The later generic-basis theorem has a different hypothesis. [Bendory–Edidin, §4.3](https://arxiv.org/html/2002.10081#S4.SS3) · [SIAM publication](https://doi.org/10.1137/20M132136X) · [Edidin–Suresh](https://doi.org/10.1016/j.acha.2026.101888)

The enumeration covers 305 dihedral classes, 192 eligible. It decides same-support generic uniqueness on **every class**, including those outside the hypothesis. Every one of the 23 unordered inequivalent pairs with identical difference multiplicities is distinguishable for generic weights over both fields. Under each tabulated convention, for each eligible input marked unique, all competing supports of at most that size are excluded, including competitors that could cancel an extra lag. The table entries below are counts in **increasing k starting at 1**. [All representatives, multiplicity vectors and verdicts](NOTES.md#complete-support-catalog) · [Proof](PROOF.md)

| N | Eligible counts by k | Inequivalent homometric pairs by k | Eligible same-support failures (real / complex) |
|---:|---|---|---|
| 4 | 0,0 | 0,0 | 0 / 0 |
| 5 | 0,0 | 0,0 | 0 / 0 |
| 6 | 0,0,1 | 0,0,0 | 0 / 0 |
| 7 | 0,0,1 | 0,0,0 | 0 / 0 |
| 8 | 0,0,2,4 | 0,0,0,1 | 0 / 0 |
| 9 | 0,0,3,7 | 0,0,0,0 | 0 / 0 |
| 10 | 0,0,4,11,12 | 0,0,0,0,3 | 2 / 2 at k=5 |
| 11 | 0,0,5,15,21 | 0,0,0,0,0 | 0 / 0 |
| 12 | 0,0,7,22,34,43 | 0,0,0,1,3,15 | 1 / 1 at k=5; 3 / 2 at k=6 |

The source's four-site conclusions at orders eight and nine survive independent rational rank checks. Its preprint Table 4 lists a signed stabilizer size of six at {0,1,3,6} modulo nine; direct enumeration gives two. This matters because a component living over special inputs can contribute to the degree of the full incidence without giving generic rivals. The new checks work with generic fibres. The source's N=100 table gives random-support timings. [Tables 1–5 and Examples 12–15](https://arxiv.org/html/2002.10081#S4.SS3)

For an ideal periodic diffraction benchmark, the integer twins test whether reconstruction software reports a unique answer when complete intensity data permit two positive profiles even at known sites. The support catalogue also supplies cases for which generic uniqueness does hold.

# 2. Signed grid TV at cutoff two

**The least separation is three grid steps** (3/8 of a period). At separation two the even and odd four-spike indicators are distinct minimizers with the same measurements. At separation three there are at most two spikes. The four dual polynomials in the proof cover both relative signs at distances three and four; every off-support inequality is strict. This treats exact Fourier modes −2 through 2 on eight fixed sites. [Proof and certificates](PROOF.md#2-signed-tv-on-the-eight-site-fourier-grid) · [Candès–Fernandez-Granda, §1.4 and §2.1](https://arxiv.org/abs/1203.5871)

# 3. Seven-by-seven Hermitian three-paving

**The sharp constant exceeds 0.6871841.** The Gaussian-integer witness has operator norm <10,000,000 and all 35 principal triples have norm >6,871,841. Every three-paving contains one of these triples. This certifies a lower bound consistent with the authors’ numerical 0.6872; the exact optimum remains undetermined. [AIM Problem 5.5(a)](https://aimath.org/WWN/kadisonsinger/Pavingtext.pdf) · [Authors’ numerical table](https://homepages.uc.edu/~schmiddr/PavingTable.htm)

## Reproduction

From the repository root run the standard-library verifier. The rational replay takes about 11 seconds on this machine. Omitting the flag uses faster modular minor certificates. Add `--catalog` to print the full support catalog. Use `--witness` for just the sparse twins. The Lean kernel checks `SparsePeriodic.family_equal`, `generic_exclusion`, `open_nonempty`, `witness_outside`, `SparseHermitian.twin_six`, and `SparseTV.strict_duals`. All print only propext, Classical.choice and Quot.sound. The classification and paving bound await independent referee review.

    lean/capped.sh -m 6G python3 results/sparse-periodic-phase-retrieval/verify.py --rational
    cd lean
    ./capped.sh -m 12G lake env lean ../results/sparse-periodic-phase-retrieval/Check.lean

## cross-check checks

1. Check the source's folded-lag condition, the support-preserving involution, and the polynomial excluding all intrinsic motions.
2. Audit the generic tangent-space and projective rank bounds, especially their specialization and the complex phase quotient. Recheck the order-nine stabilizer against the source table.
3. Substitute the TV polynomials on the eight sites. Recompute the paving witness’s Hermitian minors.
