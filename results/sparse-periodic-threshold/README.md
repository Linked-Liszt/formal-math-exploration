> Four atoms works with physical complex genericity. Literal holomorphic genericity already fails at three atoms. The cube-root random regime is sufficient and the prime-period extension is conjectural. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# Sparse periodic phase retrieval depends on the sites

**Four atoms is the sharp uniform guarantee.** At every period, under the authors’ strict hypothesis D>k, every support with k≤4 gives generic recovery even when the sites are unknown. For every exact k≥5 there are arbitrarily dilute eligible supports with generic same-support twins, as well as recoverable supports at the same N and k. This holds for real weights and for complex weights generic in their real and imaginary parts. The four-site proof exhausts abstract edge labels and orientations at two primes, independently of N. [All-period proof](PROOF.md#sharp-uniform-atom-count-threshold-independent-of-period)

**Even the support can be generically unidentifiable.** For real weights, the first counterexample to Bendory–Edidin's **support-recovery Conjecture 4.8** under its strict lag hypothesis occurs at **18 sites and eight atoms**, in lexicographic order by period and sparsity. Three-site cosets can exchange which one contains a vacancy. The ambiguity persists on an open set of positive weights. At **18 sites and nine atoms**, two supports each determine their own generic weights uniquely, yet a rational transformation transfers the weights between the supports without changing a single intensity. The nine-atom result holds at every period 6q with q≥3. The eight-atom result holds at every period 3q with q≥6, including arbitrarily large odd periods. The constructions work for physical complex weights too.

The source fixes a support S and quantifies over generic *weights*. Its hypothesis counts distinct cyclic differences modulo sign, including zero, and requires D>k. Journal 4.7 asks for the entire sparse signal, 4.8 for its support and 4.11 for the weights on prescribed sites. The original conjecture is stronger than a claim about most randomly chosen supports. The earlier run had already refuted 4.7 and 4.11 at (10,5). Its same-support twins leave 4.8 untouched. [Bendory–Edidin, §§4.2–4.3 and appendices](https://arxiv.org/html/2002.10081) · [Journal](https://doi.org/10.1137/20M132136X) · [Earlier reviewed result](../sparse-periodic-phase-retrieval/CROSSCHECK.md)

## What changes the answer

* **Moving a vacancy.** In period 18 use blocks (0,6,12), (1,7,13), (3,9,15). Put (0,9,12), (14,5,2), (3,3,3) on them, respectively. Exchange the first two weight profiles. The new vacancy is in a dihedrally inequivalent position. Reflect each block about its mean to produce the displayed twin. Varying a common Fourier phase moves the vacancy for an open neighborhood of inputs. A two-prime exhaustion together with the earlier census establishes the real minimum.
* **Knowing the sites can settle the inverse problem.** For N=6q, fully occupy the six multiples of q. In the next coset take sites 1+qj with j in {0,1,3} or {0,1,4}. There are ten folded lags for nine weights. Reversing the three-site polynomial changes its phase. The full coset can absorb that change at every subgroup frequency. On either prescribed support, a frequency-by-frequency quadratic and an exact rank calculation recover the partial block and hence the full block.
* **Odd periods also have same-support twins.** For N=hq with h≥2, q≥5, fully occupy residues 0 and 2 modulo q and put a singleton at 1. Reflect only their coset means about residue 1. This gives eligible positive twins at (15,7) and at arbitrarily small densities through odd periods with h=3. Real and complex constructions are given in the proof.
* **The full difference multiset is insufficient.** At (16,6), {0,1,2,5,8,10} and {0,1,3,4,9,11} have identical difference multiplicities at each labelled lag. The first has a generic same-support real twin. The second gives generic real recovery even among all six-sparse competitors. A separate pair at the same size and lag count shows that a trivial dihedral stabilizer is also insufficient.
* **Collisions can be tolerated.** Let e be the number of unordered site pairs minus the number of distinct nonzero folded distances. If k≥3e+4 then generic recovery holds even with unknown sites, over both fields. The individually matched edges still contain a triangle at every site. Starting from one triangle, two measured chords at a time locate each remaining site. For a uniformly chosen support this gives high-probability generic recovery when k=o(N^{1/3}). For prescribed sites a connected nonbipartite graph of isolated pair products suffices. Powers-of-two supports give successes at the same large (N,k) as the nine-atom failures.
* **Corrected conjecture.** At prime N, D>k suffices for generic recovery against all k-sparse competitors over the reals and for physical-complex genericity. Every eligible prime-order class through 23 passes, including all 8,373 eligible affine classes at period 23. The unrestricted prime statement remains conjectural. For arbitrary periods we give a necessary-and-sufficient semialgebraic rank criterion using midpoints and linear systems. Its cell decomposition can be expensive. A simple combinatorial characterization and a sharp random-support transition remain unresolved. [Arguments and conventions](PROOF.md)

## Reading a table entry

Through N=24 the four main columns decide all 153,381 affine classes (743,199 dihedral classes, representing 33,554,430 support instances). The [full table](supports.csv) has one row per affine support class, every k from zero through N. The four main columns give the answer for real and complex weights, known sites and unknown sites. Unknown sites allow every rival of sparsity **at most** k, including special weights. A multiplier by a unit only relabels a whole instance. Fixed-data equivalence uses shifts, a global sign or phase and (conjugate) reflection as appropriate. The dihedral-class count tells how many distinct dihedral shapes a row represents.

| Code | Meaning |
|---|---|
| small, prior-yes, rank | Generic uniqueness by elementary argument, earlier result, or exact rank certificate |
| prior-no | Failure established by the earlier result |
| dimension, parity, charts, slice | Failure by dimension, regular-value parity, an exact regular pair, or parity on a compressed affine slice |
| mean-reflection, channel, odd-parity, filter | Same-support failure by the indicated subgroup construction |
| cross-filter | Failure on a dihedrally inequivalent support, with known-support uniqueness in that row |
| ? | Unresolved |

Physical-complex genericity excludes a proper real algebraic set in real and imaginary coordinates. The supplementary hol_known and hol_unknown columns use the source's literal **holomorphic** Zariski topology. Both are complete through N=9. At larger periods their yes/no entries are certified and question marks denote an incomplete classification. At period nine, {0,1,3,4} admits holomorphic generic recovery on the prescribed sites by two-variable polynomial factorization, yet a smooth incidence with a different support precludes holomorphic generic recovery when the sites are unknown. Under this literal topology every atom count k≥3 admits arbitrarily dilute strictly eligible failures. For example, {0,1,3} at period six is physically generically identifiable, but an antipodal relative-phase constraint gives a holomorphically dense set of twins. Likewise, a negative real verdict can disprove holomorphic generic uniqueness even if physical-complex uniqueness holds. Negative entries exclude a generic-uniqueness theorem. They need not assert ambiguity at almost every real input.

## What a diffraction experiment can establish

These statements concern an ideal one-dimensional periodic grid, independently variable scattering weights and labelled noiseless intensities at all reciprocal sites. Here the number of atoms and sampling density alone cannot guarantee the structure. For a candidate support, the known-site column tests whether fitting the weights is identifiable. The unknown-site column tests whether complete diffraction data also identify the arrangement. For at most four atoms, if more than k folded bins are visible, the support satisfies the hypothesis and generic recovery follows. The positive vacancy example gives two distinct arrangements even before noise or incomplete sampling. Repeated chemical species, angle-dependent form factors and a three-dimensional crystal impose different constraints.

## What was read and checked

Checked 2026-11-30. I read the full proofs in the accessible 2020 v2 manuscript, including the dimension and arithmetic-progression arguments, the incidence and degree calculations, the generic group-element rank argument and Appendices B–E. I used the authors' four-site tables and their explicit ineligible (8,4) twin. I inspected their public MATLAB repository at d27b987. The figure scripts count differences or reconstruct by RRR. It contains no Macaulay2 table generator. The SIAM site presented a browser challenge to the earlier direct fetch. The arXiv full text and the earlier referee's typeset-to-HTML numbering crosswalk supplied the statements. I read the earlier run's mathematical arguments, table, referee report and verification code. [Primary text](https://arxiv.org/html/2002.10081) · [Authors' code](https://github.com/TamirBendory/crystallographicPR/tree/d27b9870022bae99268c5b2f368c69ab91acacf4)

I checked the **relevant sections of the full texts** of the following later papers, skimming material outside this inverse problem. Bendory–Edidin repeat the coordinate claim and give an incidence Conjecture 1 that the nine-site graph also refutes. Bendory–Mickelin–Singer (§2), Bendory–Khoo–Kileel–Mickelin–Singer (§1.4), and Bendory–Edidin–Gonzalez (introduction) use strict or inclusive half-density shorthand. The related MRA, cryo-EM and finite-alphabet theorems have additional hypotheses. [Notices manuscript](https://arxiv.org/html/2203.02774) · [Sparse MRA](https://arxiv.org/html/2109.11656) · [Cryo-EM with sparsity](https://arxiv.org/html/2209.10531) · [Finite alphabets](https://arxiv.org/html/2301.10647)

Bendory–Edidin–Mickelin give collision-free orthogonal-group bounds and a real generic-weight success result in §3 and §4.2. Ghosh–Rigollet §1.4.2 states a local result. Ranieri et al. §IV use aperiodic turnpike geometry, including a six-point exception for positions. Edidin–Suresh's generic-basis theorem and the Bendory–Dym–Edidin–Suresh transversality result vary the prior. Their proofs do not imply fixed-coordinate recovery. [Beltway](https://arxiv.org/html/2402.03787) · [Ghosh–Rigollet](https://arxiv.org/html/2106.12996) · [Ranieri et al.](https://arxiv.org/html/1308.3058) · [Generic basis](https://arxiv.org/html/2307.06835) · [Transversality](https://arxiv.org/html/2405.04354)

Priority searches combined “crystallographic phase retrieval,” “Conjecture 4.8,” fixed support, prime cyclic, counterexample, generic weights, homometric supports, subgroup, and convolution. I checked the repository's AI-lab catalogue and searched local mathlib for phase retrieval. Reciprocal-factor reversal is classical. The specific contributions claimed here are its generic dominance between two eligible coordinate support spaces, the vacancy mechanism, minimality and prescribed-site comparison. I found no earlier statement of these conclusions in the screened material. Historical priority is unverified. [Classical factor homometry](https://epubs.siam.org/doi/10.1137/0603035)

## Reproduction

From the repository root, use the installed tools environment. Python 3.12, NumPy, python-flint 0.9.0 and SymPy implement exact arithmetic. Random seeds only choose candidate nonzero minors. Each period and prime is a separate checkpoint. Use a fresh directory for a clean replay. The independent checker uses characteristic zero and Burnside orbit counts for every listed period. Its --witness-only mode uses the Python standard library to compute exact Fourier intensities in cyclotomic rings at periods 8, 10, 15 and 18. The optional example replay constructs 615 nontrivial tabulated obstruction instances and checks their autocorrelations directly. This full verifier took 4.9 seconds on the run machine. No floating-point fibre count enters a result.

    export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
    d=.scratch/sparse-periodic-threshold/replay
    r=results/sparse-periodic-threshold
    mkdir -p "$d"
    for n in $(seq 1 24); do
      for p in 65537 1000003; do
        lean/capped.sh -m 6G python3 "$r/generate.py" "$n" "$d/$n-$p.csv" --prime "$p"
      done
    done
    lean/capped.sh -m 6G python3 "$r/assemble.py" "$d" 24 "$d/supports.csv"
    cmp "$d/supports.csv" "$r/supports.csv"
    lean/capped.sh -m 6G python3 "$r/four_sites.py"
    lean/capped.sh -m 6G python3 "$r/four_complex.py"
    lean/capped.sh -m 6G python3 "$r/verify.py" --examples
    lean/capped.sh -m 6G python3 "$r/support_minimum.py"
    lean/capped.sh -m 6G python3 "$r/reference/test_recovery.py"
    (cd lean && ./capped.sh -m 12G lake env lean ../results/sparse-periodic-threshold/Check.lean)

[Reference implementation](reference/recovery.py) provides analyze(N,S,field,known), returning the decision and an exact example pair on failure. classify_support returns only True, False or None. example returns just the pair. The two outputs are a constructed input and a rival. A failure of generic uniqueness need not give a rival for each specified weight vector. coset_reflection and reverse_block transform supplied weights when their hypotheses hold and vacancy_twins returns the explicit positive family. Outside the table only the implemented all-period criteria apply. The separately supplied decision_formula.py (z3-solver for SMT-LIB export) emits an exact quantified sentence for any ordered support pair, including the literal holomorphic convention. Its general elimination cost can be high. The tests include the authors' eight-site formula, the earlier ten-site pair, the odd-period witness, the different-support families, complex conjugation, and deliberately corrupted data. [Tests](reference/test_recovery.py)

## cross-check priorities

1. Audit the all-period four-site reduction, especially the two impossible diameter pairs, signed edge orientations and the intrinsic orbit count. Check Conjecture 4.8 against the two inequivalent supports, both projections of the vacancy incidence, and the dense-open six-site filter.
2. Recompute the six-frequency deletion minors and the path-product argument establishing prescribed-site uniqueness.
3. Audit the real (18,8) minimum, especially the antipodal quotient exclusions and the imported real pair checks through period 12.
4. Verify degree parity on the stabilizer quotient, specialization of tangent normals, and the corank-one dual-hypersurface shortcut. Confirm that a multiplier is never used as a fixed-data symmetry.
5. Replay the four-way table at both primes, check both projections of the six holomorphic charts and the parallelogram factorization, and rerun the reference tests and the three pairs of Lean witness theorems and the folded-lag bisector lemmas.

## Tool fixes after the cross-check

The intrinsic-orbit comparison tried to choose a nonzero pivot in the zero signal.
It now checks the zero orbit directly before enumerating translations and reflections.
Regression coverage is in [test_cross_check.py](reference/test_cross_check.py).

For concrete weighted signals the intrinsic-motion comparison normalizes both vectors before choosing a pivot. Products and proportionality residuals use exact algebraic components identified by rational values or isolated minimal-polynomial roots.

[Seeded spelling and oracle checks](reference/fuzz_spelling.py).

Cyclic correlations accept indexed complex cubic roots. Divisors, within-block indices, vacancies and site lists use exact integer conversion before choosing a coset or allocating a vector. [Regression tests](reference/test_round3.py).

For a sum of square roots of pairwise coprime positive nonsquare integers, with rational coefficients of the same sign, the scalar converter takes successive quadratic norms and selects the extremal real root. The seven-radical reviewer case has degree 128.
