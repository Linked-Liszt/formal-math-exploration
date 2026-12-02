> The five-site example needs fixed measurement labels. At seven sites on the prime square the example hides weights on known sites. Punctured lines hide sites. The one-dimensional prime-period question and sharp random exponent remain open. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# Sparse periodic diffraction on product grids

**Four atoms is the sharp uniform guarantee for identification of the occupied sites, in both the real and physical complex models.** Five positive atoms on a 2 by 4 grid can hide which sites are occupied. Real weights are generically identifiable through four atoms. Complex weights can already fail at three atoms on known sites. These thresholds apply in each of ranks two and three.

Bendory–Edidin explicitly formulate the finite abelian group problem in Appendix E, equation (23) and Conjectures 27–29 of the arXiv HTML. They count vector differences modulo simultaneous negation, including zero, with the strict hypothesis $D>k$. They ask for the full sparse signal, support alone and weights on a prescribed support, respectively. Here the intensities are noiseless and labelled at every reciprocal grid site. Genericity is in the independently variable weights on each fixed support. All positive unknown-site results allow arbitrary competitors of sparsity **at most** $k$, including exceptional cancellations. [Primary source](https://arxiv.org/html/2002.10081) · [Earlier cyclic result and referee corrections](../sparse-periodic-threshold/CROSSCHECK.md)

| Guarantee through atom count under $D>k$ | Real | Physical complex | Literal holomorphic genericity |
|---|---:|---:|---:|
| Occupied sites up to translation and simultaneous inversion | 4 | 4 | 2 |
| Weights on known sites, up to intrinsic symmetries | 4 | 2 | 2 |
| Entire signal among all at-most-$k$ rivals | 4 | 2 | 2 |

A threshold of two is vacuous under the strict hypothesis. For physical complex weights, generic excludes a proper real algebraic set in the real and imaginary parts. The stronger holomorphic convention allows exclusion only by complex polynomials in the weights themselves.

**Exact small-support exceptions.** In any finite abelian group every eligible triple or tetrad identifies its sites generically in the real and physical complex models. For known complex weights let $m$ count directed differences including zero and $h$ count distinct nonzero self-inverse labels. Failure occurs precisely when $h\ge2$ and $m\le2k-1$. The triple lies in a Klein four coset. The failing tetrads are an affine basis of an elementary eight-group or two disjoint pairs of distinct involution directions in a $C_2\times C_4$ coset with seven directed differences. On every other eligible triple and tetrad the entire signal is generically identifiable. The proof uses the previously reviewed abstract four-edge-color tests and new exact fibre tests in three model groups. [Proof and classification](PROOF.md)

**Five-site support failure.** In row-major order on $C_2\times C_4$, the two positive-on-support vectors $(7,7,3,5,10,0,0,0)$ and $(10,7,0,5,7,0,3,0)$ give exactly the same data, with $D=6$. The empty antipodal pair stays fixed and the singleton changes pairs. An explicit formula continues this exchange through a neighborhood of real inputs. The source support identifies its own generic real weights. A separate physical complex rank-eight chart proves open ambiguity between the same masks. On six and seven atoms, two masks in the rank-two group $C_2^2\times C_3$ have different row occupancies and the same full-dimensional local data. Exact rational Jacobians verify both branches. Together with the eight-site vacancy and the full cyclic row plus an asymmetric triple at every $k\ge9$, this gives support failures at **every exact $k\ge5$** in both ranks and both physical fields.

**Odd prime grids.** Five by five already fails with prescribed sites: a full line and a pair on the next line have $k=7,D=8$. Reversing the pair and filtering the full line gives an exact twin for generic weights. The construction works for every odd prime $p\ge5$. On the 3 by 3 by 3 grid, a vacancy moves between three parallel three-point blocks over a noncollinear quotient triangle, with $k=8,D=11$.

**Even excluding every complete affine line does not rescue the conjecture.** For prime $p\ge7$, occupy rows 0, 1 and 3 with one hole in each. The support spans the plane, has no translation period, contains no coset of a nontrivial proper subgroup, and has $D=(7p+1)/2>3p-3=k$. Start with all three holes in column zero. In the respective rows put weight two at columns 1, 2 and 3, and one at every other occupied site. Reflection about each row mean moves the three holes by different amounts, preserving every labelled intensity. An invertible sine/cosine derivative proves the ambiguity persists on a positive open set, for real weights and on a complex neighborhood for physical complex weights. Known-site recovery also fails by a torus parity argument. On elementary 2-groups the exact real criterion is different: generic sites are always recovered, and generic weights are recovered exactly when the translation stabilizer of the support has size at most two. [Subgroup arguments](PROOF.md)

## Exhaustive computations and limits

| Grid | Exhaustive range | Prescribed-site result for real and physical complex weights |
|---|---|---|
| $C_3^2$ | All eligible sizes, through 4 | All 3 eligible affine classes recover, including against unknown-site rivals |
| $C_5^2$ | All eligible sizes, through 12 | 1,648 recover, 4 have constructive generic failures |
| $C_3^3$ | All eligible sizes, through 13 | 494 recover, 9 have constructive generic failures |
| $C_7^2$ | All sizes through 6 | All 217 eligible classes recover on known sites; failures proved separately at 9 and 18 sites |
| Rank-two groups of order at most 36 | Every eligible support through 4 sites | Complete three-way small-support theorem above |

The GAP table has 874 affine rows, 721 eligible. It also includes all eligible sizes at orders through 12 in the noncyclic rank-two grids, all of $C_2^3$, and through five sites in $C_2^2\times C_4$. The four columns distinguish known weights from support alone; the full-signal verdict is their conjunction. There are four rows with unresolved cells, representing two support-only cases in two isomorphic presentations in the extended ranges. Every eligible support in every noncyclic group of order below **12** is fully decided (the largest such group has order nine). In $C_2^3$ all eligible real inputs recover generically; complex weights fail for every eligible size, complex sites recover through four and can fail at five, six and seven. At seven all equal-size masks are translates, and the rival can be smaller. The product $C_2^2\times C_3$ is also covered in its isomorphic $C_2\times C_6$ presentation. [Small-group table](small.csv) · [Prime-grid table](prime.csv)

Prime-grid orbit completion beyond four sites certifies the **known-site** columns. A positive diagonal test alone gives no unknown-site verdict. A full all-sizes support-only and full-signal classification on the larger grids remains unfinished. At $p=7$, the 24-site layer alone has at least 639,833,407 affine orbits by orbit size; it was not enumerated. The subgroup avoidance conjecture is false as stated with either a trivial stabilizer or the stronger exclusion of all complete nontrivial cosets. A complete structural classification on arbitrary groups and a sharp random transition remain unresolved.

## Random occupancy and a practical grid

For fixed $d$, a uniform $k$-subset of $(\mathbb Z/N)^d$ admits generic recovery with unknown sites with probability tending to one if $k=o(N^{d/3})$. The proof tolerates repeated labels and controls involutions separately. Thus the sufficient side-length exponent is $2/3$ in 2-D and $1$ in 3-D. Merely excluding every collision gives $d/4$. The finite bound uses the total number of grid sites and also applies to rectangular cells.

CCP4 gives a crystallographic map example sampled on a $40\times80\times40$ unit-cell grid; at ten uniformly random occupied grid points, our finite bound gives **over 99.2%** probability that generic weights and sites are identifiable from complete noiseless labelled intensities. Applying that number to a real structure requires a model for its positions, repeated atomic scattering factors and measured Fourier coverage. [CCP4 example](https://www.ccp4.ac.uk/html/zeroed.html)

## Reference tool and reproduction

From reference/ call `analyze([2,4], [(0,0),(0,1),(0,2),(0,3),(1,0)], [7,7,3,5,10])`. It reports $D$, collision excess, known-site and support-only verdicts, their joint status, the applicable tests and an exact rival for supplied weights when found. The example returns the five-site exchange above. Use `field='complex'` for Gaussian rational input. The singleton-edge odd-cycle certificate gives an unconditional prescribed-site guarantee on nonzero weights. Tables use generic verdicts. A generic failure can coexist with uniqueness at a particular input. Fast transforms use rational arithmetic; the exact solver can express nonrational coordinates by isolated real algebraic roots. `complete_witness=False` selects only fast constructions. The general decomposition can be prohibitively expensive; direct checks only exercised tiny residual fibres. [Tool](reference/recovery.py) · [Exact fallback](reference/exact.py) · [Tests](reference/test_recovery.py)

Run from the repository root, in order. The main independent verifier uses standard-library rational arithmetic (under one second here); it checks every displayed witness at every lag, disproves all intrinsic motions for it, checks the physical chart and the orbit-size totals, and compares 339 overlapping eligible cyclic rows via the Chinese remainder theorem without redoing a cyclic census. The reference tests independently evaluate constructed twins in all thirteen failing prime-table classes. The Lean file checks both components of every Klein-triangle autocorrelation and proves inequivalence by a magnitude mismatch. `KleinTriangle.equal_data` and `KleinTriangle.different_magnitude` use only propext, Classical.choice and Quot.sound. The same standalone check proves the real five-site equalities and inequivalent masks in FiveSites.equal_data and FiveSites.inequivalent_sites.

```bash
r=results/sparse-periodic-higher-dim
d="$PWD/.scratch/sparse-periodic-higher-dim"
mkdir -p "$d/reps" "$d/prime"
job() {
  lean/capped.sh -m 6G env TMPDIR="$d" OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 \
    PATH="$PWD/.tools/mamba/envs/solvers/bin:$PATH" "$@"
}
job python3 "$r/verify.py"
job python3 "$r/reference/analyze.py" '[2,4]' '[[0,0],[0,1],[0,2],[0,3],[1,0]]' --weights '[7,7,3,5,10]'
job python3 "$r/reference/test_recovery.py"
(cd lean && ./capped.sh -m 12G env TMPDIR="$d" lake env lean -j2 "../$r/Check.lean")
job gap -q -b -c "outdir:=\"$d/reps\";; Read(\"$r/orbits.g\");"
job python3 "$r/census.py" "$d/reps" > "$d/small.csv"
cmp "$d/small.csv" "$r/small.csv"
for spec in '3 3 13' '5 2 12' '7 2 6'; do
  job python3 "$r/prime_orbits.py" "$d/prime" $spec
done
```

For a fresh prime replay use a new empty subdirectory under the run scratch directory. The prime generator checkpoints one file per grid and cardinality. prime.csv concatenates these in filename order, with p,d prefixed. GAP 4.16, pynauty 2.8.8.1, python-flint 0.9.0, Singular 4.4.1 and SymPy 1.14.0 were used. Modular specialization proves lower bounds on matrix rank. Fibre upper bounds require the separate normal-kernel and Hilbert-function argument in PROOF.md. No stochastic fibre counts enter the result.

## Sources and priority

Checked November 30, 2026 (local date). I read Appendix E of the primary manuscript in full, including its definitions and all three conjectures, and consulted its fixed-support, dimension, incidence and generic group-element arguments in §§4–5 and appendices. I used the repository's archived HTML/text, both previous results' mathematical arguments, cyclic certificates and referee reports, and inspected the authors' archived MATLAB figure code. I did not independently re-audit every line of the two cyclic codebases or the full SIAM typeset text; I relied on the reviewed abstract test output rather than replaying the one-dimensional census. The paper’s HTML has apparent dropped minus signs or support subscripts in Appendix E; equation (23), the stated group action on subsets and §4 fix the conventions. [Primary text](https://arxiv.org/html/2002.10081) · [Journal](https://doi.org/10.1137/20M132136X) · [Figure code](https://github.com/TamirBendory/crystallographicPR/tree/d27b9870022bae99268c5b2f368c69ab91acacf4)

Priority searches combined the title and “finite abelian groups”, “higher dimensions”, “generic weights”, “subgroup”, “counterexample”, “support”, “Lean” and the authors’ names. The relevant later statements have different hypotheses: Bendory–Edidin–Gonzalez §6.1 discusses finite alphabets over general groups; Edidin–Suresh moves the sparsifying basis. Ghosh–Rigollet §1.4 gives local information; Bendory–Edidin–Mickelin study a beltway model, and Edidin–Katz use third-degree invariants. I checked relevant passages or abstracts and the existing referee’s source crosswalk, rather than reading all these later papers in full. No source screened established the product-grid thresholds or the punctured-line vacancy theorem. Historical priority is unverified. The cube-root scale and odd-cycle recovery criterion have antecedents discussed by the cyclic referee. [Finite alphabets](https://arxiv.org/html/2301.10647) · [Generic basis](https://arxiv.org/html/2307.06835) · [Ghosh–Rigollet](https://arxiv.org/html/2106.12996) · [Beltway](https://arxiv.org/html/2402.03787) · [Edidin–Katz](https://arxiv.org/html/2408.09599)

## cross-check priorities

1. Check the two real residual colors at a shared vertex and transfer of the directed single-involution certificate. Audit the multi-involution reduction to three model groups and generic orbit counts.
2. Check both five-site real branches, the support inequivalence in the four-point quotient, and the physical complex rank-eight submersions at the common seed.
3. For the punctured-line pair, check positivity, coset avoidance, the sine and shifted-cosine derivative blocks at both sets of holes, and parity modulo global phase on known sites.
4. Reproduce the GAP and nauty orbits and the specialized homogeneous fibre bounds, especially full source rank before excluding cancellations. Recheck the thirteen constructive negative prime-grid rows and the order-nine completeness boundary.
5. Audit the missing-edge budget when a special rival hides an involution singleton, and the two-anchor step on a group with multiple involutions. Distinguish a sufficient random scale from a sharp transition.
6. Replay the direct rational verifier, Lean axioms, and malformed-input and exact-root tests. Assess cost before attempting general cylindrical decomposition on large masks.

## Tool fixes after the cross-check

A transposed product group could miss the five-site construction and the table lookup.
The analyzer now permutes the axes with the factors before classification and returns witness coordinates in the caller’s order.
Regression coverage is in [test_cross_check.py](reference/test_cross_check.py).

The analyzer normalizes weights before the Gaussian-rational input check. The intrinsic-motion and witness tests reduce algebraic real and imaginary components to rationals or isolated roots of minimal polynomials. The CAD fallback uses that policy for the sign of an algebraic sample.

[Seeded spelling and oracle checks](reference/fuzz_spelling.py).

The orbit comparator, transformations and CAD entry point normalize residue keys and weights before comparing supports. Labelled-data equivalence uses translations, conjugate reversal and global phase. A change of group coordinates transports lag labels. [Regression tests](reference/test_round3.py).

For a sum of square roots of pairwise coprime positive nonsquare integers, with rational coefficients of the same sign, the scalar converter takes successive quadratic norms and selects the extremal real root. The seven-radical reviewer case has degree 128.
