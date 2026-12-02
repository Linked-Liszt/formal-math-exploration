> Rational half-rank realization is the design contribution. The decoder also needs the constant coefficient at degree one. The Vinzant control hardcodes the diagonal and the complex dimension-eight upper endpoint rests on an unreplayed manuscript. [Independent cross-check](CROSSCHECK.md)

witness found (unverified)

# Ten rank-three projection energies suffice in real dimension six

**Ten is optimal.** The projections have rational entries. More generally, for every even $n\ge4$, $2n-2$ projections onto $n/2$-dimensional real subspaces suffice, with a direct noiseless decoder. The known lower bound for arbitrary symmetric forms matches this construction throughout $n=2^a+2$, $a\ge1$. This answers dimension six of Cahill–Casazza–Peterson–Woodland Problem 5.1, which asks for the minimum number of subspaces whose projection norms recover every real vector up to sign. Edidin's generic result previously gave eleven in dimension six. The ten-hyperplane question in dimension six remains separate. [CCPW](https://arxiv.org/abs/1305.6226) · [Edidin, Theorems 1.1 and 1.4](https://arxiv.org/abs/1506.00674) · [Wang–Xu, Theorem 5.1](https://arxiv.org/abs/1605.08034)

A real six-mode signal is encoded as three complex coefficients of a polynomial $p$. Each detector reading pools the squared amplitudes of three orthogonal real channels. The ten energies determine the coefficients of $p(z)^2-3\|p\|^2z$ by linear inversion. The highest coefficients of this polynomial recover $p$ up to its unavoidable sign. This gives a calibrated mathematical measurement scheme; noise tolerance and a beamline realization remain to be assessed.

**Ten also is the minimum for signed Hermitian forms on $\mathbb C^4$.** Xu's Problem 4.3 concerns all vectors, with unknown norm. The earlier lead missed Wang–Xu's explicit extension of the upper bound in the proof of Theorem 5.2 to $d>2$, which gives $16-3-2-1=10$. The ten nonidentity Pauli words of Ma et al., Eq. (3), give a short independent certificate even with the norm omitted. The lower bound follows from nonembedding of $\mathbb{CP}^3$ in $\mathbb R^8$ after radial normalization of the output. This is a correction to the lead and an explicit realization of the bound. The signed kernel contains a rank-two positive semidefinite matrix. The certificate proves exactly the required inertia exclusion. Nine linear observables on known-unit-norm states, or ten positive outcomes for unknown norms, remain separate questions. [Wang–Xu, proof of Theorem 5.2](https://archive.ymsc.tsinghua.edu.cn/pacm_download/360/9155-PR-min_rev_17.pdf) · [Ma et al., Theorem 1](https://arxiv.org/abs/1601.05379) · [HMW, Theorem 6 and Fig. 3](https://arxiv.org/abs/1109.5478)

## Frontier

All columns count real scalar readings, on every signal with unknown norm. Projection rank may vary. Intervals are bounds supported by the indicated sources. A dagger marks reliance on a subsequent repository manuscript for the rank-one endpoint; its topology and large certificates have not been independently reproduced here.

| Dimension | Real rank one | Real projections | Real symmetric | Complex Hermitian | Complex rank one |
|---:|---:|---:|---:|---:|---:|
| 2 | 3 | 3 | 2 | 3 | 4 |
| 3 | 5 | 5 | 5 | 8 | 8 |
| 4 | 7 | 6 | 6 | **10** | 11 |
| 5 | 9 | 9 | 9 | 16 | 16 |
| 6 | 11 | **10** | 10 | 18 | 19† |
| 7 | 13 | 10–13 | 10–12 | 23 | 23† |
| 8 | 15 | **10–14** | 10–14 | 24–25 | 24–27† |
| 9 | 17 | 17 | 17 | 32 | 32 |
| 10 | 19 | **18** | 18 | 34 | 35† |

BCE's complement property gives the real rank-one column. Edidin and Xu give the projection controls and the $2^a+1$ obstruction. Wang–Xu supply the symmetric and Hermitian bounds. The real seven-dimensional upper endpoint 12 is Colbrook's archived integral construction, independently reviewed within that archive. The lower bound 10 in dimensions seven and eight follows by restricting arbitrary symmetric measurements to six coordinates; this does not assume that restricted projectors remain projectors. [BCE](https://doi.org/10.1016/j.acha.2005.07.001) · [Edidin](https://arxiv.org/abs/1506.00674) · [Xu, Theorem 4.2](https://arxiv.org/abs/1505.07204) · [Wang–Xu](https://arxiv.org/abs/1605.08034) · [Colbrook archive](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/colbrook-frames-2026-09-11)

For complex rank-one frames CEHV give generic sufficiency and necessity at powers of two plus one. Vinzant's 11-row upper bound and Huang–Jihun Kim's rank-one obstruction give eleven at four. Minwook Kim's 19-row preprint at six and later manuscript for $4d-5$ are distinct sources. At six and ten the latter claims a further rank-one lower bound. At seven and eight its constructions give the indicated upper endpoints. The remaining tickets, eleven symmetric forms in real dimension seven and 26 intensity vectors in complex dimension eight, receive no new bound from this run. [CEHV](https://doi.org/10.1016/j.acha.2014.06.005) · [Vinzant](https://arxiv.org/abs/1502.04656) · [Huang–Kim](https://arxiv.org/abs/2607.27719v3) · [Kim, 19 vectors](https://arxiv.org/abs/2608.06822) · [Kim, classification and open questions](https://github.com/rkka02/phase-retrieval-4d-5/blob/main/paper/main.tex)

For complex orthogonal projections, rank-one projections inherit every rank-one upper bound in the table and arbitrary Hermitian forms give lower bounds. Thus in dimension four the mixed-rank interval is 10–11. For a prescribed all-rank-two family the generic theorem gives 12, hence 10–12. HMW Fig. 3 gives 9–10 for linear expectations on normalized pure states. The signed construction counts ten independent scalar readings and uses no given norm. [Wang–Xu, Theorem 4.4](https://arxiv.org/abs/1605.08034) · [HMW](https://arxiv.org/abs/1109.5478)

## Evidence and replay

[PROOF.md](PROOF.md) gives the construction for every even dimension, both lower-bound arguments, the decoder, and the exact criterion for arbitrary subsets of two-qubit Pauli observables. [projections.json](projections.json) contains the ten explicit $6\times6$ arrays as rational strings. [pauli.json](pauli.json) lists the ten Gaussian-integer tensor matrices in the usual Pauli convention. [reference/retrieval.py](reference/retrieval.py) constructs the projectors, checks families, produces collision pairs when its negative tests apply, and decodes consistent projection readings. Its classifier takes the signal field explicitly. An unrecognized input can return unknown.

From the repository root run the following sequentially. The replay requires Python with SymPy 1.14 and Singular 4.4.1 on PATH (about four seconds here).

```sh
: # Set up the solver tools on PATH before running.
lean/capped.sh -m 6G python -B results/minimal-phase-retrieval-counts/verify.py
(cd lean && ./capped.sh -m 12G lake env lean -j1 ../results/minimal-phase-retrieval-counts/Check.lean)
```

The control replay starts with Wang–Xu's two-dimensional kernel and Vinzant's actual eleven-frame elimination: exact ideal membership for the printed degree-20 eliminant, its infinity chart, and zero real roots by exact root counting. For the new projection family the verifier extracts the polynomial equations directly from the stored arrays, checks idempotence, rank and span, then recomputes a characteristic-zero Gröbner basis. The stored Nullstellensatz multipliers provide a second replay with no Gröbner engine. [check_lift.py](check_lift.py) reconstructs the twelve generators and multiplies out their rational polynomial identity to obtain exactly 1 using only Python’s standard library. The same verifier also symbolically checks the Pauli characteristic polynomial. Tests cover four even real dimensions, exact decoding at zero and on different supports, inadmissible readings, an unclassified input, and exact collisions after deleting each of the ten complex measurements.

Lean kernel-checks **QuadraticCounts.polynomial_graph_kernel**, **QuadraticCounts.encodedSquare_injective_mod_sign** and **QuadraticCounts.scalar_clifford_kernel**, with only the three standard axioms. The polynomial uniqueness result holds for arbitrary $k$. The projection realization and row inversion are paper proofs with exact finite checks; the topological lower bounds are external mathematics. There are no numerical-minimization claims. Independent coordinator review is pending.

For example, the packed vector $(1,2,-1,0,3,1)$ produces the energies $(17/6,41/3,23/6,23/3,40/3,47/6,16/3,25/6,8563/750,5233/375)$. Exact decoding returns its negative. The tests also exercise the degree-one case where the norm term and an unknown square coefficient occupy the same position.

## Reading and priority

Sources were checked on 2026-11-30. Read BCE and Vinzant through their concluding discussions. Read the mathematical arguments in CEHV §§3–5, HMW §§2–4, Edidin §§3–5 and Wang–Xu §§2–5, including the full relevant proofs and numerical tables. For the remaining literature the reading was selective: Xu's low-rank recovery Algorithm 1 and projection Theorem 4.2, Ma et al. Theorem 1, Huang–Kim's normal-bundle obstruction, Xu's survey definitions and bounds, the recent subspace papers, Colbrook's submission record and Kim's classification manuscript. The new proofs do not depend on the unchecked portions of the recent manuscripts. The older nonembedding papers and Milgram's original construction were not independently audited. Full source texts of the named modern papers were available. [NOTES.md](NOTES.md) records the status search, controls, earlier local results, and limits on attribution.

## cross-check priorities

1. Reconstruct $P$ from the Hankel recipe with real parts first. Check the shared real coefficient at index one, the Vandermonde basis and the real row determinant from the JSON.
2. Prove the product obstruction independently, including zero and degree-one signals. Rebuild the normalized Singular ideal, and check that positive semidefinite rank two is excluded for the projection family.
3. Check the dimension range of Wang–Xu Theorem 5.1(ii) and search for an earlier all-even projection construction. Xu's rank-two example in real dimension four is prior.
4. For the complex entry, inspect the upper-bound remark inside Wang–Xu's proof, the multiplicities after dropping Ma's identity reading, and the radial immersion step in the lower bound. Test the explicit positive rank-two kernel element against any proposed stronger interpretation.

## Tool fixes after the cross-check

The old Vinzant control assumed a zero diagonal before reading the measurements. Erasing coordinate rows could therefore leave the tested system unchanged.
The control now solves for all sixteen real Hermitian coordinates and checks the kernel dimension and diagonal before testing the eliminant.
The new projection bounds and certificates are independent of this control. The eleven-vector result is Vinzant’s published theorem, also independently replayed from the full kernel in the cross-check.
Regression coverage is in [test_cross_check.py](reference/test_cross_check.py).

The reference normalizes exact algebraic matrix entries and readings before the Gaussian-rational and rational domain checks. It identifies each irrational real component by its minimal polynomial and isolated conjugate. The decoder uses the same policy on its final energy residuals.

[Seeded spelling and oracle checks](reference/fuzz_spelling.py).

Exact matrix intake accepts a sum of all three indexed roots of a cubic as a spelling of its rational trace. For a nonreal conjugate pair it obtains both parts from the real root by Viète’s formulas. [Regression tests](reference/test_round3.py).

For a sum of square roots of pairwise coprime positive nonsquare integers, with rational coefficients of the same sign, the scalar converter takes successive quadratic norms and selects the extremal real root. The seven-radical reviewer case has degree 128.
