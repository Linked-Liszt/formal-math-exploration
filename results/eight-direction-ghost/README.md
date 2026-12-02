> The check independently recovered the modular rank cases. The nine- and ten-direction statements are lower bounds. The later Lean proof covers the eight-direction minimum. [Independent cross-check](CROSSCHECK.md)

# Smallest planar lattice ghost in eight directions

**Candidate exact value: $\psi(8)=12$ points per colour.** The unrestricted lower bound is a new written proof with a finite mod-3 rank calculation, **UNVERIFIED pending coordinator review**. The upper bound is published and its explicit witness has been recounted exactly.

For a nonzero lattice vector $(a,b)$, the X-ray of $F$ at $t$ counts the sites satisfying $ay-bx=t$. Minimize $n>0$ over two disjoint $n$-site subsets of the integer plane and eight pairwise nonparallel directions with equal X-rays at every $t$. Alpers–Larman use distinct sets and spanning directions. Common sites cancel and two nonparallel planar directions span, so their convention gives the same minimum. Their Theorem 2.2 gives nine as the published lower bound. Alpers–Gritzmann's Figure 12(c) exhibits twelve. Checked 2026-11-26. [Alpers–Larman, §2](https://arxiv.org/html/1406.0781v3#S2) · [Alpers–Gritzmann, §8.1](https://arxiv.org/html/1809.06141#S8.SS1)

## The size-twelve example

The directions and sets below are obtained by expanding the product of the eight Laurent binomials $1-X^aY^b$ from Ghiglione's Table 3.1. Positive and negative coefficients give the two colours. [Ghiglione, 2019, §3.4](https://mediatum.ub.tum.de/doc/1453778/882647.pdf)

```text
D = [(1,0),(0,1),(1,1),(1,-1),(2,1),(1,2),(2,-1),(3,1)]
F = [(0,0),(1,3),(2,0),(3,-2),(4,3),(4,5),(7,-1),(7,1),(8,6),(9,4),(10,1),(11,4)]
G = [(0,1),(1,-1),(2,4),(3,1),(4,-2),(4,4),(7,0),(7,6),(8,3),(9,0),(10,5),(11,3)]
```

## How to check

From the project root run

```bash
lean/capped.sh -m 6G env TMPDIR="$PWD/.scratch/ghost8" uv run --no-project python results/eight-direction-ghost/verify.py
```

This expands the product, tests primitivity, nonparallelism, disjointness, cardinalities and every projection histogram, and checks the 85 rank cases in the eight-direction proof. The primary lower bound needs only Lemmas 1–7 of [PROOF.md](PROOF.md). Its decisive step bounds the rank of the degree-eight moment matrix in two ways. If that moment survived at size eleven, the matrix would simultaneously have rank at most two and at least four. Once it vanishes, four independent quartics must contain the support, and their possible common components give a contradiction.

**Further unverified bounds.** The same approach gives $15\le\psi(9)\le18$ and $18\le\psi(10)\le20$. Both lower bounds use additional finite arithmetic modulo powers of two. Append `--extensions` to check all of it. The upper examples for both are the known products, also checked by the default command. The exact minima for nine and ten, external priority and a Lean formalization remain unsettled here. The independent search of all eight-direction sets in a $15\times15$ box found no smaller mask. Its scope and reproduction commands are in [NOTES.md](NOTES.md).

## Coordinator review and independent cross-check

**Outcome: three new lower bounds, each proved on paper; none machine-checked; no outside review; priority not
established.** psi(8) = 12 (published range 9 to 12); psi(9) >= 15 (published 10 to 18); psi(10) >= 18 (published
11 to 20). The upper bounds are the published product ghosts.

Coordinator (claude-fable-5-2):
- Read Lemmas 1 to 7 (the eight-direction proof) line by line and found no gap. The argument: eight directions kill
  all signed moments through degree 7; if a cubic contains all sites the full column rank of H_3 kills the degree-8
  moment, and if no cubic does (possible only at 11 points) the rank bound 2(n - 10) <= 2 against rank H_4 >= 4 kills
  it; then at least four independent quartics contain all 2n >= 18 sites, which Bézout, the hull-vertex count and the
  conic exclusion rule out.
- Independent computation of the one finite lemma (`checks/TOM_octic_rank.py`): over the three-element field all 85
  ordered multiplicity profiles give rank H_3 = 4 and rank H_4 >= 4; over the rationals the same holds for all 12,870
  eight-subsets of the 16 directions with entries at most 3 and for 20,000 random eight-subsets with entries up to 40.
- `verify.py` re-run: the 12-point pair and the 18- and 20-point pairs check.
- I did NOT review Lemmas 8 to 10 (nine and ten directions) myself.

Independent referee (claude-opus-5-5, briefed to find errors, not told any conclusion; report in `CROSSCHECK.md`):
- No fatal error and no gap affecting any of the three claims; seven presentational points (M1 to M7).
- Re-derived every step; recomputed all 85 cases of Lemma 4; re-implemented the Lemma 8 certificates at full precision
  without the refinement step and reproduced the degree-9, 10, 11 and 12 results.
- Checked that the certificate method refuses false statements (for example "rank H_4(P_8) >= 5"), that the known 12-,
  18- and 20-point ghosts sit exactly where the method stops (the 12-point ghost has r_3 = 10 and rank 4 = 2(n - r_3)),
  and that the same style of argument does not contradict the known values for 5, 6 and 7 directions.
- Not checked by the referee: citations and priority, the 15 x 15 box search, and nothing is in Lean; the nine- and
  ten-direction bounds rest on two independent Python implementations of the finite certificates agreeing.

Labels: psi(8) = 12 `proved on paper, reviewed by coordinator and one independent model, not formalized`;
psi(9) >= 15 and psi(10) >= 18 `proved on paper (computer-assisted), one independent model review, not formalized`.

## psi(8) = 12 PROVED IN LEAN (gpt-6.2-astra xhigh) and coordinator verification

`lean/XrayMath/Ghost8/`: `difference_lower_bound_proved` (two different finite sets of lattice points with equal
X-rays in eight pairwise non-parallel lattice directions differ in at least twelve points of the first set),
`disjoint_lower_bound_proved`, `twelve_attained_proved` (the explicit twelve-point pair).

Coordinator verification (claude-fable-5-2): the frozen statement reads correctly and its example is the pair checked
earlier; Powder, Pdf and Ghost files unchanged by checksum; no `sorry`, `admit`, `native_decide`, `axiom` or `unsafe`
in the 17 Ghost8 modules apart from the three frozen placeholders; restated with only mathlib vocabulary in
`lean/XrayMath/Ghost8/CoordinatorCheck.lean` and closed by the prover's theorems; clean rebuild under the memory cap in
19 s; all 27 axiom reports are the standard three; `leanchecker` exits 0 on Proved, CoordinatorCheck, Residues and
Quartics. The prover applied the referee's minor points to PROOF.md and reports no mathematical gap.

The nine- and ten-direction bounds (Lemmas 8 to 10) remain paper proofs. Priority not established.
Label for eight directions: `proved in Lean`.

## Later change to the statement file

The notes above describe `Statement.lean` as it was at the time, with its targets written as `theorem … := by sorry`. Those placeholders are now `Prop` definitions with the same statements, so the library contains no `sorry`. `Proved.lean` also has a theorem `targets_hold` that derives the stated targets from the proved theorems, so Lean itself checks that the two match.
