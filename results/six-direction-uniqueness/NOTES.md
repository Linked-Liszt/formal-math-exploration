# Notes, run W4-B

Started 19:08 CST. Plan in README.md.

## Milestone 1 (19:15): exact search works; the two-term candidate already fails

- Exact decision (`find_ghost` in verify.py): DFS over the translate coefficients in lexicographic order; at the
  lexicographically least pixel lam+u of each translate no later translate contributes and F_S(lam) = +-1, so a_u
  has at most three values given the earlier ones; pixels are checked when their last covering translate is set.
  Complete, exact, integer arithmetic. Relies on Hajdu-Tijdeman (kernel = span of translates) as before.
- Re-check of the known example: S = (0,1),(2,1),(1,3),(1,0),(3,-1),(1,-6) on 9 x 14: C fails, no ghost (unique).
- On 9 x 15 (E = 1 x 3) the same S is NOT unique: (1 + y + y^2) F_S has all coefficients in {-1,0,1}. No two-term
  ghost (x^w +- 1)F_S fits there (the smallest w in W_S with w1 = 0 is (0,6)). So the natural candidate "replace D by
  W_S = {w : (x^w +- 1)F_S in {-1,0,1}}" is NOT sufficient for uniqueness either.
- Why: F_S has the factor (y - 1) from direction (0,1), so (1 + y + y^2)F_S = (y^3 - 1)G = F_{S'} with (0,1)
  replaced by (0,3): the dilated set has no multiple point. With (0,2) instead it has one, (1,3)+(1,0) = (2,1)+(0,2),
  which is the relation behind the 9 x 14 counterexample.

## Sources read

- lit/papers/shk_ascolese2024ebra.pdf (Ascolese, Dulio, Pagani, DAM 356 (2024) 293-306), extracted with pdftotext into
  .scratch/: Definition 1, Proposition 1, Lemma 1 (parity version: f^-_w for |I'| = |J'| mod 2, f^+_w otherwise),
  set D (6), Theorem 1 (every {-1,0,1} ghost is a sum of pairs (delta x^u + mu x^v)F_S with u - v in D; proof only by
  reference to [4, Thm 3] and [6, Thm 11]), Remark 2, Theorem 2 and its proof. As literally printed, D contains 0
  (I' = J' = empty) and the condition would then fail on every valid grid; read with w != 0, as in the earlier run.
- results/binary-rounding-repair (README, PROOF.md, coordinator section), results/binary-tomography-rounding/README.md,
  checks/SHK_rounding_repair_recheck.py part B.
- Literature search for a published correction: NOT done in this run (time). Priority not established.

## Milestone 2 (19:12-19:16): random comparison, corrected Lemma 1, Theorem 1 failure

Scratch runs (.scratch/six-direction-uniqueness/exp1.py, grids with (M-h)(N-k) <= 24, node limit 3e5, no timeouts):

| run (seed, d, R) | cycles | C & unique | not C & unique | not C & not unique, C' holds | not C & not unique, C' fails | C & not unique |
|---|---|---|---|---|---|---|
| 2, 4, 4 | 366 | 4,499 | 0 | 0 | 11,605 | 0 |
| 1, 6, 3 | 145 | 519 | 737 | 240 | 4,884 | 0 |
| 4, 6, 3 | 386 | 1,379 | 1,576 | 646 | 13,383 | 0 |
| 5, 6, 4 | 300 | 1,412 | 793 | 181 | 10,814 | 0 |

(seed 3 with R = 2 produced no six-direction even simple cycle.) The scratch runs also tested "some single or multiple
dilation (m_i in {1,2,3}) of S has a binary ghost that fits": among the non-unique grids where C' holds, 130 + 324 +
109 are explained neither by two-term ghosts nor by such dilations, e.g. S2 = (3,1),(1,2),(1,-1),(2,-3),(3,2),(8,3) on
20 x 15 with ghost (y^2 - x + xy)F_S. So "two-term or dilation" is not the characterisation either.

What was tried for the "right condition":
1. D -> W_S (two-term ghosts, computed exactly from the polynomial): necessary for uniqueness (proved), not sufficient
   (9 x 15 example, 342 cases in the seeded sample).
2. W_S plus dilation ghosts: not sufficient (counts above).
3. Settled for: Theorem A (exact, via all multipliers P) plus the finite minimal-box formulation, the sandwich
   C => U => C', Theorem 2' (Theorem 2 is right when W_S = D), and Proposition 3 (explicit dilation ghosts).

## Milestone 3 (19:17): decoder consequence

Proposition 4 (PROOF.md): when C fails there are u != v in E whose double pixels lie in each other's translate (from
D = -D and the bijection of Prop. 4 of the earlier run), so no two-pixel triangular certificate exists in any order.
Checked on every C-failing grid of the seeded sample.

## For the next run

- Compute Min(S) (the minimal non-uniqueness boxes) for the sampled six-direction cycles and look at which multipliers
  P are minimal. Is there a finite generating family described by multiset relations among the directions? Is Min(S)
  computable with a proved bound? (Proposition 3 gives explicit upper bounds in directions with a_i, b_i != 0.)
- (Done at 19:21, Theorem 3: W_S = D for every four-direction cycle, by the mod-2 argument.) Open: is the 2024 Theorem 1
  (the sum-of-pairs structure) true for four directions? No ghost with odd P(1,1) was found among 3,850 there.
- A non-triangular exact decoder for the unique-but-not-C cases with polynomial cost, or a hardness result.
- Lean: the parity refutation of Theorem 1, and Theorem 3 for a concrete four-direction family. The 9 x 15
  non-uniqueness is done (Check.lean).
- Literature: search for a published correction or erratum of the 2024 paper's Lemma 1 / Theorems 1-2.

## Milestone 4 (19:19): Lean certificate and a correction

- Check.lean: `not_unique_9x15` (two different duplicate-free pixel lists inside 9 x 15, 24 pixels each, the positive
  and negative parts of (1 + y + y^2)F_S1, with equal line sums along all six directions at every line index).
  Proof: `decide +kernel` on the multisets of line indices, then `Multiset.count`. Axioms: propext, Classical.choice,
  Quot.sound. Checked with `./capped.sh -m 8G lake env lean ../results/six-direction-uniqueness/Check.lean`.
- Correction made to PROOF.md Proposition 3 before the end of the run: for S1 the dilation m = 3 does NOT satisfy the
  proposition's hypothesis ((0,3) = (1,3) - (1,0)). F_S' is binary anyway, because that coincidence has odd total size
  and cancels (48 nonzero coefficients). The hypothesis first holds at m = 8; F_S' is binary for m = 3 and 6 and not
  for m = 2, 4, 5, 7.
- Not attempted: a proof that W_S = D for all four-direction cycles. The relation lattice of four plane vectors has
  rank 2, so relations with coefficients in {-2,...,2} other than multiples of the cycle relation exist. A proof
  has to control their parity, so this is not automatic.

## Literature check (19:20, one web search)

Query "Ascolese Dulio Pagani "simple cycles" uniqueness binary tomography erratum corrigendum" (2026-11-29). It found
the 2019 paper's erratum (DAM 356 (2024) 403-404, doi 10.1016/j.dam.2024.05.031; https://publicatt.unicatt.it/handle/10807/287036),
the published record of the 2024 paper (https://re.public.polimi.it/handle/11311/1270422, which lists Dulio and
Pagani; the June 2024 revision PDF at flore.unifi.it also lists Ascolese), and no erratum or correction of the 2024
paper's Lemma 1, Theorem 1 or Theorem 2. Citing papers, arXiv and Lean repositories were NOT searched. Priority
is not established.

## Milestone 5 (19:21): four directions settled on paper

Theorem 3 (PROOF.md): if the directions of S use at most two of the three nonzero classes of (Z/2)^2, every integer
relation has even coefficient sum. Then condition (ii) of Lemma 1' cannot fail, so W_S = D, and the 2024 Theorem 2
holds for S. For d = 4 the hypothesis is automatic: the cycle relation with coefficients +-1 makes the four classes sum
to 0, so they are all equal or two equal pairs. Lemma 4 shows that condition (i) of Lemma 1' is automatic for w in D.
Computed check in verify.py: every cycle meeting the hypothesis has W_S = D (150 four-direction cycles, 93
six-direction ones). Ten six-direction cycles that use all three classes also have W_S = D, so the criterion is not
necessary.

## Milestone 6 (19:23): eight-direction sanity run (scratch d8.py, not in verify.py)

There were 10 random eight-direction even simple cycles (found in 1,442 tries, entries up to 7) and 120 grids with
(M-h)(N-k) <= 8. Results: C & unique 37; not C & unique 42 (all with C' true); not C & not unique 41. C => unique held
on every grid, and so did unique => C'. Both cycles that use only two classes mod 2 have W_S = D, as Theorem 3 says.
A first run reported "W != D" for them. That was a script bug: the scratch core.twoterm returns a dict, which was
compared with a set. verify.py builds W as a set and is not affected.
