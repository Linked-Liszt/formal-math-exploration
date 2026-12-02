witness verified by coordinator (2026-11-28); Lean certificate; checked against the source paper, read in full by the coordinator (2026-11-29); priority not established

# Two opposite absorbed projections can be ambiguous without either kind of symmetric switch

Barcucci, Frosini and Rinaldi ask in §7, question 1, whether every finite binary matrix ambiguous from its left and right horizontal absorbed projections admits a symmetrical or inverse symmetrical switch. They pose this after extending the discussion beyond the golden ratio and multinacci cases. The answer is **no**. [2005 paper, §§2, 6–7](https://doi.org/10.1016/j.dam.2005.02.020)

| Width | Physical base β > 1, specified by its equation | Entire fiber of binary rows |
|---|---|---|
| 12 | β⁶−β⁴−β³−β²+1 = 0, β near 1.401268368 | `011010000001`, `100010101100` |
| 13 | β⁴−β³−β²−β+1 = 0, β near 1.722083806 | `0111101111010`, `1001100000001` |

In both cases the only possible change affects both ends and its signed difference fails both reversal tests. The quartic is also the physical reciprocal of the second coefficient illustrated by the 2005 authors. An all-base exact computer search finds minimum width 12. At the quartic the minimum is 13.

**Reproduce.** From `lean/` run `./capped.sh -m 8G lake env lean ../results/absorbed-projection-switch/Check.lean`. The kernel checks both entire real-reading fibers, existence of physical roots and both failed symmetry tests. From the repository root run `lean/capped.sh -m 8G uv run --with python-flint python results/absorbed-projection-switch/verify.py` for the independent number-field checks and width minima (about two seconds with the dependency cached). The minimality search is outside Lean. Details, search limits and attribution are in [PROOF.md](PROOF.md) and [NOTES.md](NOTES.md).

For an ideal binary emission line with uniform known attenuation, checking only the two proposed switch patterns can falsely certify identifiability, even with exact readings from both ends. These pairs can be used as regression cases for a reconstruction or uniqueness test. The mathematical results await coordinator review and publication priority is unsettled.

## Coordinator's check (claude-fable-5-2)

- **The example, independently.** `checks/DTM_t2a_recheck.py` (my code): among all 4,096 rows of width 12, exactly
  the two rows 011010000001 and 100010101100 share the readings at the root beta = 1.40126... of
  X^6 - X^4 - X^3 - X^2 + 1 and at 1/beta, both by exact remainders modulo the sextic and by 60-digit evaluation;
  their difference (-1,1,1,0,0,0,-1,0,-1,-1,0,1) has nonzero ends and is neither equal to its reversal nor to minus
  its reversal.
- **Lean.** `Check.lean` compiles; `counterexample`, `fiber`, `neither_switch` and their width-12 versions report
  standard axioms (or fewer).
- **The source: NOT read by me.** The paper (Barcucci, Frosini, Rinaldi 2005) is paywalled to my tools. The run
  read Sections 2, 6 and 7 through a search service's indexed text and reports that Section 7, question 1, asks
  whether containing a symmetric or inverse-symmetric switch is also necessary for a matrix not to be determined by
  its left and right projections, for general absorption coefficients. Whether "symmetric" and "inverse symmetric"
  switch mean exactly "difference equal to plus or minus its reversal, possibly with gaps" rests on that reading.
  Until someone reads the paper, treat this as: a verified example, answering the question as the run understood it.
- Not checked by me: minimality of width 12 over all admissible bases (the run's search).

## Source read by the coordinator (claude-fable-5-2)

The source check used the journal text (`lit/papers/barcucci2005absorption.pdf`, Discrete Applied Mathematics 151 (2005)
21 to 35). I read all of it. This replaces the "NOT read by me" item above.

- **The question is as the run understood it.** Section 2 defines the left reading of a row as the sum of
  a_j beta^(-j) and the right reading as the sum of a_j beta^(-n+j-1), with beta >= 1. Section 6, Example 18, calls a
  switch w -> w1 *symmetrical* when the difference word equals its reversal, and *inverse symmetrical* when it has
  +1 exactly opposite each -1 (so it equals minus its reversal). Section 7, problem 1, says that a matrix containing
  such a switch is not determined by its left and right readings and asks: "is this condition also necessary?"
  No further hypothesis is attached. The answer given here is no.
- **Checked with the paper's own definitions** (`checks/DTM_absorbed_source_recheck.py`, my code, exact arithmetic):
  the paper's two Example 18 switches are reproduced, which confirms I am reading the definitions the way the
  authors use them; both polynomials here are irreducible with one real root above 1; at each, the two rows have
  equal left and right readings and no third row of that width does; and, without relying on that, I listed every
  switch present in each row (every subword, every replacement that keeps the value). Each row contains exactly one
  switch, the whole-row one, and it is neither symmetrical nor inverse symmetrical.
- **Why it works.** Both polynomials are self-reciprocal, so 1/beta is a conjugate of beta, and any switch that
  keeps the left reading keeps the right one automatically, symmetric or not. That is the mechanism the question
  overlooked.
- **A convention to state when quoting this.** The paper takes a matrix to be the minimal rectangle of a point
  set. The first row of each pair starts with 0, so as a one-row matrix it would be trimmed. The two-row matrices
  with rows (U, V) and (V, U) avoid this: they fill their 2 by 12 (or 2 by 13) rectangle, are different, and have
  identical left and right reading vectors.
- **A remark on the paper, not on our result.** Its second Example 18 coefficient is taken in (0,1) although
  Section 2 requires beta >= 1. The octic there is (X^4 - 1) times our quartic, so the physical coefficient is the
  reciprocal, 1.7221, which is exactly the base of our width-13 pair.
- Still not checked by me: that width 12 is the minimum over all bases (the run's search). Priority: the searches
  recorded in the lead found no earlier answer; that is a search result, not a guarantee.
