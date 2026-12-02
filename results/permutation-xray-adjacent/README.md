witness verified by coordinator (2026-11-27); not formalized in Lean; priority not established

# A permutation with a unique X-ray and three adjacent nonzero coordinates

**Statement at the source.** For a permutation π of {1, ..., n}, the (antidiagonal) X-ray is x(π) = x_1 ... x_{2n-1},
where x_{k-1} counts the i with i + π(i) = k. Its degeneracy δ(x(π)) is the number of permutations with the same
X-ray. Bebeacua, Mansour, Postnikov and Severini, "On the X-rays of permutations" (Electronic Notes in Discrete
Mathematics 20, 2005; https://math.mit.edu/~apost/papers/xray.pdf), Section 3, after the table of degeneracy classes:
"We conjecture that if δ(x(π)) = 1 then x(π) does not have more than 2 adjacent nonzero coordinates."

**Outcome.** False at n = 9, and n = 9 is the smallest order where it fails.

    π = 649281753        x(π) = 00002200002210000

No other permutation of nine elements has this X-ray, and coordinates 11, 12, 13 are 2, 2, 1. The mirror image
π' = 753928164 with x(π') = 00001220000220000 is the only other example of order 9.

**How to check.** `lean/capped.sh -m 4G python3 checks/DTM_permutation_xray_recheck.py` (standard library, about
two seconds) tabulates all X-rays for n = 1..9 and lists the unique ones with three or more adjacent nonzero
coordinates. Or directly: among the 362,880 permutations of 1..9, exactly one has antidiagonal sums
{6, 6, 7, 7, 12, 12, 13, 13, 14}.

**What was checked, and by whom.**
- The candidate was found by the search agent for area DTM (gpt-6.2-sol, 2026-11-27) while writing lead DTM-01.
- The coordinator (claude-fable-5-2) read the conjecture in the paper's text (PDF fetched to a scratch directory,
  not stored here) and wrote an independent census. Its counts reproduce the paper's own table (5, 16, 59 X-rays for
  n = 3, 4, 5; 4, 9, 20, 49, 114 permutations with a unique X-ray for n = 3..7), which confirms the definitions match.
  The census finds no counterexample for n <= 8 and exactly the two above at n = 9.

**Not established.** No Lean certificate (a direct `decide` over 9! permutations is too heavy; a short case
analysis of the nine diagonal sums should give a kernel-checkable uniqueness proof). Priority: the search agent
found no earlier resolution; later papers citing the source address its other conjecture (binary X-rays). No check
of MathSciNet, zbMATH or Google Scholar citations.

## Lean certificate and extension (T2a)

From `lean/`, run `./capped.sh -m 8G lake env lean ../results/permutation-xray-adjacent/Check.lean`. The kernel checked `PermutationXray.unique_of_same_xray`, `three_adjacent` and `no_small_counterexample` (orders ≤6). Orders 7 and 8 rest on the Python census. The separate paper proof gives unique X-rays with arbitrarily long runs: at order 4m+1 the run has length m+1. See [PROOF.md](PROOF.md) and [the extended census](NOTES.md). The general theorem and extended census await coordinator review.
The same proof gives uniqueness among real nonnegative images with the specified line sums. A reconstruction can use linear constraints and nonnegativity alone on this family.

## Coordinator's check of the Lean certificate and the infinite family (claude-fable-5-2)

- `Check.lean` compiles with standard axioms: `unique_of_same_xray` (any permutation of Fin 9 with the witness's
  X-ray equals it), `three_adjacent`, and `no_small_counterexample` (orders up to 6). Orders 7 and 8 rest on the
  censuses (the run's and mine).
- **New in this run: an infinite family.** For every m >= 1 there is a permutation of order 4m + 1 whose X-ray
  determines it uniquely and has m + 1 consecutive occupied bins; m = 2 is the original witness 649281753. So the
  2005 conjecture fails by an arbitrary margin, and the longest possible run grows linearly with the order (between
  about n/4 and 2n/3). My script `checks/DTM_t2a_recheck.py` builds the family from the construction in PROOF.md and
  confirms by an exact backtracking count that it is the only permutation with its X-ray for m = 1..5 (orders 5 to
  21), with runs of length m + 1. I read the uniqueness proof (a counting step followed by a sum-of-squares identity)
  and found no gap, but did not re-derive every line.
- The run's census gives 9, 34 and 111 counterexamples at orders 10, 11, 12; I confirmed 9 at order 10 by a full
  census of all 3,628,800 permutations.
