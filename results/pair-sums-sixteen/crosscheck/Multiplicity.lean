-- Append to Check.lean on stdin to test the actual definition.
open PairSumsSixteen

-- Two multisets with the same support of sums and the same number of sums
-- can still have unequal decks. Each sums to 0, 1, or 2.
example : pairSums ({0, 0, 0, 1, 1} : Multiset ℕ) ≠
    pairSums ({0, 0, 1, 1, 1} : Multiset ℕ) := by decide
