# Unique permutation X-rays with arbitrarily long runs

Use indices 0 through n−1. A cell (i,j) contributes one count at i+j. The argument below applies to every permutation with the given data, including permutations that are not involutions.

## Construction

For every m ≥ 1 set n = 4m+1. Define an involution by fixing 3m and taking the following disjoint transpositions, one of each kind for every t = 0,…,m−1.

| First index | Second index | Sum |
|---|---|---|
| t | 3m−1−2t | 3m−1−t |
| 3m+1+t | 3m−2−2t | 6m−1−t |

The second indices partition the middle interval [m,3m−1] into its two alternating subsequences. Thus every index occurs exactly once. Its X-ray has counts 2 on [2m,3m−1], counts 2 on [5m,6m−1], and count 1 at 6m. The last two parts give m+1 consecutive occupied bins.

## Why these data force every cell

Partition the indices into L = [0,m−1], M = [m,3m−1], H = [3m,4m]. Call a cell low when its sum is in [2m,3m−1]. Every occurrence of an L index is in a low cell, since its sum is at most 5m−1. Two L indices cannot occur together, since their sum is at most 2m−2. Counting row and column occurrences of L now accounts for **all 2m low cells**. Their partners belong to M, because any H partner gives sum at least 3m.

There are 2m middle row/column occurrences left after pairing with L, and 2m+2 occurrences of H. Thus at least one cell must pair H with H. The only admissible such cell is (3m,3m), which also consumes the entire bin at 6m. The remaining 2m occurrences from H must pair with all remaining 2m middle occurrences. In particular every nonfixed cell has exactly one outer index and one middle index.

For a low cell, write its outer index as t and its sum as 2m+j. Its middle index is z = 2m+j−t. For a high nonfixed cell, write the outer index as 3m+1+t and its sum as 5m+j. Here z = 2m−1+j−t. In **each** group t ranges over 0,…,m−1 twice (one row and one column), and j ranges over the same list twice (the prescribed counts).

Across both groups the sum of the z² is fixed, since each middle index occurs twice. In either group write z = C+j−t with the indicated constant C. The sum of z² differs from the sum of (j−t)² by a constant fixed by the two marginal lists. Also
[
 (j-t)^2 + (j+t-(m-1))^2
 = 2(j-(m-1)/2)^2 + 2(t-(m-1)/2)^2 .
]
The right-hand side has a fixed total in each group. Consequently the total of (j+t−(m−1))² across both groups is the same for **every** realization. In the displayed construction it is zero. Each term must vanish in any realization, so j=m−1−t in every cell. Substitution gives exactly the two partners in the construction, in both row and column orientations. This proves uniqueness. For m=2 it gives precisely 649281753 and explains its uniqueness without a census.

## Growth at intermediate orders

Appending one fixed point at the high end adds the single bin 2n, achievable only by (n,n). Removing this cell recovers the original problem. Thus the longest achievable singleton run R(n) is nondecreasing. For n≥5 the construction gives R(n)≥⌊(n−1)/4⌋+1. Conversely any singleton is an involution since transposition preserves all sums. Every occupied odd bin then contains at least two entries, as its cells come in reversed pairs. For r consecutive bins one needs at least r+⌊r/2⌋ entries, giving R(n)≤⌊(2n+1)/3⌋. In particular R(n) grows linearly and has no finite maximum over all orders. The optimal asymptotic constant and exact general R(n) are undetermined here.

## Independent finite checks

The Lean certificate lists feasible columns one row at a time, deleting a column and one copy of its sum. Induction shows that every permutation with the residual column and sum multisets occurs in the search. Kernel reduction gives a singleton at n=9. A second certificate checks in permutation-list notation that every order up to 6 with any three consecutive occupied bins has a distinct realization.

The Python census first lists involutions by choosing the least unassigned index as either a fixed point or an endpoint of one transposition. It discards rays represented by two involutions, then counts **all** realizations of each surviving candidate, saturating counts at two. The dynamic programming state consists of the two unused index sets and the remaining bin counts. Branch on a row with fewest possible columns. The disjoint child counts add, every edge consumes a demanded bin, and a complete placement consumes them all. This tests uniqueness against arbitrary permutations without visiting n! candidate permutations.

## Stronger conclusion for nonnegative intensities

The same family has a unique reconstruction even among **real nonnegative matrices** with every row and column summing to 1. To see this, give each cell weight equal to its entry. A zero bin excludes every cell in it by nonnegativity. The 2m units of low-bin mass are exhausted by the m row units and m column units of L, since no low cell has two L ends. There remain 2m units of middle-index incidences and 2m+2 units of H incidences. Hence the H–H cell (3m,3m) must have weight at least 1, and its row sum bounds it above by 1. All remaining high mass pairs M and H.

In the preceding square identity, weight every term by its cell entry. The prescribed row, column and bin sums give exactly the same marginals of t, j and z as before. The weighted sum of the squares (j+t−(m−1))² is again zero. Every cell of positive weight must therefore have the constructed partner. Each row has just that one possible positive entry, and the row sum sets it equal to 1. Thus linear feasibility with nonnegative variables recovers these particular permutation images exactly. This corollary concerns noiseless data.
