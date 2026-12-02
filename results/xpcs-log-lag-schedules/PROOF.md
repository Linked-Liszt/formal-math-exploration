# PROOF — logarithmic lag bins hit by N frame times (run W4-C)

Status: paper proof (unverified), written 19:15 CST; tested by exact integer computation (verify.py).

## Setting

Times x_1 < x_2 < ... < x_N are real numbers (integer frame slots are a special case). A lag is any difference
x_j − x_i with i < j. Fix r > 1 and a scale τ₀ > 0; bin k (k ∈ ℤ) is B_k = [τ₀ r^k, τ₀ r^(k+1)). Write
bin(d) for the k with d ∈ B_k, and S(X) for the set of bins containing at least one lag of X. Rescaling all times
by 1/τ₀ changes nothing, so take τ₀ = 1.

f_1(N, r) of the lead (largest K such that bins 0, …, K−1 all contain a lag) satisfies f_1(N, r) ≤ max |S(X)|, so
Theorem 1 bounds it.

## Theorem 1 (r ≥ 2)

For every r ≥ 2 and every set X of N ≥ 2 reals, |S(X)| ≤ 2N − 3.

Proof by strong induction on N. N = 2: one lag, one bin, 1 = 2·2 − 3.

Let N ≥ 3. Let g be the largest gap between consecutive points, between x_p and x_(p+1), and split
X = L ∪ R with L = {x_1, …, x_p}, R = {x_(p+1), …, x_N}. Both are nonempty. Every lag of X is a lag of L, a lag
of R, or a cross lag y − x with x ∈ L, y ∈ R. Write dL, dR for the diameters of L and R (0 for a single point),
M = max(dL, dR), D = x_N − x_1 = dL + g + dR, and k_g = bin(g). Then

  |S(X)| ≤ |S(L)| + |S(R)| + |C|,   C = set of bins that contain a cross lag but are not in S(L) ∪ S(R).

**Density lemma.** Let Y be one of L, R, with diameter dY, and let k be an integer with g ≤ r^k ≤ dY. Then
k ∈ S(Y). Proof: let y_0 < … < y_m be the points of Y and δ_i = y_i − y_0; consecutive δ differ by a gap of X,
so by at most g. Since δ_0 = 0 < r^k ≤ δ_m, take the first i with δ_i ≥ r^k; then i ≥ 1, δ_(i−1) < r^k and
δ_i ≤ δ_(i−1) + g < r^k + g ≤ 2 r^k ≤ r^(k+1) (here r ≥ 2 is used). So δ_i ∈ B_k, and δ_i is a lag of Y. ∎

**Which bins can be in C.** Every cross lag d satisfies g ≤ d ≤ D. A bin k containing a cross lag therefore has
r^(k+1) > g, i.e. k ≥ k_g, and r^k ≤ D. If k > k_g then r^k > g; if also r^k ≤ M, the density lemma applied to
the side of diameter M gives k ∈ S(L) ∪ S(R). Hence

  C ⊆ {k_g} ∪ {k > k_g : M < r^k ≤ D}.                                   (*)

**Counting.** Case 1: both L and R have at least two points. Then D = dL + g + dR ≤ 3·max(M, g).
- If M ≥ g: D ≤ 3M, and the powers r^k in (M, 3M] are at most 2 (three consecutive powers span a ratio
  r² ≥ 4 > 3). With k_g, |C| ≤ 3.
- If M < g: all bins in (*) satisfy k_g ≤ k and r^k ≤ D < 3g < 3 r^(k_g+1), so k ≤ k_g + 2 when r² ≥ 3; |C| ≤ 3.
Then |S(X)| ≤ (2|L| − 3) + (2|R| − 3) + 3 = 2N − 3.

Case 2: one side is a single point, say |L| = 1 (the other case is the mirror image). Then dL = 0, M = dR,
D = g + dR, S(L) = ∅ and |R| = N − 1 ≥ 2.
- If M ≥ g: D ≤ 2M, and (M, 2M] contains at most one power of r (two consecutive powers r^k, r^(k+1) in it would
  need r^(k+1) ≤ 2M < 2 r^k, i.e. r < 2). With k_g, |C| ≤ 2.
- If M < g: D < 2g < 2 r^(k_g+1) ≤ r^(k_g+2), so C ⊆ {k_g, k_g + 1}; |C| ≤ 2.
Then |S(X)| ≤ 0 + (2(N − 1) − 3) + 2 = 2N − 3. ∎

Where r ≥ 2 is used: the density lemma (bin width r^k(r − 1) ≥ g) and Case 2 (at most one power in (M, 2M]);
Case 1 needs only r² ≥ 3.

## Theorem 2 (the bound is attained for r ≥ φ)

For r ≥ φ = (1 + √5)/2 and real times, X = {0} ∪ {r^(2j) : j = 0, …, N − 2} has S(X) ⊇ {0, 1, …, 2N − 4}, so
S(X) = {0, …, 2N − 4} (every other lag r^(2j) − r^(2i), i < j − 1, also lies in bin 2j − 1), so
f_1(N, r) ≥ 2N − 3 for real times (τ₀ = 1), with equality for r ≥ 2 by Theorem 1; for φ ≤ r < 2 the upper bound
is open.
Proof: r^(2j) − 0 ∈ B_(2j). For j ≥ 1, r^(2j) − r^(2j−2) = r^(2j−2)(r² − 1) lies in [r^(2j−1), r^(2j)) iff
r² − 1 ≥ r, i.e. r ≥ φ. ∎
For integer times and r = 2 this is the lead's {0} ∪ {4^j}: bins 0, …, 2N − 4 are all hit, so f_1(N, 2) = 2N − 3
for integer times too (τ₀ = 1). Exactness for integer r = 2 schedules is therefore settled for all N.

For integer times at r = φ (τ₀ = 1) the lead's {0} ∪ {round(φ^(2j))} was checked to N = 12 only (lead); the
general integer case at r = φ is not proved here.

## Lemma 3 (gap reduction; makes the multiplicity searches exact)

Fix K and m. If an integer schedule has at least m pairs in each of the bins 0, …, K − 1 (r = 2, τ₀ = 1), then so
does the schedule obtained by shrinking any consecutive gap of length ≥ 2^K to exactly 2^K. Proof: a pair that
straddles the gap has lag ≥ the gap ≥ 2^K before and lag ≥ 2^K after, so it lies in no bin below K either way;
pairs on one side keep their lag. ∎ Hence an exhaustive search over schedules with all consecutive gaps ≤ 2^K
(t_N ≤ (N − 1)·2^K) is exhaustive over all integer schedules. verify.py uses this for m = 3.

## Lemma 4 (counting)

Each frame pair has one lag, so m·f_m(N, r) ≤ N(N − 1)/2. With the witnesses in Check.lean and verify.py this gives
f_2(N, 2) = ⌊N(N − 1)/4⌋ for N = 3, …, 6 and f_3(N, 2) = ⌊N(N − 1)/6⌋ for N = 4, …, 7 (f_3(3, 2) = 0: three lags
a, b, a + b cannot all lie in [1, 2)).

## Theorem 5 (m = 2 construction, r = 2, integer times)

For N ≥ 4, X = {0, 1} ∪ {4^j + 1 : 0 ≤ j ≤ N − 3} (N points: 0, 1, 2, 5, 17, 65, …) has at least two pairs in
each octave 0, …, 2N − 6. Proof: octave 0: 1 − 0, 2 − 1. Octave 1: 2 − 0 = 2, 5 − 2 = 3. Octave 2j (1 ≤ j ≤ N − 3):
(4^j + 1) − 0 and (4^j + 1) − 1 = 4^j. Octave 2j − 1 (2 ≤ j ≤ N − 3): (4^j + 1) − 2 = 4^j − 1 and
(4^j + 1) − (4^(j−1) + 1) = 3·4^(j−1), both in [2^(2j−1), 2^(2j)), from different pairs since 4^(j−1) + 1 ≠ 2 for
j ≥ 2. ∎ With Theorem 1, 2N − 5 ≤ f_2(N, 2) ≤ 2N − 3 for all N ≥ 4; equality f_2 = 2N − 5 for N = 4, 5, 6 by
Lemma 4. Checked by computation for N ≤ 20 (verify.py section 5).
