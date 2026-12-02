# Coverage argument for the computer-assisted result

Let N(p,w) be the number of embeddings of p as an increasing subsequence of w, with the empty pattern counted once. Write J for a wildcard, allowing either letter independently. Define S(k) for lengths n ≥ k. This is the ordinary deck of strictly increasing index sets used in the enumeration paper. [Chrisnata et al.](https://doi.org/10.3934/amc.2021032)

## Reduction to pairs with different end symbols

For |p| = j ≤ k ≤ n, count a marked embedding of p together with a k-set containing all its positions. This gives

```text
choose(n-j,k-j) N(p,w) = sum_{|q|=k} N(p,q) N(q,w).
```

Equality of the k-decks therefore gives equality of all decks through k. In the noncommutative polynomial ring over the integers truncated above degree k, form the product of (1 + X_b) over the letters b of w in order. The coefficient of a pattern p is N(p,w). Each factor has a two-sided inverse given by the finite geometric series through degree k. Common initial or terminal symbols can thus be cancelled, preserving equality through k. They can also be appended to propagate a collision. Distinct words of length ≤ k cannot agree through k, since the word itself has count one in its own length and zero in its partner.

Hence a shortest collision must differ at both ends. Exchanging the two words fixes the first bit of the first word to one. This keeps one ordering of every unordered colliding pair at the first collision length. For larger lengths the census reports only pairs differing at both ends.

## Enumerating signed position differences

Index the two words x,y from 0. Let d_i = x_i − y_i, in {-1,0,1}. The count of the wildcard pattern J^a 1 is the sum of choose(i,a) x_i. Consequently

```text
sum_i choose(i,a) d_i = 0,     0 ≤ a < k.                    (1)
```

Equivalently D(z) = sum d_i z^i vanishes to order ≥ k at 1. This is necessary for deck equality. Extra conditions on the common bits are essential. The one- and two-marked moment implications also appear in Dudík and Schulman. [§5.1](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf)

The polynomials choose(i,a) form a rational basis through degree k−1. In (1) one can therefore replace them by choose((i-c)/2,a) for either c = 0 or c = 1. For c = 1 all odd-position terms are integers, so the sum over **even** positions must be integral for each a. For c = 0 the **odd** sum must be integral by the same argument. These restrictions apply independently to the two halves.

Set M = 4^(k−1). Every half-integer binomial in use has denominator dividing M. Indeed the series for (1+t)^(-1/2) has coefficient (-1)^a choose(2a,a)/4^a. Multiplying by a nonnegative integer power of (1+t) gives every half-integer exponent used here, including −1/2. Multiplying the integrality test by M makes it a residue-vector equality modulo M.

For each parity, split its positions into two quarters. Enumerate every ternary assignment on each quarter with d_0 = 1 and d_(n−1) nonzero wherever applicable. Join quarters with opposite residue vectors. Keep the masks P and Q of positive and negative entries and the exact vector of ordinary moments in (1). Join an even half to every odd half with opposite ordinary moments. Every admissible signed difference occurs, with its unique four quarter assignments. Arrays in the program retain multiple rows with an equal key.

In the Python implementation, the ordinary moment vector is encoded linearly by powers of a base B exceeding twice the largest binomial coefficient choose(n,j) for 0 ≤ j ≤ k. The absolute value of each component of (1) is at most choose(n,a+1), by summing over positions. Thus zero encoded difference implies all components vanish, by reducing modulo B and dividing successively. For the quarter residues the code separately packs representatives in [0,M−1]. Each signed digit sum has absolute value ≤ n(M−1). Adding (n+1)M to each digit makes it nonnegative and smaller than the chosen radix. The mask consequently extracts its true residue independently in each digit. The bias is zero modulo M.

## Filling common positions

For 0 ≤ a,b with a+b+2 ≤ k, count the pattern J^a 1 J^b 1. A particular ordered pair i<j of marked one positions contributes

```text
H_ab(i,j) = choose(i,a) choose(j-i-1,b).
```

Let H(i,j) collect all these components and use H(j,i) = H(i,j) for distinct indices. Once P and Q are fixed, the positive word has ones P ∪ T and the negative word has ones Q ∪ T, where T is an arbitrary subset of the still unassigned positions. Expand the difference of the two marked-pattern counts. Pairs in T × T cancel. The necessary equation is

```text
sum_{i in T} (sum_{j in P} H(i,j) − sum_{j in Q} H(i,j))
    = sum_{i<j in Q} H(i,j) − sum_{i<j in P} H(i,j).        (2)
```

Split the free positions in half. List all subset sums on each side of (2) and join on the required total, keeping every matching mask. The same base B encodes the vector linearly. Each coordinate of the final difference of counts is bounded by choose(n,a+b+2), since each tuple is counted at most once for a fixed wildcard pattern. In particular this comparison is exact. No statistical or modular-hash assumption enters the Python census.

Finally compare all 2^k counts on each candidate word pair. For one fixed pattern, the verifier maintains the counts of embeddings of every prefix. Reading another letter increases a matching prefix count by the previous count for its one-symbol-shorter prefix. Scanning the prefix lengths in descending order uses the new position once at most. Every counted embedding is obtained uniquely by skipping or using that position.

## Exhaustive outcome

For k = 1,...,7 the program covers every n from k through the respective endpoint 2, 4, 7, 12, 16, 30, 48, inclusive. In every row the first length with a completed collision is the endpoint. At k = 7 even equation (2) has no solution on any nonzero, normalized difference at lengths 7 through 47. At length 48 all six solutions also agree on the full decks, and the twelve words are distinct. Common-end cancellation therefore gives S(7) = 48. It also gives D₇(48) = 2^48 − 6. The lower bound and completeness of the pair lists are computer-assisted conclusions.

The Lean theorem establishes S(7) ≤ 48 in the form of an explicit pair. Its occurrence function recursively counts the embeddings that skip or use the first available letter of the word. The suffix-table lemma proves that its faster evaluation agrees with that specification. Exhausting all 128 patterns for the witness uses kernel reduction.
