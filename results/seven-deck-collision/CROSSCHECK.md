# Referee report on the shortest seven-deck collision

**Verdict — confirmed with a wording correction.** For binary words of fixed length $n\ge7$, the first seven-deck collision occurs at **48**. Exactly **six unordered pairs** collide there. They form six doubleton classes on twelve words, and each pair consists of a word and its reversal. Minimality and completeness are independently reproduced computer-assisted results. The witness upper bound also has a Lean kernel proof.

The summary should say **“at each length from 7 through 47”**. With the literal seven-deck, the one-letter words 0 and 1 both have the empty deck. The main README and proof already impose the correct domain. I found no error affecting the exclusion, the witness, or the list of pairs.

## Statement at the sources and priority check

I checked the following sources on 2026-11-29. The words have a fixed common length. Each increasing choice of indices contributes one occurrence, including when another index choice spells the same pattern. Reversal and complement act on the labelled words. Neither identifies two words for the purpose of counting pairs.

- Dudík and Schulman, §1 and Definition 2, use equality of counts through degree $k$. Their double count in §1 gives the equivalence with exact-degree counts for $n\ge k$. Their §4 table gives an upper bound of **50** at seven. Scott, §1, also explicitly defines the multiset convention. [Dudík and Schulman](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf) · [Scott](https://people.maths.ox.ac.uk/~scott/Papers/recseq.pdf)
- A335892 gives 2, 4, 7, 12, 16, 30 and the upper bound 50. Its sample code starts each search at $k+1$. Its 3-deck example and larger examples count words literally. I used the OEIS-maintained data mirror because the entry's web page gave HTTP 403. [OEIS record](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A335/A335892.seq)
- Chrisnata et al., Table 1 of the journal version of the 2019 conference paper, count distinct decks $D_k(n)$. They give $D_6(29)=2^{29}$ and $D_6(30)=2^{30}-4$. This proves the threshold 30. A deficit of four alone leaves the sizes of the exceptional classes undetermined. Four verified disjoint doubletons exhaust the deficit. [Conference paper](https://doi.org/10.1109/ISCIT.2019.8905191) · [Journal article and table](https://www.aimsciences.org/article/doi/10.3934/amc.2021032)
- I searched for the threshold and for a prior 48-bit witness using “7-deck”, “S(7)”, “7-equivalent”, “7-spectral”, “shortest”, “48”, “50”, “k-binomial”, “reconstruction”, and variants with arXiv, erratum and Lean. I also searched for shortest positive identities in nilpotent groups. I checked later papers citing the earlier work and searched the local mathlib and AI-result catalogue. I could not retrieve the full Manvel et al. and Krasikov–Roditty articles from their publisher URLs. The published definitions and numerical baseline above come directly from Dudík–Schulman and Chrisnata et al. The October 2026 paper treats restricted classes and weak reconstruction. The September 2026 work bounds the number of distinct decks asymptotically. I found no earlier exact value, length-48 witness, or correction superseding the published table. Publication priority remains uncertain. [Angal et al.](https://arxiv.org/html/2610.41110v1) · [Nilforoushan and Parvaresh](https://arxiv.org/abs/2609.23106)

## Witness and scope of the submitted exclusion

I compared every one of the 128 coordinates, first using a prefix-count recurrence and then by a second method that partitions seven-position embeddings at their fourth position. For a fixed middle position the left and right triple choices are independent, so their eight-bin histograms give all its contributions. The proposed word begins with 1 and ends with 0, so it differs from its reversal. Each deck has total 73,629,072, exactly the number of seven-position subsets. Flipping the first bit destroys equality. [Witness check](crosscheck/witness.py)

I reconstructed the coverage argument from the following implications.

1. Given an occurrence of a length-$j$ pattern, choose the other $k-j$ positions. Grouping the resulting marked $k$-sets by their word gives the lower-deck identity. The multiplier is positive for $j\le k\le n$. For cancellation there is also a direct recurrence. To recover the count of $p$ after deleting a common first letter, subtract from its old count the recovered count of its tail if its first symbol matches. Process patterns in order of increasing length. The analogous suffix operation follows by reversal. Conversely adding a common letter preserves equality. At lengths at most $k$, equality **through** $k$ distinguishes the entire word.
2. Strip the maximal common prefix and suffix of a distinct pair. A shortest collision already differs at both ends. In the submitted census $d_0=1$ fixes only the order of the two words, and $d_{n-1}$ may have either sign. There is no assumption about the interior bits, reversal, balance, runs, or complement. The optional reversal-only search cannot justify minimality by itself.
3. With $d_i=x_i-y_i$, counting one marked 1 with $a$ wildcards on its left gives the moment with coefficient `choose(i,a)`. They all vanish for $a<k$. These are the Taylor coefficients of the signed position polynomial about 1. They span all degree-below-$k$ polynomial tests over the rationals.
4. At shifted argument $(i-1)/2$ the odd positions yield integer binomials, so their even-position counterparts sum to an integer. At $i/2$ the parities interchange. Every required half-integer exponent is a nonnegative integer shift of $-1/2$. In degrees through $k-1$, multiplying the series for $(1+t)^{-1/2}$ by that integer power of $1+t$ gives denominators dividing $4^{k-1}$. This handles $i=0$ too. These are necessary restrictions only.
5. Every signed assignment has exactly one restriction to each quarter. Lists at a residue key preserve multiplicity. The two joins first impose integrality and then match opposite ordinary moment vectors, retaining both sign masks. In the fractional packed key, the per-digit bias is a multiple of $M=4^{k-1}$, exceeds the largest possible negative digit magnitude, and the maximum biased digit is below the radix. Low-bit masking therefore computes independent residues even when the packed sum before bias is negative. For the ordinary packed key, absolute final differences are bounded by `choose(n,a+1)`, below the radix. Repeated reduction modulo the radix proves injectivity of the zero test.
6. Once the sets $P,Q$ of positive and negative signs are fixed, every pair comes from one choice of the common-one set $T$. For ordered marks $i<j$, choosing the wildcards before and between them gives `choose(i,a) choose(j-i-1,b)`. In the difference of counts, free/free terms cancel, opposite signs contribute zero, equal fixed signs determine the constant, and mixed fixed/free terms are linear in the free bit. Splitting $T$ and retaining **all** matching masks solves the resulting necessary equations exactly. Even if partial signed digits are large, it is the **final difference** that needs to have magnitude below the radix. Each coordinate counts a subset of all `choose(n,a+b+2)` tuples in each word, so that bound holds.
7. For each survivor, checking every binary pattern restores full sufficiency. Descending prefix-length updates ensure one new position is used at most once. Formatting the sign masks to exactly $n$ binary digits before reversing puts bit zero at the start of the printed word and preserves trailing zero letters.

## Full word enumeration and tests of the reductions

I visited every binary word at every length in the ranges below. For each word I grouped by total ones, sum of one-indices modulo eight, and a 64-bit linear function of its exact deck. The first two quantities are determined by the lower decks. The third is computed by weighting a pattern by the product of one coefficient for each letter and its position in the pattern. Splitting an embedding at the word midpoint evaluates this fingerprint in $k+1$ terms. Unsigned wraparound is intentional. Every bucket with multiple words is repartitioned by full, exact integer decks. Thus even an identically zero fingerprint would give the same counts. The program also checks the number of visited words. [Full-word enumerator](crosscheck/allwords.cpp)

| Deck order | All lengths enumerated | First length | Unordered pairs there | Distinct decks there | Direct comparison with submitted reduced-pair counts |
|---:|---:|---:|---:|---:|---:|
| 3 | 3–22 | 7 | 2 | 126 | 3–15 |
| 4 | 4–22 | 12 | 4 | 4,092 | 4–19 |
| 5 | 5–22 | 16 | 2 | 65,534 | 5–22 |
| 6 | 6–30 | 30 | 4 | 1,073,741,820 | 6–30 |

All distinct-deck counts in these ranges agree with Chrisnata et al., Table 1. The other columns test a distinction that matters past the first collision. At $n=22$, for example, orders 3, 4 and 5 give respectively 32,234,288, 127,860 and 1,408 **total** unordered pairs. Requiring different symbols at both ends leaves 3,425,784, 2,860 and 8. Every directly compared reduced count matched. At every enumerated length I also checked that a reduced pair of length $m$ contributes exactly $(n-m+1)2^{n-m}$ padded pairs to the total, summed over all reduced pairs. The unique maximal equal prefix and suffix recover the split. For order six the independent signed-difference search also returned exactly the four printed pairs, and the submitted separator counts for `0000001` reproduced. The brute-force comparison stops at 22 for orders 3–5 and at 30 for order 6. [Journal Table 1](https://www.aimsciences.org/article/doi/10.3934/amc.2021032)

I directly enumerated increasing index sets on every word through length seven to test extension multiplicities, removal of either end, and one-mark binomial counts. For $3\le n\le10$ and $2\le k\le\min(7,n)$ I enumerated every signed half against a rational integrality oracle and every normalized signed vector against ordinary power sums. For every admissible vector I compared **the set of common-bit masks** to literal counts of the two-mark wildcard patterns, then checked the intermediate counters. All comparisons passed. The supplied self-test also passed. A weight-preserving adjacent swap in the reversal caused the submitted checker to raise `ValueError("deck mismatch")`. [Filter and negative tests](crosscheck/layers.py)

## Independent search design

I changed both stages of the search. My checker splits the **contiguous** left and right halves and visits ternary positions from the outside inward. It allows equal bits at either end, and it accepts either sign at either end. For a polynomial $p$ of degree less than $k$, a partial assignment can be extended only if

```
abs(sum of d[i] p(i) over assigned positions) <= sum of abs(p(i)) over all remaining positions.
```

The right side includes the entire opposite half. For each degree I take a product of integer linear factors whose roots are spread over the opposite half. This makes the bound small there. Any choice of roots gives a valid inequality. On the right, local coordinate $n-1-i$ is also a degree-one polynomial of the original position. At a leaf I join the two halves on opposite **ordinary integer tuples** of binomial moments in the original coordinates. Every valid assignment survives every pruning inequality and has one such split. Swapping the pair so its first nonzero sign is positive is the only symmetry reduction. This gives a second enumeration of the signed differences without fractional binomials, parity splitting, or packed keys. [Independent census](crosscheck/census.cpp)

For each difference I enumerate the common bits with a binary decision tree. For every coordinate of the two-mark equation the possible contribution of unassigned bits lies between the sum of its negative columns and the sum of its positive columns. A branch dies only if the residual goal lies outside this interval in some coordinate. All surviving leaves undergo a full prefix-tree deck comparison. This shares the necessary marked-pattern identities with the submission, but uses separate code and pruning criteria at both stages. All signed calculations use integers. For example, the polynomial bound fits in 64 bits since $48\cdot47^6<2^{63}$. A binomial-moment component fits in 32 signed bits since it is bounded by `choose(48,7)`. The unsigned masks hold all 48 positions.

### What the two searches returned

I ran the contiguous search separately for **every** $n=7,\ldots,48$. Its full pair lists matched the submitted search at every length. For each $n$, its count of one-mark differences spanning both endpoints also matched the submitted count. The unrestricted rows below include differences supported strictly inside the word.

| $n$ | Left / right half assignments surviving interval pruning | Nonzero one-mark differences up to swap | Of these, spanning both ends | Completions passing two marks | Equal full decks, unordered pairs |
|---:|---:|---:|---:|---:|---:|
| 47 | 528,573 / 599,515 | 1,163 | 132 | 0 | 0 |
| 48 | 1,004,497 / 1,004,497 | 1,810 | 240 | 6 | 6 |

All six pairs returned at 48 match the representatives printed in NOTES, letter for letter. I checked their reversals, all six distinct deck vectors, twelve distinct words, and closure of the pair list under complement. This yields $D_7(48)=2^{48}-6$. There is a second way to use just the unrestricted length-48 row. Any shorter collision with $n\ge7$ could be padded on the right by zeroes to make a length-48 collision with a common last letter. None of the six has a common last letter.

With a fresh directory, the submitted 98-row `--all` replay took **5.83 s** and peaked at **428,312 KiB** on this machine. I used no prior checkpoints. Its order-seven rows at 47 and 48 had the reported four intermediate counters. The separate submitted `--reversals 48 7` command returned the same list. The independent C++ run with undefined-behavior sanitization took **2.35 s** and **128,928 KiB** for length 48 alone. These are measured runtimes for different workloads.

## Lean audit

| Lines in Check.lean | What I checked |
|---|---|
| 1–13 | The only import is Mathlib. Boolean lists give the binary alphabet. The empty pattern has one embedding. For a nonempty pattern the recursion partitions embeddings into those skipping or using the first position. Both recursive calls decrease the termination measure. |
| 15–32 | The suffix table holds one count at every suffix, including the empty suffix. The nonempty update uses the count for skipping and the old tail count for using. Its fallback has the required zero for a nonempty pattern against the empty suffix. The nonempty specification supplies a head to `head!`. |
| 34–60 | `extend_spec` proves the update on actual suffix tables by induction on the word. The local helper only exposes their nonempty-list shape. `table_spec` proves correctness for every pattern by induction, including the all-ones base table for the empty pattern. |
| 62–69 | `patterns` prepends **both** Booleans, and `listed` proves membership for every Boolean list at its own length. There is no hypothesis about a pattern's first symbol or weight. |
| 71–76 | The string contains only 0 and 1 and is the submitted witness. The conjunction asserts length 48, inequality with its reverse, and equality of literal occurrence counts for every length-seven list. Reversal preserves length. |
| 77–87 | `decide +kernel` proves agreement on the finite pattern list. The other two conjuncts use `decide`. Membership, `table_spec` and `suffix_head` transfer that computation to the specification. The theorem has no parameter assuming a successful census. Its scope is the upper bound. |

The standalone check succeeded. `#print axioms SevenDeck.witness48` reported exactly `propext`, `Classical.choice` and `Quot.sound`. I found no proof hole, native decision axiom, or assumption of the upper bound. There is no Lean theorem in this file for absence below 48 or the six-pair count. [Lean theorem](Check.lean)

## Reproduction

From the repository root, the following commands rebuild and run the independent checks. The full-word executable prints length, order, words visited, distinct decks, unordered pairs and pairs differing at both ends. Each length is a separate job and can be restarted separately.

```bash
r=results/seven-deck-collision/referee
s=.scratch/seven-deck-collision/referee
mkdir -p "$s"
lean/capped.sh -m 6G python3 "$r/witness.py"
lean/capped.sh -m 6G python3 -B "$r/layers.py"
lean/capped.sh -m 6G g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all "$r/census.cpp" -o "$s/census"
for n in {7..48}; do lean/capped.sh -m 6G "$s/census" "$n" 7; done
lean/capped.sh -m 6G "$s/census" 30 6
lean/capped.sh -m 6G g++ -std=c++17 -O3 "$r/allwords.cpp" -o "$s/allwords"
for k in 3 4 5 6; do
    top=22
    if [ "$k" = 6 ]; then top=30; fi
    for ((n=k; n<=top; n++)); do lean/capped.sh -m 6G "$s/allwords" "$n" "$k"; done
done
(cd lean && ./capped.sh -m 12G lake env lean ../results/seven-deck-collision/Check.lean)
```

**Public claim.** For binary words of any fixed length from 7 through 47, all seven-decks are distinct. The first collision occurs at length 48, where exactly six unordered pairs collide, each a word and its reversal. An independent exhaustive computation verifies minimality and the census. Lean verifies a length-48 witness.
