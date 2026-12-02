# Finite covers and witness arguments

## 1. Complete fair-deletion laws

Every subset of positions of an n-bit input has probability 2⁻ⁿ. Let H(x,t) count subsets spelling t. The integer score is the sum over all t (including the empty trace) of |H(x,t)−H(y,t)|. Divide by 2ⁿ⁺¹ for TV.

In trace.cpp a word t is encoded by its bits preceded by a sentinel 1. Reading an input bit b preserves each old histogram entry (skip) and adds it to entry 2t+b (retain). Descending index order uses the old entries exactly once. Induction gives the complete histogram. All entries are at most 32768, and each row sums to 2ⁿ. The code visits every 0 ≤ x < y < 2ⁿ. It discards a pair only when a partial sum of absolute differences strictly exceeds the score of an explicitly evaluated pair. It therefore retains every minimizer. For each n = 1,…,15 the cover has 2ⁿ(2ⁿ−1)/2 pairs, including 2,096,128 at 11, 8,386,560 at 12 and 33,550,336 at 13. No symmetry assumption enters either search.

In trace_cross.cpp the complete mask loop constructs each histogram independently, in sparse form. Sending each trace to its first six bits (or to the entire shorter trace), or to its last six bits, is deterministic. Summing differences within those bins can only decrease L1. Survivors of both lower bounds are scored by twice (2ⁿ minus the sum of coordinatewise minima). Each block retains all ties at its own minimum. Taking the minimum across blocks and comparing every pair attaining it cross-checks both implementations. Simultaneous reversal and complementation permute trace outcomes. Only the final presentation uses these symmetries.

**Why the single-defect plateau occurs.** For n=2m compare the single-one words with m−1 and m zeros to the left of the one. Zero-only traces have identical laws. At trace 0ⁱ10ʲ the signed count in the first law minus the second is

    binom(m,i) binom(m,j) (j−i)/m.

This follows by conditioning on retaining the one. Summing over j−i=d by Vandermonde gives binom(2m,m+d). The identity d binom(2m,m+d) = m [binom(2m−1,m+d−1) − binom(2m−1,m+d)] telescopes over d>0. Thus L1 in mask counts is binom(2m,m), and TV is binom(2m,m)/2^(2m+1).

Append the same bit to both inputs. The new signed histogram is the old signed histogram plus its copy with that bit appended. For bit 1 the two supports have respectively one and two ones, hence are disjoint. For bit 0 the two terms at 0ⁱ10ʲ have signs of j−i and j−1−i when nonzero. These adjacent integers cannot have opposite strict signs. Thus both extensions double the L1 mask count and preserve the TV. The formula proves equality for these witnesses at every length. Exhaustive search establishes optimality only over the reported finite range. At 11, 13 and 15 the two endpoint-bit choices, reversal and complement exhaust all minimizers. At 7 there are additional families.

## 2. Ordered tanglegrams

Use the same distinct leaf labels on the two trees to indicate the matching. Swapping children anywhere preserves a labelled rooted tree. Encoding a fork by a parenthesized pair of its recursively sorted child strings is a complete invariant by induction and unique parsing. Fix a canonical left shape and give its leaves consecutive letters in traversal order. Every labelled right tree occurs by starting with its shape and permuting those letters. Sorting children on the right removes precisely the choices of ordering at its forks.

Two resulting right trees are equivalent for this fixed left shape precisely when a leaf automorphism of the left shape relates them. Generators are the generators in each child subtree extended by the identity on the other, together with the exchange of the two entire blocks when those child shapes agree. A rooted automorphism either fixes or exchanges the two branches, proving completeness by induction. The graph traversal from each as-yet-unassigned right tree along generator images therefore labels exactly its orbit. Sorting traversal order only chooses representatives. Distinct left shapes always have distinct parent classes.

To form each card remove the same letter in both trees and replace each unary fork with its survivor, including at the root. Renumber the surviving letters in an order that restores the canonical unlabelled left shape, then look up the relabelled right tree in that smaller shape’s orbit table. Ties in restoring the left canonical order differ by a left automorphism and give the same ID. Sort the n card IDs including repetitions, and compare globally across **all** left and right shapes. At n=7 the prequotient cover is 11²·7! = 609,840 matchings. The 25,595 quotient representatives yield 179,165 cards. Each sorted signature occurs exactly once.

To count the portion outside the all-size caterpillar theorem, fix a caterpillar on the left. It permits only the transposition of its cherry. There are 11!!=10,395 rooted binary right trees with seven named leaves (insert each new leaf above the root or on any edge). A labelled right tree fixed by that single transposition must have the transposed leaves as a cherry. Otherwise some proper descendant clade of their LCA contains one of them and another fixed leaf, and its image would overlap it without containment. Contracting the cherry leaves 9!!=945 fixed trees. Thus there are (10,395+945)/2=5,670 classes with a caterpillar on a specified side. There are 1,320 with both sides caterpillars by the §4 catergram formula. Inclusion–exclusion leaves 25,595−2·5,670+1,320=15,575 with neither side a caterpillar.

The Figure 8 control labels left leaves 1,…,6 from top to bottom. The left tree is ((1,(2,3)),(4,(5,6))). The right tree has shape (a,(b,((c,d),(e,f)))). Its labels in display order are 2,5,1,4,3,6 and 2,5,3,4,1,6. The second diagram exchanges left labels 1 and 3 on the right. Literal verification minimizes over all simultaneous relabellings. Lean instead labels leaves by rank in every planar embedding of the left tree and takes the minimum concatenated pair of prefix codes. These labelings form an isomorphism-invariant family, and equality of one pair of codes supplies a matching-preserving isomorphism. Repeated cards remain repeated in both checks.

## 3. Unordered rooted binary shapes

The root of any non-leaf shape has an unordered pair of smaller shapes. Enumerate all leaf-count splits and all such child pairs, deduplicating sorted fork codes. To get a k-card from a parent with children A and B, take i leaves from A and k−i from B for each feasible i. Independent choices give the product of the multiplicities. An empty restriction in either child leaves the other child as the card. Each subset occurs once in this partition. Comparing supports gives set decks, comparing the full count maps gives multidecks. The first injective k is recorded separately for each convention.

The independent verifier generates shapes instead by splitting any leaf into a cherry. Every full binary tree with at least two leaves has a cherry (use a deepest leaf), whose contraction reverses that move. It constructs all smaller decks by repeated single deletions. If the current card size is k, each fixed subset of k−1 leaves is contained in exactly n−k+1 subsets of size k. Divide the deletion-chain counts by that factor at each step. This verifies the full thresholds by a different generation and restriction method.

The seven-leaf lower witness has equal size-five supports. Each smaller set deck is the union of the smaller restrictions of those five-cards, because each smaller leaf subset extends to five leaves. At size six every one of the 11 signatures is different. Hence R(7)=6. The size-four multideck already distinguishes all 11.

### A hand certificate for R(7)

Write 1, 2 and 3 for the unique shapes on those leaf counts. Denote the four-leaf caterpillar and balanced shape by A and B. The five-leaf shapes are U=(1,A), V=(1,B), W=(2,3). The six-leaf shapes are P=(1,U), Q=(1,V), R=(1,W), S=(2,A), T=(2,B), H=(3,3). Their five-leaf set decks are respectively U, UV, UVW, UW, VW and W, where concatenation denotes a set of codes. These follow by deleting a leaf in each child in turn.

| Seven-leaf shape | Six-leaf set deck |
|---|---|
| (1,P) | P |
| (1,Q) | PQ |
| (1,R) | PQR |
| (1,S) | PRS |
| (1,T) | QRT |
| (1,H) | RH |
| (2,U) | PS |
| (2,V) | QST |
| (2,W) | RST |
| (3,A) | SH |
| (3,B) | TH |

The three possible root splits supply every row and the eleven signatures differ. Both (1,R) and (1,S) have five-deck UVW by taking the union of the five-decks of their six-cards. This proves the set threshold directly.

### A hand certificate for the seven-leaf multideck threshold

There are only two four-leaf shapes. Knowing the number B(T) of balanced four-leaf restrictions gives the whole four-multideck, since the total is binom(7,4)=35. For a root split of sizes a,b, a balanced card is either entirely inside one child or uses two leaves from each. Thus B(T)=B(A)+B(B)+binom(a,2)binom(b,2). Below four leaves the count is zero. At four leaves the two counts are 0,1. At five the three counts are 0,1,3. At six they are 0,1,3,6,7,9. At seven the possibilities by root split are

| Split | Balanced four-card counts |
|---|---|
| 1+6 | 0, 1, 3, 6, 7, 9 |
| 2+5 | 10, 11, 13 |
| 3+4 | 18, 19 |

All eleven counts differ. Every three-card has the sole three-leaf shape, so smaller multidecks cannot distinguish them. One integer already reconstructs the entire seven-leaf shape.

## 4. Unrestricted nine-deck exclusion

For a fixed word length n ≥ 9 the literal nine-deck determines every shorter deck. For a fixed shorter pattern t, sum the counts of its occurrences in each nine-card over the nine-deck. Each occurrence in the full word was counted exactly binom(n−|t|,9−|t|) times. Encode a word by the ordered product of (1+X_b) over its letters in noncommuting variables, truncated above degree nine. Its coefficients are exactly those shorter-deck counts. A factor with constant term one is invertible in this truncated algebra. Thus a common prefix or suffix can be cancelled or appended. Trim the common prefix of a colliding pair, exchange the inputs to make the leading bit difference +1, and pad with common zeros on the right. Every hypothetical collision at a fixed length from 9 to N therefore gives a normalized through-order-nine collision at N. Trailing zero *differences* must be allowed. Before the common-bit solve we can trim them by the same cancellation argument.

Let dᵢ be the first word's bit minus the second's, i counted from zero. Summing the counts of all (j+1)-cards ending in one yields Σᵢ binom(i,j) times the bit at i. Hence Σᵢ dᵢ binom(i,j)=0 for j=0,…,8. This kills every polynomial in i of degree at most eight. For unassigned indices congruent to b modulo s, binom((i−b)/s,j) is integral there (also for negative integers in its top argument). Therefore the assigned indices must have zero fractional sum against that polynomial. This explains the residue tests at strides 2, 4 and 8 in the previous referee's ladder. Only a necessary subset of these tests is used. Hashes only select buckets. Final candidates pass all nine ordinary binomial equations over the integers.

At padded length 78 the first stratum assigns the 38 even positions other than fixed position zero, splitting them into 18 stored and 20 scanned trits. After that the remaining indices are odd. Next assign all indices 3 modulo 4. One of these 19 trits is peeled out of the lookup and restored in all three states. The remaining positions are 1 modulo 4. Assign the 1 modulo 8 positions next, leaving precisely 5 modulo 8. Finally join on the ordinary moment fingerprint. Equivalently the three fractional tests use (s,b) = (2,1), (4,1), (8,5), respectively. All disjoint sign groups and the peeled trit are assigned before decoding. Sharding partitions the scan into 81 disjoint intervals of 43,046,721 consecutive trit codes, with exactly 3²⁰ codes overall. Up to three threads share read-only tables and each writes its own atomic checkpoint. Padded 73 uses the original offsets 1,3,7 and padded 75 uses 1,1,5 without a peeled trit.

For a surviving sign vector, nonzero signs force the two bits, and every zero sign represents a free common bit. Tests with two specified one symbols and up to seven wildcards yield affine equations in those free bits because products with two free indices cancel. One solver first works over the field of two elements using wildcard positions before and after the two marks, then resolves remaining variables by enumeration or subset sums and tests literal decks. The other uses wildcards before and *between* the marks with row reduction modulo 65,521 and exhaustive sign completion. Both tried every core sign vector. Each modular condition is necessary for integer equality, so it cannot remove a true solution. The earlier [proof](../eight-deck-collision/PROOF.md) and [referee's derivation](../eight-deck-collision/CROSSCHECK.md) give the detailed completion and packing arguments. The independently implemented completion solvers agree on zero pairs.

At 78, 4,081 normalized one-mark candidates include exactly 537 with core length ≤72. The numbers with final nonzero sign at 73,74,75,76,77,78 are 199,269,399,588,762,1327. This cover has no symmetry restriction on either input. Hence each fixed length 9–78 has injective nine-deck. The reversal-only exclusion at lengths 79–108 in the earlier result supplies no unrestricted conclusion at these lengths.

### Independent first-stage parity join for the ninth-deck bound

The second sign search retains the earlier stream.cpp derivation and uses no candidate file from the first search to generate halves. On even i require the partial sums of binom((i−1)/2,j) to be integral for j=1,…,8. The missing odd indices make integral contributions and the full polynomial sum is zero. Likewise on odd i require partial sums of binom(i/2,j) to be integral. These necessary tests can be applied to each parity *independently*. The streamed code builds their fractional residues by Vandermonde expansion at floor(i/2) with shift ±1/2. The power of two 2^(j+v₂(j!)) clears each denominator. Products of odd consecutive-step factors in the numerator cancel the odd part of the factorial, or equivalently binom(−1/2,t)=(−1)^t binom(2t,t)/4^t and binom(1/2,t)=binom(−1/2,t)+binom(−1/2,t−1). Each packed field has a guard bit for residue addition and subtraction.

In each parity, split its 39 positions into two quarters. Store all normalized assignments in the first quarter in a fractional-residue table, then stream every assignment in the other quarter and output every match with the complementary fractional key. The first (stored) quarter contains 18 even or 17 odd positions. Position zero is fixed to + in the even case. To checkpoint long generation each scanned quarter is split by its first four ternary digits, giving 81 shards. For these four positions every digit is allowed. Prefix accumulation uses the same digit order as the base-three decode. Each shard writes records of a 64-bit ordinary moment fingerprint and the complete base-three sign code. A code for 39 ternary digits fits unsigned 64 bits. On the odd side negate the fingerprint. Equal even/odd fingerprints go to the same one of 128 disk buckets. Within each bucket sort both sides, join every repeated equal key without deduplication, decode both codes and verify all nine moments over the integers. A hash collision only adds work. This parity join and the nested stride-2/4/8 search have different candidate-generation paths, packing formulas and lookup schedules. The independent replay compares every emitted string before the completion solvers are used.
