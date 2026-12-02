# Referee report on binary eight-deck collisions

**Verdict — confirmed with corrections.** Independent exhaustive computations reproduce all four claims. The independent searches cover every requested length and reproduce both multiplicities at the first collisions.

| Claim | What can be said publicly |
|---|---|
| 1. Unrestricted eight-decks | **S(8) = 67.** At every fixed length 8–66 the eight-deck determines the word. At 67 exactly two unordered pairs collide. The four words are distinct palindromes and form two doubleton deck classes, giving 2⁶⁷ − 2 distinct decks. The published upper bound was 81. |
| 2. Word versus reversal | **R(8) = R(9) = 109.** At 109 exactly two unordered reversal pairs collide for either deck. A paper proof identifies the two reversal conditions. Independent enumeration supplies the first length and the pair count. |
| 3. Unrestricted nine-decks | **73 ≤ S(9) ≤ 109.** The lower bound covers *all* words. The upper bound has explicit witnesses. Unrestricted collisions at lengths 73–108 remain undecided here. |
| 4. Reconstruction threshold | **K(n) = 8 for 48–66, and K(n) = 9 for 67–72**, inclusive. The length-48 seven-deck collision pads to every length in the first interval. The length-67 eight-deck collision does the same in the second. Eight- and nine-deck injectivity on the respective intervals supply the matching upper bounds. |

Lean certifies the explicit witness equalities. The exclusions and exact multiplicities are independently reproduced finite computations.

The length convention throughout is a **fixed** word length $k\le n$. A pair is unordered, but the words retain their binary labels. Complementation can give a second pair. A word and its reversal count as a pair only if they differ.

## Source, convention, and witness checks

Dudík and Schulman define $S(k)$ in Definition 2 by occurrence counts through order $k$. Their §1 gives the extension identity connecting that definition to the multiset of exactly $k$-letter subsequences. Their journal §4 gives **81** as the previous upper bound at eight and **131** at nine. The OEIS data file records the first six terms and the same upper bounds. I checked the journal paper, OEIS, the later enumeration paper and searches for eight-decks, 67, binary binomial equivalence, an erratum, and formalizations on 2026-11-29. The 2026 Angal et al. paper concerns restricted classes and weak reconstruction. I found no published determination superseding these numbers. This search does not establish publication priority. [Dudík–Schulman](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf) · [OEIS A335892 data](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A335/A335892.seq) · [Chrisnata et al.](https://www.aimsciences.org/article/doi/10.3934/amc.2021032) · [Angal et al.](https://arxiv.org/abs/2610.41110)

I recomputed the displayed data by processing maximal constant runs. A run of length $r$ appends $j$ copies of its symbol in exactly $\binom rj$ ways. Multiplying these contributions and truncating at the required degree gave all **256** counts for each of the four 67-bit words, and all **512** counts for each of the four 109-bit words. At each length the two pairs have different deck vectors. Each eight-deck at 67 sums to 6,522,361,560 and each nine-deck at 109 to 4,263,421,511,271. I separately checked the eight-decks at 109, the symmetries and the inequality of the two words in every pair. Swapping unequal adjacent symbols in one word broke every tested equality while preserving length and weight. [Independent witness and literal oracle](crosscheck/literals.py)

## Reconstruction of the submitted proof

1. **Lower decks.** Extend each occurrence of a $j$-letter pattern $p$ to a marked $k$-set. Counting by the induced word $q$ gives $\binom{n-j}{k-j}N(p,w)=\sum_{|q|=k}N(p,q)N(q,w)$. The multiplier is positive on the stated domain.
2. **Padding, cancellation and multiplicity.** The degree-$j$ coefficients of $G(w)=\prod_i(1+X_{w_i})$ count embeddings. Truncation at $k$ makes each factor invertible by the finite geometric series, so either common end can be added or removed. Distinct words stay distinct after trimming common ends. At length at most $k$ the word itself occurs in its through-$k$ deck. An unordered reduced pair has a unique orientation $d_0=+1$, and its last difference may have either sign. A reduced pair of length $m$ gives $(n-m+1)2^{n-m}$ pairs at $n$, since the maximal common prefix and suffix recover both the split and the padding. For a reversal collision with equal ends, remove both ends together. The result is still a distinct reversal pair.
3. **One marked position.** Write $d_i=x_i-y_i$. Counting $a$ wildcards followed by a one gives $\sum_i d_i\binom ia=0$ for $0\le a<k$. These sums are the Taylor coefficients of $D(z)=\sum_i d_i z^i$ at 1. The binomial polynomials span all polynomial tests of degree below $k$. This condition is necessary. The submitted length-49 difference passes nine such tests and fails a literal eight-deck test.
4. **Fractional parity tests.** In the polynomial test $\binom{(i-1)/2}a$ the odd-index terms are integral, hence so is the sum on the even indices. Use $\binom{i/2}a$ to exchange the roles. The denominator of the half-integer binomial divides $2^{a+v_2(a!)}$, including at $-1/2$. The odd part of $a!$ divides the numerator product after clearing powers of two, since an arithmetic progression of step two runs through all residues modulo any odd prime power. The in-memory common denominator $4^{k-1}$ suffices. Matching opposite fractional residues within each parity and opposite ordinary moments across parities keeps every solution. Each ternary vector has exactly one restriction to the four groups.
5. **Representation and joins.** In the submitted stream code an extra bit in each residue field absorbs a carry, or supplies a borrow before subtraction. Masking restores separate residues. The order-nine build needs its wider key. Three-way enumeration records zero and both signs except for the expressly fixed ends. The base-three codes fit in 64 bits. The multimap, equal-key ranges and disk buckets retain duplicates. A linear hash modulo $2^{64}$ cannot separate equal moment vectors. Decoding and comparing integer moments removes false positives in the stream path. The in-memory candidate counter is a projection count until checked independently.
6. **Two marks and common bits.** For $i<j$, $H(i,j)=\binom i\ell\binom{j-i-1}h$ counts the placements of external wildcards before and between the marked positions. Extend $H$ symmetrically with zero diagonal. Put $c_i=x_i+y_i-1$. The signed letters are $c_i\pm d_i$, with $c_i=0$ on the support of $d$. The product difference on $i,j$ is $2(c_i d_j+c_j d_i)$. The resulting equation is homogeneous and linear in the free signs. Equivalently, work with free bits in $\{0,1\}$ and a known fixed/fixed term. In reversal mode a mirror orbit has one common bit and a central singleton contributes once. Sign negation complements both words and exchanges them.
7. **Solving and certifying completions.** Reduction modulo 65,521 keeps every integer solution. After row reduction each pivot is determined by the nonpivots. Trying all nonpivot signs and testing pivot residues for $\pm1$ is exhaustive, as is joining two lists for every allowed pair of pivot values. A full-column-rank homogeneous system has only the zero vector, which contributes no sign vector when there is a column. With zero columns one still tests the fixed pair. The alternative subset-sum calculation keeps every solution of $2s=T\pmod{2^{64}}$ by checking parity of $T$ and using modulus $2^{63}$. Fixing a free sign requires restoring its complement. The final descending-length trie update partitions embeddings by use of the new position, so exact comparison is sufficient. At the reported sizes $\binom{109}{9}<2^{63}$.
8. **All wildcard tests.** A tuple of marked ones contributes a product of binomial coefficients from the gaps before, between and after the marks. Expanding a required zero as one minus a required one recovers literal pattern counts by inclusion–exclusion. One- and two-mark constraints alone need no sufficiency assumption because the final check uses literal counts.
9. **Reversal parity.** Substitute $X_b\mapsto(1+X_b)^{-1}-1$. For $A=G(w)$, $B=G(w^{\rm rev})$ this sends $A-B$ to $B^{-1}(A-B)A^{-1}$. At its first nonzero homogeneous term the right side preserves the coefficient, and substitution multiplies it by $(-1)^j$. Thus $j$ is even over the integers. Distinct words have a first differing degree, at latest their full length. Every reversal collision through degree eight therefore agrees through nine. For two palindromes, substitution gives $A^{-1}-B^{-1}=-A^{-1}(A-B)B^{-1}$, so their first differing degree is odd.
10. **Reversal enumeration.** Antisymmetric differences cancel all even centered powers. The odd powers of the positive radii of orders 1, 3, 5, 7 form the remaining one-mark tests at orders eight and nine. Scaling all radii by two has no effect. The center difference vanishes, and differing ends orient the outermost sign. For any linear combination $P$ of these four powers, the needed remainder is bounded by the sum of $|P(t)|$ over unassigned radii. Thus the submitted supporting-plane cuts are necessary. The inner-table join compares all four moments. The five outer trits following the normalized sign partition each long length into $3^5=243$ jobs. Signed dot products fit in 64 bits by the stated $8\cdot55\cdot109^7$ bound, and the subset fingerprints use unsigned arithmetic.
11. **Discovery restrictions and lifts.** A product of $k$ binomials $1-z^{a_i}$ vanishes to order $k$ at one. Later shifts of at least $a$ cannot alter lower coefficients. Reflection gives sign $(-1)^k$, and symmetric common bits give the indicated word symmetries. Exhaustion requires dropping the product restriction. For a shared through-$k$ deck, write $E=U-V$ for the difference of word series. In $EC^{-1}V-VC^{-1}E$, degree $k+1$ cancels because the other factors have constant term one. A seam giving two distinct positive words therefore yields an upper witness at order $k+1$. Neither construction classifies the first collision.
12. **One padded length covers smaller ones.** Trim the common prefix, orient positively and append common zeros to reach the target length. The two padded words remain distinct and have equal counts through $k$. A search with free trailing differences covers every shorter length. One may instead fill only the core ending at the last nonzero difference, using lemma 2 to recover its full pair count at every length. The threshold identity $K(n)=\min\{k:S(k)>n\}$ follows from padding and lower decks.

## Independent unrestricted exclusion

My first stage fixes only $d_0=1$. It assigns the other positions in the groups **even**, **1 modulo 4**, **3 modulo 8**, and **7 modulo 8**, in that order. After a step the unassigned positions all have the form $i=b+st$ with integral $t$. For every $j<k$, the partial sum of $d_i\binom{(i-b)/s}{j}$ must be integral because the rest consists of integers and the full polynomial test is zero. This successive test allows a direct lookup of the next group. The submitted search instead constructs both entire parity lists and joins them on ordinary moments. The two algorithms share the polynomial necessity in lemma 3. [Independent sign search](crosscheck/ladder.cpp)

For strides 2 and 4 I use all degrees. At stride 8 one top-degree test suffices for pruning. To compute its fractional numerator for $s=2^h$, multiply the $j$ factors $i-b-sa$, then multiply by the modular inverse of the odd part of $j!$. The residue has $hj+v_2(j!)$ bits. The final group joins on a linear hash and every survivor is compared in **all** ordinary integer moments. Every group table stores an entry per ternary assignment even if several assignments have the same key. The even positions are split once for lookup. Disjoint scan-code intervals are checkpointed by atomic rename, including those with zero hits.

For completion I used two literal ones with wildcards **before the first and after the second**, giving weights $\binom ia\binom{n-1-j}b$. For each free bit their parity columns form a linear system over $\mathbb F_2$ with the fixed/fixed term on the right. My solver constructs its affine solution space, including a basis for duplicate or dependent columns. It enumerates small nullspaces directly. For larger ones it joins all binary subsets on a linear projection of the integer equations. Both paths end in exact deck comparison. Trailing common positions are removed before this solve. [Independent common-bit solver](crosscheck/fill.cpp)

| Padded length | Order | Normalized signed differences, all core lengths | Full unordered core pairs | Conclusion |
|---:|---:|---:|---:|---|
| 48 | 7 | 647 | 6 | All six refereed word/reversal pairs, each of core length 48 |
| 55 | 8 | 120 | 0 | Separate shorter run |
| 67 | 8 | 13,155 | 2 | Both of core length 67 |
| 72 | 9 | 537 | 0 | Excludes every fixed length 9–72 |

At order eight the independent count for **every** core length 8–67 agrees with the submitted candidate counter. At 64, 65, 66 and 67 the counts are 952, 2,274, 2,739 and 5,166. At order nine only 133 of the 537 differences reach the final position at 72. Forbidding a zero last sign in that single row would lose the coverage of shorter words. For 64–67 and the padded order-nine row I also compared the entire signed-difference sets against all 128 submitted match files per length. The lists agree entry for entry after sorting. The independent length-67 sign enumeration took 102 s and peaked at 1,334,580 KiB, followed by 12 s for completion. At 72 the corresponding figures were 131 s, 2,812,324 KiB and 6 s. **Every length 49–66, both the count and identities at 67, and the lower bound 73 at order nine are independently covered.**

## Independent reversal search

I used a knapsack bound that conditions on the **exact remaining first moment**. For each prefix of the ordered positive radii and a chosen odd polynomial $P$ of degree at most seven, my table stores the maximum of $\sum_t e_tP(t)$ among ternary signs with $\sum_t e_t t=s$. The empty prefix allows only $s=0$. A new radius has exactly three transitions, with signs zero, plus and minus. Negation gives the minimum at $s$ as the negative of the maximum at $-s$. Thus a partial assignment can be rejected whenever its required moment lies outside a conditional interval or its required first moment is unattainable. Integer roots used to choose $P$ affect speed only. The inner sign table checks the entire residual vector of odd powers, including all assignments sharing its hash bucket. My four outer trits give **81** disjoint checkpoint files per length. The submitted long runs use 243. [Independent radial search](crosscheck/radii.cpp)

For each surviving antisymmetric difference, I assigned common bits by mirror orbit, using one position at an odd center. To evaluate the before/after two-mark coefficients I tabulated contributions of **binary support masks** for blocks of eight radii and subtracted the table for the negative support from the one for the positive support. If the resulting columns are $q_i$, the subset of positive common signs must satisfy $\sum_{i\in B}2q_i=\sum_i q_i$ modulo $2^{64}$, with the left sum over that subset and the right over all orbits. Each complementary subset match leads to exact deck comparison. One free sign can be fixed because the program explicitly tests both it and its global negation. [Independent reversal completion](crosscheck/reversal_fill.cpp)

I regenerated the reversal row at **every length 64–109**, including the exact intermediate count at each length. All completed shard totals and both final word pairs match the submitted census. At lengths below 64, unrestricted nine-deck injectivity and the reversal identity give the exclusion. At 48 the order-seven radial run returns all six known pairs. At 48 and 64–72 I also compared the *sets* of radial differences against the antisymmetric subset of the independent unrestricted search at the corresponding order.

| Length | Order | Normalized reversal differences | Full reversal pairs |
|---:|---:|---:|---:|
| 48 | 7 | 61 | 6 |
| 100 | 9 | 162,389 | 0 |
| 106 | 9 | 1,247,491 | 0 |
| 107 | 9 | 662,905 | 0 |
| 108 | 9 | 2,289,273 | 0 |
| 109 | 9 | 1,596,360 | 2 |

## Direct tests of the reductions

- I checked the extension identity by enumerating the actual marked index sets on every word through length seven. On every word through length eight I compared the run-length verifier to direct subsequence enumeration, tested cancellation and padding on deck classes, and checked all one/wildcard gap patterns through degree four against the product-of-binomials formula.
- I enumerated every normalized ternary difference through length ten for all tested orders 3–8 and compared the full admissible lists with ordinary power-sum tests. Through length 15 I compared both submitted fractional half counts against rational binomial enumeration for every order 3–8 that fits. I checked carry and borrow masks on simultaneous boundary values in every field at orders eight and nine, including the 67-bit packed key.
- I checked the signed two-mark formula against literal signed index tuples on every oriented pair with opposite first letters through length seven. The submitted checkpoint auditor also retested its modular completion solver on every eligible length-eight difference at orders 2–4 and on the known witness differences. Its 107-row audit passed on the historical outputs. That audit supplemented the separate searches above.
- For every normalized reversal sign vector through length 15, I compared the centered odd powers with all ordinary moments at orders 3, 5, 7, 8 and 9. Direct word enumeration through length eight verified even first discrepancy for reversal pairs. All pairs of distinct palindromes through length nine had odd first discrepancy. I checked pure-product divisibility and reflection for up to five factors of shifts 1–6, and positive seam reductions for all through-order-one or -two equal pairs up to length five and all seams up to length three.
- As a stronger negative test, I changed a *common* bit and its mirror in both words. This preserves the signed polynomial, every one-mark moment and the proposed symmetry. The indices were 3 and 63 in the 67-bit pair, and 3 and 105 in the 109-bit pair, numbered from zero. Both my literal computation and the submitted verifier rejected the altered pairs. [Literal checks](crosscheck/literals.py) · [Individual filter tests](crosscheck/filters.py) · [Comparison of finished runs](crosscheck/compare.py)

## Full-word collision censuses

I enumerated every binary word at each length in the four ranges below. The full-word oracle from the seven-deck referee groups words by weight, an index-sum residue and a concatenation fingerprint. Weight and index sum are themselves lower-deck statistics. Every duplicate fingerprint bucket is split by exact literal deck before counting unordered pairs. Each run asserts that it visited exactly 2ⁿ words. For the larger runs I expanded its half-weight array and length guard to accept 32-bit words and processed disjoint weight/residue buckets on four threads. [Full-word oracle](../seven-deck-collision/crosscheck/allwords.cpp) · [Runner and comparison](crosscheck/small.py)

For **every** reported cell, I compared the full-word count of pairs differing at both ends, the number of reduced pairs emitted by the submitted census, and the count returned independently by the residue-class search and binary completion. All three were equal. Expanding reduced counts by the padding multiplicity in lemma 2 also reproduced the full-word total at **every** length. The table gives that total, counting a class of size h as h(h−1)/2. A dash marks the end of that order’s brute-force range. The word lengths from k through 6 had zero collisions wherever defined. These cutoffs keep the explicit pair streams for orders three and four tractable. The billion-word and four-billion-word runs test orders five and six beyond their first collisions.

| Length | Three-deck pairs | Four-deck pairs | Five-deck pairs | Six-deck pairs |
|---:|---:|---:|---:|---:|
| 7 | 2 | 0 | 0 | 0 |
| 8 | 9 | 0 | 0 | 0 |
| 9 | 34 | 0 | 0 | 0 |
| 10 | 108 | 0 | 0 | 0 |
| 11 | 332 | 0 | 0 | 0 |
| 12 | 945 | 4 | 0 | 0 |
| 13 | 2,724 | 16 | 0 | 0 |
| 14 | 7,626 | 56 | 0 | 0 |
| 15 | 21,316 | 164 | 0 | 0 |
| 16 | 59,455 | 465 | 2 | 0 |
| 17 | 166,678 | 1,272 | 8 | 0 |
| 18 | 466,968 | 3,344 | 24 | 0 |
| 19 | 1,326,570 | 8,486 | 76 | 0 |
| 20 | 3,794,478 | 21,372 | 216 | 0 |
| 21 | 10,996,604 | 52,622 | 566 | 0 |
| 22 | 32,234,288 | 127,860 | 1,408 | 0 |
| 23 | 95,741,496 | 307,946 | 3,392 | 0 |
| 24 | — | 738,558 | 7,964 | 0 |
| 25 | — | 1,753,496 | 18,348 | 0 |
| 26 | — | 4,166,484 | 41,620 | 0 |
| 27 | — | — | 93,296 | 0 |
| 28 | — | — | 207,020 | 0 |
| 29 | — | — | 455,458 | 0 |
| 30 | — | — | 994,626 | 4 |
| 31 | — | — | — | 24 |
| 32 | — | — | — | 84 |

At length 22, for example, the three-deck has 32,234,288 unordered colliding pairs, of which 3,425,784 differ at both ends. At order six, the length-30 full-word count gives four pairs and 1,073,741,820 distinct decks, matching the journal’s Table 1. Distinct-deck counts alone do not give the pair count at lengths having classes larger than two. At order seven, the padded length-48 run checks all lengths 7–48. Its only six pairs match the previous referee’s exact word list, and the submitted C++ search independently emitted those same six at 48. [Journal Table 1](https://www.aimsciences.org/article/doi/10.3934/amc.2021032) · [Refereed seven-deck census](../seven-deck-collision/CROSSCHECK.md)

## Lean audit

| Lines in Check.lean | Scope and check |
|---|---|
| 1–13 | Mathlib import and binary lists. The recursion on a nonempty pattern partitions increasing embeddings by whether they use the head of the word. The empty pattern has one embedding. Both recursive calls decrease the length sum. |
| 15–32 | The table stores counts at all suffixes, including the empty suffix. The update uses the old count at the following suffix when the new symbols agree. The fallback supplies the singleton zero for a nonempty pattern against an empty word. The suffix list always has a head. |
| 34–60 | Induction on the word proves the update correct on actual suffix tables. The local helper exposes a nonempty-list shape. Induction on the pattern proves the full table specification, with all ones at the empty pattern. |
| 62–78 | Both Boolean head symbols appear in the pattern list. The membership lemma covers *every* list at its length. The bridge converts Boolean equality over that finite list into equality of the recursive occurrence counts for every pattern. |
| 80–96 | The three literals contain only binary digits and match the displayed words. The two witness theorems prove lengths, distinctness and uniform count equality. The reversal preserves length. The next two theorems give both palindrome identities at 67 and the eight-deck statement at 109. |
| 98–116 | Boolean negation complements each symbol. The last two theorems assert the complementary deck equalities. Distinctness of the two unordered pairs and distinctness of their decks were separately checked by the referee. All six headline axioms are printed. |

The standalone Lean run succeeded. Each of `EightDeck.witness67`, `witness109`, `palindromes67`, `reversal109Eight`, `complementary67` and `complementary109` reported exactly `propext`, `Classical.choice` and `Quot.sound`. The finite table decisions use the kernel. The lower bounds and completeness of the pair lists remain computer-assisted enumeration results. [Audited Lean file](Check.lean)

## Why the seven- and eight-deck examples differ

At 48, each of the six exceptional pairs consists of a word and its reversal. Each pair already separates at order eight, as the individual 256-count comparisons confirm. At 67 the two words in each exceptional pair are individually palindromic, and the two pairs are exchanged by complementing and swapping their members. Their respective counts of `000000001` are 173,191,030 versus 173,172,550 and 11,932,414 versus 11,930,734. Thus the first discrepancy is at degree nine. A reversal pair first differing at nine would contradict lemma 9. Indeed, *any* eight-deck reversal collision at length 67 would be a nine-deck collision there, which the independent unrestricted search rules out. The symmetry change is real. These parity identities explain which next degree can distinguish a given symmetric pair. They do not predict that a shortest pair at another order must possess either symmetry.

## Corrections and limits

- The summary needs **“at each fixed length from 8 through 66”**. For the literal eight-deck, lengths 1–7 have no eight-element index sets. Even the two one-letter words have identical empty eight-decks. The main definition has the intended domain. The same fixed-length qualification applies to the deletion-channel sentence.
- The in-memory column headed `one_mark_candidates` is a 64-bit projection count in the submitted executable. Our exact counts happen to agree at every length. Also, its final `DONE` counter counts full comparisons, so counting `PAIR` lines is essential. The supplied audit uses the actual pair lines.
- The standalone `families.cpp ... all` consumer relies on an upstream nonzero-difference check. Feeding it eight dots at order eight produced 256 lines labelled `PAIR`, each containing a word twice. The actual streamed inputs all have first sign +1, which rules out this control. The standalone `verify.py` explicitly checks distinctness. This interface defect has no effect on any reported census.
- Resource timings in NOTES and those in this report measure different programs. Independent verification covered mathematical results, witness data and candidate counts. Historical timings and scratch-space projections were outside the independent rerun. Publication priority remains uncertain. The conjecture that the unrestricted order-nine minimum equals 109 remains open in this review.

## Reproduction

From the repository root, the following command runs the independent searches, literal tests, full-word cross-checks, both census comparisons and the standalone Lean check. Use a fresh checkpoint directory to recompute everything. The submitted result code is invoked for cross-checks. Neither `ladder` nor `radii` reads a submitted candidate list, pair, or checkpoint to produce its results.

```bash
bash results/eight-deck-collision/crosscheck/run.sh .scratch/eight-deck-collision/fresh-referee
```
