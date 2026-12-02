# Research log

Read the seven-deck implementation, referee audit, and §§4–5 of the Dudík–Schulman paper. Its §4 table credits the small-order Fibonacci upper bounds to earlier work. The length-30 six-deck pairs already disprove a universal reversal description.

## Complete pairs at the first collision length

The first word begins with one. The second is printed in full even when it is the reversal. Orders 1–7 use the A6 census, with literal deck checks repeated here. Order 8 uses the unrestricted A13 census.

| k | First word | Second word | Reversals? |
|--:|---|---|---|
| 1 | `10` | `01` | yes |
| 2 | `1001` | `0110` | no |
| 3 | `1000110` | `0110001` | yes |
| 3 | `1001110` | `0111001` | yes |
| 4 | `100010110001` | `011000100110` | no |
| 4 | `100011010001` | `011001000110` | no |
| 4 | `100110111001` | `011100101110` | no |
| 4 | `100111011001` | `011101001110` | no |
| 5 | `1000011100000110` | `0110000011100001` | yes |
| 5 | `1001111100011110` | `0111100011111001` | yes |
| 6 | `100001110000010110000011100001` | `011000001110000100011100000110` | no |
| 6 | `100001110000011010000011100001` | `011000001110001000011100000110` | no |
| 6 | `100111110001110111100011111001` | `011110001111100101111100011110` | no |
| 6 | `100111110001111011100011111001` | `011110001111101001111100011110` | no |
| 7 | `100010101100010010110010001101010001011001000110` | `011000100110100010101100010011010010001101010001` | yes |
| 7 | `100011001100010011010010001100110001011000100110` | `011001000110100011001100010010110010001100110001` | yes |
| 7 | `100011001100010100110010001101001001011000100110` | `011001000110100100101100010011001010001100110001` | yes |
| 7 | `100110111001011011010011101100110101110011001110` | `011100110011101011001101110010110110100111011001` | yes |
| 7 | `100110111001011100110011101101001101110011001110` | `011100110011101100101101110011001110100111011001` | yes |
| 7 | `100111011001011101010011101100101101110010101110` | `011101010011101101001101110010101110100110111001` | yes |
| 8 | `1000101011000100101100100011010100010101100010011010010001101010001` | `0110001001101000101100010101100010100011010100011010001011001000110` | no |
| 8 | `1001110110010111010011101010011101011100101011100101110100110111001` | `0111010100111011010011011100101011101010011101100101101110010101110` | no |

## Sources and status

Dudík–Schulman define the threshold in Definition 2; §4 reports 81 for order eight and 131 for order nine, using the Choffrut–Karhumäki Fibonacci bound for these orders. Section 5.1 identifies the position-moment criterion with the one-mark wildcard tests. Their equivalence there concerns one-mark tests. The full k-deck includes multi-mark information. [Dudík–Schulman, journal version](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf)

Borwein–Mossinghoff determined the least degree of a nonzero height-one multiple of (z−1)^8 to be 41, and of (z−1)^9 to be 48. Combined with the one-mark implication this gives the published-results baseline 42 ≤ S(8) ≤ 81, independently of the in-house seven-deck result. The prior project's verified enumeration gives S(7)=48; none of its six minimal pairs passes the eight-deck test, improving that starting lower bound to 49. Chrisnata et al. enumerate exact deck counts through order six at length 30. The OEIS source file still lists six terms and gives both Fibonacci upper bounds. [Borwein–Mossinghoff, Tables 1–2](https://www.cecm.sfu.ca/~pborwein/PAPERS/P153.pdf) · [Chrisnata et al., Table 1](https://www.aimsciences.org/article/doi/10.3934/amc.2021032) · [OEIS master entry](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A335/A335892.seq) · [A6 referee review](../seven-deck-collision/CROSSCHECK.md)

I searched for 8-deck, binomial equivalence, S(8), 67, 81, scattered subword reconstruction, positive identities in free nilpotent groups, Lean, and later work referring to the 2003 paper. I checked the local lab catalogue, lead records and XrayMath tree. The restricted-class paper studies additional hypotheses and weak reconstruction. I found no prior determination of the eight-deck threshold or of the two reversal thresholds in these checks. Priority remains subject to independent literature review. [Angal et al.](https://arxiv.org/abs/2610.41110) · [Lejeune–Rigo–Rosenfeld](https://orbi.uliege.be/handle/2268/249124)

## Sequence of computations

1. Reused the A6 fractional-binomial and common-bit program with degree-eight arrays. It excluded each length 48–63. At 63 its two quarter tables and in-memory half join peaked at 4.59 GiB. A compact streamed join with 128 disk buckets extended the general census to 67.
2. The smallest-order signed differences factor into binomials. Enumerating pure products with symmetric common bits at every length 64–81 found length 67 first; later positives in this family are 72 and 77. The general census independently recovers the two 67-bit pairs. The palindromic-word condition excludes genuine even-order minimal pairs at some *earlier* orders, so this structured enumeration alone would give no minimality certificate.
3. A separate outer-to-inner reversal search recovered all six A6 pairs and excluded all normalized reversal pairs at every length 64–100. A pure-product search at order nine over 101–112 found its only positive length at 109. The unrestricted-in-the-reversal-family enumeration at 101–109 uses 243 disjoint endpoint-sign shards per length.
4. The original pure-family run at 101 spent minutes enumerating nonpivot signs. I interrupted it and replaced that step with the two-row meet-in-the-middle join. Only the completed replacement jobs contribute to the results.

## What the smallest examples suggest

All unordered minimal pairs at each order through eight give the *same* normalized signed polynomial for that order, although their common bits can differ. The ninth row describes both shortest reversal pairs. Their 109-bit length was found by the pure-product search and checked by exhausting all reversal differences, including nonproducts. Each entry lists a for the factors (1−z^a).

| Order | Length | Exponents |
|--:|--:|---|
| 1 | 2 | 1 |
| 2 | 4 | 1, 2 |
| 3 | 7 | 1, 2, 3 |
| 4 | 12 | 1, 2, 3, 5 |
| 5 | 16 | 1, 2, 3, 4, 5 |
| 6 | 30 | 1, 2, 3, 4, 5, 14 |
| 7 | 48 | 1, 2, 3, 5, 7, 12, 17 |
| 8 | 67 | 1, 2, 3, 5, 7, 12, 17, 19 |
| 9 | 109 | 1, 2, 3, 8, 10, 12, 18, 26, 28 |

Every product in the table has a zero of *exactly* order k at one. Its degree-k Taylor coefficient about one is (−1)^k∏aⱼ. Thus the single wildcard count Jᵏ1 separates each tabulated pair at the next order. At length 67 this signed count difference is 813,960 for both pairs. A literal binary separator is provided by the verifier as well.

In particular D₈=(1−z¹⁹)D₇. This predicts the lengths and signs of the two length-67 completions once the shift is chosen; solving the common-bit equations is essential. The chain of nested factor lists breaks between orders four and five, six and seven, and eight and the displayed order-nine witnesses. The evidence suggests the specific conjecture **S(9)=109**, since at each preceding odd order 1, 3, 5, 7 the first collision already occurs in the reversal family. A shorter pair outside that family would refute it. There is no fitted recurrence for general S(k).

The palindrome/reversal parity effect has an algebraic explanation. For two palindromic words the substitution in PROOF.md sends A−B to A⁻¹−B⁻¹, whose leading term is the negative of that of A−B. Thus two distinct palindromes first differ in an odd degree. For a word compared with its reversal they first differ in an even degree. Symmetry of a signed difference alone imposes no symmetry on the common letters.

Using the minimum-length pairs as inputs, the shortest positive seam lifts to the next order have lengths 4, 7, 12, 19, 30, 54, 94 and 129. The 67-to-129 lift is a reversal witness, already shorter than the published order-nine upper bound before the pure-product search. Ordinary Thue–Morse doubling gives lengths 256 and 512 at orders eight and nine. The verifier checks the full decks of both Thue–Morse pairs. For the position-only counterexample at 49, the eight-symbol pattern `00000001` has counts 14,401,478 and 14,288,976. It passes all nine single-position binomial tests.

## Resources and coverage

The per-length intermediate counts are in [coverage.tsv](coverage.tsv). “General” includes both end-sign possibilities, with the first sign normalized to +1. In the first in-memory implementation the candidate counter uses a 64-bit linear projection of the one-mark vector. In the streamed implementation every reported signed candidate passes the exact integer moments. At a first collision length there are no padded pairs. Past that length an endpoint-trimmed count must be distinguished from the total number of pairs.

| n | Even halves | Odd halves | Exact differences | Full eight-deck pairs | Stream stages, s | Peak process RSS, KiB |
|--:|--:|--:|--:|--:|--:|--:|
|64|39,565,755|79,131,510|952|0|25.0|1,077,856|
|65|72,005,693|122,925,681|2,274|0|39.5|1,078,100|
|66|111,571,448|223,142,896|2,739|0|66.0|1,356,396|
|67|205,988,238|346,068,577|5,166|2|97.2|2,176,364|

These times sum the quarter-generation and 128 disk-match subprocess times, excluding compilation, common-bit completion and process launch overhead. Each compressed half record occupies 16 bytes. The length-67 join writes 8.83 GB (decimal). Over 64–67 the geometric growth was 1.67× in records and 1.57× in time per added symbol. Extrapolating that short interval at the *same order* suggests about 68 GB for length 71 and about 0.54 TB for 75 alone. Those are projections, not runs. Individual quarter enumeration grows approximately threefold per four extra symbols; changing which side is stored can trade RAM for repeated enumeration. With 6 GiB per job and a few hundred GB of available scratch, the low seventies look plausible with hours and rebalancing. A straight run to the old bound of 81 would need a different storage strategy. The new unrestricted witness makes that run unnecessary.

Reversal halves use one sign per pair of mirror positions. The slower first version took 18.6 s at 96 and 84.0 s at 100; exact signed differences rose from 47,456 to 162,389. The revised code adds supporting planes, a blocked table for linear common-bit coefficients, and four workers. Aggregate memory for a parallel run is bounded by the single 6 GiB scope. Sharding changes wall time without removing exponential growth. The measured times exclude setup of the Lean environment.


At length 108 the four-variable moment test admitted 2,289,273 normalized reversal differences. None passed common-bit completion. At 109 there were 1,596,360, exactly two common-bit completions, and two full-deck pairs. They are the complementary pair of witnesses in verify.py. The 243 shards took 235 s of wall time at 108 and 353 s at 109 with four workers. The 109 row made 1,038,050,611 inner-table queries. It is a census only of word/reversal pairs. The generic parity-join estimate above does not apply to this reduced search.


For the K(n) table I also ran the general order-nine check allowing common trailing letters, at length 72. It retained 43,607,907 even and 135,459,013 odd halves. The two generation stages took 79.2 and 235.8 s with peak process RSS 4,301,152 KiB. Only 537 exact signed differences matched, and none passed the common-bit solve. This extends K(n)=9 through 72. It leaves lengths 73–108 unresolved for unrestricted nine-deck injectivity. There is no assumption that a shortest unrestricted pair has a particular symmetry.

The final replay checks also enumerated every length 8–47 at order eight and repeated the 63-bit row with the disk algorithm. The shipped audit compares the order-nine signed differences supported on 64–67 symbols against the order-eight lists with their next binomial moment tested directly. It exercises the general completion solver against brute-force words of length eight and the full known minimal-pair lists at orders six, seven and eight.

Final checks passed. The 107 census rows agree with the checkpoint audit. At 63 both general codes returned 712 signed candidates and zero pairs. The undefined-behavior-sanitized reversal executable recovered the six A6 witnesses at 48 and passed a 109-bit shard check. The standalone Lean check reported only `propext`, `Classical.choice` and `Quot.sound` for `EightDeck.witness67`, `witness109`, `palindromes67`, `reversal109Eight`, `complementary67` and `complementary109`. No exclusion or minimality claim is a Lean theorem in this file.

- Tool cross-check. Both stream modes now require a nonzero difference and return status 3 for an all-dot row.

- Mirror completion ties two common sites only when both differences are zero.
- The stream parameters require complete decimal integers before conversion.

### Round-three reference intake

The executable reads signed difference rows and integer deck parameters. The reference directory contains its spelling and independent completion control.

Reference library function count 0 → 0. The fuzz script is a standalone test driver.
