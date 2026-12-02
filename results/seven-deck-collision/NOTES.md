# Run A6

## Literature check

- OEIS A335892 states the binary multiset-deck problem and lists 2, 4, 7, 12, 16, 30. I checked the indexed entry and its 50 upper bound on 2026-11-29. [A335892](https://oeis.org/A335892)
- Dudík and Schulman, Definition 2, define the first length with two distinct equivalent words. Their §4 table gives 50 at k = 7 from the Choffrut–Karhumäki Fibonacci bound. Section 5.1 gives the one-mark and higher-mark position moment constraints. I checked these sections in the 2003 journal text on 2026-11-29. [Reconstruction from subsequences](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf)
- Chrisnata et al. define the deck by subsequence multiplicities. Table 1 in the journal paper gives 536,870,912 distinct six-decks at n = 29 and 1,073,741,820 at n = 30. This sharpens the earlier length-30 witness to S(6) = 30, and implies S(7) ≥ 30 by the lower-deck identity. The search below uses neither table entry as an input filter. Checked 2026-11-29. [Journal article and table](https://www.aimsciences.org/article/doi/10.3934/amc.2021032)
- Later-work search on 2026-11-29 used “7-deck”, “S(7)”, “7-equivalent”, “7-spectral”, “binomial equivalent”, “48”, “50”, “binary”, “shortest”, “subsequences”, “reconstruction” and searches including Lean and AI proof terms. I checked the recent restricted-class abstract, literature hits referring to the earlier papers, local mathlib, and the local AI-lab catalogue. I found no later exact S(7), prior 48-bit upper bound or Lean proof of this value. Angal et al. consider restricted classes and improve a weak reconstruction bound. This is a dated search result; priority remains open to correction. [Angal et al.](https://arxiv.org/abs/2610.41110)

## Search log

1. Derived necessary congruences by evaluating the one-position moment equations on half-integer binomials. Built a four-quarter ternary difference search, followed by a subset-sum join on two-position constraints. The first implementation in C++ used unsigned 64-bit linear combinations for the two ordinary-moment joins and exact deck comparisons for survivors. Hash coincidences could only add candidates.
2. Recovered the known endpoints at all six smaller k. At n = 30, eight normalized differences pass the k = 6 one-mark test. Four completions pass the two-mark and full-deck tests. The four distinct pairs below exhaust the deficit. At k = 7, no normalized difference at n = 30 even passes the one-mark test.
3. Checkpointed the length-by-length C++ search. The first positive seven-deck length is 48. The exploratory sweep also examined reduced pairs at 49 and 50. After 48, counting only pairs differing at both ends no longer counts every collision, because padding a shorter witness also works.
4. Implemented the shipped Python replay with exact unbounded integer moment vectors and direct rational half-integer binomials. Compared both implementations' four intermediate counters and complete pair lists at every common checkpoint. All matched. The Python run covered 98 (n,k) rows in 5.21 seconds, maximum RSS 429,168 KiB. A separate structured search at even length 48 generates antisymmetric differences from the even positions, reflecting to fill the odd positions, and requires the common bits to be symmetric. It independently recovers all six pairs within that family. The unrestricted census includes every family.
5. Compared the census with direct word enumeration for n = 1 through 8 and every k ≤ min(7,n), comparing actual normalized pair lists. Changing one bit of the witness's reversal fails verification. Checked the standalone Lean theorem from the existing workspace. The reported axioms are propext, Classical.choice and Quot.sound. Independent coordinator review is pending.

## Complete small thresholds

The search covered each length in each inclusive range. The only positive length in each row is the right endpoint.

| k | Lengths checked | Unordered pairs at first collision |
|---:|---:|---:|
| 1 | 1–2 | 1 |
| 2 | 2–4 | 1 |
| 3 | 3–7 | 2 |
| 4 | 4–12 | 4 |
| 5 | 5–16 | 2 |
| 6 | 6–30 | 4 |
| 7 | 7–48 | 6 |

## All length-30 six-deck collisions

The final columns give the counts of the pattern `0000001`. The eight words are distinct. Their four doubletons give D₆(30) = 2³⁰ − 4.

| First word | Second word | First count | Second count |
|---|---|---:|---:|
| `100001110000011010000011100001` | `011000001110001000011100000110` | 42,525 | 42,363 |
| `100111110001111011100011111001` | `011110001111101001111100011110` | 885 | 875 |
| `100001110000010110000011100001` | `011000001110000100011100000110` | 42,651 | 42,489 |
| `100111110001110111100011111001` | `011110001111100101111100011110` | 886 | 876 |

## Seven-deck coverage

For **each** n = 7 through 30 the number of normalized ternary differences passing (1) is zero. Subsequent counts below use the normalization in PROOF.md. The last column counts full unsigned word-pair completions passing (2). Every such completion at 48 passed all 128 exact comparisons.

| n | Differences satisfying (1) | Completions satisfying (2) |
|---:|---:|---:|
| 31 | 1 | 0 |
| 32 | 1 | 0 |
| 33 | 1 | 0 |
| 34 | 1 | 0 |
| 35 | 0 | 0 |
| 36 | 3 | 0 |
| 37 | 1 | 0 |
| 38 | 2 | 0 |
| 39 | 4 | 0 |
| 40 | 12 | 0 |
| 41 | 5 | 0 |
| 42 | 13 | 0 |
| 43 | 27 | 0 |
| 44 | 24 | 0 |
| 45 | 66 | 0 |
| 46 | 114 | 0 |
| 47 | 132 | 0 |
| 48 | 240 | 6 |

At 47 the parity integrality tests retain 285,857 even halves and 462,629 odd halves. At 48 the corresponding counts are 437,013 and 874,026. The six length-48 pairs below are represented by their member beginning with one. In each case the other member is its reversal.

```text
100010101100010010110010001101010001011001000110
100011001100010011010010001100110001011000100110
100011001100010100110010001101001001011000100110
100110111001011011010011101100110101110011001110
100110111001011100110011101101001101110011001110
100111011001011101010011101100101101110010101110
```

For each word, the seven-deck multiplicities sum to 73,629,072. The three representatives of weight 20 and their complemented pairs account for the six. An independent referee should first replay the exclusion and check the signed-difference coverage, which are the steps establishing minimality.
