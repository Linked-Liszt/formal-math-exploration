# Source and scope

## What the authors established

The arXiv abstract page lists v1 on 2024-08-28 and v3, the latest listed version, on 2025-03-16. The journal DOI is 10.1090/mcom/4096. I checked the statement against the author text, including the equivalence generators in §2.1, the compression convention in §2.2, and Theorem 5 and Conjecture 1 in §7. The journal landing page returned HTTP 403 to the fetch tool. [Version history](https://arxiv.org/abs/2408.15611v3) · [Author text](https://cs.uwaterloo.ca/~cbright/reports/periodic-golay-pairs.pdf) · [Journal DOI](https://doi.org/10.1090/mcom/4096)

For a binary pair of length $v$, let $a,b$ be row sums and $a',b'$ be alternating sums. Evaluating the complementary power spectrum at $+1,-1$ gives $a^2+b^2=(a')^2+(b')^2=2v$. All four numbers are even. Theorem 5 gives the two normal forms if the factorization of $v/2$ contains at most one occurrence, **counting multiplicity**, of any primes congruent to 1 modulo 4. Under that hypothesis there is at most one decomposition of $v/2$ as two squares up to signs and order. The paper's first theorem-exception with a pair is 50. The authors enumerated every length through 72 and found both row-sum types at 50 but no mixed example. The implication through 99 combines this census with the arithmetic theorem. Their length-90 existence computation was a restricted search. [§§6–7 and abstract](https://cs.uwaterloo.ca/~cbright/reports/periodic-golay-pairs.pdf) · [Authors' deposited enumerations](https://zenodo.org/records/12792345)

## Even lengths through 200

These are **all** failures of Theorem 5's factorization hypothesis in that range. For $v/2\le100$, the first products of two eligible primes are 25, 65 and 85, and one must include their multiples. The decomposition column gives nonnegative ordered-by-size coordinates whose squares sum to $2v$. The parity conjecture remained undecided in the posing paper at 100, 130, 170 and 200, allowing vacuous truth at lengths where existence is unknown. [Theorem 5 and §7](https://cs.uwaterloo.ca/~cbright/reports/periodic-golay-pairs.pdf)

| $v$ | $v/2$ | coordinates for $2v$ | status from sources and this attempt |
|---:|---:|---|---|
| 50 | 25 | (0,10), (6,8) | Pairs exist. Conjecture holds by the authors' census. |
| 100 | 50 | (2,14), (10,10) | Binary product witness here. |
| 130 | 65 | (2,16), (8,14) | Pair existence unresolved in sources checked. |
| 150 | 75 | none | No pair. The factor 3 occurs to odd exponent in 300. |
| 170 | 85 | (4,18), (12,14) | Pair existence unresolved in sources checked. |
| 200 | 100 | (0,20), (12,16) | Doubling the length-100 witness mixes these representations. |

The known even PG lengths through 200 in the sources checked are **2, 4, 8, 10, 16, 20, 26, 32, 34, 40, 50, 52, 58, 64, 68, 72, 74, 80, 82, 90, 100, 104, 116, 122, 128, 136, 144, 148, 160, 164, 180, 200**. To reproduce the list, retain positive even products at most 200 of a length in ${1,34,50,58,72,74,82,90,122}$ by $2^i10^j26^k$ with nonnegative exponents. The earlier existence list left 90 and 180 undecided. The later PG(90) and multiplication by length two settle both. The outstanding existence lengths in this interval in these sources are **106, 130, 146, 170, 178, 194**. The search found no later examples at those lengths. [Đoković–Kotsireas existence and multiplication](https://arxiv.org/abs/1409.5969) · [Earlier existence list](https://arxiv.org/abs/1310.5773) · [PG(90) and first undecided existence length](https://arxiv.org/abs/2408.15611v3)

Beyond 200, the next arithmetic candidates through 260 are 250 with $(4,22),(10,20)$ and 260 with $(6,22),(14,18)$. The cited existence list includes 250 among the undecided cases. At 260 a length-10 times length-26 product mixes the two possibilities as shown in the proof. The checker enumerates the decompositions for all even lengths through 260 using integer square roots. [Existence list](https://arxiv.org/abs/1310.5773) · [Product argument](PROOF.md)

## What produced the witness

A Golay pair gives a periodic pair by wrapping the aperiodic correlations. That observation reduces the search to a small family already accessible by multiplication. I indexed the $2^{10}$ possible single seed rows by their nine aperiodic correlations and their two endpoints. I selected a pair with opposite correlation vectors and endpoints $(2,4)$ at DC and $(4,2)$ at Nyquist, then tried that pair as both factors. The first product gave the packaged witness. Thus the decisive search did not enumerate unrestricted length-100 pairs.

For the block product in the proof, an outer row-sum vector $(c,d)$ sends each inner endpoint $(u,v)$ to $(pc+qd,pd-qc)$, where $p=(u+v)/2, q=(u-v)/2$. At even inner length, both outer evaluations are at +1. Interchanging the two inner endpoint entries thus flips the sign of $q$ and can change the representation. Kronecker block notation and the polynomial form give the same calculation. The standard generalization requires an aperiodic inner pair and allows a periodic outer pair. [Turyn multiplication and the periodic extension](https://arxiv.org/abs/1409.5969)

In the supplementary difference set representation the two blocks are the negative-support sets $X,Y$. They have sizes 49 and 43 here. At nonzero shifts their combined difference multiplicity is 42, by expanding the two correlations with signs $1-2\mathbf 1_X$ and $1-2\mathbf 1_Y$. Simultaneous modulation by $(-1)^i$ toggles both supports on odd sites and gives sizes 45,45 with multiplicity 40. This is an encoding of the same witness and also realizes the reversed DC/Nyquist assignment. No separate difference set census was used.

## Which parity candidates extend

Use $d$ for the **output length** in these notes. The paper calls the corresponding operation a $(100/d)$-compression. An entry is in $\{-m,-m+2,\ldots,m\}$ with $m=100/d$. At each shift $s$ modulo $d$, summing the original periodic equations over the shifts congruent to $s$ gives combined cyclic correlation $200\mathbf1_{s=0}$. This is the integer form of the flat-PSD filter. Row sums are preserved at every level. Alternating sums are preserved for even $d$. The odd lengths 5 and 25 impose other spectral constraints and do not determine the alternating sums.

There is a single mixed length-two type up to equivalence. Specify which endpoint has magnitudes 2 and 14, fix their order and signs, and choose the signs of the two 10s. Then the parity sums are uniquely determined by half the sum and half the difference of the corresponding endpoints. Swapping rows, shifting one row, negating one row, and modulating both rows realize all choices from the displayed pair. Thus **every signed, ordered mixed length-two candidate has a binary lift**, and therefore survives every requested divisor test. At larger output lengths there can be many inequivalent refinements of one parity candidate.

For the explicit witness, the length-2, length-4 and length-5 projections respectively are

```text
(6,-4)           (12,2)
(7,3,-1,-7)      (9,1,3,1)
(6,4,-6,0,-2)    (2,8,-2,0,6)
```

The exact 10-entry start of the lift search is

```text
(2,2,-4,-4,2,4,2,-2,4,-4)   (4,4,2,2,4,-2,4,-4,-2,2)
```

The default certificate prints both concrete rows at every requested compression, including 20, 25 and 50. It checks their integer correlation equations before printing them.

## Search coverage

Starting at the displayed length-10 compression, fix the inner $U,V$ and enumerate every binary choice of the two outer length-10 block selectors $C,D$ with ordinary sums 2,4. There are $\binom{10}{6}\binom{10}{7}=25{,}200$ choices. The compressed rows at length 10 depend only on the two selector sums. Each assignment therefore describes a lift of the same start. The enumeration imposes no prior Golay assumption on the selectors. It prunes by the exact cyclic-correlation equations at the lengths in table order. Divisors that are incomparable by divisibility impose independent constraints on a common assignment.

| Output length | Assignments passing all filters so far | Distinct projections of the final binary survivors |
|---:|---:|---:|
| 10 | 25,200 | 1 |
| 2 | 25,200 | 1 |
| 5 | 25,200 | 1 |
| 4 | 10,000 | 4 |
| 20 | 10,000 | 4 |
| 25 | 1,200 | 100 |
| 50 | 1,200 | 100 |
| 100 | 800 | 800 |

The 800 row pairs are counted as signed ordered arrays, without equivalence reduction. The function `lift_search` returns the actual sets of surviving projections. These counts cover only the specified block-product lifts. No unrestricted census at lengths 10, 20, 25, 50 or 100 and no SAT search were needed for the counterexample. The full replay used 1.62 seconds wall time and 16,220 KiB maximum resident memory on this machine. [Replay script](verify.py)

## Literature and priority

On 2026-11-26 I searched the paper title and arXiv identifier with compression, conjecture, counterexample, disproof, length 100 and Turyn. I also searched for updated periodic Golay existence lists and queried for formalizations and announcements on GitHub, arXiv, MathOverflow and the Lean forum. I found the problem listing, the authors' code and dataset, and a later citing paper on quaternionic sequences. Its abstract describes Williamson-type matrices. I found no prior identification of this binary parity counterexample. This is a bounded literature check. [Problem listing](https://mathdb.com/p/364527/the-unrestricted-classification-conjecture-for-periodic-gola) · [Authors' search code](https://github.com/tylerlumsden/GolayPair) · [Citing paper](https://arxiv.org/abs/2601.22337)

The underlying binary sequences come from classical constructions. Borwein and Ferguson catalogued short aperiodic Golay pairs and their compositions long before the periodic compression conjecture was posed. Any novelty claim would concern the implication for Conjecture 1 and would require a separate priority review. [Borwein and Ferguson](https://doi.org/10.1090/S0025-5718-03-01576-X)
