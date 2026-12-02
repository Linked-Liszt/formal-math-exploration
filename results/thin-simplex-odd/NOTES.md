# Research notes

## Source and status before the attempt

Kurylenko's Definition 1.1 defines thinness by the vanishing local \(h^*\)-polynomial. For a simplex, §2.1 expresses it as the height generating function of lattice points in the open lifted parallelepiped. Section 2.6 minimizes the difference between maximum and minimum over all nonzero integer linear forms. A linear form attains both extrema on vertices. Proposition 2.24 with two parts identifies width one with a split into two vertex sets on adjacent integral levels. Conjecture 1.6 asserts width one in odd dimensions. The lead accurately states it. [Journal article, checked 2026-11-26](https://escholarship.org/uc/item/2s97z8wq) · [Author's full text](https://arxiv.org/html/2404.03975v2)

In dimension one the unit segment is the only thin segment, by the residue test below. In dimension two the sole thin simplex outside free joins is the doubled standard triangle. In dimension three every thin simplex is a lattice pyramid. Theorem 1.3 classifies four-dimensional thin simplices outside free joins into six sporadic cases and one width-one family indexed by an even integer. Cases 1, 4, 5, 6 have width two. The remaining two have width one, and a free join has width one by its join coordinate. Conjecture 1.5 asks for finiteness of the exceptions in each even dimension. [Kurylenko, §§1.2–1.4, checked 2026-11-26](https://arxiv.org/html/2404.03975v2#S1.SS2)

The author found 69 examples in dimension five and 1,071 in dimension seven outside free joins, all of width one. In dimension six, 49 of 704 had width two. Appendix A specifies modulus and row bounds, omission of certain pyramid seeds, and retention of just one code per pair of invariants in some runs. The table is exploratory. [Experiments and questions, checked 2026-11-26](https://arxiv.org/html/2404.03975v2#S1.SS4) · [Appendix A](https://arxiv.org/html/2404.03975v2#A1)

Searches by title, conjecture number, author, “odd dimensions”, “width one”, and combinations with “character sums”, “proof”, “Lean”, “GitHub”, “MathOverflow”, and “AI proof” found no earlier resolution of this specific conjecture. The thesis poses it as Conjecture 7. The citing Hodge-vector work explains the four-dimensional family, and the Newton-number work studies another vanishing criterion. Character methods in subgroup coverings predate this attempt. This search does not establish priority. [Thesis, checked 2026-11-26](https://tesidottorato.depositolegale.it/handle/20.500.14242/184342) · [Kurylenko–Nill, §5.3](https://arxiv.org/html/2602.20765#S5.SS3) · [Selyanin](https://arxiv.org/abs/2507.03661) · [Lettl–Sun](https://arxiv.org/abs/math/0411144)

## Exact finite-group correspondence

Write \(n=d+1\), \(L=B^{-1}\mathbb Z^n\). This is a full lattice containing \(\mathbb Z^n\), and \(C=L/\mathbb Z^n\) has order \(|\det B|\). Its coordinate maps \(a_i:C\to\mathbb Q/\mathbb Z\) jointly separate points. They sum to zero because the height row of \(B\) consists of ones. Every coset has a unique representative in \([0,1)^n\), obtained by subtracting coordinate floors. That representative lies in the open cube exactly when all its coordinates modulo one are nonzero. Applying \(B\) now gives the equivalence of thinness with \(C=\bigcup_i\ker a_i\).

Conversely, given a finite abelian group and \(n\) coordinate characters of total zero, take their joint image \(C'\) and its inverse image \(L'\) in \(\mathbb Q^n\) under reduction modulo \(\mathbb Z^n\). Joint faithfulness identifies the given group with \(C'\); in general one divides out the common kernel. The sum of coordinates is integer-valued on \(L'\) and takes value one on every standard basis vector. Thus \(L'\) is the direct sum of its rank-\((n-1)\) height-zero sublattice and \(\mathbb Z e_1\). In a basis adapted to this splitting, the \(e_i\) become integer columns \((v_i,1)\). Their linear independence gives an affinely independent simplex with code \(C'\).

For a subset \(S\), let \(r\) be its indicator row. Then \(\sum_{i\in S}a_i=0\) on \(C\) iff \(rL\subseteq\mathbb Z\), iff \(rB^{-1}\) is an integer row (test standard basis vectors). This row gives an integer affine functional on the original space taking the prescribed vertex values. A nonempty proper \(S\) therefore gives width one. Conversely an integer direction with span one, after subtracting its integer minimum, has precisely such vertex values, and its augmented row times \(B\) is the indicator. Width zero in any nonzero direction would contradict affine independence. Hence a counterexample would be exactly a kernel cover whose total character sum is zero and whose proper nonempty subsums are all nonzero.

## Why the search terminates mathematically

The signed character identity in the [proof](README.md#proof) applies to each kernel cover, even without the total-sum hypothesis. To see the averaging step directly, translate the sum of a nontrivial character by an element where its value differs from one. The sum is unchanged by translation and multiplied by that value, so it vanishes. This proves equal counts of even and odd trivial-product subsets. For even \(n\) it forces an odd proper zero-sum subset. For odd \(n\) the full set itself can cancel the empty set.

This also rules out the proposed split of a redundant coordinate in any thin simplex of width greater than one. If the other kernels already covered the group, applying the identity to them would produce a nonempty zero-sum subset omitting that coordinate. More explicitly, every coordinate has a group element on which it alone vanishes. At such an element the proposed pair of split coordinates, with opposite nonzero characters on a new cyclic factor, are negatives of one another. One can choose the new coordinate to make both nonzero, losing thinness.

The Lean proof uses Dedekind independence of complex characters on the ambient integer lattice in place of summing over a finite quotient. Its characters are the exponentials of the rows of the inverse lifted matrix. Subtracting floors proves the cover directly from the definition of the open box. Applying the trivial-product identity at each standard lattice generator extracts an integer row. The formalization puts height first, a row permutation of the usual lift. The last theorem computes the least of the directional widths defined by finite maxima and minima.

## Exhaustive numerical cross-check

For both six and eight characters, `verify.py` screens **every finite abelian group of each order 1 through 32**, all ranks. Its output names each group by its invariant factors. The generator recursively selects divisors in a divisibility chain whose product is the requested order, including the empty chain at order one. The search also allows characters with a common kernel. Neither dimension produced a covering minimal zero-sum sequence. Runtime here was 1.96 seconds with standard-library Python under the 8 GB cap. The universal proof covers all larger orders without computation.

The script pairs a group element and character by the standard coordinate pairing modulo the least common multiple of the invariant factors. It orders the nonzero characters, generates nondecreasing prefixes, and rules out a prefix when a nonempty subset already sums to zero. At length \(n-1\) the last character is forced. Every proper subset containing it has a nonempty complement in the prefix, so the prefix test suffices. A bit mask records coverage. A branch stops when even the union of all kernels still available would leave some point uncovered. Simultaneous negation is a group automorphism and only the lexicographically first of two negated multisets is counted.

As a positive control the same search detects the doubled standard triangle over \((\mathbb Z/2)^2\). A second check uses the four width-two matrices in the source's dimension-four table, enumerates their words, tests all 30 proper nonempty subsets on the generating rows and counts words killed by exactly one coordinate. Each code has 16 words. The counts below show directly why the proposed lift fails in every column.

| Source case | Words killed by that coordinate alone, in source column order |
|---|---|
| 1 | 1, 1, 1, 1, 1 |
| 4 | 5, 2, 2, 2, 2 |
| 5 | 1, 2, 1, 1, 2 |
| 6 | 4, 4, 1, 2, 1 |

These controls verify thinness and exclusion of width one for the published examples. Their exact width of two comes from the source table. [Kurylenko, Theorem 1.3 and sporadic cases, checked 2026-11-26](https://arxiv.org/html/2404.03975v2#S1.SS3)
