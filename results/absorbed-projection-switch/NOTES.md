# T2a source and search record

## Scope of the question

I read the indexed primary text of §§2, 6 and 7 of Barcucci–Frosini–Rinaldi (2005), pp. 21–35. A direct HTTP fetch of the Academia landing page returned a challenge page, but the search service exposed the article text including the definitions, examples and both open questions. The physical coefficient is μ, the exponential base is β=e^μ and a unit emitter at detector distance d contributes β⁻ᵈ. The mathematical input is a known finite m×n rectangle with binary entries, β≥1 and two vectors of horizontal readings. Opposite refers to detector directions on the same finite row. [Primary article text](https://www.academia.edu/92472508/An_algorithm_for_the_reconstruction_of_discrete_sets_from_two_projections_in_presence_of_absorption) · [DOI](https://doi.org/10.1016/j.dam.2005.02.020)

Section 2.2 uses “switching components” for either of two substitute subwords. At the golden ratio the elementary substitution is 100 ↔ 011, with longer switches formed by concatenation and digits common to both sides. Section 6, equation (3), treats βₕ satisfying \(1=\sum_{j=1}^{h+2}\beta_h^{-j}\), h≥0. Corollary 17 gives uniqueness at **every** such base, hence no counterexample at any width there. The same section then considers generic substitutions at other coefficients. Example 18 defines symmetry on the signed difference of the two component words, including any unchanged internal digits. For inverse symmetry the condition relating +1 at one end to −1 at the reflected index is quantified at every index, so zeros reflect to zeros. [Sections 2 and 6](https://doi.org/10.1016/j.dam.2005.02.020)

In §7 the authors explicitly turn to other absorption coefficients. Question 1 first supposes one of the two switches is present in a matrix and then asks: “then it cannot be characterized by using left and right horizontal projections: is this condition also necessary?” Necessity is about the **given matrix**. Producing a different matrix at the same base that admits a symmetric switch does not answer it. Question 2 asks about physical realizability of a switch; it is a separate question. [Section 7, item 1, p. 34](https://doi.org/10.1016/j.dam.2005.02.020)

Example 18 first uses the reciprocal sextic X⁶−X⁵−X⁴+X³−X²−X+1. Its second example describes a coefficient in (0,1), although the forward model normally uses β>1. Deriving the equation from the two printed nine-bit words removes any OCR ambiguity: their signed polynomial is (1−X⁴)(X⁴−X³−X²−X+1). The reciprocal of a positive subunit root exchanges the two evaluation points. The physical quartic root in our theorem therefore uses the same pair of conjugate evaluation points as this example. [Section 6, Example 18](https://doi.org/10.1016/j.dam.2005.02.020)

## Related literature and access

- Kuba and Woeginger already prove ordinary opposite-view ambiguity at precisely the quartic, in Theorem 2 of *Two Remarks on Reconstructing Binary Vectors from Their Absorbed Projections* (DGCI 2005). I read §3 and Remark 2. Their displayed width-ten rows are both palindromes. The remark uses the defining quartic identity to explain the width-four lower bound for ordinary ambiguity. The theorem supplies no row lacking both kinds of switch. The five-bit substitution 10001 ↔ 01110 itself already gives ordinary ambiguity. [Kuba–Woeginger, Theorem 2](https://doi.org/10.1007/978-3-540-31965-8_14)
- The related 2007 chapter is Barcucci et al., *Emission Discrete Tomography*, pp. 333–366. I could read its abstract and references. Florence lists no associated file, Springer provides a subscription preview, and an indexed book-copy URL returned 404. I could not inspect the full chapter. Its abstract describes measurable plane sets, the golden-ratio binary row/column problem and an application to dynamic SPECT. I have not used chapter-only wording to infer the scope of the 2005 question. [Florence repository](https://flore.unifi.it/handle/2158/257569) · [Publisher chapter page](https://doi.org/10.1007/978-0-8176-4543-4_15)
- Hajdu and Tijdeman treat signed integer kernels via polynomial factors. The binary compatibility and the absence of either switch at one particular row are additional restrictions here. Search queries combined the titles, author names, “symmetrical switch”, converse/necessity, opposite projections, reciprocal roots, arXiv and Lean. Related papers and the local mathlib/AI-lab catalogue did not yield a resolution of the matrix-level question. Priority remains unverified. [Hajdu–Tijdeman](https://doi.org/10.1016/S0304-3975(02)00585-6)

## Shortest widths searched

All physical β>1 were covered through width 13 via the signed-polynomial gcd screen. Each row below denotes **all** >1 real roots of the indicated irreducible polynomial, listed by ascending coefficients. These are all eight factors admitting an asymmetric invisible difference through width 13. The final two were tested individually at width 14 as well. The width counts the full binary row. Internal zero differences and switches on subwords were allowed.

| Minimal polynomial, low degree first | First width with a non-singleton fiber and a row lacking both switches |
|---|---:|
| (1,0,−1,−2,−1,0,1) | 12 |
| (1,0,−1,−1,−1,0,1) | 12 |
| (1,0,0,−1,−1,−1,0,0,1) | 12 |
| (1,−1,−1,−1,1) | 13 |
| (1,−1,−1,1,−1,−1,1) | 13 |
| (1,−1,1,−2,1,−2,1,−1,1) | 13 |
| (1,−1,0,−1,0,−1,1) | 14 |
| (1,0,0,−1,0,−1,0,−1,0,0,1) | 14 |

At the two Example 18 coefficients the shortest answer is 13 in each case. The program prints a witnessing row and its full fiber at each of the eight factors. There is no unrestricted search over polynomials of unbounded degree here. Bases outside the table could first exhibit the obstruction at larger widths. For a fixed width the criterion in PROOF.md decides the question for every base, and for a supplied algebraic base it decides every successive finite width.
