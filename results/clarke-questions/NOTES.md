# Research record

Read Clarke's v1 HTML from a single saved copy, including the definitions, the examples in §5, Table 2 and the original questions. Proposition 2.6 concerns the degree of the *difference* of the even and odd constituents. It does not require complete period collapse. Proposition 6.5(a) preserves polynomiality in both directions for odd dilates. Proposition 8.6 gives 8.5 for effective inputs and checks Example 5.6 separately. These distinctions determine the tests below. [Clarke, v1](https://arxiv.org/html/2610.17988v1)

## A. Counterexample search and proof

The program extends the polynomial arithmetic and rational numerator reconstruction from the earlier dilates check. For each candidate it compares the two polynomials in Conjecture 8.5 before cancellation and separately checks for a pole at $-1$. With denominator two the two parity constituents have degree at most $p-1$. Their $p$th differences at step two vanish from degree $2p$ onward, so the check includes the entire fixed numerator. [Earlier verifier](../ehrhart-dilates/verify.py) · [Clarke, Lemma 8.1](https://arxiv.org/html/2610.17988v1#S8)

The box search uses all block counts in dimensions 2–4 with fixed axes, reflected axes and swapped pairs, excluding the identity. On a reflected axis the action is $x\mapsto s-x$ for side length $s$. Odd $s$ gives a fixed-point-free lattice action on odd slices. Each single axis and each swapped pair receives an independent length in $\{1,2,3\}$. The two axes of a pair have equal length. Thus cases include single reflections, mixed involutions, coordinate swaps, central inversion and actions with several odd translation components. Counts are for labelled parameter choices; some boxes are lattice-equivalent.

| Dimension | Polynomial | Pole | Total |
|---|---:|---:|---:|
| 2 | 15 | 6 | 21 |
| 3 | 81 | 18 | 99 |
| 4 | 270 | 144 | 414 |

There were also 16 polytopes based on a coordinate-swap square pyramid with sloping bound $0\le z\le h(x+y)$, $h=1,2,3,4$, $x,y\ge0$, $x+y\le1$. Each pyramid was tested alone and with an extra interval of length 1, 2 or 3. All have a pole and an ambient height-one fixed point. Every comparison passed. C supplies a separate check on a polynomial, ineffective six-dimensional input. The low-dimensional search samples these families only.

The proof replaces coefficient comparison for arbitrary nonpolynomial inputs by an application of Corollary 4.4 to a larger polytope. The key geometric requirement is that the middle section stay equal to $P$. Choosing the apices over $u$ and $\sigma u$ puts their midpoint in the base. Requiring the apices to lie directly over a fixed lattice point would miss some of the search cases. An alternative approach considered using a mixed-degree system of parameters in the Ehrhart ring. The bipyramid argument only needs the paper's existing effectiveness theorem. [Clarke, Corollary 4.4](https://arxiv.org/html/2610.17988v1#S4)

## B. Fixed polygons and face groups

The paper's initial filter gave zero polygons of type $(2,0,1)$ in Table 2. Its question allows $P$ itself as an obstructing face. The ABS-08 lead singles out a facet. The reduction in the proof shows why a facet suffices even when $M_P$ has finite index greater than one. Saturation for the facet uses dimension two and the lattice points of the entire face. Saturation for $M_P$ would be an unjustified assumption. Example 5.3 has an effective numerator and an obstructing face in dimension four, where that face has codimension two. [Clarke, Definition 4.1, Example 5.3 and §6.3](https://arxiv.org/html/2610.17988v1)

The search used every nondegenerate convex hull of three or four points from $\{0,1/2,1,3/2,2\}\times\{0,1,2\}$, deduplicated by its vertices. For each polygon the ordinary lattice in the section is $\mathbb Z^2$. Exact area and counts at scales $1,2,3,4$ recover the two linear coefficients. Of 1,162 polygons, 349 had an edge whose supporting line misses the lattice. All 349 had a strict odd deficit in the linear coefficient. The other 813 had equality. These are projected candidates, with no three-dimensional lift enumeration. The boundary argument explains the observed equivalence for all half-integral polygons. The established facet-period theorem gives another derivation of this step. [Beck–Sam–Woods](https://arxiv.org/abs/math/0702242)

## C. Vertices, finite checks and scales

The search tested Clarke's Example 5.6 at $m=1,3,5,7,9$. The first new scale already worked. For $0\le k\le6$, the program enumerates the full six-dimensional integer box $[0,k]^6$ and tests hull membership using all nonsingular seven-vertex subsets with exact barycentric inequalities. At height 7 it also enumerates every lattice point in the fixed bounding box. These vertex-based checks cover every count needed to reconstruct the ordinary base numerator (degree at most 6) and the cleared fixed base numerator (degree at most 7). For greater heights the program uses the derived sum over triples $A+B+C=k$. It reconstructs both numerator evaluations from counts at multiples of $m$ and independently compares with polynomial extraction, printing the complete lists for every tested scale. The all-odd conclusion uses an interval-sum bound, since checks at 3, 5, 7, 9 alone leave infinitely many odd scales uncovered. [Clarke, Example 5.6 and Question 8.8](https://arxiv.org/html/2610.17988v1) · [Odd extraction](../ehrhart-dilates/PROOF.md)

The Python program prints its wall time (under a second on the recorded run). Lean checked the sums for the coefficients at scales 1 and 3 through degree six, the displayed tables, the base violation and the seven coefficient bounds. The three printed axiom lists contained only standard axioms. The geometric derivation of the layer counts and the argument excluding higher degrees are in PROOF.md. The independent six-coordinate hull enumeration, scales 5, 7, 9, and the bounded searches for A and B run only in Python.

## Literature and follow-up

On 2026-11-26 I searched the paper ID with the question numbers, “coefficient-wise inequality”, “effective dilates”, “solved”, and “Lean”, and searched equivariant Ehrhart theory with “mixed degree parameters”, “order two”, and “sufficiently large” dilates. No returned item supplied these three answers. The literature search on the period of the second Ehrhart coefficient did find the Beck–Sam–Woods result used for comparison in B. The older result settles the period step once the obstructing facet has been related to its fixed supporting line. [Clarke's record](https://arxiv.org/abs/2610.17988) · [Beck–Sam–Woods](https://arxiv.org/abs/math/0702242)

The earlier run records a cited-by lookup pointing to Uchiumi. I checked the v2 abstract, which concerns a modified denominator for particular rational simplices and cross-polytopes. It gives no resolution of the present questions in its abstract. I did not redo the full citation census. The search and the calculations do not establish priority. [Uchiumi, v2](https://arxiv.org/abs/2610.41529) · [Earlier citation record](../ehrhart-dilates/NOTES.md)
