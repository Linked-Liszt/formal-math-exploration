# Research notes

## The source and the counting polynomial

SymCat's entry fixes the alphabet size and multiplies **both** boundary partitions by the same integer. It cites Brenti for straight shapes, and gives evidence through outer partition size eight and alphabet size four. Its example is \((3,2)/(1),k=3\), with count \((n+1)^2(7n^2+10n+4)/4\) and numerator \(1+16t+22t^2+3t^3\). The entry contains no separate conjecture number or date of proposal. The page's modification date is 2026-11-26. Its linked definition uses the dimension-plus-one denominator and starts at dilation zero. The linked discussion identifies Brenti's Worpitzky-transform criterion (Theorem 4.6.1). [Posing entry](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjSkewSchurHStar) · [Definition](https://www.symmetricfunctions.com/polytopes.htm#hStarPolynomial) · [Straight shapes](https://www.symmetricfunctions.com/realRootedTableaux.htm#schurEhrhartRealRooted) · [Brenti, 1989](https://doi.org/10.1090/memo/0413)

The list omits the lead's feasibility qualification. At \(n=0\) there is one empty filling, while a column taller than \(k\) gives no filling at any positive dilation. That sequence has no polynomial interpolant on all nonnegative integers, so the stated lattice-polytope normalization needs the feasibility qualification. Conversely, when every column has height at most \(k\), filling each column with \(1,2,\ldots\) from its top gives a tableau (column tops move weakly upward from left to right).

Polynomiality for every feasible shape follows without an extra integrality hypothesis. Record at each of the \(k-1\) intermediate levels the partition obtained by adjoining all letters up to that level to \(\mu\). Each pair of consecutive levels interlaces, the endpoints are \(\mu,\lambda\), and integer arrays are in bijection with tableaux by the horizontal-strip rule. The inequalities only compare two coordinates or a coordinate to an integral mark. At a vertex, every component of the graph of tight equalities must contain a marked coordinate. Otherwise perturb the common value on the component slightly in both directions, preserving all strict inequalities. Thus every vertex is integral. For nonempty polytopes dilation scales the endpoints, including at zero. Ehrhart's theorem gives a polynomial on all \(n\ge0\), of degree at most \(r(k-1)\) for \(r\) nonempty rows. Weight restrictions can change the vertex argument. The present problem sums over all weights. A non-polynomial detection in the verifier would stop the computation for investigation; interpolating one residue class would not check the source conjecture. [Jochemko–Menon, §§1 and 3.2, especially Theorem 3.5](https://arxiv.org/html/2604.08394v1)

## Literature check

On 2026-11-26 I searched for “skew Schur Ehrhart h* real rooted”, “skew Gelfand Tsetlin polytope h* real-rooted skew Schur Ehrhart numerator proof” (including an arXiv domain search), and the two-row/three-letter specialization. I followed the list's straight-shape reference and compared the 2018 question and the 2026 marked-order-polytope paper. The latter proves positivity of the ordinary coefficients in the dilation variable. The list still presents numerator real-rootedness as a conjecture. I found no general resolution or previous statement of the precise symbolic ranges below. Priority of the family results has not been established. [SymCat](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjSkewSchurHStar) · [2018 MathOverflow question](https://mathoverflow.net/questions/317210/an-ehrhart-positivity-question-related-to-schur-polynomials) · [Jochemko–Menon](https://arxiv.org/abs/2604.08394)

I also checked product preservation and nearby Pitman–Stanley results. Wagner's hypothesis applies to the pointwise product of the component count sequences. The Pitman–Stanley result concerns a specific family of polytopes; I found no identification covering all skew GT polytopes. [Wagner](https://doi.org/10.1016/0022-247X(92)90261-B) · [Brändén–Ferroni–Jochemko](https://arxiv.org/abs/2408.12386) · [Avila–Ferroni–Morales](https://arxiv.org/abs/2603.19194)

## Finite counterexample search

The exhaustive loop includes **all** partitions of outer size 0 through 18, every contained partition (including equality and the empty partition), and every feasible \(1\le k\le8\), without bounds on row count. Each column becomes \(n\) adjacent copies under dilation. Deleting globally empty columns or rows therefore preserves the count at all dilations. The search caches identical diagrams after these deletions and identical numerators.

| Outer size | Feasible triples | Outer size | Feasible triples |
|---:|---:|---:|---:|
|0|8|10|8,786|
|1|16|11|14,693|
|2|47|12|24,717|
|3|100|13|40,130|
|4|226|14|65,196|
|5|430|15|103,502|
|6|871|16|163,781|
|7|1,565|17|254,388|
|8|2,896|18|394,005|
|9|5,035| | |

The total is 1,080,392 triples, or 117,879 after row and column normalization. The targeted pass made another 1,947 feasible visits, including overlaps with the census and with itself. Together they cover 119,664 distinct normalized triples and 53,221 distinct numerators. Every numerator passed an exact root count. The lead's earlier Newton screen is described in the lead but no skew-Schur check script is named there. This search was implemented independently.

The exact targeted input generator is `targets()` in [verify.py](verify.py). It includes the following sets, subject throughout to feasibility.

- Two rows of lengths \(a\in\{2,4,8,16,32\}\), \(b\in\{2,5,11,23\}\), overlap in \(\{0,1,\lfloor\min(a,b)/2\rfloor,\min(a,b)\}\), and \(k\in\{3,5,8,12\}\).
- Ribbons of 3 through 7 rows of common width 2, 3, 5 or 9, with consecutive rows sharing one column, at \(k=3,5,8\).
- 1,500 reproducible irregular connected diagrams. Python's `Random(271828)` chooses 3 through 8 rows, row lengths in \(\{1,2,3,5,8,13,21\}\), and positive adjacent overlaps up to the shorter length. Trial \(j=0,\ldots,1499\) uses the maximum column height plus \(j\bmod9\) letters.
- \((3,2)/(1), (5,4,2)/(2,1), (6,4,3)/(3,1)\), each at \(k=16,24,32\).
- Thick staircase bands with 3 through 7 rows. Inner parts decrease by \(s=1,2,4\) to zero, each row has width \(s+2\) or \(2s+2\), and \(k=4,6,9\).

For each normalized diagram the verifier evaluates the binomial Jacobi–Trudi determinant exactly for \(n=0,\ldots,B+2\), \(B=r(k-1)\), checks \(f(0)=1\), and takes forward differences to obtain the degree in the Newton interpolation basis. Two values beyond the interpolation bound guard against a formula or implementation error. The program reproduces the source example, including its counting polynomial through \(n=10\). Signed binomial convolution with exponent \(d+1\) gives the numerator. The verifier removes repeated factors by dividing by the gcd with the derivative. On each open half-line it uses the substitution \(x=\pm u/(1-u)\), Bernstein coefficients and exact dyadic subdivision. Zero sign changes exclude roots, one sign change certifies exactly one by Descartes' rule, and midpoint roots are counted once. Because the constant is 1, there is no root at zero. This counts all distinct real roots directly and needs no Newton prefilter.

## Symbolic coverage and audit boundary

Each row below counts complete rank patterns for connected feasible shapes with exactly the stated number of nonempty rows. A box is a leaf of the exhaustive integer-gap partition, certified over all nonnegative values of its free variables. A pattern is counted once for each listed alphabet. For fixed \(r,k\) the code regenerates the rank patterns from scratch. Smaller row counts and disconnected shapes follow as described in [PROOF.md](PROOF.md).

| Nonempty rows | Alphabets, in order | Rank patterns per alphabet | Certified boxes, in the same order |
|---:|---|---:|---|
|2|3 through 12|4 each|7, 11, 16, 25, 31, 49, 60, 83, 107, 131|
|3|3, 4, 5|24 each|75, 89, 131|
|4|3, 4|112, 176|617, 1,358|
|5|3|544|5,432|

The implementation evaluates an explicit signed permutation expansion of the symbolic determinant. It cross-checks two specializations of each pattern against the literal Jacobi–Trudi routine. Every sign test uses integer coefficients after clearing a positive denominator. The proof for two rows and three letters also has a separate Lean check. Its theorem has axioms `propext`, `Classical.choice` and `Quot.sound`. Lean proves the splitting property of the polynomial defined there. The combinatorial specialization and the symbolic verifier are outside that formalization.

The direct test of Newton inequalities from the lead supplied no witness. Here subdivision made an exact test of each square-free numerator practical. Treating disconnected shapes as products then explained why combining already real-rooted components cannot give a counterexample. For two rows and three letters I tried a quartic discriminant in the three shifted lengths. Fixed sign evaluations gave a shorter certificate and continued to work in higher degrees after splitting the integer parameter ranges. A single set of sign points on the entire orthant did not suffice for several larger alphabets. There is no proof here that recursive subdivision will succeed for arbitrary row and alphabet counts.

The catalogue's Schur page independently identifies the two relevant formulas, the stretching-positivity theorem and skew Jacobi–Trudi. As a small independent arithmetic check, the verifier also fills cells recursively for \((3,2)/(1), k=3\), \((4,2)/(2), k=2\), and \((2,2,1)/(1), k=2\) at dilations zero through three. [SymCat, Schur specializations and Jacobi–Trudi](https://www.symmetricfunctions.com/schur.htm)

## Replay measurements

The packaged verifier completed with Python 3.12 and python-flint 0.9.0 in 210.4 seconds on the shared machine. The finite search took 43.8 seconds of that run. Maximum resident size reported by GNU time was 191,096 KiB under the 8 GiB cap. The separate 6 GiB-capped Lean invocation exited successfully and printed only the three axioms listed above. Run the commands in [README.md](README.md) with assertions enabled.
