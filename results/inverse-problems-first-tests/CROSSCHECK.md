# Referee review of the five inverse-problem tests

**Verdict — confirmed with corrections, 2026-11-30.** All five mathematical claims survive independent checks. The main citation correction concerns a published erratum to the independent-set obstruction. The main interpretation correction concerns what can be inferred about the historical distance-test implementation. All source and priority checks below are as of the review date.

## Grades and sentences for public use

| Claim | Grade | Public sentence |
|---|---|---|
| 1 · Barrett et al. | Confirmed with citation correction | The known value q = 3 for K₅ with a triangle’s edges removed contradicts Conjecture 5.5 of Barrett et al., and this graph is the sole counterexample up to isomorphism on three through eight vertices. |
| 2 · Two-shell cryo-EM | Confirmed | In the homogeneous, uniformly rotated two-shell cryo-EM model, exact Jacobian minors certify generic recovery up to finitely many rotation orbits from population moments through degree three at every band limit from 6 through 12. |
| 3 · Four-point distances | Confirmed with interpretation correction | Among 58,905 four-site subsets of the 6×6 grid, 8,594 have a noncongruent planar realization with the same distances, 35,583 fail literal condition (1.5), and 41,441 fail when repeated distances also cause rejection. |
| 4 · Seven point sources | Confirmed | On either the 6×6 or the 7×7 lattice grid, every seven grid sources with no three collinear distinguish all binary specimens on that grid which avoid the lines joining pairs of sources. |
| 5 · Threshold graph | Confirmed | The eight-vertex threshold graph with creation word 01001001 has minimum eigenvalue count four, attained by an integer symmetric matrix with distinct eigenvalues −2, 0, 2 and 7. |

## 1. The conjecture, the obstruction and the complete census

**Source and hypotheses.** The arXiv history lists only v1, 19 November 2024. I read the definition in §1, the definition of the tree family, the hypotheses in §§3–4, and the final paragraph of §5 in v1 and the journal. I also inspected the typeset journal page 160 visually because PDF text extraction loses the overbars. Write H for the complement of G. The conjecture quantifies over simple graphs of order n ≥ 3 with e(H) ≤ n−2. It predicts q(G) = 3 precisely for H isomorphic to Sₐ,ᵦ disjoint union K₁, a,b ≥ 0, and q(G) = 2 in the remaining cases. The quantifier carries no connectivity, bipartiteness, SSP, or named-family restriction. The paragraph introducing 5.5 explicitly extends the question beyond bipartite complements. The separate bipartite theorems are 3.7 and 4.1. In §1 the minimization ranges over all real symmetric matrices whose off-diagonal entries are nonzero exactly on the edges. The diagonal is free. [Version history](https://arxiv.org/abs/2411.12917) · [v1, §5](https://arxiv.org/html/2411.12917v1#S5) · [journal, pp. 146, 148, 160](https://journals.uwyo.edu/index.php/ela/article/download/9443/7389)

Here G is connected, of order five, with two universal vertices. Its missing graph consists of a triangle and two isolates. It has precisely three edges, equal to n−2, and contains a cycle, which excludes every permitted Sₐ,ᵦ disjoint union K₁, including the degenerate stars. Thus 5.5 predicts two. The example lies beyond the n−3 hypothesis of Conjecture 1.1.

**Independent lower bound by extremal Rayleigh quotients.** Suppose the spectrum of a realization A consists of two numbers α < β. Every coordinate vector at one of the independent triple has Rayleigh quotient strictly between α and β. Equality at an endpoint would make that coordinate vector an eigenvector, impossible because its column has a nonzero off-diagonal entry. On the three-dimensional coordinate subspace of the triple, the compression is diagonal. Consequently every nonzero vector there has Rayleigh quotient strictly between the endpoints, by weighted averaging. One of the two eigenspaces of a five-dimensional symmetric matrix has dimension at least three. Its intersection with that coordinate subspace has dimension at least one, a contradiction. A one-level matrix is scalar and cannot realize an edge. Independently computing the characteristic polynomial of the displayed split matrix gives (x+1)²(x−2)²(x−4), so the bound is attained.

**Citation correction.** Ahmadi et al. corrected precisely Theorem 4.4 and Corollaries 4.5–4.6, cited in the submission. Their amended theorem requires each member of the independent set to share a neighbor with another member. Here every pair shares both universal vertices, and the union of pairwise common neighborhoods has size two for an independent set of size three. Cite the erratum alongside the original. Fallat–Mojallal’s complete-split formula independently gives the value for creation word 00011, as Theorem 5.3 in the preprint and 5.4 in print. The old eigenvalue value and its attribution should travel with any public statement. [Original obstruction](https://doi.org/10.13001/1081-3810.1679) · [authors’ erratum](https://journals.uwyo.edu/index.php/ela/article/download/1293/5765) · [preprint](https://arxiv.org/abs/2110.10143) · [published complete-split theorem](https://doi.org/10.1016/j.laa.2022.02.001)

**Prior notice.** I searched the paper title, arXiv ID, conjecture number, authors, and combinations of triangle, complete split, 00011, counterexample, erratum, correction and formalization. The journal and arXiv versions both retain the conjecture. I checked the three citing works returned by OpenAlex. The products paper cites the original, the path-complement paper points out a *different* five-vertex exception to the discussion after Porism 5.4 (the complement of P₅ has four missing edges), and Nguyen addresses the n−3 conjecture. Earlier work already covers the n−3 regime at orders seven and eight. I found no public notice identifying the triangle counterexample to 5.5. The local lead already makes the connection, and the search cannot establish priority. [Citation records](https://api.openalex.org/works?filter=cites:W7133568905) · [graph products](https://doi.org/10.13001/ela.2025.9277) · [path complements, §6](https://arxiv.org/html/2608.27227#S6) · [Nguyen](https://arxiv.org/abs/2611.09111) · [earlier finite-order result](https://doi.org/10.3390/math11163595)

**Independent census.** I generated H as an unordered multiset of connected Graph Atlas components. A component on k vertices consumes at least k−1 edges, so six edges require components of order at most seven. Unique component decomposition gives the classification up to isomorphism. As a second coverage check I summed n! divided by the automorphism count over representatives in each edge layer m. Every layer gave exactly the binomial coefficient choosing m edges from n(n−1)/2. Bipartite complements use the two published theorems. For the boundary exception I recognized the nontrivial component as a tree of diameter at most three accompanied by exactly one isolate. Each remaining nonbipartite complement except the triangle case matched exactly one submitted box by graph isomorphism.

| n | Bipartite, q=2 | Bipartite, q=3 | Triangle exception | Verified q=2 boxes | Labeled graphs covered |
|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 1 | 0 | 0 | 4 |
| 4 | 3 | 1 | 0 | 0 | 22 |
| 5 | 5 | 2 | 1 | 0 | 176 |
| 6 | 13 | 2 | 0 | 3 | 1,941 |
| 7 | 26 | 3 | 0 | 11 | 27,896 |
| 8 | 62 | 3 | 0 | 35 | 499,178 |

For all 49 boxes I independently formed the integer residuals and restricted derivatives of UᵀU = I and the missing-edge row products, inverted the square matrix exactly with SymPy, and checked both contraction inequalities and every required nonzero row product. In the radius-ρ box the change in a Jacobian row has absolute row sum at most 2nρ, since a quadratic equation contains at most n products. The residual step below ρ/2 and Lipschitz constant below 1/2 give a fixed point in the box. The edge margins preserve the prescribed support, so UUᵀ is an actual real projector of rank strictly between zero and n. The rational data certify existence of real realizations. Enumeration stops at eight. The optional arbitrary-order sufficient condition in PROOF.md follows at the level of the stated Nguyen lemmas (retaining a non-four-cycle in each cyclic component saves one dimension). I did not referee that preprint's proofs or the proposed unrestricted classification.

**Lean audit.** I checked the declarations and proofs in order and recompiled the standalone file under 6G. All five printed axiom lists contained exactly `propext`, `Classical.choice` and `Quot.sound`.

- Lines 5–10 use a real 5×5 matrix and require the support equivalence only at unequal indices. Vertices 0,1,2 form the independent triple. Vertices 3,4 are adjacent to each other and to all three. Hermitian over ℝ is symmetric.
- Lines 11–42 prove the row obstruction by a polynomial identity, then derive its three dot products from the off-diagonal entries of a putative quadratic identity. The handling of diagonal factors uses the opposite zero factor and places no restriction on the diagonal itself.
- Lines 44–64 quantify over every matching symmetric matrix and every pair of real numbers, including equal numbers. The spectral theorem transfers the quadratic identity for the diagonal matrix of eigenvalues to A. The conclusion excludes every cover of its spectrum by two values.
- Lines 66–74 check the support, symmetry and cubic annihilator of one concrete matrix. Acting on an eigenvector gives a root in {−1,2,4}. This usual spectral implication and minimization over realizations complete the mathematical q = 3 inference. The Lean file itself ends this part at the annihilator statement.
- Lines 76–87 count unordered missing pairs once and rule out every Boolean two-coloring of the missing graph. Identifying the named double-star exception as bipartite and comparing to the published conjecture are paper steps.
- Lines 90–116 test the six supplied squared lengths on permutations of six distinct indices. The first/last indices sum to five exactly for opposite edges. The kernel computation accepts all eligible assignments for this one repeated-distance control. It formalizes neither a grid enumeration nor a graph census.

## 2. The projected moment minors

Bandeira et al. take independent shell coefficients for degrees 1 through F, with Fourier conjugacy from a real molecule. One Haar rotation acts on both shells before equatorial restriction. Their §4.6 gives quotient dimension 2F(F+2)−3, an exact result through F=6, floating-point evidence through F=10, and the shell-extension proposition. Four-copy guarantees and results for unprojected invariants have different hypotheses. I used the revised author text for the model and theorem numbering. [Model and Conjecture 4.17](https://arxiv.org/html/1712.10163#S4.SS6) · [journal record](https://doi.org/10.1016/j.acha.2023.06.001) · [four-copy result](https://pmc.ncbi.nlm.nih.gov/articles/PMC12382280/) · [spherical orbit recovery](https://arxiv.org/abs/2508.02674)

I checked the map to the claimed model before computing rank. In the complex binary-form realization of spin ℓ, evaluation at the pole selects weight zero up to a nonzero degree-dependent constant. Rotating pole to equator selects the middle coefficient after a quarter turn. Rotating around its axis supplies the output Fourier weight. This sums *all* degrees contributing to the same shell and output frequency. The omitted normalization of the quarter turn contributes a nonzero scalar per degree and can be absorbed into the input basis. Complexifying the source's real form permits independent weight coordinates. Its real points are Zariski dense.

I recomputed every listed square minor at its specified input. I multiplied linear polynomials to obtain the rotation coefficients, removed the input azimuth by direct convolution of Laurent coefficients, and integrated in t = cos²(β/2) with different nodes and weights obtained by solving a modular Vandermonde system. Each term surviving both azimuth integrals has even sine and cosine exponents, hence degree at most 3F in t. Integrating tʲ gives 1/(j+1), with every denominator invertible modulo 65537. Ordinary Gaussian elimination on the supplied row and column order then gave:

| F | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Minor size | 93 | 123 | 157 | 195 | 237 | 283 | 333 |
| Determinant mod 65537 | 61896 | 51009 | 4727 | 415 | 53863 | 45631 | 15528 |

Each residue certifies a nonzero characteristic-zero polynomial minor. Generic rotations have three-dimensional orbits here (already two nonparallel degree-one vectors fix a frame). Invariance bounds the generic rank from above by the same minor size. The source’s Jacobian criterion now gives generic finite lists. This establishes the stated population-moment guarantee, with no list size, noise bound or conclusion for larger F. No formula for a unique reconstruction is required.

## 3. Distances of four points

The source uses squared distances. In (1.5) the six input **pairs** must be distinct, and the pairs assigned first and last share a vertex. Theorem 1.3 starts at five points. Section 2 also reports a four-point experiment. The early printed MATLAB appendix has cancelling mixed terms in the determinant and compares to zero even though its function accepts a tolerance. The revised text gives the polynomial test. Its reported small-grid tally agrees with separately rejecting all repeats. The wording “as in the authors’ reported control” should refer to this numerical agreement and their discussion of repeats. Their executable and the procedure actually used to produce the table were unavailable. [Revised manuscript, §§1–2](https://graphics.stanford.edu/courses/cs468-08-fall/pdf/BK.pdf) · [earlier appendix](https://www.math.cit.tum.de/fileadmin/w00ccg/algebra/people/kemper/Boutin.Kemper_03.pdf) · [journal record](https://doi.org/10.1142/S0218195907002239)

I enumerated every four-site subset with its multiplicity as an input, and all 720 assignments per distinct labeled input word. I placed the endpoints of squared length a at (0,0) and (2a,0) after scaling by 2√a. The other abscissas x,z and squared ordinates Y,W follow from their distances to these anchors. For last squared distance f, set T = (x−z)²+Y+W−4af. Then T² = 4YW is the polynomial test (equivalently the doubled Gram determinant vanishes, since a>0). Realizability also requires Y,W ≥ 0, sufficient by choosing signs to give 2yw = T, including the collinear case. The 24 vertex permutations identify congruence including reflection. This test allows the competitor anywhere in the real plane.

All four table rows for sides 4–7 matched. On side six the three counts were 8,594 ambiguous, 35,583 literal failures, and 41,441 failures with the repeat screen, out of 58,905. Exactly 5,858 repeated-distance inputs pass the literal test. Among 21,920 distinct-length inputs the two failure sets and the ambiguity set coincide on 4,456 inputs, checked input by input. The submitted verifier prints the joint counts but its aggregate assertions alone do not test that set equality. A square is determined despite failing the literal test, and the submitted repeated-length control passes it.

## 4. Seven sources on a finite grid

The 2007 chapter asks about any seven or more noncollinear lattice sources for convex lattice sets in the plane. The present theorem imposes no three collinear, restricts *both* centers and objects to one grid, and excludes every joining line from the specimen. Source measurements count points on entire unoriented lines. I checked the source definition, the indexed chapter passages on pp. 28–29, and the coordinates for the four-source control. The six-source dodecagon is attributed to Theorem 7.6 of the 2006 paper. I could not check its full construction or coordinates, and did not use it. [Chapter record](https://re.public.polimi.it/handle/11311/551780) · [original article and measurement definition](https://doi.org/10.1137/040621375)

I used an independent linear-algebra test. For each admissible seven-center subset I built the incidence rows of the measured lines, restricted to grid sites off the joining lines, and row-reduced them over the two-element field. On 6×6 I enumerated **1,073,076** source sets, of which 172 left no possible specimen sites. On 7×7 I enumerated **15,657,764**, all with sites remaining. Every incidence matrix had full column rank, including the vacuous zero-column cases. Thus parity of all the counts already distinguishes binary objects. A nonzero minor modulo two also gives full column rank over the reals. Increasing center indices enumerate unordered sets exactly once, and a new center is excluded precisely when it lies on a previous joining line. This run used neither the fourteen-site cutoff nor singleton peeling. The submitted peeling proof and its full replay also passed.

## 5. The threshold graph

I checked the word and the “3 or 4” entry against row 10 in the source. The general four-level construction and Breen–Fallat–Parenteau’s three-level construction for row 17 leave the row-10 lower bound to prove. Searches by title, word and author names found no prior resolution of this entry. [Original table](https://doi.org/10.1016/j.laa.2022.02.001) · [accessible preprint](https://arxiv.org/abs/2110.10143) · [uniform upper bound](https://arxiv.org/abs/2505.13024) · [row 17, Example 3.2](https://arxiv.org/html/2609.10623#S3)

**Independent lower bound by strict interlacing.** At a border write D = B ⊕ [d₁] ⊕ [d₂], with last column v above diagonal h. Every entry of v is nonzero. Call a distinct eigenvalue t of D active if its eigenspace projection vₜ of v is nonzero. On the span of these projections and the new vertex, the bordered eigenvalues are the roots of x−h−Σₜ‖vₜ‖²/(x−t). Positive residues and strict increase on each interval give one root in each gap and each exterior interval. Directions orthogonal to vₜ in each eigenspace retain their old eigenvalue.

At most three levels allow at most two active poles. Two poles would give three new roots, so both active eigenspaces would have to be simple to avoid retaining a fourth value. Both leaf diagonals are active. If equal they already have multiplicity two. If distinct they exhaust both simple active eigenspaces, leaving no active component for the nonzero restriction of v to B. Thus there is just one pole d, both leaves have diagonal d, and Dv=dv. The eigenvalue d survives between the two new roots. Its eigenvectors have zero border coordinate by the leaf equation. Every eigenvalue of B belongs to those three values, and the restriction of v to B is a fully nonzero d-eigenvector.

The word is obtained by applying this border twice to K₂. At the outer border the inner block must therefore have a fully nonzero middle eigenvector: applying the same argument to the inner border forces three distinct values, so its middle value coincides with the outer one. But its own leaf equation forces zero at its universal vertex. This excludes all three-level realizations with arbitrary diagonal and edge weights. It also checks the submitted cubic proof’s crucial middle-eigenvalue identification.

**Upper bound.** Independently rebuild the integer matrix from the creation word. Use diagonal (−1,−1,0,0,0,2,2,5), weight one on each of the 12 edges except weight two between the fifth and eighth vertices (one-based), and zero on every nonedge. The exact characteristic polynomial is (x+2)² x³ (x−2)² (x−7). The lower bound is a paper argument, and the attaining spectrum is an exact symbolic computation.

## Reproduction and checks on the checkers

From the repository root, the following commands run the independent checks one job at a time. The Python checks use standard Python, NumPy, or SymPy and NetworkX as indicated. Scratch holds the compiled C++ executable. The submitted full verifier additionally passed with NumPy installed and assertions enabled. In the default system Python here NumPy was absent, so I used the cached uv environment. In a negative test I changed one numerator in the first projector center by 10¹⁴ in memory. Both the submitted box checker and the independently written one rejected it. The JSON on disk was untouched.

```sh
R=results/inverse-problems-first-tests
S=.scratch/inverse-problems-first-tests/referee
mkdir -p "$S"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
lean/capped.sh -m 6G uv run --offline --with networkx --with sympy python "$R/crosscheck/graphs.py"
lean/capped.sh -m 6G uv run --offline --with numpy python "$R/crosscheck/minors.py"
lean/capped.sh -m 6G python3 "$R/crosscheck/grid.py"
lean/capped.sh -m 6G g++ -std=c++20 -O3 "$R/crosscheck/pencils.cpp" -o "$S/pencils"
lean/capped.sh -m 6G "$S/pencils"
lean/capped.sh -m 6G uv run --offline --with numpy python -B "$R/verify.py" --all
(cd lean && ./capped.sh -m 6G lake env lean -j2 ../"$R"/Check.lean)
```
