# Source and verification record

## Source audit

Clarke's §8 inherits the order-two setting of §2.2. The quantified objects in Conjecture 8.7 are the invariant lattice polytopes of §2.1, full-dimensional in their height-one hyperplane. There is no dimension bound, face hypothesis, or requirement that the lattice points of $P$ generate the ambient affine lattice. The antecedent is effectiveness. Conjecture 2.1, refuted earlier in the paper, has polynomiality as antecedent and concerns a single polytope. [Clarke, §§2 and 8](https://arxiv.org/html/2610.17988)

The lead's two scalar series are the evaluations of one representation-ring numerator. The permutation representations enter the counting series. The denominator uses the natural homogeneous lattice representation, including its height direction. In Reiner's normal form with $a$ trivial blocks, $b$ sign blocks and $c$ swap blocks, Clarke takes $p=a+c$, $q=b+c$. Proposition 2.5 accounts for both signs in the lead's test. The numerator starts life as a formal series. An effective coefficient with zero dimension vanishes, so the ordinary Ehrhart degree bound implies polynomiality under the conjecture's hypothesis. [Clarke, §§2.1–2.2](https://arxiv.org/html/2610.17988#S2)

Proposition 6.5(a) gives equivalence of polynomiality under odd dilation. Part (b) preserves absence of obstructing faces under odd dilation. Together with Theorem 4.2 and the even case this proves effectiveness for all dilates of a polytope without an obstructing face. Example 5.3 shows why the face criterion leaves cases of 8.7 uncovered. The lead states the scope of 8.7 correctly. Its even-case citation needs the repair given in the next paragraph. [Clarke, §§5–6](https://arxiv.org/html/2610.17988#S6.SS2)

Clarke cites Stapledon's original Corollary 7.14. Its proof used Corollary 7.10, for which the erratum reports a proof gap. The later Theorems 1.5 and 1.4 recover 7.14, first by triangulating in the refined lattice and then by deducing effectiveness. I checked the statements and the erratum, and used these theorems as inputs. [Stapledon, Theorems 1.4–1.5 and §1.1](https://arxiv.org/html/2311.17273v3)

## Search for a prior resolution

The arXiv submission history lists only v1 of Clarke's preprint, dated 13 October 2026. I searched the paper identifier, the phrase “Effectiveness of dilates”, Clarke with “Conjecture 8.7”, and combinations of equivariant Ehrhart, odd dilates, Veronese, effectiveness and proof. I also searched indexed GitHub and Clopen results with the paper and topic terms. I found the posing paper and related triangulation results, but no prior solution in the returned material. The search does not establish priority. [Clarke's version history](https://arxiv.org/abs/2610.17988)

OpenAlex's cited-by query returned one work, by Uchiumi. Its v2 of 4 November concerns a modified denominator for special rational simplices and cross-polytopes. That theorem does not imply 8.7 for Clarke's denominator on arbitrary invariant lattice polytopes. [OpenAlex citing works](https://api.openalex.org/works?filter=cites:W7221819855&select=id,title,doi) · [Uchiumi's abstract and version history](https://arxiv.org/abs/2610.41529)

## Algebra and exact tests

Three points mattered in checking the sketch. Regrading the full slices at multiples of $m$ preserves the rational representation even when the integral action changes form. Oddness gives the plus sign in the telescoping identity at $-t$. Finally, taking both character multiplicities in the representation ring gives integral halves automatically. The signed extraction need not preserve positivity of the signed coefficients themselves. The proof uses absolute values throughout.

The independent counting formulas in verify.py use interval counts for boxes, row lengths for the diamond, stars and bars for simplices, and layer counts for Clarke's two four-dimensional examples. Each case computes the counts at the desired scale directly, then recovers the ordinary numerator and the complete rational fixed evaluation. Specifically, $(1-t^2)^p F$ has degree below $2p$: on each parity the count is a polynomial of degree at most $p-1$, so its $p$-th backwards difference vanishes from degree $2p$ onward. This follows from the half-integral fixed polytope of dimension $p-1$. Clearing denominators in the odd extraction test allows comparison of whole polynomials even when the original fixed evaluation has a pole. [Clarke, Lemmas 2.2 and 8.1](https://arxiv.org/html/2610.17988#S8.SS1)

The 29 bases were four reflected segments, eighteen reflected or centrally inverted rectangles with side lengths 1–3, the centrally inverted unit diamond, standard simplices in dimensions 2–5 with a coordinate swap, and Clarke's Examples 5.3 and 5.5. Counts for $m=1,\ldots,7$ gave 23 effective bases. All 174 dilates with $2\le m\le7$ passed the applicable checks. The unsigned identity was tested for every scale and the signed identity for every odd scale. All even dilates were effective, including those of the six ineffective bases.

- For the unit square reflected across $x=1/2$, the fixed evaluation is $(1+t^2)/(1+t)$. It becomes $(1+5t^2)/(1+t)$ at $m=3$. Keeping the denominator detects ineffectiveness in both cases.
- Example 5.3 has an obstructing face. Its computed evaluations at $m=1$ are $1+5t+2t^2$ and $1+3t+2t^2$, as in the paper. At $m=3$ their coefficient vectors are $(1,115,390,140,2)$ and $(1,37,78,44,2)$.
- Example 5.5 tests a negative fixed-evaluation coefficient of an effective input. Its evaluations at $m=1$ are $1+t+t^2$ and $1-t+t^2$. Both match the paper. [Clarke's examples](https://arxiv.org/html/2610.17988#S5)

The Lean theorem takes the two extracted product formulas as hypotheses, proves coefficientwise domination through multiplication and powers in integer formal power series, and evaluates at the selected degrees. Its hypotheses already encode the step requiring oddness. The formal check uses the pinned workspace and reports only the standard three axioms. The slice argument, the derivation of the formulas and the appeal to Stapledon remain written mathematics.
