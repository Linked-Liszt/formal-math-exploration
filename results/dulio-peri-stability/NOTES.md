# Source checks and search record

Checked 2026-11-25.

## Obtaining and testing the definitions

The DOI redirects through Elsevier to ScienceDirect. Direct article and PDF requests returned an access challenge, and the Elsevier metadata API supplied bibliographic data. Both institutional records lacked an attached paper. A title search returned the publisher's indexed **article body**, including the preliminary support-quadrant definition, Definitions 1–3, the discussion of maximality, Lemma 1, Proposition 3, Conjecture 1, Eq. (5.1), and the Figure 14 caption. I read these passages and compared the counts with the publisher's separate figure asset. A related 2011 departmental manuscript by the same authors discusses strict twisting in Definition 7 and uses different numbering. The 2013 journal text controls the predicates. [Published article](https://doi.org/10.1016/j.dam.2013.03.025) · [UniCatt record](https://publicatt.unicatt.it/handle/10807/43371) · [Polimi record](https://re.public.polimi.it/handle/11311/747588) · [2011 manuscript](https://www.mate.test.polimi.it/wp-content/themes/mymate2/send_new.php?file=qdd108&tipo=1)

I transcribed the coordinate examples as lattice sites. Translation and reversing the row order do not affect any test. The first regression run, before searching pairs, reproduced Figure 2 and both Figure 14 objects. Later regressions covered the remaining coordinate examples below. The site's filled and hollow symbols in Figure 14 are separate sets, with its double symbol in both. The numbers on the axes there are absolute projection differences.

| Figure | Result of the coordinate predicate |
|---|---|
| [2](https://ars.els-cdn.com/content/image/1-s2.0-S0166218X13001728-gr2.jpg) | 90 sites covered by three maximal positive-area rectangles and two maximal segments. All three rectangle pairs satisfy the strict condition. The paper labels this set inscribable. |
| [3](https://ars.els-cdn.com/content/image/1-s2.0-S0166218X13001728-gr3.jpg) | Inscribable and degenerate. Full-span segments cover the set. |
| [4](https://ars.els-cdn.com/content/image/1-s2.0-S0166218X13001728-gr4.jpg) | Two separated rectangles pass ordinary inscribability. Their shared range of heights prevents strictness. |
| [11](https://ars.els-cdn.com/content/image/1-s2.0-S0166218X13001728-gr11.jpg) | Inscribable. Some vertical sections have gaps. |
| [12](https://ars.els-cdn.com/content/image/1-s2.0-S0166218X13001728-gr12.jpg) | Inscribable. |
| [14](https://ars.els-cdn.com/content/image/1-s2.0-S0166218X13001728-gr14.jpg) | Both sets are nondegenerate and inscribable, and both fail strictness. E has 8 sites, F has 17, and they share 1. Each directional discrepancy is 11. |

For Figure 14, using intervals of occupied x at successive rows from the top, E has [1,2], [0,2], [0,2], ∅, ∅. F has [3,4], [3,4], [2,4], [0,4], [0,4]. E's two maximal rectangles share their right and bottom boundaries. F's three maximal rectangles do likewise. These boundary contacts fail the interior test in Definition 3.

**Three-direction caveat.** Figures 5 and 9 use the extra diagonal (1,1). I ran a separate diagnostic with y increasing upwards. It enumerated all counterclockwise convex polygons with edges in the six oriented directions, tested the outward open cone at each turn, checked every lattice site inside for membership, included eligible segments, and took inclusion maxima. It reproduced ordinary inscribability and failure of strictness for Figure 5. For my 211-site transcription of Figure 9 it reproduced ordinary inscribability but failed the published strict label. There is a concrete issue for a reader to inspect. With the bottom row at y = 0 and the leftmost column at x = 0, I read the red quadrilateral as having vertices (0,4), (14,18), (13,18), (0,5). I find the strictly larger inscribed hexagon with successive vertices (0,4), (13,4), (14,5), (14,18), (13,18), (0,5). The caption calls the shaded polygons maximal. The transcription or interpretation of this three-direction picture needs independent review. The two-coordinate constructor and Lean checker make no use of this diagnostic. Its row data and enumeration are in `.scratch/dulio-peri/fig9.py`. [Figure 5](https://ars.els-cdn.com/content/image/1-s2.0-S0166218X13001728-gr5.jpg) · [Figure 9](https://ars.els-cdn.com/content/image/1-s2.0-S0166218X13001728-gr9.jpg)

The standalone verifier includes a shorter check for this diagnostic. On the same transcription the hexagon with vertices (0,4), (13,4), (15,6), (15,17), (12,17), (0,5) is also inscribed. Any convex polygon in these three directions is an intersection of bounds on x, y and x−y. A polygon containing both hexagons must therefore contain the absent site (15,18), whose three coordinates lie within the respective extrema. Any maximal extensions of the two hexagons are distinct. Both retain (0,4) as a vertex, since it is the lexicographically least site of the whole picture. A shared vertex violates the interior condition. This localizes the mismatch to a check on the transcription and the geometric definition.

## Prior-resolution screen

The OpenAlex forward list had five records. They concerned discrete ghosts, four-view uniqueness, blocking components, and two works on hv-convex switching components. Searches for the title, strict inscribability, the conjecture, counterexamples, stability, and Lean surfaced no prior resolution of the coefficient-one inequality. I screened the cited titles and accessible abstracts. This is a limited priority check. [OpenAlex citing records](https://api.openalex.org/works?filter=cites:W2117534180&select=display_name,doi,publication_year) · [Dulio–Frosini](https://doi.org/10.1007/s10851-022-01093-z)

I also checked the stability literature by Alpers–Gritzmann, Alpers–Brunetti, and van Dalen. It treats related questions about line-sum errors, uniqueness and differences between binary images. The 2013 paper itself discusses these earlier bounds before Proposition 3. A joint keyword search of `.scratch/sc/CONTENTS.md` and `.scratch/sc/README.md` for `inscribable|dulio|discrete tomography|van dalen` returned no matches. [Alpers–Gritzmann](https://doi.org/10.1137/040617443) · [Alpers–Brunetti](https://mediatum.ub.tum.de/doc/1391970/1391970.pdf) · [van Dalen](https://arxiv.org/abs/0806.3722)

## Exhaustion and extremizers

Within its own bounding box a strict set is a union of its maximal positive-area rectangles and full-span segments. For two inscribed rectangles, Proposition 2 and Definition 3 give strict containment of their horizontal intervals in one order and strict containment of their vertical intervals in the opposite order. Conversely, that interval relation puts both sets of corners in the required open strips. Thus the generator enumerates all chains of such rectangles, then all subsets of full rows and columns avoiding the forbidden corner quadrants. It rechecks coverage and all actual maximal rectangles in the resulting union, since adjacent segments can form new rectangles. For testing maximality, enlarging an inscribed rectangle inside the occupied sites can only shrink its forbidden quadrants. A one-side enlargement by one unit suffices to detect a larger rectangle.

The generator includes every relative placement. It constructs each single set in its own normalized bounding box, then places it at every offset inside the search box. Only the first operand is reduced by simultaneous reflections and, in square boxes, transposition. The second operand ranges over all placements and orientations. The line sums occupy separate unary fields of a bit mask. XOR and population count give their exact ℓ¹ difference. As a separate check, I scanned **all binary masks** in 2×5, 3×3, 4×3 and 4×4 using the literal coordinate checker. The accepted mask sets agreed exactly with the constructive generator.

The mask encoding in the table is Σ 2^(y·width+x) over occupied sites. Each row concerns distinct sets in the indicated ambient box and all its subboxes. The two mask columns give examples attaining each maximum.

| Box | Placed sets | Max excess | Masks E, F | Max ratio | Masks E, F |
|---|---:|---:|---|---:|---|
| 2×2 | 1 | — | — | — | — |
| 3×2 | 7 | 0 | 27, 54 | 1 | 27, 54 |
| 4×2 | 30 | 0 | 51, 102 | 1 | 51, 102 |
| 5×2 | 92 | 0 | 99, 198 | 1 | 99, 198 |
| 6×2 | 238 | 0 | 195, 390 | 1 | 195, 390 |
| 3×3 | 57 | 0 | 27, 54 | 1 | 27, 54 |
| 4×3 | 242 | 1 | 118, 4072 | 7/6 | 630, 4074 |
| 4×4 | 1,007 | 1 | 118, 4072 | 7/6 | 630, 4074 |
| 5×5 | 9,253 | 1 | 230, 15816 | 7/6 | 2278, 15818 |
| 6×6 | 61,071 | 2 | 3981832, 26842596368 | 7/6 | 8646, 62346 |

The 6×6 run evaluated 488,682,140 ordered representative comparisons. Its excess-two pair has 18 differing sites and errors 8 + 8. In the 4×3 box, direct comparison of all 29,161 unordered pairs found eight violations. The ratio-maximizing example differs in **only one row sum and one column sum**. Its three rows are `.##.`, `###.`, `.#..` for E and `.#.#`, `.###`, `####` for F. The two discrepant lines each change by three. Proposition 3 handles agreement on all lines of one direction and does not apply.

## Minimization

The smallest joint bounding-box area is 12. A positive-area rectangle needs two rows and two columns. Up to transposition, the boxes of smaller area fit inside 5×2 or 3×3, both exhausted. The pair (118, 4072) fits in 4×3.

There is a separate finite reduction for total site count. If |E| + |F| ≤ 12, both sets have between four and eight sites. Two distinct strict maximal rectangles require at least twelve sites in their union. Indeed the narrow width and short height are at least two sites each, and strict containment adds at least two columns to the wider rectangle and two rows to the taller. Thus each set under this budget has one maximal rectangle plus spanning segments.

Both sets contain a 2×2 block. Within each set, therefore, the number of occupied columns is at most its size minus two, and likewise for rows. Together they occupy at most eight distinct columns and eight distinct rows. In their joint bounding box, compress each run of jointly empty columns to one empty column, and do the same for rows. No filled piece can cross an empty line perpendicular to its span. Keeping one separator preserves every consecutive interval of occupied coordinates. Ordering of all endpoints, outward quadrant tests, spans, inclusion of pieces, counts, and discrepancies survive. The compressed joint box is at most 15×15.

The `--minimality` mode generates a filled rectangle and all full-span segment additions for every normalized bounding box up to 15×15, filters to at most eight occupied sites, and runs the point-set predicate. The numbers of distinct normalized admissible shapes for sizes four through eight are 1, 8, 78, 92, and 602. For each allowed pair of sizes, it tests every relative translation having both an occupied row and an occupied column in common. If one coordinate has disjoint supports, that projection alone contributes |E| + |F|. Across 198,204 distinct-set alignment tests, including symmetry-equivalent comparisons, the maximum excess was zero. The main 5 + 8 candidate attains total size 13. This minimality result depends on the finite reduction and Python enumeration.

## Nonvacuous strictness and scaling

I separately exhausted pure chains of at least two positive-area interlacing rectangles, with no added spanning segments, in square boxes of side 5 through 9. These contain 25, 226, 1,274, 5,685, and 23,013 distinct sets respectively. The maximum excess in each was zero and the maximum ratio was one. Chain lengths two through four occur in the 9×9 run. Here the endpoints of the k horizontal intervals are any 2k distinct coordinates, paired outside-in, and the vertical endpoints are paired in the reverse order. Reproduction script in `.scratch/dulio-peri/crosses.py`.

A structured perturbation of Figure 14 does succeed. Replace each site by a k×k block and move coincident outer rectangle sides inward by one or two sites so consecutive intervals strictly interlace. The specific inclusive rectangles, in (xmin,xmax,ymin,ymax) order, are

```text
E: (k,3k−2,0,3k−1), (0,3k−1,k,3k−2)
F: (3k,5k−3,0,5k−1), (2k,5k−2,2k,5k−2), (0,5k−1,3k,5k−3)
```

At k = 12 this gives 3,166 versus 3,160. The exploratory sweep through k = 17 gave 6,441 versus 6,350 at its upper endpoint, an excess of 91. Deleting common row or column coordinates while preserving positive areas, strict nesting and positive excess reduced the k = 12 pair to the 19×19 rectangle-only pair in the README. The literal predicate independently checked that pair's full lists of maximal rectangles.

For this 19×19 pair the additive excess can grow without bound. Replace each site of **both** sets by its aligned t×t block. Every inclusion-maximal filled rectangle in the new union is block-aligned, since a partially intersected block can be included by expanding to the corresponding block boundaries. This expansion preserves the empty-quadrant test. Hence maximal inscribed rectangles are precisely the lifted originals. Their strict containment orders survive, and coverage by positive-area rectangles survives as well. Each differing site contributes t² sites and each original line contributes t copies with its discrepancy multiplied by t. Thus the lift has excess t² and the same ratio 239/238. This argument gives no global upper bound on the ratio.

The conjecture's hypothesis list was re-read after finding the small pair. Definition 3 explicitly quantifies over maximal nondegenerate polygons. Proposition 3 explicitly assumes equality of an entire projection. Equation (5.1) places no equality-of-cardinality condition on E,F. The Python and Lean checks certify the stated coordinate predicates; interpreting the published definitions and the separate Figure 9 discrepancy remains part of coordinator review.
