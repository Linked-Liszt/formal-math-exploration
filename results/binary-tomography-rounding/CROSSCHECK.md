# Independent review of the rounding-theorem findings

Referee: Claude Opus 5.5, one pass, launched by the coordinator. The referee was given only the 2019 paper with its
appended erratum (`lit/papers/shk_dulio2019bra.pdf`) and five neutral questions. It was told not to open `checks/` or
`results/`, and was not told the coordinator's answers. Its scripts are in `crosscheck/` (run from that folder; the
rank script needs numpy). This file is the coordinator's summary of its report.

## Verdicts

| Question | Referee | Agrees with the coordinator |
|---|---|---|
| Q1. On the 5 by 5 grid of Section 5.2, does plain rounding of the exact central solution recover every binary image? | No. Witness: the four pixels (0,0), (1,1), (2,2), (3,3); the central value at (2,2) is 4/9, the true value 1. Exhaustive over all images: failure for about 3% of them, always and only at the double pixel. The paper's own image happens to round correctly. | Yes. The coordinator's witness was the eight pixels where F_S is -1 (value 8/9 at a true 0); the referee's is smaller and is now in `checks/SHK_ebra_source_recheck.py`. |
| Q2. On the 51 by 51 grid of Example 12, does Theorem 13 as printed hold for every binary image? Does bound (13)? | No to both. The hypotheses hold; the kernel has dimension exactly 15; the Gram matrix of the translates has off-diagonal entries 4, so the step that splits the squared norm into separate functions is invalid; the exact range of the coefficient is up to 40/77. Witness: a 13-pixel image, identical to the coordinator's. | Yes, same image and same numbers, found independently. |
| Q3. Does the erratum's replacement of the single pixel by the double pixel preserve Theorem 13? | No on both grids. On 5 by 5 it fails whenever the coefficient is nonzero (witness: the single pixel (2,2)); on 51 by 51 witness: the single pixel (24,23). | Yes. |
| Q4. Does the algorithm BRA, run on the exact central solution, return the right image? | Printed version: wrong on the 13-pixel image (15 wrong pixels); correct on 400 random images. Erratum version: wrong on 390 of 400 random images. No rounding ties occur, so more solver iterations do not help. | Yes for the 13-pixel image (coordinator: 15 wrong pixels in both versions). The random-image counts are the referee's only. |

## Points the referee added

- **Corollary 16, read literally, can never apply.** The index sets used in its hypothesis leave out the double
  pixel, so the hypothesis fails at that pixel on every grid. The paper itself applies the corollary to the 5 by 5
  grid in Section 5.2, so the authors' intended reading counts the double pixel, and under that reading the
  conclusion is false. Either way the sentence in Section 5.2, that on this grid reconstruction is obtained simply by
  rounding, is false for some images.
- **Remark 15 is false on the Example 12 grid**: a 17-pixel image whose central solution is exactly 1/2 at some
  pixels. Re-checked by the coordinator (`checks/SHK_bra_overlap_recheck.py`, item 7).
- **The paper's Section 5.3 experiment set-up** (512 by 512): the referee reports overlapping translates and a
  24-pixel image with coefficient 3476/5605, about 0.62. This assumes the kernel is spanned by the 300 translates,
  which the referee did not verify at that size. NOT re-checked by the coordinator.
- The caption of Fig. 2 gives M - h = N - k = 3 and nine configurations; with the stated grid and directions it is 2
  and four. (The coordinator saw the same.)
- The erratum repairs only the single-pixel half of Lemma 10. The gap that produces the failure on Example 12 is
  the separability step, which the erratum does not touch.

## Not verified by anyone here

The kernel dimension at 512 by 512; the "only if" direction of the paper's uniqueness theorem; any released
implementation of the algorithm. Priority: no published correction beyond the 2024 erratum is known to us, which is
a search result, not a guarantee. Nothing has been sent to the authors.
