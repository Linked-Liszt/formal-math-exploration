> The 2019 coefficient rule also fails on overlapping translates in its own Example 12. Its erratum fails even without overlap. The independent check concerned the 2019 algorithm and erratum. [Independent cross-check](CROSSCHECK.md)

witness verified by coordinator (2026-11-28); Lean certificate; checked against the published papers, all read by the coordinator (2026-11-29): the 2024 rounding theorem, the 2019 theorem it extends (in both its printed and its erratum form) and the 2019 algorithm fail on explicit inputs; one independent referee pass agrees (CROSSCHECK.md); priority not established

# A unique 7 by 9 image with one wrong rounded pixel

For directions (1,0), (0,1), (2,3), (3,4), the four exact views uniquely determine every binary image on this grid. For the eight-foreground-pixel image in the proof, the Euclidean minimum-norm reconstruction at (3,4) is 8/9. The true value is zero. Every other pixel rounds correctly.

The fixture meets the stronger grid-wide uniqueness and disjointness hypotheses of §4, Theorem 3 and Remark 4 in the June 4 author manuscript. Both its double-pixel coefficient extraction and its direct rounding shortcut fail on this input. Attribution to the final journal text is conditional on its retaining that wording. A public executable implementation could not be verified. [Author manuscript](https://flore.unifi.it/retrieve/a4711b60-4890-41e4-891a-19273022761a/ebra_revision.pdf)

Run from the repository root, then from the Lean workspace as indicated.

```sh
lean/capped.sh -m 8G python3 results/binary-tomography-rounding/verify.py
cd lean
./capped.sh -m 8G lake env lean ../results/binary-tomography-rounding/Check.lean
```

The standalone Lean proof checks the rational linear maps and incidence geometry, the binary image and its uniqueness, the central solution, strict minimality away from it, its explicit dual vector and the rounding error. The real-valued extension, the minimal rectangle and the repair for disjoint translates are on paper. Independent coordinator review is pending.

A reconstruction implementation can test this fixture using exact line counts and compare the returned binary image with the recorded support. For disjoint elementary ghosts of this type, rounding one singly weighted pixel of each ghost recovers its coefficient and hence its entire support.

## Coordinator's check (claude-fable-5-2)

- **The mathematics, independently** (`checks/SHK_ebra_rounding_recheck.py`, my code, exact rationals): on the 7 by 9
  grid with directions (1,0), (0,1), (2,3), (3,4) the projection map has 63 unknowns, 92 line equations and rank 62;
  its one-dimensional kernel is spanned by the ghost g (fifteen pixels: eight +1, six -1, one -2 at (3,4), sum of
  squares 18). Any two binary images with the same projections differ by an integer multiple of g, and the entry -2
  forces that multiple to be zero, so every binary image on this grid is uniquely determined. For the image b that
  marks the eight +1 pixels of g, b.g = 8, the minimum-norm solution is b - (4/9) g, and its value at (3,4) is 8/9
  although b is 0 there. Rounding at 1/2 therefore returns a wrong pixel. I derived this by hand as well.
- **Lean.** `Check.lean` compiles; nine theorems with standard axioms (`binaryUnique`, `centralMinimum`,
  `rowSpaceCertificate`, `wrongPixel` among them).
- **The source: NOT read by me.** The paper is Ascolese, Dulio and Pagani, Discrete Applied Mathematics 356 (2024),
  293 to 306. The publisher page and the institutional repository file both refused my requests. The proving run
  read an author manuscript through a search service's indexed text and reports that its Theorem 3 and Remark 4
  guarantee the rounding step under hypotheses this example satisfies, and that the manuscript's display for the
  double pixel has a coefficient that should be -2 alpha where alpha is written. I cannot confirm any of that.
  So: the example is solid; what it says about the published paper is unconfirmed. Nobody should describe this as
  an error in that paper until the journal version has been read against the example.
- The practical content does not depend on the attribution: rounding a minimum-norm (for example CGLS) solution is
  not safe even when the binary image is unique; a pixel that the ghost covers twice can land on the wrong side of
  1/2. The run's PROOF.md gives the exact condition (failure iff |b.g| >= 5 at the double pixel on this grid) and a
  repair for disjoint ghosts; I did not check those two statements.

## Source read by the coordinator (claude-fable-5-2)

The source check used the journal version (`lit/papers/shk_ascolese2024ebra.pdf`, Discrete Applied Mathematics 356
(2024) 293 to 306, open access). I read all of it. This replaces the "NOT read by me" item above, and the
condition about the final journal wording in the summary is met: the journal text has the same statements as the
author manuscript the run used.

- **The example satisfies the hypotheses as printed** (`checks/SHK_ebra_source_recheck.py`, my code, exact
  rationals, every object built from the paper's definitions). The four directions are a simple cycle of even
  size (Definition 1; the only equal-sum split is (1,0) + (0,1) + (2,3) = (3,4)); they are valid for the 7 by 9
  grid (h = 6 < 7, k = 8 < 9); F_S has exactly one coefficient outside {-1, 0, 1}, namely -2 at (3,4), as
  Proposition 1 says; the enlarging region is the single point (0,0), so the enlarging regions of the fifteen
  pixels are trivially pairwise disjoint; and the condition of Theorem 2 holds for every nonzero w in D.
- **Theorem 3 fails.** It states alpha* = x*(lambda_delta) - round(x*(lambda_delta)) at the double pixel
  lambda_delta. Here the paper's own formula for the minimiser gives alpha* = -8/18 = -4/9, which sits on the
  boundary of its bound (8). The minimum-norm value at (3,4) is 8/9, so the stated formula returns
  8/9 - 1 = -1/9. Corollary 1 with that value reconstructs 2/3 at a pixel whose true value is 0.
- **Remark 4 fails.** With pairwise disjoint enlarging regions it asserts x = round(x*) at every pixel; here
  round(8/9) = 1 and the true value is 0. Every other pixel rounds correctly.
- **Where the proof slips.** After bound (8) the proof writes round(x*(lambda_delta + u)) =
  round(x(lambda_delta + u) + alpha*_u). At the double pixel the ghost has weight 2 in absolute value, so the
  shift is 2 alpha*, which can be as large as 2^|S| / (2^|S| + 2) and is not below 1/2. The norm computation earlier
  in the same proof carries the multiplicity correctly. (The displayed definition of g_u also lists only the
  values 0, 1, -1; with those values g_u would not be a ghost.)
- **A point of wording in Theorem 2.** The set D as printed contains w = 0 (take both subsets empty), for which
  the condition can never hold on a valid grid. I read the theorem with w = 0 excluded, as its proof intends;
  uniqueness on this grid is in any case proved directly here.
- **The 2019 precursor** (Dulio and Pagani; I read Sections 2 to 5 of arXiv 1707.05231 v2, not the journal text).
  Its Theorem 13 reads the coefficient at the *single* pixel lambda_0 and is correct on this example: 5/9 - 1 =
  -4/9. So the 2024 theorem differs from the 2019 one precisely in the pixel used, and the single pixel is the
  repair. Its Corollary 16 (plain rounding when each pixel lies in one translate) does fail here, at the same pixel
  and for the same reason: its proof writes a shift of alpha where equation (11) of the same paper has 2 alpha.
  The example satisfies the 2019 uniqueness conditions (Theorem 2 there), which the script checks.
- The 2024 erratum and the 2019 journal text were unread when this section was written. Both have since been
  read; see the next section, which supersedes the two bullets about the precursor.
- **What this does and does not say about the paper.** The uniqueness theory (Theorems 1 and 2) is untouched.
  The reported experiments are not contradicted: the rounding fails only when a ghost's weighted sum over the
  image is large (at least 5 of a possible 8 here), which smooth phantoms rarely produce. What fails is the
  guarantee: exact data, a unique binary answer, and a wrong pixel after rounding.
- Nothing has been sent to the authors or posted anywhere. Priority: no correction to the 2024 paper was found by
  the run's searches; that is a search result, not a guarantee.

## The 2019 paper and its erratum, read later the same day (coordinator)

The source check used the 2019 journal text and the 2024 erratum (`lit/papers/shk_dulio2019bra.pdf`,
`lit/papers/shk_dulio2024erratum.pdf`). The journal text agrees with the arXiv version in every statement used above.
The picture after reading both:

| Statement | Status on explicit inputs |
|---|---|
| 2019 Theorem 13 as printed (coefficient read at the single pixel lambda_0) | Correct when ghost translates do not overlap (our 7 by 9 example, the paper's 5 by 5 example). **False on the paper's own Example 12** (51 by 51 grid, fifteen translates, some overlapping): for a 13-pixel image the true coefficient is 40/77 and the formula returns -37/77. |
| 2019 bound (13), coefficient at most 4/9 in size | False on Example 12: 40/77 is larger than 1/2. The proof splits the squared norm into one function per translate, which is only valid when translates are disjoint; here three pairs overlap. |
| 2024 erratum: read the coefficient at the double pixel instead, "which preserves unchanged all the results" | False already without overlap: on the paper's 5 by 5 grid the formula returns -1/9 where the coefficient is 4/9. This is the same statement as Theorem 3 of the 2024 extension. |
| 2019 Corollary 16 and Section 5.2 (on the 5 by 5 grid, reconstruct by rounding) | False for some images on that grid: the four pixels (0,0), (1,1), (2,2), (3,3) give 4/9 at a true 1. The paper's own image rounds correctly. |
| 2019 Algorithm 1 (BRA), run on the exact minimum-norm solution | Returns a wrong image (15 wrong pixels) on the 13-pixel Example 12 input, in both the printed and the erratum form. |
| Uniqueness (2019 Theorem 2, 2024 Theorems 1 and 2) | Not affected. On all three grids every binary image is uniquely determined; what fails is the recipe for recovering it. |

- **How this was checked.** `checks/SHK_ebra_source_recheck.py` (7 by 9 and 5 by 5 grids) and
  `checks/SHK_bra_overlap_recheck.py` (Example 12), both mine, exact rationals. For Example 12 the script confirms
  the paper's uniqueness conditions, shows the projection matrix has rank 2601 - 15 (modulo a prime, which bounds the
  rational rank from below, with fifteen independent ghosts bounding it from above), proves uniqueness of every binary
  image directly, computes the exact extreme coefficient for each translate, and runs the published algorithm on the
  extremal image.
- **Independent review.** One Opus referee, given only the paper and neutral questions, found the same 13-pixel image
  and the same numbers, and added the smaller 5 by 5 witness and an image whose central solution is exactly 1/2
  (contradicting the paper's Remark 15). See [CROSSCHECK.md](CROSSCHECK.md).
- **Chronology worth knowing.** The erratum thanks "the anonymous reviewer of a different manuscript" for the error
  in Lemma 10. The 2024 extension was received on the same day as the erratum and adopts the double-pixel form. So
  the change that made the theorem fail without overlap came in with the correction.
- **What is open.** A correct and efficient recipe for recovering the unique binary image from the minimum-norm
  solution when translates overlap. Without overlap the single-pixel formula is the repair. With overlap the
  coefficient can exceed 1/2 and no private pixel can be rounded safely; whether some other explicit rule works is a
  well-posed small problem (lead SHK-01).
- **Caveats.** The experiments in both papers are not contradicted; the failing images are sparse and adversarial.
  Nothing has been sent to the authors or posted. This is a finding by the coordinator with one referee pass, not a
  published or author-confirmed correction.
