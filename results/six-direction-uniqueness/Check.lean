import Mathlib

/-!
# Run W4-B (2026-11-29): the six directions of the 9 × 14 counterexample do NOT determine binary images on 9 × 15

`S = (0,1), (2,1), (1,3), (1,0), (3,-1), (1,-6)` is an even simple cycle; on 9 × 14 every binary image is determined
by its line sums (results/binary-rounding-repair, `necessity_counterexample`). On 9 × 15 it is not: below are two
different binary images (sets of pixels, each without repetition, inside `[0,9) × [0,15)`) with the same line sums
along every direction of `S`. They are the positive and negative parts of `(1 + y + y^2) F_S`, on which no two-term
ghost `(x^w ± 1) F_S` fits (results/six-direction-uniqueness/PROOF.md, Section 3).

A pixel is `(ξ, η)`; the line of `(a, b)` through it has index `a * η - b * ξ` (Ascolese-Dulio-Pagani 2024). Two
images have the same line sums along `(a, b)` iff the multisets of line indices of their pixels coincide.
-/

/-- the six directions -/
def dirs : List (ℤ × ℤ) := [(0, 1), (2, 1), (1, 3), (1, 0), (3, -1), (1, -6)]

/-- index of the line of direction `d` through pixel `p = (ξ, η)` -/
def line (d p : ℤ × ℤ) : ℤ := d.1 * p.2 - d.2 * p.1

/-- the 9 × 15 grid -/
def inGrid (p : ℤ × ℤ) : Bool := 0 ≤ p.1 && p.1 < 9 && 0 ≤ p.2 && p.2 < 15

/-- first binary image (its pixels) -/
def img1 : List (ℤ × ℤ) := [(0, 7), (1, 4), (1, 13), (2, 1), (2, 10), (2, 11), (3, 2), (3, 7), (3, 8), (3, 9), (4, 0), (4, 6), (4, 8), (4, 14), (5, 5), (5, 6), (5, 7), (5, 12), (6, 3), (6, 4), (6, 13), (7, 1), (7, 10), (8, 7)]

/-- second binary image (its pixels) -/
def img2 : List (ℤ × ℤ) := [(0, 10), (1, 1), (1, 7), (2, 7), (2, 8), (2, 13), (3, 4), (3, 5), (3, 6), (3, 14), (4, 2), (4, 3), (4, 11), (4, 12), (5, 0), (5, 8), (5, 9), (5, 10), (6, 1), (6, 6), (6, 7), (7, 7), (7, 13), (8, 4)]

/-- line sums of image `img` along `d` at line `t` -/
def lineSum (img : List (ℤ × ℤ)) (d : ℤ × ℤ) (t : ℤ) : ℕ := (img.filter fun p => line d p = t).length

theorem lineSum_eq_count (img : List (ℤ × ℤ)) (d : ℤ × ℤ) (t : ℤ) :
    lineSum img d t = Multiset.count t ((img.map (line d) : List ℤ) : Multiset ℤ) := by
  rw [Multiset.coe_count, List.count, List.countP_map, List.countP_eq_length_filter]
  unfold lineSum
  congr 1

theorem images_valid :
    img1.Nodup ∧ img2.Nodup ∧ img1.all inGrid = true ∧ img2.all inGrid = true := by
  decide +kernel

theorem images_differ : img1 ≠ img2 ∧ (0, 7) ∈ img1 ∧ (0, 7) ∉ img2 := by
  decide +kernel

theorem same_line_multisets :
    ∀ d ∈ dirs, ((img1.map (line d) : List ℤ) : Multiset ℤ) = ((img2.map (line d) : List ℤ) : Multiset ℤ) := by
  decide +kernel

/-- headline: the two different binary images have equal line sums along every direction, at every line -/
theorem not_unique_9x15 :
    img1.Nodup ∧ img2.Nodup ∧ img1.all inGrid = true ∧ img2.all inGrid = true ∧
    (∃ p, p ∈ img1 ∧ p ∉ img2) ∧
    ∀ d ∈ dirs, ∀ t : ℤ, lineSum img1 d t = lineSum img2 d t := by
  refine ⟨images_valid.1, images_valid.2.1, images_valid.2.2.1, images_valid.2.2.2,
    ⟨(0, 7), images_differ.2.1, images_differ.2.2⟩, ?_⟩
  intro d hd t
  have h := congrArg (Multiset.count t) (same_line_multisets d hd)
  rw [lineSum_eq_count, lineSum_eq_count]
  exact h

#print axioms not_unique_9x15
