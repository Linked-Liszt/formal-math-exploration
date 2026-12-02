import XrayMath.Pdf.LowShells

namespace XrayMath.Pdf
open Real

/-- Positive visible support in the primitive-unit normal form. -/
def primitiveSupport (k s X Y : ℝ) : Set ℝ :=
  {t | ∃ i j : ℤ, 0 < t ∧ 1+cos (i*X+j*Y) ≠ 0 ∧ t = (i+j*s)^2+(j*k)^2}

private def IntegerSquare (t : ℝ) := ∃ n : ℤ, t = (n:ℝ)^2

private lemma row_witness {k s X Y : ℝ} (hk : 1/3 < k^2) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (hy : 1+cos Y ≠ 0 ∨ 1+cos (Y-X) ≠ 0) :
    ∃ t ∈ primitiveSupport k s X Y, t ≤ k^2+1 ∧ ∃ i : ℤ, t = (i+s)^2+k^2 := by
  rcases hy with h | h
  · refine ⟨s^2+k^2,⟨0,1,by nlinarith [sq_nonneg s],by simpa,by push_cast; ring⟩,
      ?_,0,by simp⟩
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hs')]
  · refine ⟨(-1+s)^2+k^2,⟨-1,1,by nlinarith [sq_nonneg (s-1)],?_,by push_cast; ring⟩,
      ?_,-1,by push_cast; ring⟩
    · simpa [sub_eq_add_neg,add_comm] using h
    · nlinarith [mul_nonneg hs (sub_nonneg.mpr hs')]

private lemma off_axis_rep {k s X Y t : ℝ} (hk : 1/3 < k^2) (ht : t ≤ k^2+1)
    (h : t ∈ primitiveSupport k s X Y) (hn : ¬ IntegerSquare t) :
    ∃ i : ℤ, t = (i+s)^2+k^2 := by
  obtain ⟨i,j,_,_,rfl⟩ := h
  have hj : j ≠ 0 := by rintro rfl; exact hn ⟨i,by simp⟩
  by_cases j₁ : j = 1
  · subst j; exact ⟨i,by simp⟩
  by_cases j₂ : j = -1
  · subst j; exact ⟨-i,by push_cast; ring⟩
  have hj4 : (4:ℝ) ≤ (j:ℝ)^2 := by
    have hj2 : (2:ℝ) ≤ j ∨ (j:ℝ) ≤ -2 := by exact_mod_cast (show 2 ≤ j ∨ j ≤ -2 by omega)
    rcases hj2 with h | h <;> nlinarith [sq_nonneg ((j:ℝ)-2),sq_nonneg ((j:ℝ)+2)]
  exfalso
  nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hj4), sq_nonneg ((i:ℝ)+j*s)]

private lemma shear_eq_of_rows {s w : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (hw : 0 ≤ w) (hw' : w ≤ 1/2) {i j : ℤ} (h : ((i:ℝ)+s)^2 = ((j:ℝ)+w)^2) : s = w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · have h₀ : (j:ℝ)-1 < i := by linarith
    have h₁ : (i:ℝ)-1 < j := by linarith
    have he : i = j := by
      have h₂ : j-1 < i := by exact_mod_cast h₀
      have h₃ : i-1 < j := by exact_mod_cast h₁
      omega
    subst i; linarith
  · have h₀ : (i:ℝ)+j ≥ -1 := by linarith
    have h₁ : (i:ℝ)+j ≤ 0 := by linarith
    have h₂ : i+j ≥ -1 := by exact_mod_cast h₀
    have h₃ : i+j ≤ 0 := by exact_mod_cast h₁
    have he : (i:ℝ)+j = -1 ∨ (i:ℝ)+j = 0 := by exact_mod_cast (show i+j = -1 ∨ i+j = 0 by omega)
    rcases he with h' | h' <;> linarith

private lemma square_interval_unique {k t u : ℝ} (hk : 0 < k^2) (ht : IntegerSquare t)
    (hu : IntegerSquare u) (ht₁ : k^2 ≤ t) (ht₂ : t ≤ k^2+1)
    (hu₁ : k^2 ≤ u) (hu₂ : u ≤ k^2+1) : t = u := by
  obtain ⟨i,rfl⟩ := ht
  obtain ⟨j,rfl⟩ := hu
  have hi : (0:ℤ) < |i| := abs_pos.mpr (by rintro rfl; simp at ht₁; simp [ht₁] at hk)
  have hj : (0:ℤ) < |j| := abs_pos.mpr (by rintro rfl; simp at hu₁; simp [hu₁] at hk)
  have hl : |i|^2 ≤ |j|^2+1 ∧ |j|^2 ≤ |i|^2+1 := by
    simp only [sq_abs]
    exact_mod_cast (show (i:ℝ)^2 ≤ (j:ℝ)^2+1 ∧ (j:ℝ)^2 ≤ (i:ℝ)^2+1 by constructor <;> linarith)
  have he : |i| = |j| := by
    rcases lt_trichotomy |i| |j| with h | h | h
    · nlinarith [mul_nonneg (show 0 ≤ |j|-|i|-1 by omega) (show 0 ≤ |i|+|j| by omega)]
    · exact h
    · nlinarith [mul_nonneg (show 0 ≤ |i|-|j|-1 by omega) (show 0 ≤ |i|+|j| by omega)]
  exact_mod_cast (sq_eq_sq_iff_abs_eq_abs i j).mpr he

/-- In P–P with k² > 1/3 one common interval of the visible support determines the shear.
The two phase alternatives express visibility of b or b−p. -/
theorem primitive_shear_large {k s w X Y U V : ℝ} (hk : 1/3 < k^2)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    (hy : 1+cos Y ≠ 0 ∨ 1+cos (Y-X) ≠ 0) (hv : 1+cos V ≠ 0 ∨ 1+cos (V-U) ≠ 0)
    (he : primitiveSupport k s X Y = primitiveSupport k w U V) : s = w := by
  obtain ⟨t,ht,ht',i,hi⟩ := row_witness hk hs hs' hy
  obtain ⟨u,hu,hu',j,hj⟩ := row_witness hk hw hw' hv
  by_cases hsqt : IntegerSquare t
  · by_cases hsqu : IntegerSquare u
    · have hh := square_interval_unique (by linarith : 0 < k^2) hsqt hsqu
        (by nlinarith [sq_nonneg ((i:ℝ)+s)]) ht' (by nlinarith [sq_nonneg ((j:ℝ)+w)]) hu'
      exact shear_eq_of_rows hs hs' hw hw' (i := i) (j := j) (add_right_cancel (hi.symm.trans (hh.trans hj)))
    · obtain ⟨m,hm⟩ := off_axis_rep hk hu' (he.symm ▸ hu : u ∈ primitiveSupport k s X Y) hsqu
      exact shear_eq_of_rows hs hs' hw hw' (i := m) (j := j) (add_right_cancel (hm.symm.trans hj))
  · obtain ⟨n,hn⟩ := off_axis_rep hk ht' (he ▸ ht : t ∈ primitiveSupport k w U V) hsqt
    exact shear_eq_of_rows hs hs' hw hw' (i := i) (j := n) (add_right_cancel (hi.symm.trans hn))

#print axioms primitive_shear_large
end XrayMath.Pdf
