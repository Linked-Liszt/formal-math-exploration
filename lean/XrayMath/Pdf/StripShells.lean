import XrayMath.Pdf.ShellResidual

namespace XrayMath.Pdf
open Real
open scoped Classical
noncomputable section

def axisMass (t : ℝ) : ℝ := if ∃ n : ℤ, 0 < n ∧ (n:ℝ)^2 = t then 4 else 0

theorem axisMass_one : axisMass 1 = 4 := if_pos ⟨1,by decide,by norm_num⟩

theorem axisMass_between {t : ℝ} (ht : 1 < t) (h4 : t < 4) : axisMass t = 0 := by
  apply if_neg
  rintro ⟨n,hn,he⟩
  by_cases h : n = 1
  · simpa [h,← he] using ht
  · linarith [two_le_sq_of_two_le (show 2 ≤ n by omega)]

def offMass (a s H X Y t : ℝ) :=
  massOn (rowForm a s H) (onRows (fun z => ¬horizontal z) (pairMass X Y)) t

/-- A primitive horizontal period with full occupation, or a half period with odd
multiples extinct, has the same positive-square background. -/
theorem horizontal_mass {a s H X Y t : ℝ}
    (mode : a = 1 ∧ (X : Angle) = 0 ∨ a = 1/2 ∧ (X : Angle) = π) :
    massOn (rowForm a s H) (onRows horizontal (pairMass X Y)) t = axisMass t := by
  have ev {d : ℤ} (hd : 0 < d) (hg : a*(d:ℝ) = 1)
      (full : ∀ n : ℤ, pairMass X Y (d*n,0) = 4)
      (vis : ∀ i : ℤ, pairMass X Y (i,0) ≠ 0 → d ∣ i) :
      massOn (rowForm a s H) (onRows horizontal (pairMass X Y)) t = axisMass t := by
    have indices (z : Index₂) (hu : Upper z) (he : rowForm a s H z = t)
        (hv : onRows horizontal (pairMass X Y) z ≠ 0) :
        ∃ n : ℤ, 0 < n ∧ (n:ℝ)^2 = t ∧ z = (d*n,0) := by
      obtain ⟨i,j⟩ := z
      by_cases hj : j = 0
      · subst j
        obtain ⟨n,rfl⟩ := vis i (by simpa [onRows,horizontal] using hv)
        refine ⟨n,?_,?_,rfl⟩
        · simpa [Upper,hd] using hu
        · simpa [rowForm,← mul_assoc,hg] using he
      · simp [horizontal,onRows,hj] at hv
    unfold axisMass
    split_ifs with h
    · obtain ⟨n,hn,he⟩ := h
      rw [massOn_eval {(d*n,0)} (fun z hu ht hv => ?_)]
      · simp [Upper,rowForm,horizontal,onRows,hd,hn,← mul_assoc,hg,he,full]
      · obtain ⟨m,hm,hm',rfl⟩ := indices z hu ht hv
        have hh : (m:ℝ) = n := (sq_eq_sq₀ (by exact_mod_cast hm.le) (by exact_mod_cast hn.le)).mp (hm'.trans he.symm)
        simp [show m = n by exact_mod_cast hh]
    · rw [massOn_eval ∅ (fun z hu he hv => ?_),Finset.sum_empty]
      obtain ⟨n,hn,hn',_⟩ := indices z hu he hv
      exact (h ⟨n,hn,hn'⟩).elim
  rcases mode with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · have hc := pairMass_angle_congr (U := 0) (V := Y) (by simpa using h) rfl
    exact ev (d := 1) one_pos (by norm_num) (fun n => by rw [hc]; norm_num [pairMass]) (by simp)
  · have hc := pairMass_angle_congr (U := π) (V := Y) h rfl
    apply ev (d := 2) (by decide) (by norm_num)
    · intro n
      rw [hc]; norm_num [pairMass,show (2:ℝ)*n*π = n*(2*π) by ring,cos_int_mul_two_pi]
    · intro i hi
      by_contra hn
      obtain ⟨m,hm⟩ := Int.even_or_odd i |>.resolve_left (fun he => hn (even_iff_two_dvd.mp he))
      rw [hc,hm] at hi
      norm_num [pairMass,show (2*(m:ℝ)+1)*π = m*(2*π)+π by ring,cos_int_mul_two_pi_add_pi] at hi

theorem strip_decomposition {a s H X Y : ℝ} (ha : 0 < a) (hH : 0 < H)
    (mode : a = 1 ∧ (X : Angle) = 0 ∨ a = 1/2 ∧ (X : Angle) = π) (t : ℝ) :
    coordWeight (rowForm a s H) X Y t = axisMass t + offMass a s H X Y t := by
  rw [coordWeight_mass,massOn_split (finiteLevel_row ha hH) horizontal,horizontal_mass mode]
  rfl

theorem offMass_nonzero {a s H X Y t : ℝ} (ha : 0 < a) (hH : 0 < H) :
    offMass a s H X Y t ≠ 0 ↔ ∃ i j : ℤ, 0 < j ∧ rowForm a s H (i,j) = t ∧ pairMass X Y (i,j) ≠ 0 := by
  rw [offMass,massOn_restrict_nonzero (finiteLevel_row ha hH) _ (pairMass_nonneg X Y)]
  simp only [Prod.exists,Upper,horizontal]
  grind

/-- Exact geometric row-one minimum, including the centered tie. -/
theorem strip_short {a s H : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hs' : s ≤ a/2)
    (hH : 0 < H) (height : s^2+H < 4*H) {i j : ℤ} (hj : 0 < j)
    (he : rowForm a s H (i,j) ≤ s^2+H) :
    j = 1 ∧ (i = 0 ∨ i = -1 ∧ 2*s = a) := by
  change (a*i+s*j)^2+H*j^2 ≤ s^2+H at he
  have hj1 : j = 1 := by
    by_contra hn
    have := two_le_sq_of_two_le (show 2 ≤ j by omega)
    nlinarith [mul_le_mul_of_nonneg_left this hH.le,sq_nonneg (a*i+s*j)]
  subst j
  norm_num at he
  have hab : -(2*s) ≤ a*i ∧ a*i ≤ 0 := by
    have := abs_le.mp ((sq_le_sq).mp (show (a*i+s)^2 ≤ s^2 by linarith))
    rw [abs_of_nonneg hs] at this
    constructor <;> linarith [this.1,this.2]
  have hi : -1 ≤ i ∧ i ≤ 0 := by
    constructor
    · have : a*(-1) ≤ a*i := by linarith [hab.1]
      exact_mod_cast (le_of_mul_le_mul_left this ha)
    · exact_mod_cast (nonpos_of_mul_nonpos_right hab.2 ha)
  refine ⟨rfl,?_⟩
  obtain ⟨hi₀,hi₁⟩ := hi
  interval_cases i
  · right; constructor <;> norm_num at * <;> linarith [hab.1]
  · simp

theorem offMass_least {a s H X Y : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hs' : s ≤ a/2)
    (hH : 0 < H) (height : s^2+H < 4*H) (hy : cos Y ≠ -1) :
    IsLeast {t | offMass a s H X Y t ≠ 0} (s^2+H) := by
  constructor
  · apply (offMass_nonzero ha hH).mpr
    exact ⟨0,1,by decide,by simp [rowForm],by simp [pairMass]; intro h; exact hy (by linarith)⟩
  · intro t ht
    obtain ⟨i,j,hj,he,_⟩ := (offMass_nonzero ha hH).mp ht
    by_contra! hn
    obtain ⟨rfl,h | ⟨h,ht⟩⟩ := strip_short ha hs hs' hH height hj (he ▸ hn.le)
    · simp [h,rowForm] at he; linarith
    · simp [h,rowForm] at he; nlinarith [ht]

theorem offMass_at_min {a s H X Y : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hs' : s ≤ a/2)
    (hH : 0 < H) (height : s^2+H < 4*H) :
    offMass a s H X Y (s^2+H) =
    2*(1+cos Y) + (if 2*s=a then 2*(1+cos (Y-X)) else 0) := by
  unfold offMass
  rw [massOn_eval {(0,1),(-1,1)} (fun ⟨i,j⟩ hu he hv => by
    have hj : 0 < j := by
      by_contra! h
      have : j = 0 := by simp [Upper] at hu; omega
      simp [onRows,horizontal,this] at hv
    obtain ⟨rfl,h | ⟨h,_⟩⟩ := strip_short ha hs hs' hH height hj he.le <;> simp [h])]
  · have h : (-a+s)^2+H = s^2+H ↔ 2*s=a := by
      constructor
      · intro he
        have := sq_eq_sq_iff_eq_or_eq_neg.mp (show (-a+s)^2=s^2 by linarith)
        rcases this with h | h <;> linarith
      · rintro rfl; ring
    norm_num [Upper,rowForm,horizontal,onRows,pairMass,h,show -X+Y=Y-X by ring]

#print axioms strip_decomposition
#print axioms offMass_least
#print axioms offMass_at_min
end
end XrayMath.Pdf
