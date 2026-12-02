import XrayMath.Ghost8.Conic
import XrayMath.Ghost.Integration

namespace XrayMath.Ghost
noncomputable section
open MvPolynomial

private theorem adjacent {F G : Finset Point} {v : Direction} {p : Point} (hp : p ∈ F)
    (hx : ∀ t, xray F v t = xray G v t) : ∃ q ∈ G, det v q = det v p := by
  have hpos : 0 < xray F v (det v p) :=
    Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  rw [hx] at hpos
  exact Finset.filter_nonempty_iff.mp (Finset.card_pos.mp hpos)

private theorem scalar_step {v p q : Point} (hn : v.1 ≠ 0 ∨ v.2 ≠ 0) (hne : q ≠ p)
    (h : det v q = det v p) :
    ∃ t : ℚ, t ≠ 0 ∧ (q.1 : ℚ) = p.1+t*v.1 ∧ (q.2 : ℚ) = p.2+t*v.2 := by
  have hr : (v.1 : ℚ)*q.2-v.2*q.1=v.1*p.2-v.2*p.1 := by exact_mod_cast h
  have step (t : ℚ) (hx : (q.1 : ℚ) = p.1+t*v.1) (hy : (q.2 : ℚ) = p.2+t*v.2) :
      t ≠ 0 := by
    rintro rfl
    simp at hx hy
    exact hne (Prod.ext hx hy)
  rcases hn with ha | hb
  · have ha' : (v.1 : ℚ) ≠ 0 := by exact_mod_cast ha
    let t : ℚ := (q.1-p.1 : ℚ)/v.1
    have hx : (q.1 : ℚ) = p.1+t*v.1 := by simp [t,ha']
    have hy : (q.2 : ℚ) = p.2+t*v.2 := by dsimp [t]; field_simp; linear_combination hr
    exact ⟨t,step t hx hy,hx,hy⟩
  · have hb' : (v.2 : ℚ) ≠ 0 := by exact_mod_cast hb
    let t : ℚ := (q.2-p.2 : ℚ)/v.2
    have hy : (q.2 : ℚ) = p.2+t*v.2 := by simp [t,hb']
    have hx : (q.1 : ℚ) = p.1+t*v.1 := by dsimp [t]; field_simp; linear_combination -hr
    exact ⟨t,step t hx hy,hx,hy⟩

private def latticeChart {D : SevenDirections} {F G : Finset Point} (hd : Nonparallel D)
    (hfg : Disjoint F G) (hx : EqualXRays D F G) : ChordChart (F ∪ G : Finset Point) ℚ where
  x p := p.val.1
  y p := p.val.2
  u i := (D i).1
  v i := (D i).2
  independent i j hij := by exact_mod_cast hd i j hij
  partner i p := by
    have hn : (D i).1 ≠ 0 ∨ (D i).2 ≠ 0 := by
      by_contra! h
      let j : Fin 7 := if i = 0 then 1 else 0
      have hij : i ≠ j := by by_cases he : i = 0 <;> simp [j,he]
      exact hd i j hij (by simp [det,h.1,h.2])
    have existsMate : ∃ q ∈ F ∪ G, q ≠ p.val ∧ det (D i) q = det (D i) p.val := by
      rcases Finset.mem_union.mp p.prop with hf | hg
      · obtain ⟨q,hq,he⟩ := adjacent hf (hx i)
        exact ⟨q,Finset.mem_union_right _ hq,fun e => Finset.disjoint_left.mp hfg hf (e ▸ hq),he⟩
      · obtain ⟨q,hq,he⟩ := adjacent hg (fun t => (hx i t).symm)
        exact ⟨q,Finset.mem_union_left _ hq,fun e => Finset.disjoint_left.mp hfg (e ▸ hq) hg,he⟩
    obtain ⟨q,hq,hne,he⟩ := existsMate
    obtain ⟨t,ht,hx,hy⟩ := scalar_step hn hne he
    exact ⟨⟨q,hq⟩,t,ht,hx,hy⟩

private def exponent (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a,b]
private def degrees : Finset (ℕ × ℕ) := {(2,0),(1,1),(0,2),(1,0),(0,1),(0,0)}

private theorem quadratic_sum {q : PlanePoly} (hq : q.totalDegree ≤ 2) :
    q = ∑ z ∈ degrees, monomial (exponent z.1 z.2) (q.coeff (exponent z.1 z.2)) := by
  classical
  let pair (d : Fin 2 →₀ ℕ) := (d 0,d 1)
  have inv (d : Fin 2 →₀ ℕ) : exponent (pair d).1 (pair d).2 = d := by
    ext i; fin_cases i <;> simp [pair,exponent]
  have inj : Function.Injective pair := fun d e h =>
    (inv d).symm.trans ((congrArg (fun z : ℕ × ℕ => exponent z.1 z.2) h).trans (inv e))
  have sub : q.support.image pair ⊆ degrees := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
    have he := (le_totalDegree hd).trans hq
    simp [Finsupp.sum_fintype, Fin.sum_univ_two] at he
    simp only [degrees,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,pair]
    omega
  rw [← Finset.sum_subset sub]
  · rw [Finset.sum_image (fun _ _ _ _ e => inj e)]
    simpa only [inv] using q.as_sum
  · intro z _ hn
    have h : exponent z.1 z.2 ∉ q.support := by
      intro he
      exact hn (Finset.mem_image.mpr ⟨_,he,by simp [pair,exponent]⟩)
    simp [notMem_support_iff.mp h]

theorem conic_exclusion_22 {D : SevenDirections} {F G : Finset Point} (hd : Nonparallel D)
    (hfg : Disjoint F G) (hf : F.Nonempty) (hx : EqualXRays D F G) (size : (F ∪ G).card ≤ 22)
    (q : PlanePoly) (hq : q.totalDegree ≤ 2) (hz : ∀ p ∈ F ∪ G, atSite q p = 0) : q = 0 := by
  let S := latticeChart hd hfg hx
  let : Nonempty (F ∪ G : Finset Point) := (hf.mono Finset.subset_union_left).to_subtype
  let c (i j : ℕ) := q.coeff (exponent i j)
  have exp := quadratic_sum hq
  have ev (p : (F ∪ G : Finset Point)) := congrArg (fun r => atSite r p.val) exp
  have h := S.conic_coefficients_zero_22 (by simpa using size)
    (c 2 0) (c 1 1) (c 0 2) (c 1 0) (c 0 1) (c 0 0) (by
      intro p
      have he := ev p
      rw [hz p.val p.prop] at he
      simp [atSite,degrees,exponent,eval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two] at he
      dsimp [S,latticeChart,c,exponent]
      linear_combination -he)
  rcases h with ⟨ha,hb,hc,hd,he,hf⟩
  change (q.coeff _) = 0 at ha hb hc hd he hf
  rw [exp]
  simp [degrees,ha,hb,hc,hd,he,hf]

#print axioms conic_exclusion_22
end
end XrayMath.Ghost
