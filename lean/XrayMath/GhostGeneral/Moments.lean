import XrayMath.GhostGeneral.Rank
import XrayMath.GhostGeneral.Newton

namespace XrayMath.GhostGeneral
open Polynomial
open Ghost (Point Direction det xray sum_projection_eq)
noncomputable section

def chart (s : ℚ) (o p : Point) : ℚ × ℚ :=
  ((p.1:ℚ)-o.1+s*((p.2:ℚ)-o.2),(p.2:ℚ)-o.2)

def signedForm (s : ℚ) (o : Point) (F G : Finset Point) (k : ℕ) : ℚ[X] :=
  ∑ p ∈ F, factor (chart s o p)^k - ∑ p ∈ G, factor (chart s o p)^k

theorem cards_eq {m : ℕ} {D : Family m} {F G : Finset Point}
    (h : GhostPair D F G) (i : Fin m) : F.card = G.card := by
  simpa using sum_projection_eq (h.2.2.2.2 i) (fun _ => (1 : ℕ))

private theorem chart_exists {m : ℕ} (hm : 2 ≤ m) {D : Family m} (hd : apart D) :
    ∃ s : ℚ, ∀ i, (D i).1 + s * (D i).2 ≠ 0 := by
  obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image (fun i => -((D i).1 : ℚ) / (D i).2))
  refine ⟨s,fun i h => ?_⟩
  by_cases hb : ((D i).2 : ℚ) = 0
  · rw [hb,mul_zero,add_zero] at h
    have ha' : (D i).1 = 0 := by exact_mod_cast h
    have hb' : (D i).2 = 0 := by exact_mod_cast hb
    let j : Fin m := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have ne : i ≠ j := by intro e; have := congrArg Fin.val e; dsimp [j] at this; split at this <;> simp_all
    exact hd i j ne (by simp [det,ha',hb'])
  · exact hs (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,((eq_div_iff hb).mpr (by linarith)).symm⟩)

private theorem factors_of_views {m : ℕ} {D : Family m} {F G : Finset Point}
    (h : GhostPair D F G) (s : ℚ) (hs : ∀ i, (D i).1+s*(D i).2 ≠ 0)
    (o : Point) (k : ℕ) (hn : signedForm s o F G k ≠ 0) :
    HasFactors m k (signedForm s o F G k) := by
  let root (i : Fin m) := -((D i).2 : ℚ) / ((D i).1+s*(D i).2)
  have inj : Function.Injective root := by
    intro i j he
    by_contra hij
    have eq := (div_eq_div_iff (hs i) (hs j)).mp he
    apply h.1 i j hij
    unfold det
    exact_mod_cast (show ((D i).1:ℚ)*(D j).2-(D i).2*(D j).1=0 by linarith)
  have hv (i : Fin m) : (signedForm s o F G k).eval (root i) = 0 := by
    have e (p : Point) : (factor (chart s o p)).eval (root i) =
        ((det (D i) p : ℚ) - det (D i) o) / ((D i).1+s*(D i).2) := by
      simp [factor,chart,det,root]; field_simp [hs i]; ring
    simp only [signedForm,eval_sub,eval_finsetSum,eval_pow,e,sub_eq_zero]
    exact sum_projection_eq (h.2.2.2.2 i) (fun t => (((t:ℚ)-det (D i) o)/((D i).1+s*(D i).2))^k)
  let P := ∏ i, (X-C (root i))
  obtain ⟨Q,eq⟩ := Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj)
    (fun i => dvd_iff_isRoot.mpr (hv i))
  have qn : Q ≠ 0 := fun e => hn (by simp [eq,e])
  have pn : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have dp : P.natDegree = m := by unfold P; rw [natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero (root i))]; simp
  have degree (S : Finset Point) : (∑ p ∈ S, factor (chart s o p)^k).natDegree ≤ k := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    rw [natDegree_pow]
    simpa using Nat.mul_le_mul_left k (show (factor (chart s o i)).natDegree ≤ 1 from natDegree_linear_le)
  have bound := (natDegree_sub_le ..).trans (max_le (degree F) (degree G))
  change (signedForm s o F G k).natDegree ≤ k at bound
  change signedForm s o F G k = P * Q at eq
  rw [eq,natDegree_mul pn qn,dp] at bound
  refine ⟨by omega,fun i => (1,-root i),Q,by omega,?_,?_⟩
  · intro i j hij; simpa using inj.ne hij.symm
  · simpa [P,sub_eq_add_neg] using eq

private theorem nonzero_before {s : ℚ} {o : Point} {F G : Finset Point} (ho : o ∈ F)
    (dis : Disjoint F G) (cards : F.card = G.card) :
    ∃ k ≤ F.card, signedForm s o F G k ≠ 0 := by
  by_contra! allzero
  let f (p : Point) := factor (chart s o p)
  have prod := product_of_powers (fun i : F => f i) (fun i : G => f i)
    (by simpa using cards) (fun k hk => by
      rw [Finset.sum_coe_sort F (fun i => f i ^ k),Finset.sum_coe_sort G (fun i => f i ^ k)]
      exact sub_eq_zero.mp (allzero k (by simpa using hk)))
  have fo : f o = 0 := by simp [f,factor,chart]
  rw [Finset.prod_eq_zero (Finset.mem_univ (⟨o,ho⟩ : F)) fo] at prod
  apply (Finset.prod_ne_zero_iff.mpr _ prod.symm)
  intro i _ eq
  have y := congrArg (fun A : ℚ[X] => A.coeff 0) eq
  have x := congrArg (fun A : ℚ[X] => A.coeff 1) eq
  have c0 (v : ℚ × ℚ) : (factor v).coeff 0 = v.2 := by simp [factor]
  have c1 (v : ℚ × ℚ) : (factor v).coeff 1 = v.1 := by simp [factor]
  simp only [f,c0,c1,coeff_zero,chart] at x y
  have ef : (i.val.1:ℚ) = o.1 := by rw [y] at x; linarith
  have es : i.val = o := Prod.ext (by exact_mod_cast ef) (by exact_mod_cast sub_eq_zero.mp y)
  exact Finset.disjoint_left.mp dis ho (es ▸ i.property)

theorem first_moment {m : ℕ} (hm : 2 ≤ m) {D : Family m} {F G : Finset Point}
    (h : GhostPair D F G) : ∃ (s : ℚ) (o : Point) (k : ℕ), k ≤ F.card ∧
      signedForm s o F G k ≠ 0 ∧ HasFactors m k (signedForm s o F G k) ∧
      ∀ j < k, signedForm s o F G j = 0 := by
  classical
  obtain ⟨s,hs⟩ := chart_exists hm h.1
  obtain ⟨o,ho⟩ := h.2.2.1
  have hex := nonzero_before (s:=s) ho h.2.1 (cards_eq h ⟨0,by omega⟩)
  let k := Nat.find hex
  obtain ⟨le,ne⟩ := Nat.find_spec hex
  refine ⟨s,o,k,le,ne,factors_of_views h s hs o k ne,fun j hj => ?_⟩
  by_contra hn
  exact Nat.find_min hex hj ⟨hj.le.trans le,hn⟩

#print axioms first_moment
end
end XrayMath.GhostGeneral
