import Mathlib

namespace PairSumsSixteen
open Polynomial ComplexConjugate
noncomputable section

/-- Twice the pair-sum generating polynomial. -/
def data (p : ℝ[X]) := p ^ 2 - p.comp (X ^ 2)

private theorem diff_identity {a b : ℝ[X]} (h : data a = data b) :
    (a-b).comp (X^2) = (a-b)*(a+b) := by
  unfold data at h
  rw [sub_comp]
  linear_combination -h

private theorem factor_five {d s : ℝ[X]} (hd : d ≠ 0)
    (h : d.comp (X^2) = d*s) (hs : s.eval 1 = 32) :
    ∃ q : ℝ[X], d = (X-1)^5*q ∧ q.eval 1 ≠ 0 := by
  obtain ⟨q, hq, hnd⟩ := d.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hd 1
  let k := d.rootMultiplicity 1
  change d = (X-C 1)^k*q at hq
  have hq1 : q.eval 1 ≠ 0 := fun he => hnd (dvd_iff_isRoot.mpr he)
  rw [C_1] at hq
  rw [hq, mul_comp, pow_comp, sub_comp] at h
  simp only [X_comp, one_comp] at h
  rw [show (X:ℝ[X])^2-1 = (X-1)*(X+1) by ring, mul_pow] at h
  have hn : (X-1 : ℝ[X])^k ≠ 0 := pow_ne_zero _ (by simpa using (X_sub_C_ne_zero (1:ℝ)))
  have hc : (X+1)^k*q.comp (X^2) = q*s := by
    apply mul_left_cancel₀ hn
    linear_combination h
  have he := congrArg (eval 1) hc
  simp [eval_comp, hs] at he
  have hk2 : (2:ℝ)^k = 2^5 := by
    norm_num at he ⊢
    exact mul_right_cancel₀ hq1 (by linarith)
  have hk : k = 5 := (Nat.pow_right_injective (by decide : 2 ≤ 2)) (by exact_mod_cast hk2)
  exact ⟨q, hk ▸ hq, hq1⟩

private theorem root_circle {p s : ℂ[X]} (hp : p ≠ 0)
    (h : p.comp (X^2) = p*s) {z : ℂ} (hz : p.eval z = 0) :
    z = 0 ∨ ‖z‖ = 1 := by
  classical
  have step (w : ℂ) (hw : p.eval w = 0) : p.eval (w^2) = 0 := by
    simpa [eval_comp, hw] using congrArg (eval w) h
  have orbit (i : ℕ) : p.eval (z^(2^i)) = 0 := by
    induction i with
    | zero => simpa using hz
    | succ i ih => simpa [pow_succ (2:ℕ), pow_mul] using step _ ih
  obtain ⟨i,j,hij,he⟩ := (finite_setOfPred_isRoot hp).exists_lt_map_eq_of_forall_mem
    (f := fun i : ℕ => z^(2^i)) orbit
  have hnorm := congrArg norm he
  simp only [norm_pow] at hnorm
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  right
  have hpz := norm_pos_iff.mpr hz0
  have hlt : (2:ℕ)^i < 2^j := Nat.pow_lt_pow_right (by decide) hij
  rcases lt_trichotomy ‖z‖ 1 with hl | h1 | hg
  · exact False.elim ((pow_lt_pow_right_of_lt_one₀ hpz hl hlt).ne hnorm.symm)
  · exact h1
  · exact False.elim ((pow_lt_pow_right₀ hg hlt).ne hnorm)

/-- Evaluational reciprocity, up to a scalar and a monomial. -/
private def Reciprocal (p : ℂ[X]) : Prop :=
  ∃ n : ℕ, ∃ u : ℂ, ∀ x : ℝ, x ≠ 0 →
    p.eval (x : ℂ) = u*(x : ℂ)^n * conj (p.eval ((x : ℂ)⁻¹))

private theorem recip_mul {p q : ℂ[X]} (hp : Reciprocal p) (hq : Reciprocal q) :
    Reciprocal (p*q) := by
  obtain ⟨n,u,hu⟩ := hp
  obtain ⟨m,v,hv⟩ := hq
  refine ⟨n+m,u*v,fun x hx => ?_⟩
  simp only [eval_mul,map_mul,pow_add]
  rw [hu x hx, hv x hx]
  ring

private theorem recip_linear {z : ℂ} (hz : z = 0 ∨ ‖z‖ = 1) : Reciprocal (X-C z) := by
  rcases hz with rfl | h
  · refine ⟨2,1,fun x hx => ?_⟩
    simp
    field_simp
  · refine ⟨1,-z,fun x hx => ?_⟩
    have hn : z * conj z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
      norm_num
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx
    simp only [eval_sub,eval_C,eval_X,map_sub,map_inv₀,Complex.conj_ofReal,pow_one]
    field_simp
    linear_combination -(x:ℂ) * hn

private theorem recip_of_roots (p : ℂ[X]) (hp : p ≠ 0)
    (hr : ∀ z ∈ p.roots, z = 0 ∨ ‖z‖ = 1) : Reciprocal p := by
  classical
  have prod (l : Multiset ℂ) (hl : ∀ z ∈ l, z = 0 ∨ ‖z‖ = 1) :
      Reciprocal ((l.map fun z => (X-C z : ℂ[X])).prod) := by
    induction l using Multiset.induction with
    | empty => exact ⟨0,1,by simp⟩
    | cons z l ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact recip_mul (recip_linear (hl _ (by simp))) (ih (fun w hw => hl w (by simp [hw])))
  have hc : Reciprocal (C p.leadingCoeff) := by
    refine ⟨0,p.leadingCoeff / conj p.leadingCoeff,fun x hx => ?_⟩
    simp [leadingCoeff_ne_zero.mpr hp]
  exact (IsAlgClosed.splits p).eq_prod_roots ▸ recip_mul hc (prod _ hr)

private abbrev liftP (p : ℝ[X]) := p.map Complex.ofRealHom

private theorem eval_lift (p : ℝ[X]) (x : ℝ) :
    (liftP p).eval (x:ℂ) = ((p.eval x : ℝ):ℂ) := p.eval_map_apply Complex.ofRealHom x

/-- Every distinct polynomial partner has reciprocal values with a single integral shift. -/
private theorem reflection_parameter {a b : ℝ[X]} (ha : a.eval 1 = 16)
    (hb : b.eval 1 = 16) (hab : a ≠ b) (he : data a = data b) :
    ∃ m : ℕ, ∀ x : ℝ, 1 < x → b.eval x = x^m * a.eval x⁻¹ := by
  let d := a-b
  let s := a+b
  have hd : d ≠ 0 := sub_ne_zero.mpr hab
  have hid : d.comp (X^2) = d*s := diff_identity he
  have hs : s.eval 1 = 32 := by simp [s,ha,hb]; norm_num
  obtain ⟨q,hq,hq1⟩ := factor_five hd hid hs
  have hd' : liftP d ≠ 0 := by simpa [liftP] using hd
  have hid' : (liftP d).comp (X^2) = liftP d * liftP s := by
    simpa [liftP,Polynomial.map_comp] using congrArg liftP hid
  have hcircle := fun {z : ℂ} (hz : (liftP d).eval z = 0) => root_circle hd' hid' hz
  have hq' : liftP d = (X-1)^5*liftP q := by simp [hq,liftP]
  have qne : liftP q ≠ 0 := by
    intro h
    exact hq1 (by simpa [liftP] using congrArg (fun t : ℂ[X] => t.eval (Complex.ofRealHom 1)) h)
  obtain ⟨n,u,hu⟩ := recip_of_roots (liftP q) qne (by
    intro z hz
    apply hcircle
    rw [hq',eval_mul, (mem_roots qne).mp hz,mul_zero])
  have hreal (x : ℝ) (hx : x ≠ 0) :
      ((q.eval x : ℝ):ℂ) = u*(x:ℂ)^n*(q.eval x⁻¹ : ℝ) := by
    simpa only [← Complex.ofReal_inv, eval_lift,Complex.conj_ofReal] using hu x hx
  have hu1 := hreal 1 one_ne_zero
  simp only [Complex.ofReal_one,one_pow,mul_one,inv_one] at hu1
  have hu' : u = 1 := (mul_right_cancel₀ (by exact_mod_cast hq1 : ((q.eval 1 : ℝ):ℂ) ≠ 0))
    (by simpa using hu1.symm)
  have hqr (x : ℝ) (hx : x ≠ 0) : q.eval x = x^n * q.eval x⁻¹ := by
    have h := hreal x hx
    rw [hu',one_mul] at h
    exact_mod_cast h
  let m := n+5
  have hdiff (x : ℝ) (hx : x ≠ 0) : d.eval x = -(x^m) * d.eval x⁻¹ := by
    simp only [hq, eval_mul,eval_pow,eval_sub,eval_X,eval_one]
    rw [hqr x hx]
    dsimp [m]
    rw [pow_add]
    field_simp
    ring
  refine ⟨m,fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by linarith
  have hdx : d.eval x ≠ 0 := by
    intro he0
    have hr := hcircle (z := (x:ℂ)) (by rw [eval_lift,he0]; simp)
    rcases hr with h | h
    · exact hx0 (by exact_mod_cast h)
    · simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < x)] at h
      linarith
  have hds (t : ℝ) : d.eval (t^2) = d.eval t * s.eval t := by
    simpa [eval_comp] using congrArg (eval t) hid
  have h0 := hdiff x hx0
  have h2 := hdiff (x^2) (pow_ne_zero _ hx0)
  rw [← inv_pow, hds, hds, ← pow_mul, Nat.mul_comm, pow_mul] at h2
  have hsum : s.eval x = x^m * s.eval x⁻¹ := by
    apply mul_left_cancel₀ hdx
    linear_combination h2 - x^m * s.eval x⁻¹ * h0
  simp only [d,s,eval_add,eval_sub] at hsum h0
  linarith only [hsum,h0]

set_option maxHeartbeats 800000 in
theorem no_third_polynomial {a b c : ℝ[X]}
    (ha : a.eval 1 = 16) (hb : b.eval 1 = 16) (hc : c.eval 1 = 16)
    (he : data a = data b) (hf : data a = data c) :
    a = b ∨ a = c ∨ b = c := by
  by_cases hab : a = b
  · exact Or.inl hab
  by_cases hac : a = c
  · exact Or.inr (Or.inl hac)
  obtain ⟨m,hm⟩ := reflection_parameter ha hb hab he
  obtain ⟨n,hn⟩ := reflection_parameter ha hc hac hf
  have scale (p : ℝ[X]) (k : ℕ) (hk : ∀ x : ℝ, 1 < x → p.eval x = x^k*a.eval x⁻¹)
      (x : ℝ) (hx : 1 < x) : (data p).eval x = (x^k)^2 * (data a).eval x⁻¹ := by
    simp only [data,eval_sub,eval_pow,eval_comp,eval_X]
    rw [hk x hx, hk (x^2) (by nlinarith), ← inv_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    ring
  have hb0 : data b ≠ 0 := by
    intro h
    have := congrArg (eval (1:ℝ)) h
    norm_num [data,eval_comp,hb] at this
  obtain ⟨bound,hbound⟩ := (data b).exists_max_root hb0
  let x := max bound 1 + 1
  have hx : 1 < x := by dsimp [x]; linarith [le_max_right bound 1]
  have hbx : (data b).eval x ≠ 0 := by
    intro hz
    have := hbound x hz
    dsimp [x] at this
    linarith [le_max_left bound 1]
  have hmx := scale b m hm x hx
  have hnx := scale c n hn x hx
  have hax : (data a).eval x⁻¹ ≠ 0 := by intro h; simp [h,hbx] at hmx
  have hbc := congrArg (eval x) (he.symm.trans hf)
  have hmn := mul_right_cancel₀ hax (hmx.symm.trans (hbc.trans hnx))
  have hk : m = n := (pow_right_strictMono₀ hx).injective
    ((sq_eq_sq₀ (by positivity) (by positivity)).mp hmn)
  exact Or.inr (Or.inr (b.eq_of_infinite_eval_eq c ((Set.Ioi_infinite (1:ℝ)).mono
    (fun y hy => by change b.eval y = c.eval y; rw [hm y hy,hn y hy,hk]))))

def pairSums {R : Type*} [AddCommMonoid R] (a : Multiset R) : Multiset R :=
  (a.powersetCard 2).map Multiset.sum

private theorem pairSums_cons {R : Type*} [AddCommMonoid R] (r : R) (a : Multiset R) :
    pairSums (r ::ₘ a) = pairSums a + a.map (r+·) := by
  simp [pairSums,Multiset.powersetCard_cons,Multiset.powersetCard_one]

private def gen (a : Multiset ℕ) : ℝ[X] := (a.map fun r => (X:ℝ[X])^r).sum

private theorem gen_cons (r : ℕ) (a : Multiset ℕ) :
    gen (r ::ₘ a) = X^r + gen a := by simp [gen]

private theorem gen_mass (a : Multiset ℕ) : (gen a).eval 1 = a.card := by
  induction a using Multiset.induction with
  | empty => simp [gen]
  | cons r a ih => simp [gen_cons, ih, add_comm]

private theorem gen_coeff (a : Multiset ℕ) (i : ℕ) : (gen a).coeff i = a.count i := by
  induction a using Multiset.induction with
  | empty => simp [gen]
  | cons r a ih =>
    by_cases h : r = i <;> simp [gen_cons,ih, coeff_X_pow, Multiset.count_cons,h,add_comm]

private theorem gen_inj {a b : Multiset ℕ} (h : gen a = gen b) : a = b := by
  ext i
  exact_mod_cast (gen_coeff a i).symm.trans ((congrArg (fun p : ℝ[X] => p.coeff i) h).trans
    (gen_coeff b i))

private theorem gen_shift (a : Multiset ℕ) (r : ℕ) : gen (a.map (r+·)) = X^r*gen a := by
  induction a using Multiset.induction with
  | empty => simp [gen]
  | cons t a ih => simp [gen_cons,ih,pow_add,mul_add]

private theorem gen_data (a : Multiset ℕ) : data (gen a) = 2*gen (pairSums a) := by
  induction a using Multiset.induction with
  | empty => simp [gen,data,pairSums,Multiset.powersetCard_zero_right]
  | cons r a ih =>
    have hadd (b c : Multiset ℕ) : gen (b+c) = gen b + gen c := by simp [gen]
    rw [pairSums_cons,hadd,gen_shift,gen_cons]
    unfold data at *
    rw [add_comp,pow_comp,X_comp, ← pow_mul, Nat.mul_comm, pow_mul]
    linear_combination ih

theorem no_third_nat {a b c : Multiset ℕ}
    (ha : a.card = 16) (hb : b.card = 16) (hc : c.card = 16)
    (he : pairSums a = pairSums b) (hf : pairSums a = pairSums c) :
    a = b ∨ a = c ∨ b = c := by
  rcases no_third_polynomial (by simp [gen_mass,ha] : (gen a).eval 1 = 16)
      (by simp [gen_mass,hb] : (gen b).eval 1 = 16)
      (by simp [gen_mass,hc] : (gen c).eval 1 = 16)
      (by rw [gen_data,gen_data,he]) (by rw [gen_data,gen_data,hf]) with h | h | h
  · exact Or.inl (gen_inj h)
  · exact Or.inr (Or.inl (gen_inj h))
  · exact Or.inr (Or.inr (gen_inj h))

private theorem map_pairSums {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (a : Multiset R) (f g : R → S)
    (h : ∀ x ∈ a, ∀ y ∈ a, f x + f y = g (x+y)) :
    pairSums (a.map f) = (pairSums a).map g := by
  induction a using Multiset.induction with
  | empty => simp [pairSums,Multiset.powersetCard_zero_right]
  | cons r a ih =>
    simp only [Multiset.map_cons,pairSums_cons,Multiset.map_add,Multiset.map_map]
    rw [ih (by intro x hx y hy; exact h x (by simp [hx]) y (by simp [hy]))]
    exact congrArg (_ + ·) (Multiset.map_congr rfl (fun y hy => h r (by simp) y (by simp [hy])))

open Filter in
/-- Project the integral span of the joint support to integers, separating its entries,
then apply one translation for entries and twice that translation for their sums. -/
private theorem finite_encoding (T : Finset ℝ) :
    ∃ f g : ℝ → ℕ, Set.InjOn f T ∧ ∀ x ∈ T, ∀ y ∈ T, f x + f y = g (x+y) := by
  classical
  let V := Submodule.span ℤ (T : Set ℝ)
  let B := Module.finBasis ℤ V
  let P (v : V) : ℤ[X] := ∑ i, monomial i.val (B.repr v i)
  have hcoeff (v : V) (i : Fin (Module.finrank ℤ V)) :
      (P v).coeff i.val = B.repr v i := by
    simp [P,coeff_monomial,Finsupp.single_apply, ← Fin.ext_iff]
  have pi : Function.Injective P := by
    intro v w h
    apply B.repr.injective
    ext i
    rw [← hcoeff, ← hcoeff,h]
  let v (r : ℝ) : V := if h : r ∈ V then ⟨r,h⟩ else 0
  have vin (r : ℝ) (h : r ∈ V) : (v r : ℝ) = r := by simp [v,h]
  have memV {r : ℝ} (h : r ∈ T) : r ∈ V := Submodule.subset_span h
  have good : ∀ᶠ z : ℤ in atTop, ∀ x ∈ T, ∀ y ∈ T,
      (P (v x)).eval z = (P (v y)).eval z → x = y := by
    refine (eventually_all_finset T).2 (fun x hx => (eventually_all_finset T).2 (fun y hy => ?_))
    by_cases h : x = y
    · exact Eventually.of_forall (fun _ _ => h)
    have hp : P (v x) - P (v y) ≠ 0 := by
      intro he
      have hv := congrArg Subtype.val (pi (sub_eq_zero.mp he))
      exact h (by simpa only [vin _ (memV hx),vin _ (memV hy)] using hv)
    filter_upwards [eventually_atTop_not_isRoot hp] with z hz
    exact fun he => False.elim (hz (by simp [IsRoot,he]))
  obtain ⟨z,hz⟩ := good.exists
  let L (x : ℝ) := (P (v x)).eval z
  have pos : ∀ᶠ k : ℤ in atTop, ∀ x ∈ T, 0 ≤ L x + k := by
    refine (eventually_all_finset T).2 fun x _ => ?_
    filter_upwards [eventually_ge_atTop (-L x)] with k hk
    omega
  obtain ⟨k,hk⟩ := pos.exists
  refine ⟨fun x => (L x+k).toNat,fun x => (L x+2*k).toNat,?_,?_⟩
  · intro x hx y hy he
    exact hz x hx y hy (by have := hk x hx; have := hk y hy; dsimp at he; change L x = L y; omega)
  · intro x hx y hy
    have vx := memV hx
    have vy := memV hy
    have he : v (x+y) = v x + v y := Subtype.ext (by
      change (↑(v (x+y)) : ℝ) = ↑(v x) + ↑(v y)
      rw [vin _ (V.add_mem vx vy),vin _ vx,vin _ vy])
    have add : L (x+y) = L x + L y := by
      simp [L,P,he,Finset.sum_add_distrib]
    have := hk x hx
    have := hk y hy
    dsimp only
    omega

theorem no_third_real {a b c : Multiset ℝ}
    (ha : a.card = 16) (hb : b.card = 16) (hc : c.card = 16)
    (he : pairSums a = pairSums b) (hf : pairSums a = pairSums c) :
    a = b ∨ a = c ∨ b = c := by
  classical
  let T := a.toFinset ∪ b.toFinset ∪ c.toFinset
  have ma : ∀ x ∈ a, x ∈ T := fun x h => by simp [T,h]
  have mb : ∀ x ∈ b, x ∈ T := fun x h => by simp [T,h]
  have mc : ∀ x ∈ c, x ∈ T := fun x h => by simp [T,h]
  obtain ⟨f,g,hi,hadd⟩ := finite_encoding T
  have deck (s : Multiset ℝ) (hs : ∀ x ∈ s, x ∈ T) :
      pairSums (s.map f) = (pairSums s).map g :=
    map_pairSums s f g (fun x hx y hy => hadd x (hs x hx) y (hs y hy))
  have inv (s : Multiset ℝ) (hs : ∀ x ∈ s, x ∈ T) :
      (s.map f).map (Function.invFunOn f T) = s := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr (g := id) rfl (fun x hx => hi.leftInvOn_invFunOn (hs x hx))).trans s.map_id
  rcases no_third_nat (by simpa using ha : (a.map f).card = 16)
    (by simpa using hb : (b.map f).card = 16) (by simpa using hc : (c.map f).card = 16)
    (by rw [deck a ma, deck b mb,he]) (by rw [deck a ma,deck c mc,hf]) with h | h | h
  · exact Or.inl ((inv a ma).symm.trans (h ▸ inv b mb))
  · exact Or.inr (Or.inl ((inv a ma).symm.trans (h ▸ inv c mc)))
  · exact Or.inr (Or.inr ((inv b mb).symm.trans (h ▸ inv c mc)))

private def evenBag : Multiset ℕ :=
  {0} + Multiset.replicate 10 2 + Multiset.replicate 5 4
private def oddBag : Multiset ℕ :=
  Multiset.replicate 5 1 + Multiset.replicate 10 3 + {5}

private theorem sharp_pair : evenBag.card = 16 ∧ oddBag.card = 16 ∧
    evenBag ≠ oddBag ∧ pairSums evenBag = pairSums oddBag := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro h
    have : 0 ∈ oddBag := h ▸ (by simp [evenBag] : 0 ∈ evenBag)
    simp [oddBag] at this
  · apply gen_inj
    suffices h : data (gen evenBag) = data (gen oddBag) by
      rw [gen_data,gen_data] at h
      exact mul_left_cancel₀ (by norm_num : (2:ℝ[X]) ≠ 0) h
    simp [gen,data,evenBag,oddBag,add_comp,pow_comp,X_comp]
    ring

theorem two_real :
    ∃ a b : Multiset ℝ, a.card = 16 ∧ b.card = 16 ∧ a ≠ b ∧ pairSums a = pairSums b := by
  obtain ⟨ha,hb,hab,he⟩ := sharp_pair
  let f (i : ℕ) : ℝ := i
  have hh (s : Multiset ℕ) : pairSums (s.map f) = (pairSums s).map f :=
    map_pairSums s f f (fun _ _ _ _ => (Nat.cast_add _ _).symm)
  exact ⟨evenBag.map f,oddBag.map f,by simpa using ha,by simpa using hb,
    fun h => hab (Multiset.map_injective (Nat.cast_injective (R := ℝ)) h),
    (hh _).trans ((congrArg (Multiset.map f) he).trans (hh _).symm)⟩

#print axioms no_third_polynomial
#print axioms no_third_nat
#print axioms no_third_real
#print axioms two_real
end
end PairSumsSixteen
