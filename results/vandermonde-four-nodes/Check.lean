import Mathlib

namespace FourNodes
noncomputable section

abbrev M := Matrix (Fin 4) (Fin 4) ℝ

def V (x : Fin 4 → ℝ) : M := (Matrix.vandermonde x).transpose

def rowSum (A : M) (i : Fin 4) := ∑ j, |A i j|

def normInf (A : M) := max (max (rowSum A 0) (rowSum A 1)) (max (rowSum A 2) (rowSum A 3))

def coeff (u v w : ℝ) : Fin 4 → ℝ := ![-u*v*w, u*v+u*w+v*w, -(u+v+w), 1]

def lag (t u v w : ℝ) (j : Fin 4) := coeff u v w j / ((t-u)*(t-v)*(t-w))

def L (p q r s : ℝ) : M :=
  Matrix.of ![lag p q r s, lag q p r s, lag r p q s, lag s p q r]

private theorem evalLag (t u v w x : ℝ) :
    (∑ j : Fin 4, lag t u v w j * x^j.val) =
      (x-u)*(x-v)*(x-w) / ((t-u)*(t-v)*(t-w)) := by
  simp [lag, coeff, Fin.sum_univ_succ, div_eq_mul_inv, mul_inv_rev]
  ring

theorem inverse_formula {p q r s : ℝ} (h₁ : p < q) (h₂ : q < r) (h₃ : r < s) :
    (V ![p,q,r,s])⁻¹ = L p q r s := by
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [L, V, evalLag, sub_ne_zero.mpr, ne_of_lt, ne_of_gt, *] <;>
    grind

def quotient (t u v w : ℝ) :=
  (|u*v*w| + |u*v+u*w+v*w| + |u+v+w| + 1) / |(t-u)*(t-v)*(t-w)|

private theorem sumLag (t u v w : ℝ) :
    (∑ j : Fin 4, |lag t u v w j|) = quotient t u v w := by
  simp [lag, coeff, quotient, Fin.sum_univ_succ, abs_div, -neg_add_rev, abs_neg]
  ring

theorem inverse_norm {p q r s : ℝ} (h₁ : p < q) (h₂ : q < r) (h₃ : r < s) :
    normInf (V ![p,q,r,s])⁻¹ =
      max (max (quotient p q r s) (quotient q p r s))
          (max (quotient r p q s) (quotient s p q r)) := by
  rw [inverse_formula h₁ h₂ h₃]
  simp [normInf,rowSum,L,sumLag]

def inner (a b : ℝ) := (1+a)*(1+b^2)/(2*a*(b^2-a^2))

private theorem symRows {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    quotient (-b) (-a) a b = inner b a * (-1) ∧
    quotient (-a) (-b) a b = inner a b ∧
    quotient a (-b) (-a) b = inner a b ∧
    quotient b (-b) (-a) a = inner b a * (-1) := by
  have hb : 0 < b := by linarith
  have h : 0 < b^2-a^2 := by nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b+a by linarith)]
  have h1 := mul_pos ha h
  have h2 := mul_pos hb h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold quotient inner <;> ring_nf <;>
    simp only [abs_mul, abs_neg, abs_pow, abs_of_pos ha, abs_of_pos hb] <;>
    first | rw [abs_of_nonneg (by nlinarith)] | rw [abs_of_nonpos (by nlinarith)]
  all_goals field_simp (disch := first | positivity | nlinarith only [h,h1,h2]); ring

theorem symmetric_inverse_norm {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    normInf (V ![-b,-a,a,b])⁻¹ = inner a b := by
  rw [inverse_norm (by linarith) (by linarith) hab]
  obtain ⟨h1,h2,h3,h4⟩ := symRows ha hab
  rw [h1,h2,h3,h4]
  have hb : 0 < b := by linarith
  have hd : 0 < b^2-a^2 := by nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b+a by linarith)]
  have h : inner b a * (-1) ≤ inner a b := by
    unfold inner
    rw [show a^2-b^2 = -(b^2-a^2) by ring]
    field_simp
    nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < 1 + a^2+a*b+b^2+a*b*(a+b) by positivity)]
  rw [max_eq_right h, max_eq_left h, max_self]

/-- Reduced numerator of the differentiated symmetric objective on a³+b³=2. -/
def H (a b : ℝ) :=
  (2*a^3+3*a^2)*b^2 + (-a^5+2*a^4+7*a^3+6*a^2-2)*b - (2-a^3)^2

def radius (a : ℝ) := (2-a^3)^((3:ℝ)⁻¹)

private theorem radius_bounds {a : ℝ} (h : a ∈ Set.Icc (1/2 : ℝ) (3/5)) :
    (radius a)^3 = 2-a^3 ∧ 6/5 < radius a ∧ radius a < 5/4 := by
  obtain ⟨hl,hu⟩ := h
  have l : (1/2:ℝ)^3 ≤ a^3 := by gcongr
  have u : a^3 ≤ (3/5:ℝ)^3 := by gcongr
  have e : (radius a)^3 = 2-a^3 :=
    Real.rpow_inv_natCast_pow (by norm_num at u ⊢; linarith) (by decide)
  have pos : 0 ≤ radius a := Real.rpow_nonneg (by norm_num at u ⊢; linarith) _
  refine ⟨e, ?_, ?_⟩
  · by_contra! hh
    have : (radius a)^3 ≤ (6/5:ℝ)^3 := by gcongr
    norm_num at *; linarith
  · by_contra! hh
    have : (5/4:ℝ)^3 ≤ (radius a)^3 := by gcongr
    norm_num at *; linarith

private theorem stationary_exists :
    ∃ a ∈ Set.Icc (1/2:ℝ) (3/5), H a (radius a) = 0 := by
  let f := fun a : ℝ => H a (radius a)
  have cont : Continuous f := by
    dsimp [f,H,radius]
    fun_prop (disch := norm_num)
  apply intermediate_value_Icc (by norm_num : (1/2:ℝ) ≤ 3/5) cont.continuousOn
  obtain ⟨_,hl,hu⟩ := radius_bounds (a := (1/2:ℝ)) (by constructor <;> norm_num)
  obtain ⟨_,hl',hu'⟩ := radius_bounds (a := (3/5:ℝ)) (by constructor <;> norm_num)
  constructor <;> dsimp [f,H] <;> norm_num <;>
    nlinarith [sq_nonneg (radius (3/5) - 6/5), mul_nonneg (sub_nonneg.mpr hu.le)
      (show 0 ≤ 5/4 + radius (1/2) by linarith)]

def aStar : ℝ := Classical.choose stationary_exists
def bStar : ℝ := radius aStar

theorem candidate_equations :
    aStar ∈ Set.Icc (1/2:ℝ) (3/5) ∧ bStar ∈ Set.Ioo (6/5:ℝ) (5/4) ∧
    aStar^3+bStar^3 = 2 ∧ H aStar bStar = 0 := by
  obtain ⟨ha,hs⟩ := Classical.choose_spec stationary_exists
  change aStar ∈ _ at ha
  obtain ⟨he,hl,hu⟩ := radius_bounds ha
  exact ⟨ha, ⟨hl,hu⟩, by change aStar^3 + (radius aStar)^3 = 2; linarith, hs⟩

theorem candidate_condition :
    let x : Fin 4 → ℝ := ![-bStar,-aStar,aStar,bStar]
    normInf (V x) * normInf (V x)⁻¹ =
      2*(1+aStar)*(1+bStar^2)/(aStar*(bStar^2-aStar^2)) := by
  dsimp only
  obtain ⟨⟨hal,hau⟩,⟨hbl,hbu⟩,hc,_⟩ := candidate_equations
  have ha : 0 < aStar := by linarith
  have hb : 0 < bStar := by linarith
  rw [symmetric_inverse_norm ha (by linarith)]
  have hlin (t : ℝ) (ht : 0 ≤ t) : 3*t ≤ 2+t^3 ∧ 3*t^2 ≤ 1+2*t^3 := by
    constructor <;> nlinarith [mul_nonneg (sq_nonneg (t-1)) (show 0 ≤ t+2 by linarith),
      mul_nonneg (sq_nonneg (t-1)) (show 0 ≤ 2*t+1 by linarith)]
  obtain ⟨la,qa⟩ := hlin _ ha.le
  obtain ⟨lb,qb⟩ := hlin _ hb.le
  have hn : normInf (V ![-bStar,-aStar,aStar,bStar]) = 4 := by
    simp [normInf,rowSum,V,Fin.sum_univ_succ,abs_pow,abs_of_pos ha,abs_of_pos hb]
    repeat' rw [max_def]
    split_ifs <;> linarith
  rw [hn]
  unfold inner
  field_simp; ring

/-- The tangent vector (b²,-a²) annihilates the quotient-rule numerator. -/
theorem tangent_stationarity :
    let a := aStar
    let b := bStar
    let N := 2*(1+a)*(1+b^2)
    let D := a*(b^2-a^2)
    b^2*(2*(1+b^2)*D - N*(b^2-3*a^2)) -
      a^2*(4*(1+a)*b*D - N*(2*a*b)) = 0 := by
  dsimp only
  obtain ⟨_,_,hc,hs⟩ := candidate_equations
  unfold H at hs
  linear_combination 2*hs + (2*(2*aStar^3*bStar + 3*aStar^2*bStar - bStar -
      bStar^3 + aStar^3 - 2)) * hc

def polyA (x : ℝ) := 3*x^13-4*x^12-12*x^11+24*x^10+135*x^9+198*x^8+
  141*x^7+10*x^6-12*x^5+6*x^4+29*x^3-10

def polyB (x : ℝ) := 3*x^13+4*x^12+39*x^11+18*x^10+40*x^9-174*x^8-
  144*x^7-238*x^6+285*x^5+330*x^4+409*x^3-180*x^2-264*x-240

private theorem cubic_elim (x t u v w : ℝ) (hc : x^3 = t) (he : u+v*x+w*x^2=0) :
    u^3+t*v^3+t^2*w^3-3*t*u*v*w=0 := by
  rw [← hc, show u = -v*x-w*x^2 by linarith]
  ring

theorem stationary_polynomials {a b : ℝ} (hb : 0 < b) (hc : a^3+b^3=2)
    (hs : H a b = 0) : polyA a = 0 ∧ polyB b = 0 := by
  unfold H at hs
  have e := cubic_elim b (2-a^3) (-(2-a^3)^2) (-a^5+2*a^4+7*a^3+6*a^2-2)
    (2*a^3+3*a^2) (by linarith) (by linear_combination hs)
  have h : (-4*(a^3-2))*polyA a = 0 := by unfold polyA; linear_combination e
  have f := cubic_elim a (2-b^3) (-b^6-2*b^5-7*b^4+4*b^2+12*b)
    (-2*b^4+4*b) (b^4+3*b^2+4*b) (by linarith)
    (by linear_combination hs - (-a^3-a^2*b+2*a*b+b^3+2*b^2+7*b+2)*hc)
  have j : (-4*b^3)*polyB b=0 := by unfold polyB; linear_combination f
  have hb3 : 0 < b^3 := by positivity
  exact ⟨(mul_eq_zero.mp h).resolve_left (by nlinarith),
    (mul_eq_zero.mp j).resolve_left (by nlinarith)⟩

theorem candidate_polynomials : polyA aStar = 0 ∧ polyB bStar = 0 := by
  obtain ⟨_,⟨h,_⟩,hc,hs⟩ := candidate_equations
  exact stationary_polynomials (by linarith) hc hs

/-- Completing the square in the two midpoint offsets in the box comparison. -/
theorem midpoint_strict {A E r m k : ℝ} (hA : 0 < A)
    (hd : (1+r)^2 < A*E) (hne : m ≠ 0 ∨ k ≠ 0) :
    0 < A*m^2-2*(1+r)*m*k+E*k^2 := by
  by_cases hk : k = 0
  · subst k
    simp only [ne_eq, not_true_eq_false, or_false] at hne
    simpa using mul_pos hA (sq_pos_of_ne_zero hne)
  · have h := mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero hk)
    have hpos : 0 < A*(A*m^2-2*(1+r)*m*k+E*k^2) := by
      nlinarith only [sq_nonneg (A*m-(1+r)*k), h]
    exact pos_of_mul_pos_right hpos hA.le

private theorem polyA_mono : StrictMonoOn polyA (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by unfold polyA; fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨hl,hu⟩ := hx
  have p (i j : ℕ) (h : i ≤ j) : x^j ≤ x^i := pow_le_pow_of_le_one hl.le hu.le h
  unfold polyA
  simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add]
  nlinarith only [p 9 10 (by decide), p 9 11 (by decide), p 2 4 (by decide),
    pow_pos hl 2, pow_pos hl 3, pow_pos hl 5, pow_pos hl 6, pow_pos hl 7,
    pow_pos hl 8, pow_pos hl 9, pow_pos hl 12]

theorem stationary_unique {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : a^3+b^3=2) (hs : H a b=0) : a = aStar ∧ b = bStar := by
  obtain ⟨⟨hl,hu⟩,_,he,_⟩ := candidate_equations
  have hb : 0 < b := by linarith
  have ha1 : a ≤ 1 := by
    by_contra! h
    have h1 : (1:ℝ)^3 < a^3 := by gcongr
    have h2 : a^3 < b^3 := by gcongr
    nlinarith
  have h := (stationary_polynomials hb hc hs).1
  have heq := polyA_mono.injOn (show a ∈ Set.Icc 0 1 from ⟨ha.le,ha1⟩)
    (show aStar ∈ Set.Icc 0 1 from ⟨by linarith,by linarith⟩)
    (h.trans candidate_polynomials.1.symm)
  refine ⟨heq, ?_⟩
  rw [heq] at hc
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective (by linarith : b^3 = bStar^3)


/-- Reciprocal of the symmetric condition number on the open normalized family.
Its continuous extension vanishes at the endpoints. -/
def G (a : ℝ) := a*(radius a^2-a^2)/(2*(1+a)*(1+radius a^2))

private theorem cube_radius {a : ℝ} (h : 0 < 2-a^3) : radius a ^ 3 = 2-a^3 :=
  Real.rpow_inv_natCast_pow h.le (by decide)

private theorem symMax_unique {a : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hmax : IsMaxOn G (Set.Icc 0 1) a) : a = aStar := by
  have gp : 0 < G aStar := by
    obtain ⟨⟨hl,hu⟩,⟨bl,bu⟩,_,_⟩ := candidate_equations
    have hd : 0 < bStar^2-aStar^2 := by
      nlinarith [mul_pos (show 0 < bStar-aStar by linarith) (show 0 < bStar+aStar by linarith)]
    change 0 < aStar*(bStar^2-aStar^2)/(2*(1+aStar)*(1+bStar^2))
    have : 0 < aStar := by linarith
    positivity
  have gpos : 0 < G a := by
    obtain ⟨⟨hl,hu⟩,_,_,_⟩ := candidate_equations
    exact gp.trans_le (isMaxOn_iff.mp hmax _ ⟨by linarith, by linarith⟩)
  obtain ⟨hal,hau⟩ := ha
  have h0 : 0 < a := lt_of_le_of_ne hal (by rintro rfl; simp [G] at gpos)
  have h1 : a < 1 := lt_of_le_of_ne hau (by rintro rfl; norm_num [G,radius] at gpos)
  have hcube : a^3 < (1:ℝ)^3 := by gcongr
  have base : 0 < 2-a^3 := by norm_num at hcube; linarith
  have hc := cube_radius base
  let b := radius a
  have hb : 0 < b := Real.rpow_pos_of_pos base _
  have hab : a < b := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp
    change a^3 < (radius a)^3
    nlinarith
  have dx := hasDerivAt_id a
  have db : HasDerivAt radius (-(a^2)/b^2) a := by
    have dp := ((dx.pow 3).const_sub 2).rpow_const (p := (3:ℝ)⁻¹) (Or.inl base.ne')
    apply dp.congr_deriv
    simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, Real.rpow_sub_one base.ne']
    change -(3*a^2*1)*3⁻¹*(b/(2-a^3)) = -(a^2)/b^2
    rw [← hc]
    change -(3*a^2*1)*3⁻¹*(b/b^3) = -(a^2)/b^2
    field_simp
  have hn : 2*(1+a)*(1+b^2) ≠ 0 := by positivity
  have dg := (dx.mul ((db.pow 2).sub (dx.pow 2))).div
    (((dx.const_add 1).const_mul 2).mul ((db.pow 2).const_add 1)) hn
  have localMax := hmax.isLocalMax (Icc_mem_nhds h0 h1)
  have e := localMax.hasDerivAt_eq_zero dg
  change (_ / (2*(1+a)*(1+b^2))^2) = 0 at e
  rw [div_eq_zero_iff] at e
  have ee := e.resolve_right (pow_ne_zero _ hn)
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul] at ee
  change b^3 = 2-a^3 at hc
  change ((b^2-a^2)+a*(2*b*(-a^2/b^2)-2*a))*(2*(1+a)*(1+b^2))-a*(b^2-a^2)*(2*(1+b^2)+2*(1+a)*(2*b*(-a^2/b^2)))=0 at ee
  field_simp [hb.ne'] at ee
  suffices hh : H a b = 0 from (stationary_unique h0 hab (by linarith) hh).1
  unfold H
  linear_combination -b*ee/2 - (2*a^3*b + 3*a^2*b - b -
      b^3 + a^3 - 2)*(hc)

theorem symmetric_max_iff {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    IsMaxOn G (Set.Icc 0 1) a ↔ a = aStar := by
  refine ⟨symMax_unique ha, ?_⟩
  rintro rfl
  have con : ContinuousOn G (Set.Icc 0 1) := by
    have hr : Continuous radius := by unfold radius; fun_prop (disch := norm_num)
    apply ((continuous_id.mul ((hr.pow 2).sub (continuous_id.pow 2))).continuousOn).div
      (((continuous_const.mul (continuous_const.add continuous_id)).mul
        (continuous_const.add (hr.pow 2))).continuousOn)
    intro t ht
    change 2*(1+t)*(1+radius t^2) ≠ 0
    have : 0 ≤ t := ht.1
    positivity
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num)) con
  rwa [← symMax_unique hx hm]


def chart (a b m k : ℝ) : Fin 4 → ℝ := ![m-b,k-a,k+a,m+b]



private theorem middle_rows {a b m k : ℝ} (ha : 0 < a)
    (hp : m-b < k-a) (hs : k+a < m+b) :
    (1+a)*(1+b^2-m^2)-2*m*k ≤
    normInf (V (chart a b m k))⁻¹ * (2*a*(b^2-a^2-(k-m)^2)) := by
  let z := normInf (V (chart a b m k))⁻¹
  let p := m-b
  let q := k-a
  let r := k+a
  let s := m+b
  have hpq : p < q := hp
  have hqr : q < r := by dsimp [q,r]; linarith
  have hrs : r < s := hs
  have hz : z = max (max (quotient p q r s) (quotient q p r s))
      (max (quotient r p q s) (quotient s p q r)) := inverse_norm hpq hqr hrs
  have hq : quotient q p r s ≤ z := by rw [hz]; exact (le_max_right ..).trans (le_max_left ..)
  have hr : quotient r p q s ≤ z := by rw [hz]; exact (le_max_left ..).trans (le_max_right ..)
  unfold quotient at hq hr
  rw [abs_mul ((q-p)*(q-r)) (q-s),abs_mul (q-p) (q-r),abs_of_pos (sub_pos.mpr hpq),abs_of_neg (sub_neg.mpr hqr),
    abs_of_neg (sub_neg.mpr (hqr.trans hrs))] at hq
  rw [abs_mul ((r-p)*(r-q)) (r-s),abs_mul (r-p) (r-q),abs_of_pos (sub_pos.mpr (hpq.trans hqr)),abs_of_pos (sub_pos.mpr hqr),
    abs_of_neg (sub_neg.mpr hrs)] at hr
  have qbound := (div_le_iff₀ (mul_pos (mul_pos (sub_pos.mpr hpq) (neg_pos.mpr (sub_neg.mpr hqr)))
    (neg_pos.mpr (sub_neg.mpr (hqr.trans hrs))))).mp hq
  have rbound := (div_le_iff₀ (mul_pos (mul_pos (sub_pos.mpr (hpq.trans hqr)) (sub_pos.mpr hqr))
    (neg_pos.mpr (sub_neg.mpr hrs)))).mp hr
  have signedQ : 1+(p+r+s)-(p*r+p*s+r*s)-p*r*s ≤ z*((q-p)*(-(q-r))*(-(q-s))) := by
    linarith only [le_abs_self (p+r+s), neg_le_abs (p*r+p*s+r*s), neg_le_abs (p*r*s), qbound]
  have signedR : 1-(p+q+s)-(p*q+p*s+q*s)+p*q*s ≤ z*((r-p)*(r-q)*(-(r-s))) := by
    linarith only [neg_le_abs (p+q+s), neg_le_abs (p*q+p*s+q*s), le_abs_self (p*q*s), rbound]
  dsimp only [p,q,r,s] at signedQ signedR
  change _ ≤ z * _
  nlinarith only [signedQ,signedR] -- normalize products in the two polynomial inequalities

private theorem cube_pair (d t : ℝ) :
    2*d^3+6*d*t^2 ≤ |t-d|^3+|t+d|^3 := by
  have h1 := (Odd.strictMono_pow (by decide : Odd 3)).monotone (le_abs_self (t+d))
  have h2 := (Odd.strictMono_pow (by decide : Odd 3)).monotone (neg_le_abs (t-d))
  nlinarith only [h1,h2]

private theorem deficit {a b B m k : ℝ} (ha : 0 < a) (hab : a < b) (hB : 0 < B)
    (hn : |m-b|^3+|k-a|^3+|k+a|^3+|m+b|^3=4) (hc : a^3+B^3=2) :
    b ≤ B ∧ 2*(b*m^2+a*k^2)/B ≤ B^2-b^2 := by
  have hb : 0 < b := by linarith
  have h : 3*(b*m^2+a*k^2) ≤ B^3-b^3 := by
    linarith only [cube_pair a k, cube_pair b m, hn, hc]
  have hbb : b ≤ B := (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
    (by nlinarith [mul_nonneg hb.le (sq_nonneg m),mul_nonneg ha.le (sq_nonneg k)] : b^3 ≤ B^3)
  refine ⟨hbb,(div_le_iff₀ hB).mpr ?_⟩
  have hpos : 0 < B^2+B*b+b^2 := by positivity
  apply le_of_mul_le_mul_right (a := B^2+B*b+b^2) _ hpos
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ B*(B+b) by positivity),
    mul_nonneg (show 0 ≤ b*m^2+a*k^2 by positivity)
      (mul_nonneg (sub_nonneg.mpr hbb) (show 0 ≤ B+2*b by positivity))]

/-- This is the comparison-box test from verify.py. -/
def comparison (a b B : ℝ) : Prop :=
  let L := (1+a)*(1+a^2)/(B^2-a^2)
  let r := 1+a+L
  (1+r)^2 < (L*(1+2*b/B))*(r+2*a*L/B)

set_option maxHeartbeats 600000 in
theorem asymmetric_comparison {a b m k : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : m-b < k-a) (hs : k+a < m+b)
    (hn : |m-b|^3+|k-a|^3+|k+a|^3+|m+b|^3=4)
    (hdet : comparison a b (radius a)) (hne : m ≠ 0 ∨ k ≠ 0) :
    4*inner a (radius a) < 4*normInf (V (chart a b m k))⁻¹ := by
  have hb : 0 < b := by linarith
  have hsum : a^3+b^3 ≤ 2 := by
    nlinarith only [cube_pair a k,cube_pair b m,hn,mul_nonneg ha.le (sq_nonneg k),
      mul_nonneg hb.le (sq_nonneg m)]
  let B := radius a
  have hbase : 0 < 2-a^3 := by linarith [pow_pos hb 3]
  have hB : 0 < B := Real.rpow_pos_of_pos hbase _
  have hc : a^3+B^3=2 := by have hh := cube_radius hbase; dsimp [B]; linarith
  obtain ⟨hbb,hd⟩ := deficit ha hab hB hn hc
  have hab' := hab.trans_le hbb
  have gap : 0 < B^2-a^2 := by nlinarith [mul_pos (sub_pos.mpr hab') (show 0 < B+a by linarith)]
  let L := (1+a)*(1+a^2)/(B^2-a^2)
  let r := 1+a+L
  have hL : 0 < L := by dsimp [L]; positivity
  have hR : r*(B^2-a^2) = (1+a)*(1+B^2) := by dsimp [r,L]; field_simp; ring
  have q := midpoint_strict (show 0 < L*(1+2*b/B) by positivity) hdet hne
  let T := b^2-a^2-(k-m)^2
  have ht : 0 < T := by
    have hα := mul_pos (show 0 < k-a-(m-b) by linarith) (show 0 < m+b-(k-a) by linarith)
    have hβ := mul_pos (show 0 < k+a-(m-b) by linarith) (show 0 < m+b-(k+a) by linarith)
    dsimp [T]; nlinarith
  have hJ : r*T < (1+a)*(1+b^2-m^2)-2*m*k := by
    change 0 < L*(1+2*b/B)*m^2-2*(1+r)*m*k+(r+2*a*L/B)*k^2 at q
    have e : (1+a)*(1+b^2-m^2)-2*m*k-r*T =
        L*(B^2-b^2)+L*m^2-2*(1+r)*m*k+r*k^2 := by
      dsimp [T]
      have he : r-(1+a)-L=0 := by dsimp [r]; ring
      linear_combination -hR + (B^2-b^2+m^2)*he
    apply sub_pos.mp
    rw [e]
    calc
      0 < _ := q
      _ = L*(2*(b*m^2+a*k^2)/B)+L*m^2-2*(1+r)*m*k+r*k^2 := by ring
      _ ≤ _ := by gcongr
  have hm := middle_rows ha hp hs
  change _ ≤ normInf (V (chart a b m k))⁻¹ * (2*a*T) at hm
  have hr : r < normInf (V (chart a b m k))⁻¹*(2*a) :=
    lt_of_mul_lt_mul_right (by simpa only [mul_assoc] using hJ.trans_le hm) ht.le
  have hi : inner a B = r/(2*a) := by unfold inner; field_simp; nlinarith only [hR]
  change 4*inner a B < _
  rw [hi]
  gcongr
  exact (div_lt_iff₀ (by positivity)).mpr hr


private theorem star_mem : aStar ∈ Set.Icc 0 1 := by
  obtain ⟨⟨hl,hu⟩,_,_,_⟩ := candidate_equations
  exact ⟨by linarith,by linarith⟩

private theorem star_max : IsMaxOn G (Set.Icc 0 1) aStar :=
  (symmetric_max_iff star_mem).2 rfl

private theorem inner_recip (a : ℝ) : inner a (radius a) = 1/(4*G a) := by
  simp [inner,G,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem cutoff : 4*inner aStar bStar < 1472/125 := by
  let t : ℝ := 55524/100000
  have ht : t ∈ Set.Icc 0 1 := by constructor <;> norm_num [t]
  have hc := cube_radius (a := t) (by norm_num [t])
  have hl : (1222898/1000000 : ℝ) < radius t :=
    (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp (by rw [hc]; norm_num [t])
  have hu : radius t < (1222901/1000000 : ℝ) :=
    (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp (by rw [hc]; norm_num [t])
  have lo : (1222898/1000000 : ℝ)^2 ≤ (radius t)^2 := by gcongr
  have up : (radius t)^2 ≤ (1222901/1000000 : ℝ)^2 := by gcongr
  have gt : 125/1472 < G t := by
    unfold G
    apply (lt_div_iff₀ (by dsimp [t]; positivity)).mpr
    dsimp [t] at *
    nlinarith only [lo,up]
  have gs := gt.trans_le (isMaxOn_iff.mp star_max _ ht)
  change 4*inner aStar (radius aStar) < _
  rw [inner_recip]
  have pos : 0 < G aStar := by linarith
  field_simp
  linarith

/-- The sole box-classification premise. The Python certificate establishes it for
each normalized ordered chart with nonnegative outer midpoint. -/
def classified (a b m k : ℝ) : Prop :=
  comparison a b (radius a) ∨ 1472/125 < 4*normInf (V (chart a b m k))⁻¹

set_option maxHeartbeats 900000 in
theorem normalized_minimum_of_classified {a b m k : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : m-b < k-a) (hs : k+a < m+b)
    (hn : |m-b|^3+|k-a|^3+|k+a|^3+|m+b|^3=4) (cover : classified a b m k) :
    inner aStar bStar < normInf (V (chart a b m k))⁻¹ ∨
    (a=aStar ∧ b=bStar ∧ m=0 ∧ k=0) := by
  rcases cover with test | high
  swap
  · left; linarith only [cutoff,high]
  have hb := ha.trans hab
  have hsum : a^3+b^3 ≤ 2 := by
    nlinarith only [cube_pair a k,cube_pair b m,hn,mul_nonneg ha.le (sq_nonneg k),
      mul_nonneg hb.le (sq_nonneg m)]
  have base : 0 < 2-a^3 := by linarith [pow_pos hb 3]
  have hc := cube_radius base
  have hB : 0 < radius a := Real.rpow_pos_of_pos base _
  have hbb := (deficit ha hab hB hn (by linarith)).1
  have hba := hab.trans_le hbb
  have h1 : a ≤ 1 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
    nlinarith [(Odd.strictMono_pow (by decide : Odd 3)) hab]
  have mem : a ∈ Set.Icc 0 1 := ⟨ha.le,h1⟩
  have gpos : 0 < G a := by
    have hgap : 0 < (radius a)^2-a^2 := by
      nlinarith [mul_pos (sub_pos.mpr hba) (show 0 < radius a+a by linarith)]
    unfold G; positivity
  have gm := isMaxOn_iff.mp star_max _ mem
  have hr : inner aStar bStar ≤ inner a (radius a) := by
    change inner aStar (radius aStar) ≤ _
    rw [inner_recip,inner_recip]
    gcongr
  by_cases hoff : m ≠ 0 ∨ k ≠ 0
  · have scaled := asymmetric_comparison (a := a) (b := b) (m := m) (k := k) ha hab hp hs hn test hoff
    exact Or.inl (hr.trans_lt (by linarith only [scaled]))
  push Not at hoff
  obtain ⟨rfl,rfl⟩ := hoff
  simp [abs_of_pos ha,abs_of_pos hb] at hn
  have heq : b = radius a := (Odd.strictMono_pow (by decide : Odd 3)).injective (by linarith)
  by_cases he : a=aStar
  · exact Or.inr ⟨he,by simpa [he,bStar] using heq,rfl,rfl⟩
  have gg : G a < G aStar := lt_of_le_of_ne gm (by
    intro h
    exact he ((symmetric_max_iff mem).1 (isMaxOn_iff.mpr fun y hy => h ▸ isMaxOn_iff.mp star_max y hy)))
  left
  simp only [chart,zero_sub,zero_add,symmetric_inverse_norm ha hab]
  rw [heq,inner_recip a]
  change inner aStar (radius aStar) < _
  rw [inner_recip]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)


theorem normalized_forward_norm (p q r s : ℝ) (hc : |p|^3+|q|^3+|r|^3+|s|^3=4) :
    normInf (V ![p,q,r,s]) = 4 := by
  have h (x : ℝ) : 3*|x| ≤ 2+|x|^3 ∧ 3*|x|^2 ≤ 1+2*|x|^3 := by
    constructor <;> nlinarith only [mul_nonneg (sq_nonneg (|x|-1)) (show 0 ≤ |x|+2 by positivity),
      mul_nonneg (sq_nonneg (|x|-1)) (show 0 ≤ 2*|x|+1 by positivity)]
  obtain ⟨p1,p2⟩ := h p
  obtain ⟨q1,q2⟩ := h q
  obtain ⟨r1,r2⟩ := h r
  obtain ⟨s1,s2⟩ := h s
  simp [normInf,rowSum,V,Fin.sum_univ_succ,abs_pow] at *
  repeat' rw [max_def]
  split_ifs <;> linarith

def condition (x : Fin 4 → ℝ) := normInf (V x) * normInf (V x)⁻¹

theorem condition_minimum_of_classified {a b m k : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : m-b < k-a) (hs : k+a < m+b)
    (hn : |m-b|^3+|k-a|^3+|k+a|^3+|m+b|^3=4) (cover : classified a b m k) :
    condition ![-bStar,-aStar,aStar,bStar] < condition (chart a b m k) ∨
    chart a b m k = ![-bStar,-aStar,aStar,bStar] := by
  rcases normalized_minimum_of_classified ha hab hp hs hn cover with h | ⟨rfl,rfl,rfl,rfl⟩
  · left
    obtain ⟨⟨hl,hu⟩,⟨bl,bu⟩,hc,_⟩ := candidate_equations
    have p : 0 < aStar := by linarith
    have q : 0 < bStar := by linarith
    have eq : normInf (V ![-bStar,-aStar,aStar,bStar]) = 4 := by
      apply normalized_forward_norm
      simp [abs_of_pos p,abs_of_pos q]
      linarith
    unfold condition
    rw [eq,symmetric_inverse_norm p (by linarith),
      show normInf (V (chart a b m k)) = 4 from normalized_forward_norm _ _ _ _ hn]
    linarith
  · right; simp [chart]


/-- Rational enclosures, with enough precision to round both nodes and the
condition number to the ten decimal places in the original table. -/
theorem candidate_intervals :
    aStar ∈ Set.Ioo (0.55523959082296:ℝ) 0.55523959082297 ∧
    bStar ∈ Set.Ioo (1.22289927437743:ℝ) 1.22289927437745 ∧
    condition ![-bStar,-aStar,aStar,bStar] ∈
      Set.Ioo (11.77553367727:ℝ) 11.77553367729 := by
  let al : ℝ := 0.55523959082296
  let au : ℝ := 0.55523959082297
  let bl : ℝ := 1.22289927437743
  let bu : ℝ := 1.22289927437745
  have hal : al < aStar := by
    by_contra! hh
    have j := polyA_mono.monotoneOn star_mem (show al ∈ Set.Icc 0 1 by constructor <;> norm_num [al]) hh
    rw [candidate_polynomials.1] at j
    norm_num [polyA,al] at j
  have hau : aStar < au := by
    by_contra! hh
    have j := polyA_mono.monotoneOn (show au ∈ Set.Icc 0 1 by constructor <;> norm_num [au]) star_mem hh
    rw [candidate_polynomials.1] at j
    norm_num [polyA,au] at j
  have aC := (Odd.strictMono_pow (by decide : Odd 3)) hal
  have bC := (Odd.strictMono_pow (by decide : Odd 3)) hau
  obtain ⟨_,_,hc,_⟩ := candidate_equations
  have hbl : bl < bStar := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp
    dsimp [bl,au] at *; linarith only [bC,hc]
  have hbu : bStar < bu := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp
    dsimp [bu,al] at *; linarith only [aC,hc]
  refine ⟨⟨hal,hau⟩,⟨hbl,hbu⟩,?_⟩
  unfold condition
  rw [candidate_condition]
  have al0 : 0 ≤ al := by norm_num [al]
  have bl0 : 0 ≤ bl := by norm_num [bl]
  have a0 := al0.trans_lt hal
  have b0 := bl0.trans_lt hbl
  have gap0 : 0 < bl^2-au^2 := by norm_num [bl,au]
  have gap : 0 < bStar^2-aStar^2 := lt_of_lt_of_le gap0 (by gcongr)
  have nlo : 2*(1+al)*(1+bl^2) ≤ 2*(1+aStar)*(1+bStar^2) := by gcongr
  have nhi : 2*(1+aStar)*(1+bStar^2) ≤ 2*(1+au)*(1+bu^2) := by gcongr
  have dlo : al*(bl^2-au^2) ≤ aStar*(bStar^2-aStar^2) := by gcongr
  have dhi : aStar*(bStar^2-aStar^2) ≤ au*(bu^2-al^2) := by gcongr
  constructor
  · apply (lt_div_iff₀ (mul_pos a0 gap)).mpr
    dsimp [al,au,bl,bu] at *
    linarith only [nlo,dhi]
  · apply (div_lt_iff₀ (mul_pos a0 gap)).mpr
    dsimp [al,au,bl,bu] at *
    linarith only [nhi,dlo]

#print axioms inverse_formula
#print axioms inverse_norm
#print axioms symmetric_inverse_norm
#print axioms candidate_equations
#print axioms candidate_condition
#print axioms tangent_stationarity
#print axioms stationary_polynomials
#print axioms candidate_polynomials
#print axioms midpoint_strict
#print axioms stationary_unique
#print axioms symmetric_max_iff
#print axioms asymmetric_comparison
#print axioms normalized_minimum_of_classified
#print axioms normalized_forward_norm
#print axioms condition_minimum_of_classified
#print axioms candidate_intervals

end
end FourNodes
