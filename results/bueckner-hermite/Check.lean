import Mathlib

open Polynomial Complex
open scoped Polynomial ComplexConjugate

namespace Bueckner

private lemma scaledDerivative (s : ℂ) (k : ℕ) (F : ℂ[X]) :
    (X - C s) * derivative ((X - C s)^k * F) =
      (X - C s)^k * (C (k : ℂ) * F + (X - C s) * derivative F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      Nat.cast_succ, map_add, map_natCast, map_one] at *
    linear_combination (X - C s) * ih

/-- The residue of a difference of logarithmic derivatives counts roots with sign. -/
theorem residue (B D : ℂ[X]) (hB : B ≠ 0) (hD : D ≠ 0) (s b : ℂ)
    (h : (X^2 - C (s^2)) * (derivative B * D - B * derivative D) =
      C (-2*b) * B * D) :
    b = ((D.rootMultiplicity s : ℂ) - (B.rootMultiplicity s : ℂ))*s := by
  obtain ⟨F,hF,hf⟩ := B.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hB s
  obtain ⟨G,hG,hg⟩ := D.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hD s
  let L : ℂ[X] := X - C s
  let m := B.rootMultiplicity s
  let k := D.rootMultiplicity s
  have dF := scaledDerivative s m F
  have dG := scaledDerivative s k G
  have e : (L^m * L^k) * ((X+C s) *
      ((C (m : ℂ)*F + L*derivative F)*G - F*(C (k : ℂ)*G + L*derivative G))
      - C (-2*b)*F*G) = 0 := by
    change B = L^m * F at hF
    change D = L^k * G at hG
    rw [hF,hG] at h
    change L * derivative (L^m * F) = L^m * _ at dF
    change L * derivative (L^k * G) = L^k * _ at dG
    rw [map_pow] at h
    linear_combination h - (X+C s)*L^k*G*dF + (X+C s)*L^m*F*dG
  have l0 : L ≠ 0 := X_sub_C_ne_zero s
  have e' := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero _ l0) (pow_ne_zero _ l0))
  have ev := congrArg (eval s) e'
  simp [L] at ev
  have f0 : F.eval s ≠ 0 := fun hz => hf (dvd_iff_isRoot.mpr hz)
  have g0 : G.eval s ≠ 0 := fun hz => hg (dvd_iff_isRoot.mpr hz)
  apply (mul_left_inj' (mul_ne_zero f0 g0)).mp
  change b * _ = (((k : ℂ) - (m : ℂ))*s) * _
  linear_combination ev / 2

/-- Single unbalanced root orbit on one side. The other factor and its reflection
    are B and D. The hypotheses are the top-coefficient and Wronskian identities. -/
theorem singleOrbit (B D : ℂ[X]) (hB : B ≠ 0) (hD : D ≠ 0)
    (a b : ℂ) (ha : a ≠ 0) (u n : ℝ) (hn : 0 < n)
    (orth : conj a * b + conj b * a = 0)
    (h : (C (conj a) * (X^2 - C ((a*u)^2)) - C ((n : ℂ)*a)) *
      (derivative B * D - B * derivative D) = C (2*a*conj b) * B * D) : b = 0 := by
  have ha2 : 0 < normSq a := normSq_pos.mpr ha
  let t := Real.sqrt (u^2+n/normSq a)
  have ht : t^2 = u^2+n/normSq a := Real.sq_sqrt (by positivity)
  have hs : conj a * (a*(t : ℂ))^2 = conj a * (a*u)^2 + n*a := by
    have ht' : (t : ℂ)^2 = (u : ℂ)^2+(n : ℂ)/(normSq a : ℂ) := by exact_mod_cast ht
    have hnorm : conj a * a = (normSq a : ℂ) := by rw [mul_comm, Complex.mul_conj]
    calc
      _ = a*(conj a*a)*(t : ℂ)^2 := by ring
      _ = _ := by rw [hnorm,ht']; field_simp [ne_of_gt ha2]; rw [← hnorm]; ring
  have hr : (X^2 - C ((a*t)^2)) * (derivative B * D - B * derivative D) =
      C (-2*b)*B*D := by
    apply mul_left_cancel₀ (show C (conj a) ≠ 0 by simpa using ha)
    have hc := congrArg (C : ℂ → ℂ[X]) hs
    have ho := congrArg (C : ℂ → ℂ[X]) orth
    simp only [map_mul,map_add,map_zero] at hc ho
    simp only [map_mul,map_neg,map_ofNat] at h ⊢
    linear_combination h - hc*(derivative B*D-B*derivative D) + 2*ho*B*D
  have br := residue B D hB hD (a*t) b hr
  let v : ℝ := ((D.rootMultiplicity (a*t) : ℝ) - B.rootMultiplicity (a*t))*t
  have bv : b = (v : ℂ)*a := by rw [br]; dsimp [v]; push_cast; ring
  rw [bv] at orth
  simp only [map_mul,conj_ofReal] at orth
  have : (v : ℂ)*a*conj a = 0 := by linear_combination orth / 2
  have hv := (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by simpa using ha))).resolve_right ha
  simpa [hv] using bv


private def H (a c t : ℂ) := (t+c)^2 - a^2*t

private lemma exceptionalQuad (a c : ℂ) (h : H a c c = 0) :
    ∃ u : ℝ, ∀ t : ℂ, H a c t = (t-c)*(t-(a*u)^2) := by
  have hz : c*(4*c-a^2) = 0 := by dsimp [H] at h; linear_combination h
  rcases mul_eq_zero.mp hz with hc | hc
  · exact ⟨1, fun t => by simp [H,hc]; ring⟩
  · refine ⟨1/2, fun t => ?_⟩
    norm_num [H]
    linear_combination (t* (3/4) + c/4)*hc

/-- Two quadratic factors, including every repeated, zero, or opposite root.
    The displayed equation is the cleared second-coefficient identity in t=z². -/
theorem twoQuadratics (a c b d : ℂ) (n : ℝ) (hn : 0 < n)
    (orth : conj a*b + conj b*a = 0)
    (h : ∀ t, n*a*b*(t-c)*(t-d) - conj a*b*(t-d)*H a c t
              - conj b*a*(t-c)*H b d t = 0) : a = 0 ∨ b = 0 := by
  by_contra! hab
  obtain ⟨ha,hb⟩ := hab
  have ab := mul_ne_zero ha hb
  have pos (u v : ℝ) : (n : ℂ) + u^2*(conj a*a) + v^2*(conj b*b) ≠ 0 := by
    rw [mul_comm (conj a),mul_comm (conj b),mul_conj,mul_conj]
    have := normSq_nonneg a
    have := normSq_nonneg b
    exact_mod_cast (by positivity : n+u^2*normSq a+v^2*normSq b ≠ 0)
  by_cases cd : c = d
  · subst d
    have e (t : ℂ) (ht : t ≠ c) :
        (n : ℂ)*(t-c)+(conj a*a+conj b*b)*t = 0 := by
      apply (mul_eq_zero.mp (show a*b*(t-c)*_ = 0 from by
        dsimp [H] at h
        linear_combination h t + (t-c)*(t+c)^2*orth)).resolve_left
        (mul_ne_zero ab (sub_ne_zero.mpr ht))
    have e1 := e (c+1) (by simp)
    have e2 := e (c+2) (by simp)
    apply pos 1 1
    push_cast
    linear_combination e2 - e1
  · have hc : H a c c = 0 := by
      have e : conj a*b*(c-d)*H a c c = 0 := by linear_combination -h c
      exact (mul_eq_zero.mp e).resolve_left
        (mul_ne_zero (mul_ne_zero (by simpa using ha) hb) (sub_ne_zero.mpr cd))
    have hd : H b d d = 0 := by
      have e : conj b*a*(d-c)*H b d d = 0 := by linear_combination -h d
      exact (mul_eq_zero.mp e).resolve_left
        (mul_ne_zero (mul_ne_zero (by simpa using hb) ha) (sub_ne_zero.mpr (Ne.symm cd)))
    obtain ⟨u,hu⟩ := exceptionalQuad a c hc
    obtain ⟨v,hv⟩ := exceptionalQuad b d hd
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ({c,d} : Finset ℂ)
    simp at ht
    have e := h t
    rw [hu,hv] at e
    apply pos u v
    apply (mul_eq_zero.mp (show a*b*(t-c)*(t-d)*_ = 0 from by
      linear_combination e + (t-c)*(t-d)*t*orth)).resolve_left
      (mul_ne_zero (mul_ne_zero ab (sub_ne_zero.mpr ht.1)) (sub_ne_zero.mpr ht.2))


/-- Quartic ambiguity polynomial, collected in powers of w.
    The input P is monic of degree four in z. -/
noncomputable def ambiguity4 (P : ℂ[X]) : (ℂ[X])[X] :=
  let a := C (conj (P.coeff 3))
  let b := C (conj (P.coeff 2))
  let c := C (conj (P.coeff 1))
  let d := C (conj (P.coeff 0))
  let f := derivative P
  let g := derivative f
  let j := derivative g
  C (d*P+c*f+b*g+a*j+derivative j) +
    X*(C (c*P+2*b*f+3*a*g+4*j) +
    X*(C (b*P+3*a*f+6*g) + X*(C (a*P+4*f) + X*C P)))

noncomputable def magnitude4 (P : ℂ[X]) := ambiguity4 P * ambiguity4 (P.comp (-X))

private lemma edge (P R : ℂ[X]) :
    ((ambiguity4 P * ambiguity4 R).coeff 8 = P*R) ∧
    ((ambiguity4 P * ambiguity4 R).coeff 6 =
      (C (conj (P.coeff 2))*P+3*C (conj (P.coeff 3))*derivative P+6*derivative (derivative P))*R
      + (C (conj (P.coeff 3))*P+4*derivative P)*(C (conj (R.coeff 3))*R+4*derivative R)
      + P*(C (conj (R.coeff 2))*R+3*C (conj (R.coeff 3))*derivative R+6*derivative (derivative R))) := by
  constructor <;> rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    <;> norm_num [Finset.sum_range_succ, ambiguity4, coeff_X_mul, coeff_C]

theorem leadingProduct {P Q : ℂ[X]} (h : magnitude4 P = magnitude4 Q) :
    P * P.comp (-X) = Q * Q.comp (-X) := by
  simpa only [magnitude4,(edge _ _).1] using congrArg (fun p : (ℂ[X])[X] => p.coeff 8) h

private noncomputable def wr (P R : ℂ[X]) := derivative P * R - P * derivative R

/-- Coefficient w^6 for P=AB, Q=AD, with E,D the monic reflections of A,B.
    The scalar inputs are the leading two subcoefficients of A and B. -/
private lemma splitEdge (A B E D : ℂ[X]) (a b c d : ℂ)
    (p3 : (A*B).coeff 3 = a+b) (r3 : (E*D).coeff 3 = -(a+b))
    (q3 : (A*D).coeff 3 = a-b) (s3 : (E*B).coeff 3 = -(a-b))
    (p2 : (A*B).coeff 2 = c+d+a*b) (r2 : (E*D).coeff 2 = c+d+a*b)
    (q2 : (A*D).coeff 2 = c+d-a*b) (s2 : (E*B).coeff 2 = c+d-a*b)
    (h : ambiguity4 (A*B)*ambiguity4 (E*D) = ambiguity4 (A*D)*ambiguity4 (E*B)) :
    4*wr A E*wr B D + 2*C (conj a)*A*E*wr B D + 2*C (conj b)*B*D*wr A E = 0 := by
  have h6 := congrArg (fun p : (ℂ[X])[X] => p.coeff 6) h
  simp only [(edge _ _).2,p3,r3,q3,s3,p2,r2,q2,s2,map_add,map_sub,map_mul,map_neg,
    derivative_mul] at h6
  dsimp [wr]
  linear_combination -h6

private noncomputable def lin (a : ℂ) : ℂ[X] := X+C a
private noncomputable def quad (a c : ℂ) : ℂ[X] := X*lin a + C c
private noncomputable def cub (b c d : ℂ) : ℂ[X] := X*quad b c + C d

private lemma lin_ref (a : ℂ) : (lin a).comp (-X) = -lin (-a) := by
  simp [lin,add_comp]; ring
private lemma quad_ref (a c : ℂ) : (quad a c).comp (-X) = quad (-a) c := by
  simp [quad,add_comp,mul_comp,lin_ref]
private lemma cub_ref (a c d : ℂ) : (cub a c d).comp (-X) = -cub (-a) c (-d) := by
  simp [cub,add_comp,mul_comp,quad_ref]; ring

local macro "top_coeff" : tactic => `(tactic|
  (rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   norm_num [Finset.sum_range_succ,cub,quad,lin,coeff_X_mul,coeff_C,coeff_X]
   <;> ring))

set_option maxHeartbeats 2000000 in
theorem linearCubic (a b c d : ℂ)
    (h : magnitude4 (lin a*cub b c d) = magnitude4 (lin a*cub (-b) c (-d))) :
    a = 0 ∨ (b = 0 ∧ d = 0) := by
  simp only [magnitude4,mul_comp,lin_ref,cub_ref,neg_mul_neg,neg_neg] at h
  have w := splitEdge (lin a) (cub b c d) (lin (-a)) (cub (-b) c (-d)) a b 0 c
    (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff)
    (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff) h
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  have hcub (x y z : ℂ) : cub x y z ≠ 0 := by
    intro hz
    have he := congrArg (fun p : ℂ[X] => p.coeff 3) hz
    norm_num [cub,quad,lin,coeff_X_mul,coeff_C,coeff_X] at he
  have ode : (C (conj a) * (X^2 - C ((a*(1:ℝ))^2)) - C ((4:ℝ)*a)) *
      wr (cub b c d) (cub (-b) c (-d)) =
      C (2*a*conj b)*cub b c d*cub (-b) c (-d) := by
    simp only [wr,lin,derivative_add,derivative_X,derivative_C,add_zero,map_neg,map_mul,
      map_ofNat,ofReal_one,mul_one,map_pow,ofReal_ofNat] at w ⊢
    apply (mul_right_inj' (show (2 : ℂ[X]) ≠ 0 by norm_num)).mp
    linear_combination w
  have orth : conj a*b+conj b*a = 0 := by
    have ev (z : ℂ) := congrArg (eval z) ode
    have e0 := ev 0
    have e1 := ev 1
    have e2 := ev 2
    have e3 := ev 3
    norm_num [wr,cub,quad,lin,derivative_mul] at e0 e1 e2 e3
    linear_combination e0/72-e1/48+e2/120-e3/720
  have hb := singleOrbit _ _ (hcub b c d) (hcub (-b) c (-d)) a b ha 1 4 (by norm_num) orth ode
  refine ⟨hb, ?_⟩
  subst b
  have nonzero : C (conj a) * (X^2 - C ((a*(1:ℝ))^2)) - C ((4:ℝ)*a) ≠ 0 := by
    intro hz
    have he := congrArg (fun p : ℂ[X] => p.coeff 2) hz
    norm_num [← map_pow,coeff_C] at he
    exact ha he
  have wh : wr (cub 0 c d) (cub (-0) c (-d)) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left nonzero
    simpa using ode
  have ev (z : ℂ) := congrArg (eval z) wh
  have e0 := ev 0
  have e1 := ev 1
  norm_num [wr,cub,quad,lin,derivative_mul] at e0 e1
  linear_combination (e0-e1)/6

theorem quadraticPair (a c b d : ℂ)
    (h : magnitude4 (quad a c * quad b d) = magnitude4 (quad a c * quad (-b) d)) :
    a = 0 ∨ b = 0 := by
  simp only [magnitude4,mul_comp,quad_ref,neg_neg] at h
  have w := splitEdge (quad a c) (quad b d) (quad (-a) c) (quad (-b) d) a b c d
    (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff)
    (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff) h
  have e (t : ℂ) : 4*a*b*(t-c)*(t-d) - conj a*b*(t-d)*H a c t
            - conj b*a*(t-c)*H b d t = 0 := by
    obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq t zero_lt_two
    have he := congrArg (eval z) w
    simp [wr,quad,lin,derivative_mul] at he
    dsimp [H]
    linear_combination he / 4
  have orth : conj a*b+conj b*a = 0 := by
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    dsimp [H] at e0 e1 e2 e3
    linear_combination (e0-3*e1+3*e2-e3)/6
  exact twoQuadratics a c b d 4 (by norm_num) orth (by simpa using e)

private def flip (s : Multiset ℂ) := s.map (fun x => -x)

private lemma splitSigns (s t : Multiset ℂ) (h : s+flip s = t+flip t) :
    ∃ u v, s = u+v ∧ t = u+flip v := by
  induction s using Multiset.induction generalizing t with
  | empty =>
    have he : t = 0 := by simpa [flip] using (congrArg Multiset.card h).symm
    exact ⟨0,0,by simp,by simp [he,flip]⟩
  | cons x s ih =>
    have hm : x ∈ t+flip t := h ▸ Multiset.mem_add.mpr (.inl (Multiset.mem_cons_self ..))
    rcases Multiset.mem_add.mp hm with ht | ht
    · obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ht
      have hh : s+flip s = r+flip r := by
        simpa [flip,Multiset.cons_add,Multiset.add_cons] using h
      obtain ⟨u,v,hu,hv⟩ := ih r hh
      exact ⟨x ::ₘ u,v, by simp [hu,Multiset.cons_add],by simp [hv,Multiset.cons_add]⟩
    · obtain ⟨y,hy,hyx⟩ := Multiset.mem_map.mp ht
      change -y = x at hyx
      have hy' : y = -x := by rw [← hyx,neg_neg]
      subst y
      obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem hy
      have hh : s+flip s = r+flip r := by
        simp only [flip,Multiset.map_cons,neg_neg,Multiset.cons_add,Multiset.add_cons] at h ⊢
        rw [Multiset.cons_swap (-x) x] at h
        simpa using h
      obtain ⟨u,v,hu,hv⟩ := ih r hh
      exact ⟨u,x ::ₘ v,by simp [hu,Multiset.add_cons],by simp [hv,flip,Multiset.add_cons]⟩

private noncomputable def factors (s : Multiset ℂ) : ℂ[X] := (s.map (fun x => X-C x)).prod
private lemma factors_add (s t : Multiset ℂ) : factors (s+t) = factors s*factors t := by
  simp [factors]

private lemma form1 (s : Multiset ℂ) (hs : s.card = 1) :
    ∃ a, factors s = lin a ∧ factors (flip s) = lin (-a) := by
  obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp hs
  exact ⟨-x,by simp [factors,lin,sub_eq_add_neg],by simp [factors,lin,flip]⟩

private lemma form2 (s : Multiset ℂ) (hs : s.card = 2) :
    ∃ a c, factors s = quad a c ∧ factors (flip s) = quad (-a) c := by
  obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp hs
  refine ⟨-(x+y),x*y,?_,?_⟩ <;> simp [factors,quad,lin,flip] <;> ring

private lemma form3 (s : Multiset ℂ) (hs : s.card = 3) :
    ∃ b c d, factors s = cub b c d ∧ factors (flip s) = cub (-b) c (-d) := by
  obtain ⟨x,y,z,rfl⟩ := Multiset.card_eq_three.mp hs
  refine ⟨-(x+y+z),x*y+x*z+y*z,-(x*y*z),?_,?_⟩ <;> simp [factors,cub,quad,lin,flip] <;> ring

private lemma classify (u v : Multiset ℂ) (hc : u.card+v.card = 4)
    (h : magnitude4 (factors u*factors v) = magnitude4 (factors u*factors (flip v))) :
    factors u = factors (flip u) ∨ factors v = factors (flip v) := by
  have hu : u.card ≤ 4 := by omega
  interval_cases n : u.card
  · left
    obtain rfl : u = 0 := Multiset.card_eq_zero.mp n
    rfl
  · obtain ⟨a,ua,ur⟩ := form1 u n
    obtain ⟨b,c,d,vb,vr⟩ := form3 v (by omega)
    rw [ua,vb,vr] at h
    rw [ua,ur,vb,vr]
    rcases linearCubic a b c d h with rfl | ⟨rfl,rfl⟩ <;> simp
  · obtain ⟨a,c,ua,ur⟩ := form2 u n
    obtain ⟨b,d,vb,vr⟩ := form2 v (by omega)
    rw [ua,vb,vr] at h
    rw [ua,ur,vb,vr]
    rcases quadraticPair a c b d h with rfl | rfl <;> simp
  · obtain ⟨b,c,d,ub,ur⟩ := form3 u n
    obtain ⟨a,va,vr⟩ := form1 v (by omega)
    rw [ub,va,vr] at h
    rw [ub,ur,va,vr]
    have refl (p : ℂ[X]) : magnitude4 (p.comp (-X)) = magnitude4 p := by
      simp [magnitude4,comp_neg_X_comp_neg_X,mul_comm]
    rw [mul_comm (cub b c d),mul_comm (cub b c d),← refl (lin (-a)*cub b c d)] at h
    simp only [mul_comp,lin_ref,cub_ref,neg_mul_neg,neg_neg] at h
    rcases linearCubic a b c d h with rfl | ⟨rfl,rfl⟩ <;> simp
  · right
    obtain rfl : v = 0 := Multiset.card_eq_zero.mp (by omega)
    rfl

/-- Monic complex quartics with equal squared ambiguity polynomial data
    differ only by simultaneous reflection of all roots. -/
theorem quarticUniqueness (P Q : ℂ[X]) (hp : P.Monic) (hq : Q.Monic)
    (dp : P.natDegree = 4) (_dq : Q.natDegree = 4)
    (h : magnitude4 P = magnitude4 Q) : Q = P ∨ Q = P.comp (-X) := by
  have rp := leadingProduct h
  have hroots := congrArg roots rp
  have nonzero (f : ℂ[X]) (hf : f.Monic) : f*f.comp (-X) ≠ 0 :=
    mul_ne_zero hf.ne_zero (mt comp_neg_X_eq_zero_iff.mp hf.ne_zero)
  simp only [roots_mul (nonzero P hp),roots_mul (nonzero Q hq),roots_comp_neg_X] at hroots
  obtain ⟨u,v,hu,hv⟩ := splitSigns _ _ hroots
  have factor (f : ℂ[X]) (hf : f.Monic) : f = factors f.roots :=
    (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
  have p := factor P hp
  have q := factor Q hq
  rw [hu,factors_add] at p
  rw [hv,factors_add] at q
  have card := (IsAlgClosed.splits P).natDegree_eq_card_roots
  rw [dp,hu,Multiset.card_add] at card
  have hr : (P.comp (-X)).Monic := by
    have hm := hp.neg_one_pow_natDegree_mul_comp_neg_X
    norm_num [dp] at hm
    exact hm
  have pr := factor _ hr
  rw [roots_comp_neg_X,hu,Multiset.map_add,factors_add] at pr
  change P.comp (-X) = factors (flip u)*factors (flip v) at pr
  rw [p,q] at h
  rcases classify u v card.symm h with hu' | hv'
  · exact Or.inr (by rw [q,pr,hu'])
  · exact Or.inl (by rw [p,q,hv'])

#print axioms leadingProduct
#print axioms residue
#print axioms singleOrbit
#print axioms twoQuadratics
#print axioms linearCubic
#print axioms quadraticPair
#print axioms quarticUniqueness
end Bueckner
