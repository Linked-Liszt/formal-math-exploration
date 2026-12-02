import Mathlib

/-!
# Bueckner's Hermite ambiguity problem in degree five

Attempt by claude-opus-5-5 at xhigh effort, 2026-11-29 (run-queue 2026-11-28, "Opus trial 3").
Standalone file; check from `lean/` with
`./capped.sh -m 8G lake env lean ../results/bueckner-hermite/Check5.lean`.

`ambiguity5 P` is the bivariate ambiguity polynomial `∑ₘ P⁽ᵐ⁾(z) P*⁽ᵐ⁾(w) / m!` of a
polynomial of degree at most five, written as a polynomial in `w` (outer variable) whose
coefficients are polynomials in `z`: the coefficient of `w^j` is
`∑ₘ binom(j+m, m) · conj(p_{j+m}) · P⁽ᵐ⁾`.  `magnitude5 P = A_P(z,w) · A_P(-z,-w)` is the
left side of the identity of Bonami–Garrigós–Jaming (arXiv math/0509031, eq. (14)).
For odd degree the monic reflection of `P` is `-P(-X)`; the headline theorem
`quinticUniqueness` says that monic quintics with equal data satisfy `Q = P` or
`Q = -P(-X)`.  No genericity hypothesis is assumed.
-/

open Polynomial Complex
open scoped Polynomial ComplexConjugate

namespace Bueckner5

/-! ## Definitions -/

/-- Ambiguity polynomial of a polynomial of degree at most five, collected in powers of `w`. -/
noncomputable def ambiguity5 (P : ℂ[X]) : (ℂ[X])[X] :=
  let p0 := C (conj (P.coeff 0))
  let p1 := C (conj (P.coeff 1))
  let p2 := C (conj (P.coeff 2))
  let p3 := C (conj (P.coeff 3))
  let p4 := C (conj (P.coeff 4))
  let p5 := C (conj (P.coeff 5))
  let f1 := derivative P
  let f2 := derivative f1
  let f3 := derivative f2
  let f4 := derivative f3
  let f5 := derivative f4
  C (p0*P + p1*f1 + p2*f2 + p3*f3 + p4*f4 + p5*f5) +
    X*(C (p1*P + 2*p2*f1 + 3*p3*f2 + 4*p4*f3 + 5*p5*f4) +
    X*(C (p2*P + 3*p3*f1 + 6*p4*f2 + 10*p5*f3) +
    X*(C (p3*P + 4*p4*f1 + 10*p5*f2) +
    X*(C (p4*P + 5*p5*f1) + X*C (p5*P)))))

/-- `A_P(z,w) · A_P(-z,-w)`: the ambiguity data of `P` (for real `w = -z̄` it is `|A_P|²`). -/
noncomputable def magnitude5 (P : ℂ[X]) := ambiguity5 P * ambiguity5 (P.comp (-X))

/-- Wronskian-type bracket `P' R - P R'`. -/
noncomputable def wr (P R : ℂ[X]) := derivative P * R - P * derivative R

lemma ambiguity5_neg (P : ℂ[X]) : ambiguity5 (-P) = ambiguity5 P := by
  simp only [ambiguity5, coeff_neg, map_neg, derivative_neg, neg_mul, mul_neg, neg_neg]

lemma magnitude5_comp (P : ℂ[X]) : magnitude5 (P.comp (-X)) = magnitude5 P := by
  simp [magnitude5, comp_neg_X_comp_neg_X, mul_comm]

lemma magnitude5_neg (P : ℂ[X]) : magnitude5 (-P) = magnitude5 P := by
  simp [magnitude5, neg_comp, ambiguity5_neg]

/-! ## The two top columns of the data -/

private lemma edge (P R : ℂ[X]) :
    ((ambiguity5 P * ambiguity5 R).coeff 10 =
      (C (conj (P.coeff 5)) * P) * (C (conj (R.coeff 5)) * R)) ∧
    ((ambiguity5 P * ambiguity5 R).coeff 8 =
      (C (conj (P.coeff 5)) * P) *
        (C (conj (R.coeff 3)) * R + 4 * C (conj (R.coeff 4)) * derivative R
          + 10 * C (conj (R.coeff 5)) * derivative (derivative R))
      + (C (conj (P.coeff 4)) * P + 5 * C (conj (P.coeff 5)) * derivative P) *
        (C (conj (R.coeff 4)) * R + 5 * C (conj (R.coeff 5)) * derivative R)
      + (C (conj (P.coeff 3)) * P + 4 * C (conj (P.coeff 4)) * derivative P
          + 10 * C (conj (P.coeff 5)) * derivative (derivative P)) *
        (C (conj (R.coeff 5)) * R)) := by
  constructor <;> rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    <;> norm_num [Finset.sum_range_succ, ambiguity5, coeff_X_mul, coeff_C] <;> ring

private lemma coeff5_comp (P : ℂ[X]) (hp : P.Monic) (dp : P.natDegree = 5) :
    (P.comp (-X)).coeff 5 = -1 ∧ (-(P.comp (-X))).Monic := by
  have hm := hp.neg_one_pow_natDegree_mul_comp_neg_X
  rw [dp] at hm
  norm_num at hm
  refine ⟨?_, hm⟩
  have hd : (-(P.comp (-X))).natDegree = 5 := by
    rw [natDegree_neg, natDegree_comp]; simp [dp]
  have := hm.coeff_natDegree
  rw [hd, coeff_neg] at this
  linear_combination -this

/-- The top column: equal data give `P · P(-X) = Q · Q(-X)`. -/
theorem leadingProduct {P Q : ℂ[X]} (hp : P.Monic) (hq : Q.Monic)
    (dp : P.natDegree = 5) (dq : Q.natDegree = 5) (h : magnitude5 P = magnitude5 Q) :
    P * P.comp (-X) = Q * Q.comp (-X) := by
  have h10 := congrArg (fun p : (ℂ[X])[X] => p.coeff 10) h
  simp only [magnitude5, (edge _ _).1] at h10
  have p5 : P.coeff 5 = 1 := by rw [← dp]; exact hp
  have q5 : Q.coeff 5 = 1 := by rw [← dq]; exact hq
  rw [p5, q5, (coeff5_comp P hp dp).1, (coeff5_comp Q hq dq).1] at h10
  simp only [map_one, map_neg, mul_one, one_mul] at h10
  linear_combination -h10

/-- The next informative column for a split `P = AB`, `Q = AD`, where `E`, `D` are the monic
    reflections of `A`, `B` and `a`, `b` their subleading coefficients:
    `5 U V + 2 ā A E V + 2 b̄ B D U = 0` with `U = wr A E`, `V = wr B D`. -/
private lemma splitEdge (A B E D : ℂ[X]) (a b c d : ℂ)
    (p5 : (A*B).coeff 5 = 1) (r5 : (E*D).coeff 5 = 1)
    (q5 : (A*D).coeff 5 = 1) (s5 : (E*B).coeff 5 = 1)
    (p4 : (A*B).coeff 4 = a+b) (r4 : (E*D).coeff 4 = -(a+b))
    (q4 : (A*D).coeff 4 = a-b) (s4 : (E*B).coeff 4 = -(a-b))
    (p3 : (A*B).coeff 3 = c+d+a*b) (r3 : (E*D).coeff 3 = c+d+a*b)
    (q3 : (A*D).coeff 3 = c+d-a*b) (s3 : (E*B).coeff 3 = c+d-a*b)
    (h : ambiguity5 (A*B)*ambiguity5 (E*D) = ambiguity5 (A*D)*ambiguity5 (E*B)) :
    5*wr A E*wr B D + 2*C (conj a)*A*E*wr B D + 2*C (conj b)*B*D*wr A E = 0 := by
  have h8 := congrArg (fun p : (ℂ[X])[X] => p.coeff 8) h
  simp only [(edge _ _).2, p5, r5, q5, s5, p4, r4, q4, s4, p3, r3, q3, s3, map_add, map_sub,
    map_mul, map_neg, map_one, derivative_mul] at h8
  dsimp [wr]
  linear_combination -h8


/-! ## Root multisets (as in Check.lean) -/

private def flip (s : Multiset ℂ) := s.map (fun x => -x)

private lemma flip_flip (s : Multiset ℂ) : flip (flip s) = s := by
  simp [flip, Multiset.map_map, Function.comp_def]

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

private lemma card_flip (s : Multiset ℂ) : Multiset.card (flip s) = Multiset.card s :=
  Multiset.card_map _ _

private lemma factors_add (s t : Multiset ℂ) : factors (s+t) = factors s*factors t := by
  simp [factors]

private lemma factors_comp (s : Multiset ℂ) :
    (factors s).comp (-X) = (-1)^(Multiset.card s) * factors (flip s) := by
  induction s using Multiset.induction with
  | empty => simp [factors, flip]
  | cons x s ih =>
    simp only [factors, flip, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    rw [mul_comp, ih]
    simp only [sub_comp, X_comp, C_comp, map_neg, pow_succ]
    ring

/-! ## Explicit forms -/

private noncomputable def lin (a : ℂ) : ℂ[X] := X+C a
private noncomputable def quad (a c : ℂ) : ℂ[X] := X*lin a + C c
private noncomputable def cub (b c d : ℂ) : ℂ[X] := X*quad b c + C d
private noncomputable def quart (b c d e : ℂ) : ℂ[X] := X*cub b c d + C e
/-- Monic cubic with prescribed roots. -/
private noncomputable def rc (x y z : ℂ) : ℂ[X] := (X - C x)*(X - C y)*(X - C z)

private lemma lin_ref (a : ℂ) : (lin a).comp (-X) = -lin (-a) := by
  simp [lin,add_comp]; ring
private lemma quad_ref (a c : ℂ) : (quad a c).comp (-X) = quad (-a) c := by
  simp [quad,add_comp,mul_comp,lin_ref]
private lemma cub_ref (a c d : ℂ) : (cub a c d).comp (-X) = -cub (-a) c (-d) := by
  simp [cub,add_comp,mul_comp,quad_ref]; ring
private lemma quart_ref (b c d e : ℂ) : (quart b c d e).comp (-X) = quart (-b) c (-d) e := by
  simp [quart,add_comp,mul_comp,cub_ref]
private lemma rc_ref (x y z : ℂ) : (rc x y z).comp (-X) = -rc (-x) (-y) (-z) := by
  simp [rc,sub_comp,mul_comp]; ring

local macro "top_coeff" : tactic => `(tactic|
  (rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   norm_num [Finset.sum_range_succ,quart,cub,quad,lin,coeff_X_mul,coeff_C,coeff_X]
   <;> ring))

private lemma form1 (s : Multiset ℂ) (hs : Multiset.card s = 1) :
    ∃ a, factors s = lin a ∧ factors (flip s) = lin (-a) := by
  obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp hs
  exact ⟨-x,by simp [factors,lin,sub_eq_add_neg],by simp [factors,lin,flip]⟩

private lemma form2 (s : Multiset ℂ) (hs : Multiset.card s = 2) :
    ∃ a c, factors s = quad a c ∧ factors (flip s) = quad (-a) c := by
  obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp hs
  refine ⟨-(x+y),x*y,?_,?_⟩ <;> simp [factors,quad,lin,flip] <;> ring

private lemma form3 (s : Multiset ℂ) (hs : Multiset.card s = 3) :
    ∃ x y z, factors s = rc x y z ∧ factors (flip s) = rc (-x) (-y) (-z) := by
  obtain ⟨x,y,z,rfl⟩ := Multiset.card_eq_three.mp hs
  refine ⟨x,y,z,?_,?_⟩ <;> simp [factors,rc,flip] <;> ring

private lemma form4 (s : Multiset ℂ) (hs : Multiset.card s = 4) :
    ∃ b c d e, factors s = quart b c d e ∧ factors (flip s) = quart (-b) c (-d) e := by
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card s)
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  have ht : Multiset.card t = 3 := by simpa using hs
  obtain ⟨y,z,w,rfl⟩ := Multiset.card_eq_three.mp ht
  refine ⟨-(x+y+z+w), x*y+x*z+x*w+y*z+y*w+z*w, -(x*y*z+x*y*w+x*z*w+y*z*w), x*y*z*w, ?_, ?_⟩
    <;> simp [factors,quart,cub,quad,lin,flip] <;> ring


/-! ## The single-orbit lemma (copied from Check.lean; valid for every degree) -/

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

/-- One unbalanced root orbit (coefficient `a`, multiplicity `1/u`) against an arbitrary
    factor `B` with reflection `D`: the second-coefficient identity forces `b = 0`. -/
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

/-! ## A quadratic factor against a cubic factor -/

/-- The polynomial `Z = ā (A Ǎ) - 5 a (X² - c)` for `A = X² + aX + c`. -/
private noncomputable def Zp (a c : ℂ) : ℂ[X] :=
  C (conj a) * ((X^2 + C c)^2 - C a^2 * X^2) - C (5*a) * (X^2 - C c)

private lemma eval_Zp (a c x : ℂ) :
    (Zp a c).eval x = conj a * ((x^2 + c)^2 - a^2 * x^2) - 5*a*(x^2 - c) := by
  simp [Zp]

private lemma Zp_ne (a c : ℂ) (ha : a ≠ 0) : Zp a c ≠ 0 := by
  intro hZ
  have e0 := congrArg (eval 0) hZ
  have e1 := congrArg (eval 1) hZ
  have e2 := congrArg (eval 2) hZ
  simp only [eval_Zp, eval_zero] at e0 e1 e2
  have : conj a = 0 := by linear_combination e0/4 - e1/3 + e2/12
  exact ha (by simpa using this)

private lemma X2_ne (k : ℂ) : (X^2 - C k : ℂ[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) k

/-- An orbit `w` of multiplicity `j+1` times a reflection-invariant factor `Pi`. -/
private theorem orbitQuad (a c b w : ℂ) (Pi : ℂ[X]) (j : ℕ) (hPi : Pi ≠ 0) (hw : w ≠ 0)
    (hb : b = -(((j:ℂ)+1)*w)) (orth : conj a * b + conj b * a = 0)
    (hz : wr ((X - C w)^(j+1)*Pi) ((X + C w)^(j+1)*Pi) * Zp a c =
      C (2*a*conj b) * (X^2 - C c) * ((X - C w)^(j+1)*Pi) * ((X + C w)^(j+1)*Pi)) :
    a = 0 := by
  have hj : ((j:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hb0 : b ≠ 0 := by rw [hb]; exact neg_ne_zero.mpr (mul_ne_zero hj hw)
  have hY : (X^2 - C (w^2) : ℂ[X]) = (X - C w)*(X + C w) := by simp only [map_pow]; ring
  have hV : wr ((X - C w)^(j+1)*Pi) ((X + C w)^(j+1)*Pi) =
      C (2*(((j:ℂ)+1)*w)) * Pi^2 * (X^2 - C (w^2))^j := by
    rw [hY, mul_pow]
    simp only [wr, derivative_mul, derivative_pow_succ, derivative_sub, derivative_add,
      derivative_X, derivative_C, map_mul, map_add, map_ofNat, map_one, map_natCast]
    ring
  have hBD : ((X - C w)^(j+1)*Pi) * ((X + C w)^(j+1)*Pi) = Pi^2 * (X^2 - C (w^2))^j *
      (X^2 - C (w^2)) := by rw [hY, mul_pow]; ring
  rw [hV] at hz
  have key : (Pi^2 * (X^2 - C (w^2))^j) * (C (2*(((j:ℂ)+1)*w)) * Zp a c
      - C (2*a*conj b) * (X^2 - C c) * (X^2 - C (w^2))) = 0 := by
    linear_combination hz + C (2*a*conj b) * (X^2 - C c) * hBD
  have br := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left
    (mul_ne_zero (pow_ne_zero _ hPi) (pow_ne_zero _ (X2_ne _))))
  set u : ℝ := 1/((j:ℝ)+1) with hu
  have hbu : (b*(u:ℂ))^2 = w^2 := by
    rw [hb, hu]; push_cast; field_simp
  have hAne : quad a c ≠ 0 := by
    intro h0; have := congrArg (fun p : ℂ[X] => p.coeff 2) h0
    norm_num [quad, lin, coeff_X_mul, coeff_C, coeff_X] at this
  have hEne : quad (-a) c ≠ 0 := by
    intro h0; have := congrArg (fun p : ℂ[X] => p.coeff 2) h0
    norm_num [quad, lin, coeff_X_mul, coeff_C, coeff_X] at this
  have hso : (C (conj b) * (X^2 - C ((b*u)^2)) - C (((5:ℝ):ℂ)*b)) *
      (derivative (quad a c) * quad (-a) c - quad a c * derivative (quad (-a) c)) =
      C (2*b*conj a) * quad a c * quad (-a) c := by
    rw [hbu, show (((5:ℝ):ℂ)*b) = 5*b by push_cast; ring]
    have hbw : (((j:ℂ)+1)*w) = -b := by rw [hb]; ring
    rw [hbw] at br
    simp only [Zp, quad, lin, derivative_mul, derivative_add, derivative_X, derivative_C,
      map_mul, map_neg, map_ofNat, map_pow, map_sub, map_add] at br ⊢
    linear_combination br
  have orth' : conj b * a + conj a * b = 0 := by linear_combination orth
  exact singleOrbit _ _ hAne hEne b a hb0 u 5 (by norm_num) orth' hso


/-- Two simple nonzero roots with distinct squares and a root at zero. -/
private theorem zeroPair (a c r s : ℂ) (ha : a ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hrs : r ≠ s) (hrs' : r ≠ -s) (orth : conj a * (-(r+s)) + conj (-(r+s)) * a = 0)
    (h : wr (X*(X - C r)*(X - C s)) (X*(X + C r)*(X + C s)) * Zp a c =
      C (2*a*conj (-(r+s))) * (X^2 - C c) * (X*(X - C r)*(X - C s)) * (X*(X + C r)*(X + C s))) :
    False := by
  have hsum : r + s ≠ 0 := fun h0 => hrs' (by linear_combination h0)
  have e1 : X^2 * (2 * (C (r+s) * ((X^2 - C (r*s)) * Zp a c
      - C (conj a) * (X^2 - C c) * (X^2 - C (r^2)) * (X^2 - C (s^2))))) = 0 := by
    have ho : a * conj (-(r+s)) = conj a * (r+s) := by linear_combination orth
    have ho' := congrArg (C : ℂ → ℂ[X]) ho
    simp only [wr, derivative_mul, derivative_sub, derivative_add, derivative_X, derivative_C,
      map_mul, map_add, map_sub, map_pow, map_ofNat, map_neg] at h ho' ⊢
    linear_combination h + 2 * (X^2 - C c) * X^2 * (X^2 - C r^2) * (X^2 - C s^2) * ho'
  have e2 := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left
    (pow_ne_zero 2 X_ne_zero))).resolve_left (by norm_num))).resolve_left (C_ne_zero.mpr hsum)
  have hz := sub_eq_zero.mp e2
  obtain ⟨x0, hx0⟩ := IsAlgClosed.exists_pow_nat_eq (r*s) two_pos
  have v1 := congrArg (eval x0) hz
  have v0 := congrArg (eval 0) hz
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_Zp, hx0] at v1 v0
  have hc : c = r*s := by
    have : conj a * (r*(s-r)) * (s*(r-s)) * (r*s - c) = 0 := by linear_combination -v1
    have hne : conj a * (r*(s-r)) * (s*(r-s)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simpa using ha) (mul_ne_zero hr (sub_ne_zero.mpr (Ne.symm hrs))))
        (mul_ne_zero hs (sub_ne_zero.mpr hrs))
    linear_combination -((mul_eq_zero.mp this).resolve_left hne)
  subst hc
  have : 5 * a * (r*s)^2 = 0 := by linear_combination -v0
  have : r * s = 0 := by simpa [ha] using this
  exact (mul_ne_zero hr hs) this

/-- Three simple roots with pairwise distinct nonzero squares. -/
private theorem threeOrbits (a c x y z k : ℂ) (ha : a ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz0 : z ≠ 0) (hxy : x ≠ y) (hxy' : x ≠ -y) (hxz : x ≠ z) (hxz' : x ≠ -z)
    (hyz : y ≠ z) (hyz' : y ≠ -z)
    (h : wr (rc x y z) (rc (-x) (-y) (-z)) * Zp a c =
      C k * (X^2 - C c) * rc x y z * rc (-x) (-y) (-z)) : False := by
  have ex := congrArg (eval x) h
  have ey := congrArg (eval y) h
  have ez := congrArg (eval z) h
  simp only [wr, rc, derivative_mul, derivative_sub, derivative_X, derivative_C, map_neg,
    eval_mul, eval_sub, eval_add, eval_neg, eval_X, eval_C, eval_pow, eval_one, eval_zero,
    eval_Zp] at ex ey ez
  have n1 : ∀ p q : ℂ, p ≠ q → p - q ≠ 0 := fun p q h => sub_ne_zero.mpr h
  have n2 : ∀ p q : ℂ, p ≠ -q → p + q ≠ 0 := fun p q h h0 => h (by linear_combination h0)
  have zx : conj a * ((x^2 + c)^2 - a^2 * x^2) - 5*a*(x^2 - c) = 0 := by
    have : ((x-y)*(x-z)*(2*x*(x+y)*(x+z))) *
        (conj a * ((x^2 + c)^2 - a^2 * x^2) - 5*a*(x^2 - c)) = 0 := by linear_combination ex
    refine (mul_eq_zero.mp this).resolve_left ?_
    exact mul_ne_zero (mul_ne_zero (n1 _ _ hxy) (n1 _ _ hxz))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx) (n2 _ _ hxy')) (n2 _ _ hxz'))
  have zy : conj a * ((y^2 + c)^2 - a^2 * y^2) - 5*a*(y^2 - c) = 0 := by
    have : ((y-x)*(y-z)*(2*y*(y+x)*(y+z))) *
        (conj a * ((y^2 + c)^2 - a^2 * y^2) - 5*a*(y^2 - c)) = 0 := by linear_combination ey
    refine (mul_eq_zero.mp this).resolve_left ?_
    have hyx' : y ≠ -x := fun h0 => hxy' (by linear_combination h0)
    exact mul_ne_zero (mul_ne_zero (n1 _ _ (Ne.symm hxy)) (n1 _ _ hyz))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hy) (n2 _ _ hyx')) (n2 _ _ hyz'))
  have zz : conj a * ((z^2 + c)^2 - a^2 * z^2) - 5*a*(z^2 - c) = 0 := by
    have : ((z-x)*(z-y)*(2*z*(z+x)*(z+y))) *
        (conj a * ((z^2 + c)^2 - a^2 * z^2) - 5*a*(z^2 - c)) = 0 := by linear_combination ez
    refine (mul_eq_zero.mp this).resolve_left ?_
    have hzx' : z ≠ -x := fun h0 => hxz' (by linear_combination h0)
    have hzy' : z ≠ -y := fun h0 => hyz' (by linear_combination h0)
    exact mul_ne_zero (mul_ne_zero (n1 _ _ (Ne.symm hxz)) (n1 _ _ (Ne.symm hyz)))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hz0) (n2 _ _ hzx')) (n2 _ _ hzy'))
  have key : conj a * ((x^2-y^2)*(y^2-z^2)*(z^2-x^2)) = 0 := by
    linear_combination -(y^2 - z^2) * zx - (z^2 - x^2) * zy - (x^2 - y^2) * zz
  have sq : ∀ p q : ℂ, p ≠ q → p ≠ -q → p^2 - q^2 ≠ 0 := fun p q h1 h2 => by
    rw [show p^2 - q^2 = (p-q)*(p+q) by ring]; exact mul_ne_zero (n1 _ _ h1) (n2 _ _ h2)
  have hzx : z ≠ x := Ne.symm hxz
  have hzx' : z ≠ -x := fun h0 => hxz' (by linear_combination h0)
  exact mul_ne_zero (by simpa using ha) (mul_ne_zero (mul_ne_zero (sq _ _ hxy hxy')
    (sq _ _ hyz hyz')) (sq _ _ hzx hzx')) key


/-- Every complex root of `6ξ³ - 8ξ² - 4ξ + 1 + M(2ξ-1)(ξ²-1)` (with `M > 0`) is real and lies in
    `(-1,0) ∪ (0,1/2) ∪ (1,2)`: the cubic changes sign on each of these intervals. -/
private lemma cubicRoots (M : ℝ) (hM : 0 < M) (ξ : ℂ)
    (h : 6*ξ^3 - 8*ξ^2 - 4*ξ + 1 + (M:ℂ)*(2*ξ-1)*(ξ^2-1) = 0) :
    ∃ ρ : ℝ, ξ = ρ ∧ ((-1 < ρ ∧ ρ < 0) ∨ (0 < ρ ∧ ρ < 1/2) ∨ (1 < ρ ∧ ρ < 2)) := by
  let f : ℝ → ℝ := fun x => 6*x^3 - 8*x^2 - 4*x + 1 + M*(2*x-1)*(x^2-1)
  have hc : Continuous f := by fun_prop
  obtain ⟨r1, ⟨a1, b1⟩, e1⟩ : ∃ r ∈ Set.Ioo (-1:ℝ) 0, f r = 0 :=
    intermediate_value_Ioo (by norm_num) hc.continuousOn ⟨by norm_num [f], by norm_num [f]; linarith⟩
  obtain ⟨r2, ⟨a2, b2⟩, e2⟩ : ∃ r ∈ Set.Ioo (0:ℝ) (1/2), f r = 0 :=
    intermediate_value_Ioo' (by norm_num) hc.continuousOn ⟨by norm_num [f], by norm_num [f]; linarith⟩
  obtain ⟨r3, ⟨a3, b3⟩, e3⟩ : ∃ r ∈ Set.Ioo (1:ℝ) 2, f r = 0 :=
    intermediate_value_Ioo (by norm_num) hc.continuousOn ⟨by norm_num [f], by norm_num [f]; linarith⟩
  simp only [f] at e1 e2 e3
  have c1 : 6*(r1:ℂ)^3 - 8*(r1:ℂ)^2 - 4*(r1:ℂ) + 1 + (M:ℂ)*(2*(r1:ℂ)-1)*((r1:ℂ)^2-1) = 0 := by
    exact_mod_cast e1
  have c2 : 6*(r2:ℂ)^3 - 8*(r2:ℂ)^2 - 4*(r2:ℂ) + 1 + (M:ℂ)*(2*(r2:ℂ)-1)*((r2:ℂ)^2-1) = 0 := by
    exact_mod_cast e2
  have c3 : 6*(r3:ℂ)^3 - 8*(r3:ℂ)^2 - 4*(r3:ℂ) + 1 + (M:ℂ)*(2*(r3:ℂ)-1)*((r3:ℂ)^2-1) = 0 := by
    exact_mod_cast e3
  have key : (6 + 2*(M:ℂ)) * ((ξ - r1)*(ξ - r2)*(ξ - r3)) *
      (((r1:ℂ) - r2)*((r1:ℂ) - r3)*((r2:ℂ) - r3)) = 0 := by
    linear_combination (((r1:ℂ) - r2)*((r1:ℂ) - r3)*((r2:ℂ) - r3)) * h
      - ((r2:ℂ) - r3)*(ξ - r2)*(ξ - r3) * c1 + ((r1:ℂ) - r3)*(ξ - r1)*(ξ - r3) * c2
      - ((r1:ℂ) - r2)*(ξ - r1)*(ξ - r2) * c3
  have hK : (6 + 2*(M:ℂ)) ≠ 0 := by
    have : (0:ℝ) < 6 + 2*M := by linarith
    exact_mod_cast this.ne'
  have hV : (((r1:ℂ) - r2)*((r1:ℂ) - r3)*((r2:ℂ) - r3)) ≠ 0 := by
    have : (r1 - r2)*(r1 - r3)*(r2 - r3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ne_of_lt (by linarith)))
        (sub_ne_zero.mpr (ne_of_lt (by linarith)))) (sub_ne_zero.mpr (ne_of_lt (by linarith)))
    exact_mod_cast this
  have := (mul_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hV)).resolve_left hK
  rcases mul_eq_zero.mp this with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact ⟨r1, sub_eq_zero.mp h1, Or.inl ⟨a1, b1⟩⟩
    · exact ⟨r2, sub_eq_zero.mp h2, Or.inr (Or.inl ⟨a2, b2⟩)⟩
  · exact ⟨r3, sub_eq_zero.mp h3, Or.inr (Or.inr ⟨a3, b3⟩)⟩

/-- The two real relations of the double-root case are incompatible on those intervals. -/
private lemma realContra (N A ρ : ℝ) (hN : 0 < N) (hA : 0 < A)
    (hρ : (-1 < ρ ∧ ρ < 0) ∨ (0 < ρ ∧ ρ < 1/2) ∨ (1 < ρ ∧ ρ < 2))
    (t1 : N*((2*ρ-1)*(ρ-2)*(1-ρ^2)) = 45*ρ)
    (t2 : 2*N*(3*ρ^4 - 10*ρ^3 + 6*ρ^2 - 1) = 9*A*ρ) : False := by
  rcases hρ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have p1 : 0 < (2*ρ-1)*(ρ-2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have p2 : 0 < 1 - ρ^2 := by nlinarith
    have := mul_pos hN (mul_pos p1 p2)
    linarith
  · have q1 : 0 ≤ (ρ - 2/5)^2 * (ρ + 1/5) := mul_nonneg (sq_nonneg _) (by linarith)
    have q2 : ρ^4 < 1/16 := by
      have : ρ^2 < 1/4 := by nlinarith
      nlinarith
    have neg : 3*ρ^4 - 10*ρ^3 + 6*ρ^2 - 1 < 0 := by nlinarith
    have := mul_pos hA h1
    nlinarith
  · have q : 3*ρ^2 - 10*ρ + 6 < 0 := by nlinarith
    have neg : 3*ρ^4 - 10*ρ^3 + 6*ρ^2 - 1 < 0 := by nlinarith
    have := mul_pos hA (by linarith : (0:ℝ) < ρ)
    nlinarith

/-- A double nonzero root and a simple nonzero root with different squares. -/
private theorem doubleRoot (a c r s : ℂ) (ha : a ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hrs : r ≠ s) (hrs' : r ≠ -s) (hw : 2*r + s ≠ 0)
    (orth : conj a * (-(2*r+s)) + conj (-(2*r+s)) * a = 0)
    (h : wr ((X - C r)*(X - C r)*(X - C s)) ((X + C r)*(X + C r)*(X + C s)) * Zp a c =
      C (2*a*conj (-(2*r+s))) * (X^2 - C c) * ((X - C r)*(X - C r)*(X - C s)) *
        ((X + C r)*(X + C r)*(X + C s))) : False := by
  have hrs2 : r^2 - s^2 ≠ 0 := by
    rw [show r^2 - s^2 = (r-s)*(r+s) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hrs) (fun h0 => hrs' (by linear_combination h0))
  -- cancel the common factor X² - r²
  have e1 : (X^2 - C (r^2)) * (2 * ((C (2*r+s) * X^2 - C (r*s*(r+2*s))) * Zp a c
      - C (a*conj (-(2*r+s))) * (X^2 - C c) * (X^2 - C (r^2)) * (X^2 - C (s^2)))) = 0 := by
    simp only [wr, derivative_mul, derivative_sub, derivative_add, derivative_X, derivative_C,
      map_mul, map_add, map_sub, map_pow, map_ofNat, map_neg] at h ⊢
    linear_combination h
  have h2 := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left (X2_ne _))).resolve_left
    (by norm_num))
  -- Z vanishes at r² and s²
  have vr := congrArg (eval r) h2
  have vs := congrArg (eval s) h2
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_Zp] at vr vs
  have zr : conj a * ((r^2 + c)^2 - a^2 * r^2) - 5*a*(r^2 - c) = 0 := by
    have : (2*r*(r^2 - s^2)) * (conj a * ((r^2 + c)^2 - a^2 * r^2) - 5*a*(r^2 - c)) = 0 := by
      linear_combination vr
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hr) hrs2)
  have zs : conj a * ((s^2 + c)^2 - a^2 * s^2) - 5*a*(s^2 - c) = 0 := by
    have : (s*(s^2 - r^2)) * (conj a * ((s^2 + c)^2 - a^2 * s^2) - 5*a*(s^2 - c)) = 0 := by
      linear_combination vs
    refine (mul_eq_zero.mp this).resolve_left (mul_ne_zero hs ?_)
    intro h0; exact hrs2 (by linear_combination -h0)
  have E1 : conj a * (r^2 + s^2 + 2*c - a^2) - 5*a = 0 := by
    have : (r^2 - s^2) * (conj a * (r^2 + s^2 + 2*c - a^2) - 5*a) = 0 := by
      linear_combination zr - zs
    exact (mul_eq_zero.mp this).resolve_left hrs2
  have E3 : conj a * (r^2*s^2 - c^2) - 5*a*c = 0 := by
    have : (r^2 - s^2) * (conj a * (r^2*s^2 - c^2) - 5*a*c) = 0 := by
      linear_combination s^2 * zr - r^2 * zs
    exact (mul_eq_zero.mp this).resolve_left hrs2
  -- the remaining linear factor gives (2r+s) c = r s (r + 2s)
  have hZ : Zp a c = C (conj a) * (X^2 - C (r^2)) * (X^2 - C (s^2)) := by
    apply Polynomial.funext; intro x
    simp only [eval_Zp, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
    linear_combination x^2 * E1 - E3
  rw [hZ] at h2
  have e3 : ((X^2 - C (r^2)) * (X^2 - C (s^2))) * (C (conj a) * (C (2*r+s) * X^2 - C (r*s*(r+2*s)))
      - C (a*conj (-(2*r+s))) * (X^2 - C c)) = 0 := by linear_combination h2
  have h3 := sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left (mul_ne_zero (X2_ne _) (X2_ne _)))
  have v0 := congrArg (eval 0) h3
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C] at v0
  have E4 : r*s*(r+2*s) - (2*r+s)*c = 0 := by
    have ho : a * conj (-(2*r+s)) = conj a * (2*r+s) := by linear_combination orth
    have : conj a * (r*s*(r+2*s) - (2*r+s)*c) = 0 := by
      linear_combination -v0 + c * ho
    exact (mul_eq_zero.mp this).resolve_left (by simpa using ha)
  -- real normalisation: N = |w|², A0 = |a|², with w = 2r + s
  have orth' : conj a * (2*r+s) + conj (2*r+s) * a = 0 := by
    have := orth; simp only [map_neg] at this; linear_combination -this
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = normSq (2*r+s) := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = normSq a := ⟨_, rfl⟩
  have hNpos : 0 < N := hN ▸ normSq_pos.mpr hw
  have hApos : 0 < A0 := hA0 ▸ normSq_pos.mpr ha
  have hNw : (N:ℂ) = (2*r+s) * conj (2*r+s) := by rw [hN, Complex.mul_conj]
  have hAa : (A0:ℂ) = a * conj a := by rw [hA0, Complex.mul_conj]
  have K1 : a * (N:ℂ) = -(conj a) * (2*r+s)^2 := by
    rw [hNw]; linear_combination (2*r+s) * orth'
  have K2 : a^2 * (N:ℂ) = -(A0:ℂ) * (2*r+s)^2 := by rw [hAa]; linear_combination a * K1
  have RA : (N:ℂ) * (r^2 + s^2 + 2*c) + ((A0:ℂ) + 5) * (2*r+s)^2 = 0 := by
    have : conj a * ((N:ℂ) * (r^2 + s^2 + 2*c) + ((A0:ℂ) + 5) * (2*r+s)^2) = 0 := by
      linear_combination (N:ℂ) * E1 + 5 * K1 + conj a * K2
    exact (mul_eq_zero.mp this).resolve_left (by simpa using ha)
  have RB : (N:ℂ) * ((r*s)^2 - c^2) + 5 * c * (2*r+s)^2 = 0 := by
    have : conj a * ((N:ℂ) * ((r*s)^2 - c^2) + 5 * c * (2*r+s)^2) = 0 := by
      linear_combination (N:ℂ) * E3 + 5 * c * K1
    exact (mul_eq_zero.mp this).resolve_left (by simpa using ha)
  have RC : r*s*(r+2*s) - (2*r+s)*c = 0 := E4
  -- the two homogeneous relations, in v = r + 2s and w = 2r + s
  have T1 : (N:ℂ) * ((2*(r+2*s)-(2*r+s))*((r+2*s)-2*(2*r+s))*((2*r+s)^2-(r+2*s)^2))
      - 45*(r+2*s)*(2*r+s)^3 = 0 := by
    have : (r*s) * ((N:ℂ) * ((2*(r+2*s)-(2*r+s))*((r+2*s)-2*(2*r+s))*((2*r+s)^2-(r+2*s)^2))
        - 45*(r+2*s)*(2*r+s)^3) = 0 := by
      linear_combination (-9*(2*r+s)^2) * RB + 9*((N:ℂ)*((2*r+s)*c + r*s*(r+2*s))
        - 5*(2*r+s)^3) * RC
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hr hs)
  have T2 : 2*(N:ℂ)*(3*(r+2*s)^4 - 10*(r+2*s)^3*(2*r+s) + 6*(r+2*s)^2*(2*r+s)^2 - (2*r+s)^4)
      - 9*(A0:ℂ)*(r+2*s)*(2*r+s)^3 = 0 := by
    linear_combination -9*(r+2*s)*(2*r+s) * RA - 18*(r+2*s)*(N:ℂ) * RC - T1
  have hv2w : (r+2*s) - 2*(2*r+s) ≠ 0 := by
    intro h0; exact hr (by linear_combination -h0/3)
  generalize hvv : r + 2*s = v at T1 T2 hv2w
  generalize hww : 2*r + s = w at T1 T2 hv2w hw
  -- eliminate: (v - 2w) · cubic = 0
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (A0 + N)/5 := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hM]; positivity
  have hM' : (M:ℂ) * 5 = (A0:ℂ) + (N:ℂ) := by rw [hM]; push_cast; ring
  have hcub : (N:ℂ) * (v - 2*w) * (6*v^3 - 8*v^2*w - 4*v*w^2 + w^3
      + (M:ℂ)*(2*v - w)*(v^2 - w^2)) = 0 := by
    linear_combination T2 - (M:ℂ) * T1 - 9*v*w^3 * hM'
  have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hc0 := (mul_eq_zero.mp hcub).resolve_left (mul_ne_zero hNc hv2w)
  have hξ : 6*(v/w)^3 - 8*(v/w)^2 - 4*(v/w) + 1 + (M:ℂ)*(2*(v/w)-1)*((v/w)^2-1) =
      (6*v^3 - 8*v^2*w - 4*v*w^2 + w^3 + (M:ℂ)*(2*v - w)*(v^2 - w^2)) / w^3 := by
    field_simp
  obtain ⟨ρ, hρ, hint⟩ := cubicRoots M hMpos (v/w) (by rw [hξ, hc0, zero_div])
  have hvρ : v = (ρ:ℂ) * w := by rw [← hρ, div_mul_cancel₀ v hw]
  subst hvρ
  have w4 : w^4 ≠ 0 := pow_ne_zero 4 hw
  have t1 : N*((2*ρ-1)*(ρ-2)*(1-ρ^2)) = 45*ρ := by
    have : w^4 * ((N:ℂ)*((2*ρ-1)*(ρ-2)*(1-ρ^2)) - 45*ρ) = 0 := by linear_combination T1
    have := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left w4)
    exact_mod_cast this
  have t2 : 2*N*(3*ρ^4 - 10*ρ^3 + 6*ρ^2 - 1) = 9*A0*ρ := by
    have : w^4 * (2*(N:ℂ)*(3*ρ^4 - 10*ρ^3 + 6*ρ^2 - 1) - 9*(A0:ℂ)*ρ) = 0 := by
      linear_combination T2
    have := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left w4)
    exact_mod_cast this
  exact realContra N A0 ρ hNpos hApos hint t1 t2



/-! ## Dispatch over the root patterns of the cubic factor -/

private def HZ (a c x y z : ℂ) : Prop :=
  wr (rc x y z) (rc (-x) (-y) (-z)) * Zp a c =
    C (2*a*conj (-(x+y+z))) * (X^2 - C c) * rc x y z * rc (-x) (-y) (-z)

private def OR (a x y z : ℂ) : Prop := conj a * (-(x+y+z)) + conj (-(x+y+z)) * a = 0

private lemma rc_swap12 (x y z : ℂ) : rc y x z = rc x y z := by simp only [rc]; ring
private lemma rc_swap23 (x y z : ℂ) : rc x z y = rc x y z := by simp only [rc]; ring

private lemma HZ_swap12 {a c x y z : ℂ} (h : HZ a c x y z) : HZ a c y x z := by
  unfold HZ at *
  rw [rc_swap12, rc_swap12 (-x), show -(y+x+z) = -(x+y+z) by ring]; exact h
private lemma HZ_swap23 {a c x y z : ℂ} (h : HZ a c x y z) : HZ a c x z y := by
  unfold HZ at *
  rw [rc_swap23, rc_swap23 (-x), show -(x+z+y) = -(x+y+z) by ring]; exact h
private lemma OR_swap12 {a x y z : ℂ} (h : OR a x y z) : OR a y x z := by
  unfold OR at *; rw [show -(y+x+z) = -(x+y+z) by ring]; exact h
private lemma OR_swap23 {a x y z : ℂ} (h : OR a x y z) : OR a x z y := by
  unfold OR at *; rw [show -(x+z+y) = -(x+y+z) by ring]; exact h

private lemma rc_neg (x y z : ℂ) : rc (-x) (-y) (-z) = (X + C x)*(X + C y)*(X + C z) := by
  simp only [rc, map_neg, sub_neg_eq_add]

/-- An opposite pair `y, -y` and a third root `x ≠ 0`. -/
private lemma caseOpp (a c x y : ℂ) (ha : a ≠ 0) (hx : x ≠ 0) (ho : OR a x y (-y))
    (hz : HZ a c x y (-y)) : False := by
  unfold HZ OR at *
  have e1 : rc x y (-y) = (X - C x)^(0+1) * (X^2 - C (y^2)) := by
    simp only [rc, map_neg, map_pow]; ring
  have e2 : rc (-x) (-y) (-(-y)) = (X + C x)^(0+1) * (X^2 - C (y^2)) := by
    simp only [rc, map_neg, neg_neg, sub_neg_eq_add, map_pow]; ring
  rw [e1, e2] at hz
  exact ha (orbitQuad a c _ x _ 0 (X2_ne _) hx (by push_cast; ring) ho hz)

/-- A root at zero and two nonzero roots, not opposite. -/
private lemma caseZero (a c x y : ℂ) (ha : a ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy' : x ≠ -y)
    (ho : OR a x y 0) (hz : HZ a c x y 0) : False := by
  unfold HZ OR at *
  by_cases hxy : x = y
  · subst hxy
    have e1 : rc x x 0 = (X - C x)^(1+1) * X := by simp only [rc, map_zero]; ring
    have e2 : rc (-x) (-x) (-0) = (X + C x)^(1+1) * X := by
      rw [rc_neg]; simp only [map_zero]; ring
    rw [e1, e2] at hz
    exact ha (orbitQuad a c _ x X 1 X_ne_zero hx (by push_cast; ring) ho hz)
  · have e1 : rc x y 0 = X*(X - C x)*(X - C y) := by simp only [rc, map_zero]; ring
    have e2 : rc (-x) (-y) (-0) = X*(X + C x)*(X + C y) := by
      rw [rc_neg]; simp only [map_zero]; ring
    rw [e1, e2, show -(x+y+0) = -(x+y) by ring] at hz
    rw [show -(x+y+0) = -(x+y) by ring] at ho
    exact zeroPair a c x y ha hx hy hxy hxy' ho hz

/-- A double root `x` and a simple root `z`. -/
private lemma caseDouble (a c x z : ℂ) (ha : a ≠ 0) (hx : x ≠ 0) (hz0 : z ≠ 0) (hxz : x ≠ z)
    (hxz' : x ≠ -z) (hb : x + x + z ≠ 0) (ho : OR a x x z) (hz : HZ a c x x z) : False := by
  unfold HZ OR at *
  rw [rc_neg, show -(x+x+z) = -(2*x+z) by ring] at hz
  rw [show -(x+x+z) = -(2*x+z) by ring] at ho
  exact doubleRoot a c x z ha hx hz0 hxz hxz' (by rw [show 2*x+z = x+x+z by ring]; exact hb) ho hz

/-- A triple root. -/
private lemma caseTriple (a c x : ℂ) (ha : a ≠ 0) (hx : x ≠ 0) (ho : OR a x x x)
    (hz : HZ a c x x x) : False := by
  unfold HZ OR at *
  have e1 : rc x x x = (X - C x)^(2+1) * 1 := by simp only [rc]; ring
  have e2 : rc (-x) (-x) (-x) = (X + C x)^(2+1) * 1 := by rw [rc_neg]; ring
  rw [e1, e2] at hz
  exact ha (orbitQuad a c _ x 1 2 one_ne_zero hx (by push_cast; ring) ho hz)

private lemma cubicCore (a c x y z : ℂ) (ha : a ≠ 0) (hb : x + y + z ≠ 0)
    (ho : OR a x y z) (hz : HZ a c x y z) : False := by
  -- an opposite pair
  by_cases h1 : y = -z
  · obtain rfl : z = -y := by rw [h1, neg_neg]
    exact caseOpp a c x y ha (by intro h0; apply hb; rw [h0]; ring) ho hz
  by_cases h2 : x = -z
  · obtain rfl : z = -x := by rw [h2, neg_neg]
    exact caseOpp a c y x ha (by intro h0; apply hb; rw [h0]; ring) (OR_swap12 ho) (HZ_swap12 hz)
  by_cases h3 : x = -y
  · obtain rfl : y = -x := by rw [h3, neg_neg]
    exact caseOpp a c z x ha (by intro h0; apply hb; rw [h0]; ring)
      (OR_swap12 (OR_swap23 ho)) (HZ_swap12 (HZ_swap23 hz))
  -- a zero root (then the other two are nonzero)
  by_cases hz0 : z = 0
  · subst hz0
    exact caseZero a c x y ha (by simpa using h2) (by simpa using h1) h3 ho hz
  by_cases hy0 : y = 0
  · subst hy0
    exact caseZero a c x z ha (by simpa using h3) hz0 h2 (OR_swap23 ho) (HZ_swap23 hz)
  by_cases hx0 : x = 0
  · subst hx0
    have h1' : y ≠ -z := h1
    exact caseZero a c y z ha hy0 hz0 h1' (OR_swap23 (OR_swap12 ho)) (HZ_swap23 (HZ_swap12 hz))
  -- all roots nonzero, no opposite pair
  by_cases hxy : x = y
  · subst hxy
    by_cases hxz : x = z
    · subst hxz; exact caseTriple a c x ha hx0 ho hz
    · exact caseDouble a c x z ha hx0 hz0 hxz h2 hb ho hz
  by_cases hxz : x = z
  · subst hxz
    exact caseDouble a c x y ha hx0 hy0 hxy h3 (by rw [show x + x + y = x + y + x by ring]; exact hb)
      (OR_swap23 ho) (HZ_swap23 hz)
  by_cases hyz : y = z
  · subst hyz
    have h3' : y ≠ -x := fun h0 => h3 (by rw [h0, neg_neg])
    exact caseDouble a c y x ha hy0 hx0 (Ne.symm hxy) h3'
      (by rw [show y + y + x = x + y + y by ring]; exact hb)
      (OR_swap23 (OR_swap12 ho)) (HZ_swap23 (HZ_swap12 hz))
  exact threeOrbits a c x y z _ ha hx0 hy0 hz0 hxy h3 hxz h2 hyz h1 hz

set_option maxHeartbeats 4000000 in
/-- A quadratic factor against a cubic factor, with every root pattern. -/
theorem quadCubic (a c x y z : ℂ)
    (h : magnitude5 (quad a c * rc x y z) = magnitude5 (quad a c * rc (-x) (-y) (-z))) :
    a = 0 ∨ rc x y z = rc (-x) (-y) (-z) := by
  have hB : rc x y z = cub (-(x+y+z)) (x*y+x*z+y*z) (-(x*y*z)) := by
    simp only [rc, cub, quad, lin, map_neg, map_add, map_mul]; ring
  have hD : rc (-x) (-y) (-z) = cub (x+y+z) (x*y+x*z+y*z) (x*y*z) := by
    simp only [rc, cub, quad, lin, map_neg, map_add, map_mul]; ring
  have e1 : (cub (-(x+y+z)) (x*y+x*z+y*z) (-(x*y*z))).comp (-X) =
      -cub (x+y+z) (x*y+x*z+y*z) (x*y*z) := by rw [cub_ref, neg_neg, neg_neg]
  have e2 : (cub (x+y+z) (x*y+x*z+y*z) (x*y*z)).comp (-X) =
      -cub (-(x+y+z)) (x*y+x*z+y*z) (-(x*y*z)) := cub_ref _ _ _
  have h' : ambiguity5 (quad a c * cub (-(x+y+z)) (x*y+x*z+y*z) (-(x*y*z))) *
      ambiguity5 (quad (-a) c * cub (x+y+z) (x*y+x*z+y*z) (x*y*z)) =
      ambiguity5 (quad a c * cub (x+y+z) (x*y+x*z+y*z) (x*y*z)) *
      ambiguity5 (quad (-a) c * cub (-(x+y+z)) (x*y+x*z+y*z) (-(x*y*z))) := by
    have h0 := h
    rw [hB, hD] at h0
    simp only [magnitude5, mul_comp, quad_ref, e1, e2, mul_neg, ambiguity5_neg] at h0
    exact h0
  have hE := splitEdge (quad a c) (cub (-(x+y+z)) (x*y+x*z+y*z) (-(x*y*z))) (quad (-a) c)
    (cub (x+y+z) (x*y+x*z+y*z) (x*y*z)) a (-(x+y+z)) c (x*y+x*z+y*z)
    (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff)
    (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff) h'
  rw [← hB, ← hD] at hE
  have hU : wr (quad a c) (quad (-a) c) = -2 * C a * (X^2 - C c) := by
    simp only [wr, quad, lin, derivative_mul, derivative_add, derivative_X, derivative_C,
      map_neg]; ring
  have hAE : quad a c * quad (-a) c = (X^2 + C c)^2 - C a^2 * X^2 := by
    simp only [quad, lin, map_neg]; ring
  have hz2 : 2 * (wr (rc x y z) (rc (-x) (-y) (-z)) * Zp a c -
      C (2*a*conj (-(x+y+z))) * (X^2 - C c) * rc x y z * rc (-x) (-y) (-z)) = 0 := by
    simp only [Zp, map_mul, map_ofNat]
    linear_combination hE - (5 * wr (rc x y z) (rc (-x) (-y) (-z))
      + 2 * C (conj (-(x+y+z))) * rc x y z * rc (-x) (-y) (-z)) * hU
      - 2 * C (conj a) * wr (rc x y z) (rc (-x) (-y) (-z)) * hAE
  have hz : HZ a c x y z := sub_eq_zero.mp ((mul_eq_zero.mp hz2).resolve_left (by norm_num))
  -- |p₄| = |q₄| from the top coefficient of hz (five evaluations)
  have ho : OR a x y z := by
    have ev (t : ℂ) := congrArg (eval t) hz
    have e0 := ev 0
    have e1 := ev 1
    have e2 := ev 2
    have e3 := ev 3
    have e4 := ev 4
    simp only [wr, rc, derivative_mul, derivative_sub, derivative_X, derivative_C, eval_mul,
      eval_sub, eval_add, eval_neg, eval_X, eval_C, eval_pow, eval_one, eval_zero, eval_Zp,
      map_neg, eval_ofNat] at e0 e1 e2 e3 e4
    unfold OR
    rw [map_neg]
    linear_combination (-1/2:ℂ) * (e0/576 - e1/360 + e2/720 - e3/2520 + e4/20160)
  by_cases ha : a = 0
  · exact Or.inl ha
  by_cases hb : x + y + z = 0
  · right
    have hwr : wr (rc x y z) (rc (-x) (-y) (-z)) = 0 := by
      have hz' := hz; unfold HZ at hz'
      rw [hb, neg_zero, map_zero, mul_zero, map_zero, zero_mul, zero_mul, zero_mul] at hz'
      exact (mul_eq_zero.mp hz').resolve_right (Zp_ne a c ha)
    obtain rfl : z = -x - y := by linear_combination hb
    have v0 := congrArg (eval 0) hwr
    have v1 := congrArg (eval 1) hwr
    simp only [wr, rc, derivative_mul, derivative_sub, derivative_X, derivative_C, eval_mul,
      eval_sub, eval_add, eval_neg, eval_X, eval_C, eval_pow, eval_one, eval_zero, map_neg]
      at v0 v1
    have hf : x*y*(-x-y) = 0 := by linear_combination (v1 - v0)/6
    have key : rc x y (-x-y) = rc (-x) (-y) (-(-x-y)) + C (-2*(x+y+(-x-y))) * X^2
        + C (-2*(x*y*(-x-y))) := by
      simp only [rc, map_neg, map_mul, map_add, map_sub, map_ofNat]; ring
    rw [key, hf]; simp
  · exact (cubicCore a c x y z ha hb ho hz).elim


/-! ## A linear factor against a quartic factor -/

set_option maxHeartbeats 4000000 in
theorem linearQuartic (a b c d e : ℂ)
    (h : magnitude5 (lin a * quart b c d e) = magnitude5 (lin a * quart (-b) c (-d) e)) :
    a = 0 ∨ (b = 0 ∧ d = 0) := by
  have h' : ambiguity5 (lin a * quart b c d e) * ambiguity5 (lin (-a) * quart (-b) c (-d) e) =
      ambiguity5 (lin a * quart (-b) c (-d) e) * ambiguity5 (lin (-a) * quart b c d e) := by
    have e2 : (quart (-b) c (-d) e).comp (-X) = quart b c d e := by
      rw [quart_ref, neg_neg, neg_neg]
    have h0 := h
    simp only [magnitude5, mul_comp, lin_ref, quart_ref, e2, neg_mul, ambiguity5_neg] at h0
    exact h0
  have hE := splitEdge (lin a) (quart b c d e) (lin (-a)) (quart (-b) c (-d) e) a b 0 c
    (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff)
    (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff) (by top_coeff) h'
  set B := quart b c d e with hBdef
  set D := quart (-b) c (-d) e with hDdef
  have hU : wr (lin a) (lin (-a)) = -2 * C a := by
    simp only [wr, lin, derivative_add, derivative_X, derivative_C, map_neg]; ring
  have hAE : lin a * lin (-a) = X^2 - C a^2 := by simp only [lin, map_neg]; ring
  have ode2 : 2 * ((C (conj a) * (X^2 - C ((a*((1:ℝ):ℂ))^2)) - C (((5:ℝ):ℂ)*a)) *
      wr B D - C (2*a*conj b) * B * D) = 0 := by
    simp only [Complex.ofReal_one, Complex.ofReal_ofNat, mul_one, map_mul, map_ofNat, map_pow]
    linear_combination hE - (5 * wr B D + 2 * C (conj b) * B * D) * hU
      - 2 * C (conj a) * wr B D * hAE
  have ode := sub_eq_zero.mp ((mul_eq_zero.mp ode2).resolve_left (by norm_num))
  have orth : conj a * b + conj b * a = 0 := by
    have ev (t : ℂ) := congrArg (eval t) ode
    have e0 := ev 0
    have e1 := ev 1
    have e2 := ev 2
    have e3 := ev 3
    have e4 := ev 4
    simp only [wr, hBdef, hDdef, quart, cub, quad, lin, derivative_mul, derivative_add, derivative_X,
      derivative_C, eval_mul, eval_sub, eval_add, eval_neg, eval_X, eval_C, eval_pow, eval_one,
      eval_zero, map_neg, eval_ofNat, Complex.ofReal_one, Complex.ofReal_ofNat] at e0 e1 e2 e3 e4
    linear_combination (-1/2:ℂ) * (e0/576 - e1/360 + e2/720 - e3/2520 + e4/20160)
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  have hqne : ∀ p q r t : ℂ, quart p q r t ≠ 0 := by
    intro p q r t h0
    have := congrArg (fun f : ℂ[X] => f.coeff 4) h0
    norm_num [quart, cub, quad, lin, coeff_X_mul, coeff_C, coeff_X] at this
  have hb := singleOrbit B D (hqne _ _ _ _) (hqne _ _ _ _) a b ha 1 5 (by norm_num) orth ode
  refine ⟨hb, ?_⟩
  have hmul : (C (conj a) * (X^2 - C ((a*((1:ℝ):ℂ))^2)) - C (((5:ℝ):ℂ)*a)) ≠ 0 := by
    intro h0
    have v0 := congrArg (eval 0) h0
    have v1 := congrArg (eval 1) h0
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_zero, eval_one] at v0 v1
    have : conj a = 0 := by linear_combination v1 - v0
    exact ha (by simpa using this)
  have hwr : wr B D = 0 := by
    rw [hb] at ode
    simp only [map_zero, mul_zero, map_zero, zero_mul] at ode
    exact (mul_eq_zero.mp ode).resolve_left hmul
  have v0 := congrArg (eval 0) hwr
  have v1 := congrArg (eval 1) hwr
  have v2 := congrArg (eval 2) hwr
  simp only [wr, hBdef, hDdef, hb, quart, cub, quad, lin, derivative_mul, derivative_add,
    derivative_X, derivative_C, eval_mul, eval_sub, eval_add, eval_neg, eval_X, eval_C, eval_pow,
    eval_one, eval_zero, map_neg, eval_ofNat, neg_zero] at v0 v1 v2
  linear_combination -(v0/4 - v1/3 + v2/12)/6

/-! ## Classification of all splits and the headline theorem -/

private lemma swapRoles (u v : Multiset ℂ) (hc : Multiset.card u + Multiset.card v = 5)
    (h : magnitude5 (factors u * factors v) = magnitude5 (factors u * factors (flip v))) :
    magnitude5 (factors v * factors u) = magnitude5 (factors v * factors (flip u)) := by
  have hpow : ((-1 : ℂ[X]))^(Multiset.card u) * (-1)^(Multiset.card v) = -1 := by
    rw [← pow_add, hc]; norm_num
  have e : (factors u * factors (flip v)).comp (-X) = -(factors v * factors (flip u)) := by
    rw [mul_comp, factors_comp, factors_comp, flip_flip, card_flip]
    linear_combination (factors (flip u) * factors v) * hpow
  rw [mul_comm (factors v) (factors u), h, ← magnitude5_comp (factors u * factors (flip v)), e,
    magnitude5_neg]

private lemma classifyLow (u v : Multiset ℂ) (hu : Multiset.card u ≤ 2)
    (hc : Multiset.card u + Multiset.card v = 5)
    (h : magnitude5 (factors u * factors v) = magnitude5 (factors u * factors (flip v))) :
    factors u = factors (flip u) ∨ factors v = factors (flip v) := by
  interval_cases n : Multiset.card u
  · left
    obtain rfl : u = 0 := Multiset.card_eq_zero.mp n
    rfl
  · obtain ⟨a,ua,ur⟩ := form1 u n
    obtain ⟨b,c,d,e,vb,vr⟩ := form4 v (by omega)
    rw [ua,vb,vr] at h
    rw [ua,ur,vb,vr]
    rcases linearQuartic a b c d e h with rfl | ⟨rfl,rfl⟩ <;> simp
  · obtain ⟨a,c,ua,ur⟩ := form2 u n
    obtain ⟨x,y,z,vb,vr⟩ := form3 v (by omega)
    rw [ua,vb,vr] at h
    rw [ua,ur,vb,vr]
    rcases quadCubic a c x y z h with rfl | hh
    · simp
    · exact Or.inr hh

private lemma classify (u v : Multiset ℂ) (hc : Multiset.card u + Multiset.card v = 5)
    (h : magnitude5 (factors u * factors v) = magnitude5 (factors u * factors (flip v))) :
    factors u = factors (flip u) ∨ factors v = factors (flip v) := by
  by_cases hu : Multiset.card u ≤ 2
  · exact classifyLow u v hu hc h
  · have := classifyLow v u (by omega) (by omega) (swapRoles u v hc h)
    exact this.symm

/-- **Degree five.** Monic complex quintics with equal ambiguity data `A_P A_Ṗ` are equal or
    reflections of each other (`Q = -P(-X)`, the monic reflection of `P`).  No genericity
    hypothesis: repeated roots, zero roots and opposite roots are all allowed. -/
theorem quinticUniqueness (P Q : ℂ[X]) (hp : P.Monic) (hq : Q.Monic)
    (dp : P.natDegree = 5) (dq : Q.natDegree = 5)
    (h : magnitude5 P = magnitude5 Q) : Q = P ∨ Q = -P.comp (-X) := by
  have rp := leadingProduct hp hq dp dq h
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
  rw [p,q] at h
  have pr : -P.comp (-X) = factors (flip u) * factors (flip v) := by
    rw [p, mul_comp, factors_comp, factors_comp]
    have hpow : ((-1 : ℂ[X]))^(Multiset.card u) * (-1)^(Multiset.card v) = -1 := by
      rw [← pow_add, ← card]; norm_num
    linear_combination (-(factors (flip u) * factors (flip v))) * hpow
  rcases classify u v card.symm h with hu' | hv'
  · exact Or.inr (by rw [q, pr, hu'])
  · exact Or.inl (by rw [p, q, hv'])

#print axioms leadingProduct
#print axioms residue
#print axioms singleOrbit
#print axioms quadCubic
#print axioms linearQuartic
#print axioms quinticUniqueness

end Bueckner5
