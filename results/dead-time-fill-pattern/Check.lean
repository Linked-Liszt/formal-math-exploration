import Mathlib

namespace Fill
inductive Mode where | paralysable | nonparalysable
  deriving DecidableEq

/-- Last reset time (uniquely identifies the bunch on an ordered schedule), count. -/
abbrev State := Option ℚ × ℕ

def occupied (mode : Mode) (τ t : ℚ) (s : State) : State :=
  let live := s.1.elim true (fun u => decide (u + τ ≤ t))
  if live then (some t, s.2 + 1)
  else if mode = .paralysable then (some t, s.2) else s

def run (mode : Mode) (τ : ℚ) : {n : ℕ} → (Fin n → ℚ) → (Fin n → Bool) → State → State
  | 0, _, _, s => s
  | _+1, t, b, s => run mode τ (Fin.tail t) (Fin.tail b)
      (if b 0 then occupied mode τ (t 0) s else s)

/-- Backward dynamic program for a terminal count payoff. -/
def dp {R : Type*} [CommRing R] (mode : Mode) (τ : ℚ) (f : ℕ → R) :
    {n : ℕ} → (Fin n → ℚ) → (Fin n → R) → State → R
  | 0, _, _, s => f s.2
  | _+1, t, q, s =>
    (1 - q 0) * dp mode τ f (Fin.tail t) (Fin.tail q) s +
    q 0 * dp mode τ f (Fin.tail t) (Fin.tail q) (occupied mode τ (t 0) s)

def mass {R : Type*} [CommRing R] {n : ℕ} (q : Fin n → R) (b : Fin n → Bool) :=
  ∏ i, if b i then q i else 1 - q i

theorem expectation_eq {R : Type*} [CommRing R] (mode : Mode) (τ : ℚ) (f : ℕ → R) {n : ℕ}
    (t : Fin n → ℚ) (q : Fin n → R) (s : State) :
    dp mode τ f t q s = ∑ b, mass q b * f (run mode τ t b s).2 := by
  induction n generalizing s with
  | zero => simp [dp, run, mass]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, mass, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, run, Fin.tail_cons, Bool.false_eq_true, ite_false, ite_true, dp]
    rw [ih, ih]
    simp only [mass, Fin.tail, Finset.mul_sum, mul_assoc, add_comm]

theorem distribution_eq {R : Type*} [CommRing R] (mode : Mode) (τ : ℚ) {n : ℕ}
    (t : Fin n → ℚ) (q : Fin n → R) (k : ℕ) :
    dp mode τ (fun j => if j = k then 1 else 0) t q (none, 0) =
    ∑ b, if (run mode τ t b (none, 0)).2 = k then mass q b else 0 := by
  rw [expectation_eq]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp

private theorem occupied_pos (mode : Mode) (τ t : ℚ) (s : State) (h : 0 < s.2) :
    0 < (occupied mode τ t s).2 := by
  simp only [occupied]
  split
  · exact Nat.zero_lt_succ _
  · split <;> exact h

private theorem zero_after_positive (mode : Mode) (τ : ℚ) {n : ℕ}
    (t q : Fin n → ℚ) (s : State) (h : 0 < s.2) :
    dp mode τ (fun j => if j = 0 then 1 else 0) t q s = 0 := by
  induction n generalizing s with
  | zero => simp [dp, Nat.ne_of_gt h]
  | succ n ih => simp [dp, ih _ _ s h, ih _ _ _ (occupied_pos mode τ _ s h)]

theorem empty_mass (mode : Mode) (τ : ℚ) {n : ℕ} (t q : Fin n → ℚ) :
    dp mode τ (fun j => if j = 0 then 1 else 0) t q (none, 0) = ∏ i, (1 - q i) := by
  induction n with
  | zero => simp [dp]
  | succ n ih =>
    rw [dp, ih, zero_after_positive, Fin.prod_univ_succ]
    · simp [Fin.tail]
    · exact Nat.zero_lt_succ 0

#print axioms empty_mass
def chain : Fin 4 → ℚ := ![0,1,2,5]
def pairs : Fin 4 → ℚ := ![0,1,4,5]

def moment {R : Type*} [CommRing R] (t : Fin 4 → ℚ) (p : R) (d : ℕ) :=
  dp .paralysable (3/2) (fun k => (k : R)^d) t (fun _ => p) (none, 0)

def variance {R : Type*} [CommRing R] (t : Fin 4 → ℚ) (p : R) := moment t p 2 - (moment t p 1)^2

theorem equal_curves {R : Type*} [CommRing R] (p : R) :
    moment chain p 1 = 4*p-2*p^2 ∧ moment pairs p 1 = 4*p-2*p^2 := by
  constructor <;>
    norm_num [moment, chain, pairs, dp, Fin.tail, occupied, Option.elim,
      Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

theorem variance_gap {R : Type*} [CommRing R] (p : R) :
    variance chain p - variance pairs p = 2*p^3*(1-p) := by
  norm_num [variance, moment, chain, pairs, dp, Fin.tail, occupied, Option.elim,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

theorem half_variances : variance chain (1/2 : ℚ) = 1/2 ∧ variance pairs (1/2 : ℚ) = 3/8 := by
  decide +kernel

#print axioms expectation_eq
#print axioms distribution_eq
#print axioms equal_curves
#print axioms variance_gap
#print axioms half_variances
end Fill
