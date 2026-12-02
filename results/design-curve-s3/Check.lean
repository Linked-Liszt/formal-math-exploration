import Mathlib

namespace DesignCurve

/-- A weighted squared-correlation inequality, at a lag of cosine x. -/
structure Lag where
  x : ℚ
  y : ℚ
  w : ℚ

def T : ℕ → ℚ → ℚ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => 2*x*T (n+1) x - T n x

structure Cert where
  d : ℚ
  h : ℚ
  α : ℚ
  β : ℚ
  lags : List Lag

def costA (c : Cert) (n : ℕ) : ℚ :=
  (1-2*c.h)*n^2 - c.α + (c.lags.map fun g => 2*g.y*g.w*T n g.x).sum

def costB (c : Cert) (n : ℕ) : ℚ :=
  c.h*n^2 - c.β - (c.lags.map fun g => g.w*T n g.x).sum

def base (c : Cert) : ℚ :=
  c.d*(c.α+c.β-(c.lags.map fun g => g.w*g.y^2).sum)

def floorCost (c : Cert) (n : ℕ) : ℚ :=
  if n = 0 then costB c n else 2*min 0 (min (costA c n) (costB c n))

def bound (c : Cert) : ℚ :=
  base c + ∑ n : Fin 12, floorCost c n.val

/-- Finite dual step. H is the shifted-correlation energy estimate with
nonnegative high-frequency remainder dropped, derived in PROOF.md. -/
theorem finiteDual (c : Cert) (a b : Fin 12 → ℝ) (E : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hcap : ∀ i, a i + b i ≤ 2) (az : a 0 = 0) (bz : b 0 = 1)
    (H : (base c : ℝ) + ∑ i : Fin 12,
      ((costA c i : ℝ)*a i + (costB c i : ℝ)*b i) ≤ E) :
    (bound c : ℝ) ≤ E := by
  apply le_trans _ H
  simp only [bound, Rat.cast_add, Rat.cast_sum]
  exact add_le_add le_rfl (by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = 0
    · subst i
      simp [az, bz, floorCost]
    · have hn : i.val ≠ 0 := fun hz => hi (Fin.ext hz)
      simp only [floorCost, ite_eq_right hn, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_min, Rat.cast_zero]
      let m : ℝ := min 0 (min (costA c i : ℝ) (costB c i : ℝ))
      have hm : m ≤ 0 := min_le_left _ _
      have hma : m ≤ (costA c i : ℝ) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hmb : m ≤ (costB c i : ℝ) := le_trans (min_le_right _ _) (min_le_right _ _)
      change 2*m ≤ _
      calc
        2*m ≤ (a i + b i)*m := mul_le_mul_of_nonpos_right (hcap i) hm
        _ = m*a i + m*b i := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hma (ha i))
          (mul_le_mul_of_nonneg_right hmb (hb i)))

def s3 : Cert := ⟨4, 2477/10000, 64161/10000, 56716/10000,
  [⟨-1,-1/8,3362/10000⟩, ⟨1/2,-3/8,95/100⟩, ⟨1/2,-1/4,68/100⟩, ⟨7/12,-1/4,155/100⟩]⟩

def s5 : Cert := ⟨6, 20366/100000, 1658785/100000, 1338648/100000,
  [⟨-1,0,5014/10000⟩, ⟨-11/12,0,4782/10000⟩, ⟨-2/3,0,314/10000⟩,
   ⟨-7/12,0,5474/10000⟩, ⟨-1/4,0,109/100⟩, ⟨-1/6,0,932/10000⟩,
   ⟨3/4,-3/8,984/10000⟩, ⟨5/6,-1/8,6979/1000⟩]⟩

def tailOK (c : Cert) : Prop :=
  0 < c.h ∧ 2*c.h < 1 ∧ (∀ g ∈ c.lags, 0 ≤ g.w ∧ |g.x| ≤ 1) ∧
  c.α + (c.lags.map fun g => |2*g.y*g.w|).sum ≤ (1-2*c.h)*12^2 ∧
  c.β + (c.lags.map fun g => g.w).sum ≤ c.h*12^2

instance (c : Cert) : Decidable (tailOK c) := by unfold tailOK; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem s3Certificate : 17/4*s3.d < bound s3 ∧ tailOK s3 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem s5Certificate : 48/5*s5.d < bound s5 ∧ tailOK s5 := by decide +kernel

#print axioms finiteDual
#print axioms s3Certificate
#print axioms s5Certificate
/-- A sum-free frequency set in [1,m] containing m has size at most (m+1)/2. -/
theorem frequencyPacking (S : Finset ℕ) (m : ℕ) (hm : m ∈ S)
    (upper : ∀ a ∈ S, a ≤ m)
    (free : ∀ a ∈ S, ∀ b ∈ S, a+b ∉ S) : 2*S.card ≤ m+1 := by
  let R := S.image (fun a => m-a)
  have hr : R.card = S.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb eq
    have h1 := upper a ha
    have h2 := upper b hb
    change m-a = m-b at eq
    omega
  have disj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro a ha har
    obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp har
    have h1 := upper b hb
    have eq : a+b=m := by omega
    exact free a ha b hb (eq ▸ hm)
  have sub : S ∪ R ⊆ Finset.range (m+1) := by
    intro a ha
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp ha with h | h
    · exact Nat.lt_succ_of_le (upper a h)
    · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
      omega
  have card := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj, hr, Finset.card_range] at card
  omega

#print axioms frequencyPacking
end DesignCurve
