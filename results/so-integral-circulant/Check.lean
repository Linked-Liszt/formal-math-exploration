import Mathlib

/-!
For order p^a q^b write f j i for the bit of the shell of additive order p^i q^j.
Symbols are extended by zero outside the exponent rectangle. The two applications
of `ray` below are the prime-power Ramanujan transforms at the valuations of the
two character indices. The final valuation in each direction denotes zero frequency.
-/
namespace SoCirculant

abbrev Grid := ℕ → ℕ → ℤ

/-- Sum of φ(p^j) f(j) for j≤h. -/
def accum (p : ℕ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | h+1 => accum p f h + ((p : ℤ)-1) * p^h * f (h+1)

/-- Sum of c_(p^j)(p^h) f(j), for a zero-padded sequence. -/
def ray (p : ℕ) (f : ℕ → ℤ) (h : ℕ) : ℤ := accum p f h - (p : ℤ)^h * f (h+1)

private theorem ray_step (p : ℕ) (f : ℕ → ℤ) (h : ℕ) :
    ray p f (h+1) = ray p f h + (p : ℤ)^(h+1) * (f (h+1)-f (h+2)) := by
  simp only [ray, accum, pow_succ]
  ring

private theorem ray_sub (p : ℕ) (f g : ℕ → ℤ) (h : ℕ) :
    ray p (fun i => f i-g i) h = ray p f h - ray p g h := by
  induction h with
  | zero => simp [ray, accum]; ring
  | succ h ih => simp only [ray_step, ih]; ring

/-- Fourier value at first-factor valuation i, second-factor valuation h. -/
def value (p q : ℕ) (f : Grid) (h i : ℕ) : ℤ :=
  ray q (fun j => ray p (f j) i) h

private theorem value_digit (p q : ℕ) (f : Grid) (h i : ℕ) :
    value p q f h i = (if h=0 then 0 else value p q f (h-1) i) +
      (q : ℤ)^h * ray p (fun k => f h k - f (h+1) k) i := by
  cases h with
  | zero => rw [ray_sub]; simp [value, ray, accum]
  | succ h => simp [value, ray_step, ray_sub]

/-- Nontrivial first-factor frequencies, starting at valuation k. -/
def nontrivial {α : Type*} (p : ℕ) (v : ℕ → α) (k : ℕ) : ℕ → Multiset α
  | 0 => 0
  | r+1 => ((p-1)*p^r) • {v k} + nontrivial p v (k+1) r

def block {α : Type*} (p a : ℕ) (v : ℕ → α) : Multiset α :=
  {v a} + nontrivial p v 0 a

/-- Remaining second-factor frequencies, starting at valuation h. -/
def layers (q : ℕ) (v : ℕ → Multiset ℤ) (h : ℕ) : ℕ → Multiset ℤ
  | 0 => v h
  | r+1 => ((q-1)*q^r) • v h + layers q v (h+1) r

def spectrum (p a q b : ℕ) (f : Grid) : Multiset ℤ :=
  layers q (fun h => block p a (value p q f h)) 0 b

def Symbol (a b : ℕ) (f : Grid) : Prop :=
  (∀ j i, 0 ≤ f j i ∧ f j i ≤ 1) ∧
  (∀ j i, a < i ∨ b < j → f j i = 0) ∧ f 0 0 = 0

private theorem weight_add (p r : ℕ) (hp : 1 ≤ p) :
    (p-1)*p^r + p^r = p^(r+1) := by
  rw [pow_succ, mul_comm (p^r) p]
  calc
    _ = (p-1+1)*p^r := by ring
    _ = _ := by rw [Nat.sub_add_cancel hp]

private theorem nontrivial_card {α} (p : ℕ) (hp : 1 ≤ p) (v : ℕ → α) (k r : ℕ) :
    (nontrivial p v k r).card + 1 = p^r := by
  induction r generalizing k with
  | zero => simp [nontrivial]
  | succ r ih =>
    simp only [nontrivial, Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton,
      mul_one, Nat.add_assoc, ih, weight_add p r hp]

private theorem nontrivial_labels {α} [DecidableEq α] (p : ℕ) (hp : 2 ≤ p)
    (v w : ℕ → α) (k r : ℕ) (he : nontrivial p v k r = nontrivial p w k r) :
    ∀ i, k ≤ i → i < k+r → v i = w i := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    simp only [nontrivial] at he
    have hk : v k = w k := by
      by_contra ne
      have hc := congrArg (Multiset.count (v k)) he
      simp [Multiset.count_nsmul, ne] at hc
      have hcard := nontrivial_card p (by omega) w (k+1) r
      have hle := Multiset.count_le_card (v k) (nontrivial p w (k+1) r)
      have hw : p^r ≤ (p-1)*p^r := by
        simpa using Nat.mul_le_mul_right (p^r) (show 1 ≤ p-1 by omega)
      omega
    rw [hk] at he
    have htail := add_left_cancel he
    intro i hi hi'
    by_cases h : i=k
    · simpa [h] using hk
    · exact ih (k+1) htail i (by omega) (by omega)

private theorem block_labels {α} [DecidableEq α] (p a : ℕ) (hp : 2 ≤ p)
    (v w : ℕ → α) (h0 : v a = w a) (he : block p a v = block p a w) :
    ∀ i ≤ a, v i = w i := by
  simp only [block, h0] at he
  intro i hi
  by_cases h : i=a
  · simpa [h] using h0
  · exact nontrivial_labels p hp v w 0 a (add_left_cancel he) i (by omega) (by omega)

private theorem map_nontrivial {α β} (g : α → β) (p : ℕ) (v : ℕ → α) (k r : ℕ) :
    (nontrivial p v k r).map g = nontrivial p (fun i => g (v i)) k r := by
  induction r generalizing k with
  | zero => simp [nontrivial]
  | succ r ih => simp [nontrivial, Multiset.map_nsmul, ih]

private theorem map_block {α β} (g : α → β) (p a : ℕ) (v : ℕ → α) :
    (block p a v).map g = block p a (fun i => g (v i)) := by
  simp [block, map_nontrivial]

private theorem nontrivial_congr {α} (p : ℕ) (v w : ℕ → α) (k r : ℕ)
    (he : ∀ i, k ≤ i → i < k+r → v i = w i) :
    nontrivial p v k r = nontrivial p w k r := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    simp only [nontrivial, he k (by omega) (by omega)]
    rw [ih (k+1) (by intro i hi hi'; exact he i (by omega) (by omega))]

private theorem block_congr {α} (p a : ℕ) (v w : ℕ → α) (he : ∀ i ≤ a, v i = w i) :
    block p a v = block p a w := by
  simp only [block, he a le_rfl]
  rw [nontrivial_congr p v w 0 a (by intro i _ hi; exact he i (by omega))]

private theorem folded (q : ℕ) (hq : 1 ≤ q) (v : ℕ → Multiset ℤ) (g : ℤ → ℤ)
    (base : Multiset ℤ) (k r : ℕ) (he : ∀ i ≥ k, (v i).map g = base) :
    (layers q v k r).map g = q^r • base := by
  induction r generalizing k with
  | zero => simpa [layers] using he k le_rfl
  | succ r ih =>
    simp only [layers, Multiset.map_add, Multiset.map_nsmul, he k le_rfl,
      ih (k+1) (by intro i hi; exact he i (by omega)), ← add_smul, weight_add q r hq]

private theorem stable (p q : ℕ) (f : Grid) (h k i : ℕ) (hk : h ≤ k) :
    value p q f k i ≡ value p q f h i [ZMOD (q : ℤ)^(h+1)] := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    apply Int.ModEq.trans _ ih
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, value_digit p q f (k+1) i]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (q : ℤ) (by omega)) _

private theorem residue_labels (p a q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q)
    (f g : Grid) (h r : ℕ)
    (he : layers q (fun k => block p a (value p q f k)) h r =
          layers q (fun k => block p a (value p q g k)) h r)
    (hd : value p q f (h+r) a = value p q g (h+r) a) :
    ∀ i ≤ a, value p q f h i ≡ value p q g h i [ZMOD (q : ℤ)^(h+1)] := by
  let rem := fun x : ℤ => x % (q : ℤ)^(h+1)
  have fold (u : Grid) :
      (layers q (fun k => block p a (value p q u k)) h r).map rem =
        q^r • block p a (fun i => rem (value p q u h i)) := by
    apply folded q hq
    intro k hk
    rw [map_block]
    apply block_congr
    intro i _
    exact (stable p q u h k i hk).eq
  have hm := congrArg (Multiset.map rem) he
  rw [fold, fold] at hm
  have hn : q^r ≠ 0 := pow_ne_zero _ (by omega)
  have hb := (nsmul_right_injective hn) hm
  apply block_labels p a hp _ _ _ hb
  exact (stable p q f h (h+r) a (by omega)).symm.trans
    (hd ▸ stable p q g h (h+r) a (by omega))


private theorem ray_zero (p h : ℕ) : ray p (fun _ => 0) h = 0 := by
  induction h with
  | zero => simp [ray, accum]
  | succ h ih => simp [ray_step, ih]

private theorem ray_bound (p : ℕ) (hp : 2 ≤ p) (a h : ℕ) (hh : h ≤ a)
    (f g : ℕ → ℤ) (hle : ∀ i, |f i| ≤ g i) (hg : g (a+1)=0) :
    |ray p f h| ≤ ray p g a := by
  have hp' : 2 ≤ (p : ℤ) := by exact_mod_cast hp
  have hpos : 0 ≤ (p : ℤ)-1 := by omega
  have gpos (i) : 0 ≤ g i := (abs_nonneg _).trans (hle i)
  have mono : Monotone (accum p g) := by
    apply monotone_nat_of_le_succ
    intro k
    simp only [accum, le_add_iff_nonneg_right]
    exact mul_nonneg (by positivity) (gpos _)
  have ac (k) : |accum p f k| ≤ accum p g k := by
    induction k with
    | zero => exact hle 0
    | succ k ih =>
      simp only [accum]
      refine (abs_add_le ..).trans (add_le_add ih ?_)
      rw [abs_mul, abs_of_nonneg (show 0 ≤ ((p:ℤ)-1)*p^k by positivity)]
      exact mul_le_mul_of_nonneg_left (hle _) (by positivity)
  have coeff : (p:ℤ)^h ≤ ((p:ℤ)-1)*p^h := by
    simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ p-1 by omega)
      (show (0:ℤ) ≤ (p:ℤ)^h by positivity)
  calc
    |ray p f h| ≤ |accum p f h| + |(p:ℤ)^h*f (h+1)| := abs_sub ..
    _ ≤ accum p g (h+1) := by
      rw [accum, abs_mul, abs_of_nonneg (show (0:ℤ) ≤ (p:ℤ)^h by positivity)]
      exact add_le_add (ac _) (mul_le_mul coeff (hle _) (abs_nonneg _) (by positivity))
    _ ≤ accum p g (a+1) := mono (by omega)
    _ = ray p g a := by simp [accum, ray, hg]

private theorem degree_bound (p a q b : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (f : Grid) (hf : Symbol a b f) (h i : ℕ) (hh : h ≤ b) (hi : i ≤ a) :
    value p q f h i ≤ value p q f b a := by
  apply (le_abs_self _).trans
  apply ray_bound q hq b h hh
  · intro j
    apply ray_bound p hp a i hi
    · intro t
      rw [abs_of_nonneg (hf.1 j t).1]
    · exact hf.2.1 j _ (Or.inl (by omega))
  · have hz : f (b+1) = fun _ => 0 := by
      funext t; exact hf.2.1 _ t (Or.inr (by omega))
    simp only [hz, ray_zero]

private theorem mem_nontrivial {α} (p : ℕ) (v : ℕ → α) (k r : ℕ) {x : α}
    (hx : x ∈ nontrivial p v k r) : ∃ i, k ≤ i ∧ i < k+r ∧ x=v i := by
  induction r generalizing k with
  | zero => simp [nontrivial] at hx
  | succ r ih =>
    rcases Multiset.mem_add.mp hx with ha|ha
    · exact ⟨k, by omega, by omega, Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul ha)⟩
    · obtain ⟨i, hi, hi', e⟩ := ih _ ha
      exact ⟨i, by omega, by omega, e⟩

private theorem mem_layers (q : ℕ) (v : ℕ → Multiset ℤ) (h r : ℕ) {x : ℤ}
    (hx : x ∈ layers q v h r) : ∃ i, h ≤ i ∧ i ≤ h+r ∧ x ∈ v i := by
  induction r generalizing h with
  | zero => exact ⟨h, le_rfl, by omega, hx⟩
  | succ r ih =>
    rcases Multiset.mem_add.mp hx with ha|ha
    · exact ⟨h, le_rfl, by omega, Multiset.mem_of_mem_nsmul ha⟩
    · obtain ⟨i, hi, hi', e⟩ := ih _ ha
      exact ⟨i, by omega, by omega, e⟩

private theorem mem_last (q : ℕ) (v : ℕ → Multiset ℤ) (h r : ℕ) {x : ℤ}
    (hx : x ∈ v (h+r)) : x ∈ layers q v h r := by
  induction r generalizing h with
  | zero => exact hx
  | succ r ih =>
    apply Multiset.mem_add.mpr <| Or.inr ?_
    exact ih (h+1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx)

private theorem degree_max (p a q b : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (f : Grid) (hf : Symbol a b f) :
    IsGreatest {x | x ∈ spectrum p a q b f} (value p q f b a) := by
  constructor
  · apply mem_last
    simp [block]
  · intro x hx
    obtain ⟨h, _, hh, hb⟩ := mem_layers _ _ 0 b hx
    rcases Multiset.mem_add.mp hb with h0|h1
    · rw [Multiset.mem_singleton.mp h0]
      exact degree_bound p a q b hp hq f hf h a (by omega) le_rfl
    · obtain ⟨i, _, hi, rfl⟩ := mem_nontrivial _ _ 0 a h1
      exact degree_bound p a q b hp hq f hf h i (by omega) (by omega)

private theorem recover_base (p a q : ℕ) [Fact q.Prime] (hpq : (p : ZMod q) ≠ 0)
    (u v : ℕ → ℤ) (zu : u (a+1)=0) (zv : v (a+1)=0)
    (he : ∀ i ≤ a, ray p u i ≡ ray p v i [ZMOD (q:ℤ)]) :
    ∀ i ≤ a, u i ≡ v i [ZMOD (q:ℤ)] := by
  have eqs (i) (hi : i ≤ a) := (ZMod.intCast_eq_intCast_iff ..).mpr (he i hi)
  have diffs (i) (hi : i ≤ a) :
      (u i : ZMod q)-u (i+1) = (v i : ZMod q)-v (i+1) := by
    cases i with
    | zero => simpa [ray, accum] using eqs 0 hi
    | succ i =>
      have step := eqs (i+1) hi
      simp only [ray_step, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        Int.cast_sub, eqs i (by omega), add_right_inj] at step
      exact mul_left_cancel₀ (pow_ne_zero _ hpq) step
  have back (d : ℕ) : ∀ i, i+d=a+1 → (u i : ZMod q) = v i := by
    induction d with
    | zero => intro i hi; simp only [Nat.add_zero] at hi; simp [hi, zu, zv]
    | succ d ih =>
      intro i hi
      have hh := diffs i (by omega)
      rw [ih (i+1) (by omega)] at hh
      exact sub_left_inj.mp hh
  intro i hi
  exact (ZMod.intCast_eq_intCast_iff ..).mp (back (a+1-i) i (by omega))

private theorem recover_layer (p a q b : ℕ) [Fact q.Prime] (hp : 2 ≤ p)
    (hq : 3 ≤ q) (hpq : (p : ZMod q) ≠ 0) (f g : Grid)
    (hf : Symbol a b f) (hg : Symbol a b g) (h r : ℕ) (endpt : h+r=b)
    (hd : value p q f b a = value p q g b a)
    (he : layers q (fun k => block p a (value p q f k)) h r =
          layers q (fun k => block p a (value p q g k)) h r)
    (prev : ∀ i ≤ a, h ≠ 0 → value p q f (h-1) i = value p q g (h-1) i) :
    (∀ i, f h i - f (h+1) i = g h i - g (h+1) i) ∧
    (∀ i ≤ a, value p q f h i = value p q g h i) := by
  have labels := residue_labels p a q hp (by omega) f g h _ he (endpt ▸ hd)
  let u := fun i => f h i-f (h+1) i
  let v := fun i => g h i-g (h+1) i
  have digit (i) (hi : i ≤ a) : ray p u i ≡ ray p v i [ZMOD (q:ℤ)] := by
    have e := labels i hi
    rw [value_digit p q f h i, value_digit p q g h i] at e
    have prev' : (if h=0 then 0 else value p q f (h-1) i) =
                 (if h=0 then 0 else value p q g (h-1) i) := by
      split <;> rename_i h0
      · rfl
      · exact prev i hi h0
    rw [prev', pow_succ] at e
    exact Int.ModEq.mul_left_cancel' (by positivity : (q:ℤ)^h ≠ 0)
      (Int.ModEq.add_left_cancel' _ e)
  have eqdig := recover_base p a q hpq u v
    (by simp [u, hf.2.1 _ _ (Or.inl (Nat.lt_succ_self a))])
    (by simp [v, hg.2.1 _ _ (Or.inl (Nat.lt_succ_self a))]) digit
  have d (i) : u i = v i := by
    by_cases hi : i ≤ a
    · have dvd := (eqdig i hi).dvd
      have bounds := fun (w : Grid) (hw : Symbol a b w) => And.intro (hw.1 h i) (hw.1 (h+1) i)
      have bf := bounds f hf
      have bg := bounds g hg
      have sz : |v i-u i| < (q:ℤ) := by dsimp [u,v]; rw [abs_lt]; omega
      have := Int.eq_zero_of_abs_lt_dvd dvd sz
      omega
    · simp [u, v, hf.2.1 _ _ (Or.inl (by omega : a < i)),
        hg.2.1 _ _ (Or.inl (by omega : a < i))]
  have ev (i) (hi : i ≤ a) : value p q f h i = value p q g h i := by
    rw [value_digit p q f h i, value_digit p q g h i, show (fun k => f h k - f (h+1) k) =
      (fun k => g h k - g (h+1) k) from funext d]
    by_cases h0 : h=0 <;> simp [h0, prev i hi]
  exact ⟨d, ev⟩

private theorem recover_digits (p a q b : ℕ) [Fact q.Prime] (hp : 2 ≤ p)
    (hq : 3 ≤ q) (hpq : (p : ZMod q) ≠ 0) (f g : Grid)
    (hf : Symbol a b f) (hg : Symbol a b g) (h r : ℕ) (endpt : h+r=b)
    (hd : value p q f b a = value p q g b a)
    (he : layers q (fun k => block p a (value p q f k)) h r =
          layers q (fun k => block p a (value p q g k)) h r)
    (prev : ∀ i ≤ a, h ≠ 0 → value p q f (h-1) i = value p q g (h-1) i) :
    ∀ j, h ≤ j → j ≤ b → ∀ i ≤ a, f j i = g j i := by
  induction r generalizing h with
  | zero =>
    obtain ⟨d, _⟩ := recover_layer p a q b hp hq hpq f g hf hg h _ endpt hd he prev
    intro j hj hj' i _
    have hjh : j=h := by omega
    simpa [hjh, hf.2.1 (h+1) i (Or.inr (by omega : b<h+1)),
      hg.2.1 (h+1) i (Or.inr (by omega : b<h+1))] using d i
  | succ r ih =>
    obtain ⟨d, ev⟩ := recover_layer p a q b hp hq hpq f g hf hg h _ endpt hd he prev
    have bl := block_congr p a _ _ ev
    simp only [layers, bl] at he
    have next := ih (h+1) (by omega) (add_left_cancel he)
      (by intro i hi _; simpa using ev i hi)
    intro j hj hj' i hi
    by_cases eq : j=h
    · subst j
      have e := d i
      rw [next (h+1) le_rfl (by omega) i hi] at e
      exact sub_left_inj.mp e
    · exact next j (by omega) hj' i hi

/-- So's spectral uniqueness in additive-order coordinates for two prime powers.
The second prime is chosen odd, which is always possible for distinct primes. -/
theorem two_prime_powers (p a q b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hodd : 3 ≤ q) (f g : Grid) (hf : Symbol a b f)
    (hg : Symbol a b g) (hs : spectrum p a q b f = spectrum p a q b g) : f=g := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hpq : (p : ZMod q) ≠ 0 := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff ..).mp h)).symm
  have maxf := degree_max p a q b hp.two_le (by omega) f hf
  rw [hs] at maxf
  have hd := maxf.unique (degree_max p a q b hp.two_le (by omega) g hg)
  have recov := recover_digits p a q b hp.two_le hodd hpq f g hf hg 0 b (by omega) hd hs
    (by simp)
  funext j i
  by_cases inside : i ≤ a ∧ j ≤ b
  · exact recov j (by omega) inside.2 i inside.1
  · rw [hf.2.1 _ _ (by omega), hg.2.1 _ _ (by omega)]

#print axioms two_prime_powers

open Finset
open ArithmeticFunction

/-- Integer Ramanujan sum. Summing over divisors of m with e dividing k is
the same as summing over the divisors of gcd(m,k). -/
def ramanujanSum (m k : ℕ) : ℤ :=
  ∑ e ∈ m.divisors, (if e ∣ k then (e : ℤ) else 0) * moebius (m/e)

/-- Ordinary multiset, with one entry for each frequency 0 ≤ k < n. -/
def ordinarySpectrum (n : ℕ) (D : Finset ℕ) : Multiset ℤ :=
  ∑ k ∈ range n, ({∑ d ∈ D, ramanujanSum (n/d) k} : Multiset ℤ)

private def weight (k : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun e => if e ∣ k then (e:ℤ) else 0, by simp⟩

private theorem weight_apply (k e : ℕ) : weight k e = (if e ∣ k then (e : ℤ) else 0) := rfl

private theorem weight_mult (k : ℕ) : (weight k).IsMultiplicative := by
  constructor
  · simp [weight]
  · intro m n hc
    have eq : m*n ∣ k ↔ m ∣ k ∧ n ∣ k := ⟨fun h =>
      ⟨dvd_trans (dvd_mul_right m n) h, dvd_trans (dvd_mul_left n m) h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [weight_apply, eq, Nat.cast_mul]
    split_ifs <;> simp_all

private theorem ram_conv (m k : ℕ) :
    ramanujanSum m k = (weight k * moebius) m := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => weight k x * moebius y)]
  rfl

private theorem ram_mul (m n k : ℕ) (hc : m.Coprime n) :
    ramanujanSum (m*n) k = ramanujanSum m k * ramanujanSum n k := by
  simp only [ram_conv]
  exact ((weight_mult k).mul isMultiplicative_moebius).map_mul_of_coprime hc

private theorem ram_succ (p k e : ℕ) (hp : p.Prime) :
    ramanujanSum (p^(e+1)) k = weight k (p^(e+1)) - weight k (p^e) := by
  rw [ram_conv, mul_comm (weight k) moebius, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => moebius x * weight k y), Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hz (x : ℕ) : moebius (p^(x+1+1)) = 0 := by
    rw [moebius_apply_prime_pow hp (by omega)]
    simp
  simp only [hz, zero_mul, Finset.sum_const_zero, zero_add, pow_one, pow_zero,
    Nat.div_one, moebius_apply_one, one_mul, moebius_apply_prime hp]
  simp [pow_succ, hp.pos, sub_eq_add_neg, add_comm]

private theorem ram_gcd (n m k : ℕ) (hm : m ∣ n) :
    ramanujanSum m k = ramanujanSum m (n.gcd k) := by
  apply Finset.sum_congr rfl
  intro e he
  have en := (Nat.mem_divisors.mp he).1.trans hm
  simp [Nat.dvd_gcd_iff, en]

/-- The prime-power Ramanujan coefficient, in valuation coordinates. -/
private def localCoeff (p h : ℕ) : ℕ → ℤ
  | 0 => 1
  | i+1 => if i<h then ((p:ℤ)-1)*p^i else if i=h then -(p:ℤ)^i else 0

private theorem ram_local (p q h l e : ℕ) (hp : p.Prime) (hc : p.Coprime q) :
    ramanujanSum (p^e) (p^h*q^l) = localCoeff p h e := by
  have dv (t : ℕ) : p^t ∣ p^h*q^l ↔ t ≤ h := by
    rw [← Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    exact ⟨(hc.pow t l).dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩
  cases e with
  | zero => simp [localCoeff, ramanujanSum]
  | succ e =>
    rw [ram_succ p _ e hp]
    simp only [weight_apply, dv, localCoeff, Nat.cast_pow]
    split_ifs <;> try omega
    ring

private theorem local_expand (p a h : ℕ) (hh : h ≤ a) (f : ℕ → ℤ) (hf : f (a+1)=0) :
    ray p f h = ∑ i ∈ range (a+1), localCoeff p h i * f i := by
  have part (r : ℕ) (hr : r ≤ h) :
      ∑ i ∈ range (r+1), localCoeff p h i * f i = accum p f r := by
    induction r with
    | zero => simp [localCoeff, accum]
    | succ r ih =>
      rw [Finset.sum_range_succ, ih (by omega), accum]
      simp [localCoeff, show r<h by omega]
  by_cases eq : h=a
  · subst h
    simp [ray, hf, part a le_rfl]
  · have ha : h+2 ≤ a+1 := by omega
    have cut := Finset.sum_subset (s₁ := range (h+2)) (s₂ := range (a+1))
      (f := fun i => localCoeff p h i * f i) (Finset.range_mono ha) (by
        intro i hi hn
        obtain _ | i := i
        · simp at hn
        · simp only [Finset.mem_range] at hn
          simp [localCoeff, show ¬i<h by omega, show i≠h by omega])
    rw [← cut, Finset.sum_range_succ, part h le_rfl]
    simp [localCoeff, ray, sub_eq_add_neg]

private theorem sum_divisors_chart {A} [AddCommMonoid A] (p a q b : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q) (F : ℕ → A) :
    ∑ t ∈ (p^a*q^b).divisors, F t =
      ∑ j ∈ range (b+1), ∑ i ∈ range (a+1), F (p^i*q^j) := by
  rw [(hc.pow a b).divisors_mul, Finset.sum_map]
  change (∑ z ∈ ((p^a).divisors ×ˢ (q^b).divisors).attach, F (z.val.1*z.val.2)) = _
  rw [Finset.sum_attach _ (fun z : ℕ × ℕ => F (z.1*z.2)), Finset.sum_product, Nat.sum_divisors_prime_pow hp]
  simp_rw [Nat.sum_divisors_prime_pow hq]
  rw [Finset.sum_comm]

private theorem grouped (n : ℕ) (hn : n ≠ 0) (D : Finset ℕ) (hD : D ⊆ n.divisors) :
    ordinarySpectrum n D = ∑ g ∈ n.divisors,
      (n/g).totient • ({∑ d ∈ D, ramanujanSum (n/d) g} : Multiset ℤ) := by
  unfold ordinarySpectrum
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => n.gcd k) (t := n.divisors)
    (fun k _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hn⟩)]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Nat.totient_div_of_dvd (Nat.mem_divisors.mp hg).1, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  rw [ram_gcd n _ k (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp (hD hd)).1),
    (Finset.mem_filter.mp hk).2]

private def gridOf (p a q b : ℕ) (D : Finset ℕ) : Grid := fun j i =>
  if i ≤ a ∧ j ≤ b ∧ (p^a*q^b)/(p^i*q^j) ∈ D then 1 else 0

private theorem grid_symbol (p a q b : ℕ) (D : Finset ℕ)
    (hD : D ⊆ (p^a*q^b).properDivisors) : Symbol a b (gridOf p a q b D) := by
  have hn : p^a*q^b ∉ D := fun h => (Nat.mem_properDivisors.mp (hD h)).2.false
  refine ⟨fun j i => ?_, fun j i h => ?_, ?_⟩
  · unfold gridOf; split <;> omega
  · unfold gridOf; split_ifs <;> omega
  · simp [gridOf, hn]

private theorem sum_orders (n : ℕ) (D : Finset ℕ) (hD : D ⊆ n.divisors) (F : ℕ → ℤ) :
    ∑ d ∈ D, F (n/d) = ∑ t ∈ n.divisors, if n/t ∈ D then F t else 0 := by
  have filter : n.divisors.filter (· ∈ D) = D := Finset.filter_mem_eq_inter |>.trans
    (Finset.inter_eq_right.mpr hD)
  calc
    _ = ∑ d ∈ n.divisors, if d ∈ D then F (n/d) else 0 := by rw [← Finset.sum_filter, filter]
    _ = ∑ t ∈ n.divisors, if n/t ∈ D then F (n/(n/t)) else 0 :=
      (Nat.sum_div_divisors n (fun t => if t ∈ D then F (n/t) else 0)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Nat.div_div_self (Nat.mem_divisors.mp ht).1 (Nat.mem_divisors.mp ht).2]

private theorem lookup_value (p a q b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hc : p.Coprime q) (D : Finset ℕ) (hD : D ⊆ (p^a*q^b).divisors)
    (h l : ℕ) (hh : h ≤ a) (hl : l ≤ b) :
    ∑ d ∈ D, ramanujanSum ((p^a*q^b)/d) (p^h*q^l) =
    value p q (gridOf p a q b D) l h := by
  rw [sum_orders _ _ hD (fun t => ramanujanSum t (p^h*q^l)),
    sum_divisors_chart p a q b hp hq hc]
  unfold value
  rw [local_expand q b l hl _ (by
    have : gridOf p a q b D (b+1) = fun _ => 0 := by funext i; simp [gridOf]
    rw [this, ray_zero])]
  apply Finset.sum_congr rfl
  intro j hj
  rw [local_expand p a h hh _ (by simp [gridOf]), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ram_mul _ _ _ (hc.pow i j), ram_local p q h l i hp hc,
    mul_comm (p^h) (q^l), ram_local q p l h j hq hc.symm]
  simp only [Finset.mem_range] at hi hj
  simp [gridOf, show i≤a by omega, show j≤b by omega]
  split_ifs <;> ring

private theorem div_chart (p a q b i j : ℕ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hi : i ≤ a) (hj : j ≤ b) :
    (p^a*q^b)/(p^i*q^j) = p^(a-i)*q^(b-j) := by
  have h : p^a*q^b = (p^(a-i)*q^(b-j))*(p^i*q^j) := by
    calc
      _ = (p^(a-i)*p^i)*(q^(b-j)*q^j) := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
      _ = _ := by ring
  rw [h, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hq)))]

private theorem layers_sum (p : ℕ) (hp : p.Prime) (v : ℕ → Multiset ℤ) (k r : ℕ) :
    layers p v k r = ∑ i ∈ range (r+1), (p^(r-i)).totient • v (k+i) := by
  induction r generalizing k with
  | zero => simp [layers]
  | succ r ih =>
    rw [Finset.sum_range_succ', layers, ih, Nat.sub_zero, Nat.totient_prime_pow_succ hp]
    simp [mul_comm, add_comm, add_left_comm]

private theorem block_sum (p a : ℕ) (hp : p.Prime) (v : ℕ → ℤ) :
    block p a v = ∑ i ∈ range (a+1), (p^(a-i)).totient • ({v i} : Multiset ℤ) := by
  have stack (k r : ℕ) : layers p (fun i => {v i}) k r = {v (k+r)} + nontrivial p v k r := by
    induction r generalizing k with
    | zero => simp [nontrivial, layers]
    | succ r ih =>
      simp [layers, ih, nontrivial,
        add_comm, add_left_comm]
  simpa [stack, block] using layers_sum p hp (fun i => {v i}) 0 a

private theorem ordinary_eq_chart (p a q b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hc : p.Coprime q) (D : Finset ℕ) (hD : D ⊆ (p^a*q^b).properDivisors) :
    ordinarySpectrum (p^a*q^b) D = spectrum p a q b (gridOf p a q b D) := by
  have hD' := hD.trans Nat.properDivisors_subset_divisors
  rw [grouped _ (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)) _ hD',
    sum_divisors_chart p a q b hp hq hc, spectrum, layers_sum q hq]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.zero_add, block_sum p a hp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i≤a := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  have hj' : j≤b := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  rw [div_chart p a q b i j hp.ne_zero hq.ne_zero hi' hj',
    Nat.totient_mul (hc.pow _ _), lookup_value p a q b hp hq hc D hD' i j hi' hj',
    ← mul_smul, mul_comm]

private theorem chart_divisor (p a q b : ℕ) (hp : p.Prime) (hq : q.Prime)
    {d : ℕ} (hd : d ∈ (p^a*q^b).divisors) : ∃ i ≤ a, ∃ j ≤ b, d = p^i*q^j := by
  classical
  rw [Nat.divisors_mul, Finset.mem_mul] at hd
  obtain ⟨x, hx, y, hy, rfl⟩ := hd
  obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow hp a).mp hx
  obtain ⟨j, hj, rfl⟩ := (Nat.mem_divisors_prime_pow hq b).mp hy
  exact ⟨i, hi, j, hj, rfl⟩

private theorem ordinary_injective_odd (p a q b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hodd : 3 ≤ q) (D E : Finset ℕ)
    (hD : D ⊆ (p^a*q^b).properDivisors) (hE : E ⊆ (p^a*q^b).properDivisors)
    (hs : ordinarySpectrum (p^a*q^b) D = ordinarySpectrum (p^a*q^b) E) : D=E := by
  have hc := (Nat.coprime_primes hp hq).mpr hne
  rw [ordinary_eq_chart p a q b hp hq hc D hD, ordinary_eq_chart p a q b hp hq hc E hE] at hs
  have eq := two_prime_powers p a q b hp hq hne hodd _ _
    (grid_symbol p a q b D hD) (grid_symbol p a q b E hE) hs
  ext d
  by_cases hd : d ∈ (p^a*q^b).divisors
  · have dv := Nat.mem_divisors.mp hd
    obtain ⟨i, hi, j, hj, he⟩ := chart_divisor p a q b hp hq
      (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dv.1, dv.2⟩)
    have same := congrFun (congrFun eq j) i
    simp only [gridOf, hi, hj, true_and, ← he, Nat.div_div_self dv.1 dv.2] at same
    split_ifs at same <;> simp_all
  · exact iff_of_false (fun h => hd (Nat.properDivisors_subset_divisors (hD h)))
      (fun h => hd (Nat.properDivisors_subset_divisors (hE h)))

/-- So's implication for the usual divisor sets and the n individual frequency
indices, with no ordering or separation restriction on the distinct primes. -/
theorem so_two_primes (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (D E : Finset ℕ) (hD : D ⊆ (p^a*q^b).properDivisors)
    (hE : E ⊆ (p^a*q^b).properDivisors)
    (hs : ordinarySpectrum (p^a*q^b) D = ordinarySpectrum (p^a*q^b) E) : D=E := by
  by_cases odd : 3 ≤ q
  · exact ordinary_injective_odd p a q b hp hq hne odd D E hD hE hs
  · have hp3 : 3 ≤ p := by have := hp.two_le; have := hq.two_le; omega
    rw [Nat.mul_comm (p^a) (q^b)] at hD hE hs
    exact ordinary_injective_odd q b p a hq hp hne.symm hp3 D E hD hE hs

#print axioms so_two_primes
end SoCirculant
