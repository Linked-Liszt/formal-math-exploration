import Mathlib

/-!
Standalone extensions of So's spectral uniqueness theorem. The first part reuses
the arithmetic and valuation lemmas from Check.lean. The ordinary-spectrum bridge
and reconstruction use three prime-power factors. The public results start at
`so_three_of_selected_rows`. The binary case `so_four_pq` uses an additional
singleton character and a parity fold.
-/
namespace SoThree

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

/-- Remaining second-factor frequencies, starting at valuation h. -/
def layers (q : ℕ) (v : ℕ → Multiset ℤ) (h : ℕ) : ℕ → Multiset ℤ
  | 0 => v h
  | r+1 => ((q-1)*q^r) • v h + layers q v (h+1) r

private theorem weight_add (p r : ℕ) (hp : 1 ≤ p) :
    (p-1)*p^r + p^r = p^(r+1) := by
  rw [pow_succ, mul_comm (p^r) p]
  calc
    _ = (p-1+1)*p^r := by ring
    _ = _ := by rw [Nat.sub_add_cancel hp]

private theorem folded (q : ℕ) (hq : 1 ≤ q) (v : ℕ → Multiset ℤ) (g : ℤ → ℤ)
    (base : Multiset ℤ) (k r : ℕ) (he : ∀ i ≥ k, (v i).map g = base) :
    (layers q v k r).map g = q^r • base := by
  induction r generalizing k with
  | zero => simpa [layers] using he k le_rfl
  | succ r ih =>
    simp only [layers, Multiset.map_add, Multiset.map_nsmul, he k le_rfl,
      ih (k+1) (by intro i hi; exact he i (by omega)), ← add_smul, weight_add q r hq]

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

private theorem layers_sum (p : ℕ) (hp : p.Prime) (v : ℕ → Multiset ℤ) (k r : ℕ) :
    layers p v k r = ∑ i ∈ range (r+1), (p^(r-i)).totient • v (k+i) := by
  induction r generalizing k with
  | zero => simp [layers]
  | succ r ih =>
    rw [Finset.sum_range_succ', layers, ih, Nat.sub_zero, Nat.totient_prime_pow_succ hp]
    simp [mul_comm, add_comm, add_left_comm]

private theorem chart_divisor (p a q b : ℕ) (hp : p.Prime) (hq : q.Prime)
    {d : ℕ} (hd : d ∈ (p^a*q^b).divisors) : ∃ i ≤ a, ∃ j ≤ b, d = p^i*q^j := by
  classical
  rw [Nat.divisors_mul, Finset.mem_mul] at hd
  obtain ⟨x, hx, y, hy, rfl⟩ := hd
  obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow hp a).mp hx
  obtain ⟨j, hj, rfl⟩ := (Nat.mem_divisors_prime_pow hq b).mp hy
  exact ⟨i, hi, j, hj, rfl⟩


abbrev Cube := ℕ → Grid

def transform (p q r : ℕ) (f : Cube) (h j i : ℕ) : ℤ :=
  ray r (fun k => value p q (f k) j i) h

def histogram (p a q b : ℕ) (v : Grid) : Multiset ℤ :=
  ∑ j ∈ range (b+1), ∑ i ∈ range (a+1),
    ((p^(a-i)).totient * (q^(b-j)).totient) • {v j i}

/-- A sufficient condition on the base multiplicities alone. -/
def Labels (p a q b : ℕ) : Prop :=
  ∀ v w : Grid, v b a = w b a → histogram p a q b v = histogram p a q b w →
    ∀ j ≤ b, ∀ i ≤ a, v j i = w j i

/-- Row indices whose assigned values can be recovered after anchoring the degree. -/
def LabelsOn (p a q b : ℕ) (keep : ℕ → ℕ → Prop) : Prop :=
  ∀ v w : Grid, v b a = w b a → histogram p a q b v = histogram p a q b w →
    ∀ j ≤ b, ∀ i ≤ a, keep j i → v j i = w j i

def Ternary (a b : ℕ) (u : Grid) : Prop :=
  (∀ j i, |u j i| ≤ 1) ∧ (∀ j i, a < i ∨ b < j → u j i = 0)

/-- The observed base rows distinguish bounded signed digits modulo the peeling prime. -/
def Separates (p a q b r : ℕ) (keep : ℕ → ℕ → Prop) : Prop :=
  ∀ u v : Grid, Ternary a b u → Ternary a b v →
    (∀ j ≤ b, ∀ i ≤ a, keep j i → value p q u j i ≡ value p q v j i [ZMOD (r:ℤ)]) → u=v

private def bits (p a q b r c : ℕ) (D : Finset ℕ) : Cube := fun h j i =>
  if i ≤ a ∧ j ≤ b ∧ h ≤ c ∧ (p^a*q^b*r^c)/(p^i*q^j*r^h) ∈ D then 1 else 0

private theorem base_zero (p q j i : ℕ) : value p q (fun _ _ => 0) j i = 0 := by
  simp [value, ray_zero]

private theorem base_sub (p q j i : ℕ) (f g : Grid) :
    value p q (fun y x => f y x-g y x) j i = value p q f j i - value p q g j i := by
  simp [value, ray_sub]

private theorem next_digit (p q r : ℕ) (f : Cube) (h j i : ℕ) :
    transform p q r f h j i =
    (if h=0 then 0 else transform p q r f (h-1) j i) +
      (r:ℤ)^h * value p q (fun y x => f h y x - f (h+1) y x) j i := by
  cases h with
  | zero => simp [transform, ray, accum, base_sub]
  | succ h => simp [transform, ray_step, base_sub]

private theorem stable3 (p q r : ℕ) (f : Cube) (h k j i : ℕ) (hk : h ≤ k) :
    transform p q r f k j i ≡ transform p q r f h j i [ZMOD (r:ℤ)^(h+1)] := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    apply Int.ModEq.trans _ ih
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, next_digit p q r f (k+1)]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (r:ℤ) (by omega)) _

private theorem hist_congr {p a q b} {v w : Grid}
    (e : ∀ j ≤ b, ∀ i ≤ a, v j i = w j i) : histogram p a q b v = histogram p a q b w := by
  unfold histogram
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [e j (mem_range_succ_iff.mp hj) i (mem_range_succ_iff.mp hi)]

private theorem hist_map (p a q b : ℕ) (f : ℤ → ℤ) (v : Grid) :
    (histogram p a q b v).map f = histogram p a q b (fun j i => f (v j i)) := by
  let F : Multiset ℤ →+ Multiset ℤ :=
    ⟨⟨Multiset.map f, rfl⟩, fun x y => Multiset.map_add ..⟩
  change F _ = _
  have unit (x : ℤ) : F {x} = {f x} := rfl
  simp only [histogram, map_sum, map_nsmul, unit]

private def stack (p a q b r : ℕ) (f : Cube) (h len : ℕ) :=
  layers r (fun k => histogram p a q b (transform p q r f k)) h len

private theorem residues (p a q b r : ℕ) (hr : 0 < r) {keep} (hl : LabelsOn p a q b keep)
    (f g : Cube) (h len : ℕ) (he : stack p a q b r f h len = stack p a q b r g h len)
    (hd : transform p q r f (h+len) b a = transform p q r g (h+len) b a) :
    ∀ j ≤ b, ∀ i ≤ a, keep j i → transform p q r f h j i ≡ transform p q r g h j i [ZMOD (r:ℤ)^(h+1)] := by
  let F := fun x : ℤ => x % (r:ℤ)^(h+1)
  have fold (u : Cube) :
      (stack p a q b r u h len).map F =
      r^len • histogram p a q b (fun j i => F (transform p q r u h j i)) := by
    apply folded r hr
    intro k hk
    rw [hist_map]
    exact hist_congr (fun j _ i _ => (stable3 p q r u h k j i hk).eq)
  have hm := congrArg (Multiset.map F) he
  rw [fold, fold] at hm
  exact hl _ _ ((stable3 p q r f h (h+len) b a (by omega)).symm.trans
    (hd ▸ stable3 p q r g h (h+len) b a (by omega))) ((nsmul_right_injective
      (pow_ne_zero len hr.ne')) hm)

private def Bounded (a b c : ℕ) (f : Cube) : Prop :=
  (∀ k j i, 0 ≤ f k j i ∧ f k j i ≤ 1) ∧
  (∀ k j i, a < i ∨ b < j ∨ c < k → f k j i = 0)

private theorem bits_bounded (p a q b r c : ℕ) (D : Finset ℕ) :
    Bounded a b c (bits p a q b r c D) := by
  constructor
  · intro k j i; unfold bits; split <;> omega
  · intro k j i h; unfold bits; split_ifs <;> omega

private theorem all_separate (p a q b r : ℕ) [Fact r.Prime] (hr : 3 ≤ r)
    (hp' : (p:ZMod r) ≠ 0) (hq' : (q:ZMod r) ≠ 0) :
    Separates p a q b r (fun _ _ => True) := by
  intro u v hu hv digit
  have rz (w : Grid) (hw : Ternary a b w) (i) : ray p (w (b+1)) i = 0 := by
    rw [show w (b+1) = fun _ => 0 from funext fun i => hw.2 _ _ (by omega), ray_zero]
  have inner (i) (hi : i≤a) := recover_base q b r hq' _ _ (rz u hu i) (rz v hv i)
    (fun j hj => digit j hj i hi trivial)
  funext j i
  by_cases e : i≤a ∧ j≤b
  · have dvd := (recover_base p a r hp' _ _ (hu.2 j (a+1) (by omega))
        (hv.2 j (a+1) (by omega)) (fun i hi => inner i hi j e.2) i e.1).dvd
    have sz : |v j i-u j i| < (r:ℤ) := by
      have := abs_le.mp (hu.1 j i); have := abs_le.mp (hv.1 j i)
      rw [abs_lt]; omega
    have := Int.eq_zero_of_abs_lt_dvd dvd sz
    omega
  · rw [hu.2 j i (by omega), hv.2 j i (by omega)]

private theorem recover (p a q b r c : ℕ) (hr : 0 < r) {keep}
    (hl : LabelsOn p a q b keep) (sep : Separates p a q b r keep) (f g : Cube) (hf : Bounded a b c f) (hg : Bounded a b c g)
    (hd : transform p q r f c b a = transform p q r g c b a)
    (len h : ℕ) (endpt : h+len=c)
    (he : stack p a q b r f h len = stack p a q b r g h len)
    (prev : ∀ j ≤ b, ∀ i ≤ a, h≠0 → transform p q r f (h-1) j i = transform p q r g (h-1) j i) :
    ∀ k, h≤k → k≤c → ∀ j ≤ b, ∀ i ≤ a, f k j i = g k j i := by
  induction len generalizing h with
  | _ =>
    have labels := residues p a q b r (by omega) hl f g h _ he (endpt ▸ hd)
    let diff (u : Cube) : Grid := fun j i => u h j i - u (h+1) j i
    have digit (j) (hj : j≤b) (i) (hi : i≤a) (selected : keep j i) :
        value p q (diff f) j i ≡ value p q (diff g) j i [ZMOD (r:ℤ)] := by
      have e := labels j hj i hi selected
      rw [next_digit, next_digit p q r g] at e
      have pe : (if h=0 then 0 else transform p q r f (h-1) j i) =
                (if h=0 then 0 else transform p q r g (h-1) j i) := by
        split <;> simp_all
      rw [pe, pow_succ] at e
      exact Int.ModEq.mul_left_cancel' (by positivity : (r:ℤ)^h ≠ 0) (Int.ModEq.add_left_cancel' _ e)
    have tern (u : Cube) (hu : Bounded a b c u) : Ternary a b (diff u) := by
      constructor
      · intro j i; have := hu.1 h j i; have := hu.1 (h+1) j i
        dsimp [diff]; rw [abs_le]; omega
      · intro j i e
        simp [diff, hu.2 _ _ _ (show a < i ∨ b < j ∨ c < h from by omega),
          hu.2 _ _ _ (show a < i ∨ b < j ∨ c < h+1 from by omega)]
    have de := sep _ _ (tern f hf) (tern g hg) digit
    have ev (j) (hj : j≤b) (i) (hi : i≤a) : transform p q r f h j i = transform p q r g h j i := by
      rw [next_digit, next_digit p q r g]
      change _ + _ * value p q (diff f) j i = _ + _ * value p q (diff g) j i
      rw [de]
      split <;> simp_all
    have d (j i) := congrFun (congrFun de j) i
    dsimp [diff] at d
    first
    | intro k hk hk' j _ i _; have eq : k=h := by omega
      simpa [eq, hf.2 (h+1) j i (by omega), hg.2 (h+1) j i (by omega)] using d j i
    | rename_i l ih
      have bl := hist_congr (p := p) (q := q) ev
      unfold stack at he
      simp only [layers, bl] at he
      have recur := ih (h+1) (by omega) (add_left_cancel he)
        (by intro j hj i hi _; simpa using ev j hj i hi)
      intro k hk hk' j hj i hi
      by_cases eq : k=h
      · subst k; have e := d j i
        rw [recur (h+1) le_rfl (by omega) j hj i hi] at e
        exact sub_left_inj.mp e
      · exact recur k (by omega) hk' j hj i hi

private theorem greatest (p a q b r c : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (f : Cube) (hf : Bounded a b c f) :
    IsGreatest {x | x ∈ stack p a q b r f 0 c} (transform p q r f c b a) := by
  constructor
  · apply mem_last
    simp only [histogram, Multiset.mem_sum]
    exact ⟨b, by simp, a, by simp, by simp⟩
  · intro x hx
    obtain ⟨h, _, hh, mem⟩ := mem_layers _ _ 0 c hx
    simp only [histogram, Multiset.mem_sum, mem_range_succ_iff] at mem
    obtain ⟨j, hj, i, hi, hx⟩ := mem
    rw [Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul hx)]
    apply (le_abs_self _).trans
    apply ray_bound r hr c h (by omega)
    · intro k
      apply ray_bound q hq b j hj
      · intro l
        apply ray_bound p hp a i hi
        · intro t; rw [abs_of_nonneg (hf.1 k l t).1]
        · exact hf.2 _ _ _ (by omega)
      · rw [show f k (b+1) = fun _ => 0 from funext fun i => hf.2 _ _ _ (by omega), ray_zero]
    · rw [show f (c+1) = fun _ _ => 0 from funext fun j => funext fun i => hf.2 _ _ _ (by omega)]
      exact base_zero p q b a

private theorem chart3 {A} [AddCommMonoid A] (p a q b r c : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p.Coprime q)
    (hpr : p.Coprime r) (hqr : q.Coprime r) (F : ℕ → A) :
    ∑ d ∈ (p^a*q^b*r^c).divisors, F d =
    ∑ k ∈ range (c+1), ∑ j ∈ range (b+1), ∑ i ∈ range (a+1), F (p^i*q^j*r^k) := by
  have hc := (hpr.pow a c).mul_left (hqr.pow b c)
  rw [hc.divisors_mul, sum_map]
  change (∑ z ∈ ((p^a*q^b).divisors ×ˢ (r^c).divisors).attach, F (z.val.1*z.val.2)) = _
  rw [sum_attach _ (fun z : ℕ × ℕ => F (z.1*z.2)), sum_product, sum_comm,
    Nat.sum_divisors_prime_pow hr]
  exact sum_congr rfl fun k _ => sum_divisors_chart p a q b hp hq hpq _

private theorem coeff3 (p q r h j i u v w : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    ramanujanSum (p^u*q^v*r^w) (p^i*q^j*r^h) =
    localCoeff r h w * (localCoeff q j v * localCoeff p i u) := by
  have lc (x l e t : ℕ) (hx : x.Prime) (ht : x.Coprime t) :
      ramanujanSum (x^e) (x^l*t) = localCoeff x l e := by
    simpa using ram_local x t l 1 e hx ht
  rw [ram_mul _ _ _ ((hpr.pow u w).mul_left (hqr.pow v w)), ram_mul _ _ _ (hpq.pow u v)]
  have P := lc p i u (q^j*r^h) hp ((hpq.pow_right j).mul_right (hpr.pow_right h))
  have Q := lc q j v (p^i*r^h) hq ((hpq.symm.pow_right i).mul_right (hqr.pow_right h))
  have R := lc r h w (p^i*q^j) hr ((hpr.symm.pow_right i).mul_right (hqr.symm.pow_right j))
  rw [← P, ← Q, ← R]
  ac_rfl

private theorem lookup (p a q b r c : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (D : Finset ℕ) (hD : D ⊆ (p^a*q^b*r^c).divisors) (h j i : ℕ)
    (hh : h ≤ c) (hj : j ≤ b) (hi : i ≤ a) :
    ∑ d ∈ D, ramanujanSum ((p^a*q^b*r^c)/d) (p^i*q^j*r^h) =
    transform p q r (bits p a q b r c D) h j i := by
  rw [sum_orders _ _ hD (fun t => ramanujanSum t (p^i*q^j*r^h)),
    chart3 p a q b r c hp hq hr hpq hpr hqr]
  unfold transform
  rw [local_expand r c h hh _ (by
    have : bits p a q b r c D (c+1) = fun _ _ => 0 := by funext l x; simp [bits]
    rw [this, base_zero])]
  apply sum_congr rfl; intro w hw
  unfold value
  rw [local_expand q b j hj _ (by
    have : bits p a q b r c D w (b+1) = fun _ => 0 := by funext x; simp [bits]
    rw [this, ray_zero]), mul_sum]
  apply sum_congr rfl; intro v hv
  rw [local_expand p a i hi _ (by simp [bits]), mul_sum, mul_sum]
  apply sum_congr rfl; intro u hu
  rw [coeff3 p q r h j i u v w hp hq hr hpq hpr hqr]
  simp only [mem_range_succ_iff] at hw hv hu
  simp [bits, hw, hv, hu]

private theorem bridge (p a q b r c : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (D : Finset ℕ) (hD : D ⊆ (p^a*q^b*r^c).properDivisors) :
    ordinarySpectrum (p^a*q^b*r^c) D = stack p a q b r (bits p a q b r c D) 0 c := by
  have pp := hp.pos; have qp := hq.pos; have rp := hr.pos
  have hd := hD.trans Nat.properDivisors_subset_divisors
  rw [grouped _ (by positivity) _ hd, chart3 p a q b r c hp hq hr hpq hpr hqr, stack, layers_sum r hr]
  apply sum_congr rfl; intro k hk
  simp only [histogram, Nat.zero_add, smul_sum]
  apply sum_congr rfl; intro j hj
  apply sum_congr rfl; intro i hi
  simp only [mem_range_succ_iff] at hk hj hi
  have factor (x a u : ℕ) (hu : u≤a) : x^(a-u)*x^u=x^a := by rw [← pow_add, Nat.sub_add_cancel hu]
  have eq : (p^a*q^b*r^c)/(p^i*q^j*r^k) = p^(a-i)*q^(b-j)*r^(c-k) := by
    apply Nat.div_eq_of_eq_mul_left (by positivity)
    rw [← factor p a i hi, ← factor q b j hj, ← factor r c k hk]
    ring_nf
  rw [eq, Nat.totient_mul ((hpr.pow _ _).mul_left (hqr.pow _ _)), Nat.totient_mul (hpq.pow _ _),
    lookup p a q b r c hp hq hr hpq hpr hqr D hd k j i hk hj hi, ← mul_smul, mul_comm]

private theorem bits_ext (p a q b r c : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (D E : Finset ℕ) (hD : D ⊆ (p^a*q^b*r^c).properDivisors) (hE : E ⊆ (p^a*q^b*r^c).properDivisors)
    (each : ∀ k, 0 ≤ k → k ≤ c → ∀ j ≤ b, ∀ i ≤ a,
      bits p a q b r c D k j i = bits p a q b r c E k j i) : D=E := by
  ext d
  by_cases hd : d ∈ (p^a*q^b*r^c).divisors
  · have dv := Nat.mem_divisors.mp hd
    have hm := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dv.1, dv.2⟩
    rw [Nat.divisors_mul, Finset.mem_mul] at hm
    obtain ⟨s, hs, t, ht, eq⟩ := hm
    obtain ⟨i, hi, j, hj, rfl⟩ := chart_divisor p a q b hp hq hs
    obtain ⟨k, hk, rfl⟩ := (Nat.mem_divisors_prime_pow hr c).mp ht
    have same := each k (by omega) hk j hj i hi
    simp only [bits, hi, hj, hk, true_and, eq, Nat.div_div_self dv.1 dv.2] at same
    split_ifs at same <;> simp_all
  · exact iff_of_false (fun h => hd (Nat.properDivisors_subset_divisors (hD h)))
      (fun h => hd (Nat.properDivisors_subset_divisors (hE h)))

/-- Identifiable base rows suffice when their transform separates ternary digits. -/
theorem so_three_of_selected_rows (p q r a b c : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {keep} (hl : LabelsOn p a q b keep)
    (sep : Separates p a q b r keep) (D E : Finset ℕ)
    (hD : D ⊆ (p^a*q^b*r^c).properDivisors) (hE : E ⊆ (p^a*q^b*r^c).properDivisors)
    (hs : ordinarySpectrum (p^a*q^b*r^c) D = ordinarySpectrum (p^a*q^b*r^c) E) : D=E := by
  have pq := (Nat.coprime_primes hp hq).mpr hpq
  have pr := (Nat.coprime_primes hp hr).mpr hpr
  have qr' := (Nat.coprime_primes hq hr).mpr hqr
  rw [bridge p a q b r c hp hq hr pq pr qr' D hD, bridge p a q b r c hp hq hr pq pr qr' E hE] at hs
  have maxs (A : Finset ℕ) := greatest p a q b r c hp.two_le hq.two_le hr.two_le _ (bits_bounded p a q b r c A)
  have hdg := maxs D
  rw [hs] at hdg
  have each := recover p a q b r c hr.pos hl sep _ _
    (bits_bounded p a q b r c D) (bits_bounded p a q b r c E) (hdg.unique (maxs E)) c 0 (by omega) hs (by simp)
  exact bits_ext p a q b r c hp hq hr D E hD hE each

#print axioms so_three_of_selected_rows

/-- Three arbitrary prime powers with identifiable base multiplicities. -/
theorem so_three_of_labels (p q r a b c : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hodd : 3 ≤ r)
    (hl : Labels p a q b) (D E : Finset ℕ)
    (hD : D ⊆ (p^a*q^b*r^c).properDivisors) (hE : E ⊆ (p^a*q^b*r^c).properDivisors)
    (hs : ordinarySpectrum (p^a*q^b*r^c) D = ordinarySpectrum (p^a*q^b*r^c) E) : D=E := by
  let _ : Fact r.Prime := ⟨hr⟩
  have nonzero (x : ℕ) (hx : x.Prime) (hne : x≠r) : (x:ZMod r) ≠ 0 := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hr hx).mp ((ZMod.natCast_eq_zero_iff ..).mp h)).symm
  exact so_three_of_selected_rows p q r a b c hp hq hr hpq hpr hqr
    (keep := fun _ _ => True) (fun v w anchor eq j hj i hi _ => hl v w anchor eq j hj i hi)
    (all_separate p a q b r hodd (nonzero p hp hpr) (nonzero q hq hqr)) D E hD hE hs

#print axioms so_three_of_labels

private theorem four (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (v : Grid) :
    histogram p 1 q 1 v =
    {v 1 1} + (((p-1)*(q-1)) • {v 0 0} + ((q-1) • {v 0 1} + (p-1) • {v 1 0})) := by
  simp [histogram, sum_range_succ, Nat.totient_prime hp, Nat.totient_prime hq, add_comm,
    add_assoc]

/-- Signed base-p shell digits must be identifiable from their weighted sum modulo r. -/
def AxisDigits (p a r : ℕ) : Prop :=
  ∀ u v : ℕ → ℤ, (∀ i, |u i| ≤ 1) → (∀ i, |v i| ≤ 1) →
    u (a+1)=0 → v (a+1)=0 → ray p u a ≡ ray p v a [ZMOD (r:ℤ)] →
    ∀ i ≤ a, u i = v i

private theorem parity_labels (q b : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) :
    LabelsOn 2 1 q b (fun j _ => j=b) := by
  intro v w anchor eq
  let low (u : Grid) := ∑ j ∈ range b, ∑ i ∈ range 2,
    ((2^(1-i)).totient * (q^(b-j)).totient) • ({u j i} : Multiset ℤ)
  have splitHist (u : Grid) :
      histogram 2 1 q b u = low u + {u b 0} + {u b 1} := by
    simp only [histogram, sum_range_succ _ b, Nat.sub_self, pow_zero, Nat.totient_one, mul_one]
    simp [low, sum_range_succ, add_assoc]
  rw [splitHist, splitHist, anchor] at eq
  have e := add_right_cancel eq
  have dvd (u : Grid) (z : ℤ) : q-1 ∣ (low u).count z := by
    let C : Multiset ℤ →+ ℕ := ⟨⟨Multiset.count z, rfl⟩, fun _ _ => Multiset.count_add ..⟩
    change q-1 ∣ C _
    simp only [low, map_sum, map_nsmul, nsmul_eq_mul]
    apply dvd_sum; intro j hj; apply dvd_sum; intro i _
    have pos : 0 < b-j := Nat.sub_pos_of_lt (mem_range.mp hj)
    obtain ⟨l, he⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [he, Nat.totient_prime_pow_succ hq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
  intro j hj i hi ha
  change j=b at ha
  subst j
  interval_cases i
  · by_contra ne
    obtain ⟨x, hx⟩ := dvd v (v b 0)
    obtain ⟨y, hy⟩ := dvd w (v b 0)
    have hc := congrArg (Multiset.count (v b 0)) e
    simp [Multiset.count_add, ne, hx, hy] at hc
    have lm := congrArg (· % (q-1)) hc
    simp [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < q-1 by omega)] at lm
  · exact anchor

private theorem ray_add (p : ℕ) (f g : ℕ → ℤ) (h : ℕ) :
    ray p (fun i => f i + g i) h = ray p f h + ray p g h := by
  induction h with
  | zero => simp [ray, accum]; ring
  | succ h ih => simp only [ray_step, ih]; ring

private theorem parity_separates (q b r : ℕ) [Fact r.Prime] (hr : 3 ≤ r)
    (safe : AxisDigits q b r) : Separates 2 1 q b r (fun j _ => j=b) := by
  intro u v hu hv eq
  let col (u : Grid) (i : ℕ) := ray q (fun j => u j i) b
  have val0 (x : Grid) : value 2 q x b 0 = col x 0-col x 1 := by
    change ray q (fun j => ray 2 (x j) 0) b = _
    simpa [ray, accum, col] using ray_sub q (fun j => x j 0) (fun j => x j 1) b
  have val1 (x : Grid) (hx : Ternary 1 b x) : value 2 q x b 1 = col x 0+col x 1 := by
    have hz (j) : x j 2 = 0 := hx.2 _ _ (by omega)
    change ray q (fun j => ray 2 (x j) 1) b = _
    simpa [ray, accum, col, hz] using ray_add q (fun j => x j 0) (fun j => x j 1) b
  have e0 := eq b le_rfl 0 (by decide) rfl
  have e1 := eq b le_rfl 1 le_rfl rfl
  rw [val0, val0] at e0; rw [val1 u hu, val1 v hv] at e1
  have two : (2:ZMod r) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ):ZMod r) ≠ 0 from fun h =>
      (not_le_of_gt (show 2 < r by omega))
        (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff ..).mp h)))
  have a := (ZMod.intCast_eq_intCast_iff ..).mpr e0
  have b' := (ZMod.intCast_eq_intCast_iff ..).mpr e1
  push_cast at a b'
  have same (i : ℕ) (hi : i≤1) : col u i ≡ col v i [ZMOD (r:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    apply mul_left_cancel₀ two
    interval_cases i
    · linear_combination a + b'
    · linear_combination b' - a
  funext j i
  by_cases e : i≤1 ∧ j≤b
  · exact safe _ _ (fun j => hu.1 j i) (fun j => hv.1 j i) (hu.2 _ _ (by omega))
      (hv.2 _ _ (by omega)) (same i e.1) j e.2
  · rw [hu.2 _ _ (by omega), hv.2 _ _ (by omega)]

/-- A three-prime family allowing repeated nontrivial base multiplicities. -/
theorem so_twice_prime_powers (q r b c : ℕ) (hq : q.Prime) (hr : r.Prime)
    (hq3 : 3 ≤ q) (hr3 : 3 ≤ r) (hne : q ≠ r) (safe : AxisDigits q b r)
    (D E : Finset ℕ) (hD : D ⊆ (2*q^b*r^c).properDivisors) (hE : E ⊆ (2*q^b*r^c).properDivisors)
    (hs : ordinarySpectrum (2*q^b*r^c) D = ordinarySpectrum (2*q^b*r^c) E) : D=E := by
  let _ : Fact r.Prime := ⟨hr⟩
  apply so_three_of_selected_rows 2 q r 1 b c Nat.prime_two hq hr (by omega) (by omega) hne
    (parity_labels q b hq hq3) (parity_separates q b r hr3 safe) D E
  all_goals simpa

#print axioms so_twice_prime_powers

/-- An explicit infinite family with two repeated prime factors (for c ≥ 2). -/
theorem so_242_mul_31_pow (c : ℕ) (D E : Finset ℕ)
    (hD : D ⊆ (242*31^c).properDivisors) (hE : E ⊆ (242*31^c).properDivisors)
    (hs : ordinarySpectrum (242*31^c) D = ordinarySpectrum (242*31^c) E) : D=E := by
  apply so_twice_prime_powers 11 31 2 c (by decide) (by decide) (by decide) (by decide)
    (by decide) _ D E hD hE hs
  intro u v hu hv zu zv eq i hi
  have x (k) : -2 ≤ u k - v k ∧ u k - v k ≤ 2 := by
    have := abs_le.mp (hu k); have := abs_le.mp (hv k); omega
  have key : (u 0-v 0 + 10*(u 1-v 1) + 110*(u 2-v 2)) % 31 = 0 := by
    change u 3=0 at zu; change v 3=0 at zv
    simp [ray, accum, zu, zv, Int.ModEq] at eq
    omega
  have kernel (a b d : ℤ) (ha : -2≤a ∧ a≤2) (hb : -2≤b ∧ b≤2)
      (hd : -2≤d ∧ d≤2) (e : (a+10*b+110*d)%31=0) : a=0 ∧ b=0 ∧ d=0 := by
    obtain ⟨_, _⟩ := hd; obtain ⟨_, _⟩ := hb
    interval_cases d <;> interval_cases b <;> omega
  have H := kernel _ _ _ (x 0) (x 1) (x 2) key
  interval_cases i <;> omega

#print axioms so_242_mul_31_pow

private theorem stack_card {q N : ℕ} (hq : 1 ≤ q) (v : ℕ → Multiset ℤ)
    (hv : ∀ j, (v j).card = N) (h len : ℕ) : (layers q v h len).card = q^len*N := by
  induction len generalizing h with
  | zero => simp [layers,hv]
  | succ l ih =>
    simp only [layers, Multiset.card_add, Multiset.card_nsmul, hv, ih, ← Nat.add_mul, weight_add q l hq]

private theorem separated_blocks {q N : ℕ} (hq : 1 ≤ q) (gap : N < q-1)
    (v w : ℕ → Multiset ℤ) (hv : ∀ i, (v i).card=N) (hw : ∀ i, (w i).card=N)
    (h len : ℕ) (eq : layers q v h len = layers q w h len) :
    ∀ i, h ≤ i → i ≤ h+len → v i = w i := by
  induction len generalizing h with
  | zero =>
    intro i hi hi'; have : i=h := by omega
    simpa [this,layers] using eq
  | succ l ih =>
    let W := (q-1)*q^l
    have small (u : ℕ → Multiset ℤ) (hu : ∀ i, (u i).card=N) (z : ℤ) :
        (layers q u (h+1) l).count z < W := by
      apply (Multiset.count_le_card ..).trans_lt
      rw [stack_card hq u hu, mul_comm]
      exact Nat.mul_lt_mul_of_pos_right gap (pow_pos hq _)
    change W • v h + _ = W • w h + _ at eq
    have first : v h=w h := by
      ext z
      have counts := congrArg (Multiset.count z) eq
      simp only [Multiset.count_add, Multiset.count_nsmul] at counts
      have wp : 0 < W := lt_of_le_of_lt (Nat.zero_le _) (small v hv z)
      have div (u : ℕ → Multiset ℤ) (hu : ∀ i, (u i).card=N) :
          (W*(u h).count z + (layers q u (h+1) l).count z)/W = (u h).count z := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ wp, Nat.div_eq_of_lt (small u hu z), zero_add]
      rw [← div v hv, counts, div w hw]
    rw [first] at eq
    intro i hi hi'
    by_cases e : i=h
    · simpa [e] using first
    · exact ih (h+1) (add_left_cancel eq) i (by omega) (by omega)

private def row (p a : ℕ) (v : Grid) (j : ℕ) : Multiset ℤ :=
  layers p (fun i => {v j i}) 0 a

private theorem as_layers (p a q b : ℕ) (hp : p.Prime) (hq : q.Prime) (v : Grid) :
    histogram p a q b v = layers q (row p a v) 0 b := by
  rw [histogram, layers_sum q hq]
  apply sum_congr rfl; intro j hj
  simp only [row, layers_sum p hp, Nat.zero_add, smul_sum, ← mul_smul, mul_comm]

private theorem separated_labels (p a q b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (gap : p^a < q-1) (v w : Grid)
    (he : histogram p a q b v = histogram p a q b w) :
    ∀ j ≤ b, ∀ i ≤ a, v j i = w j i := by
  intro j hj i hi
  rw [as_layers _ _ _ _ hp hq, as_layers _ _ _ _ hp hq] at he
  have card (u : Grid) (k) : (row p a u k).card=p^a := by
    simpa [row] using stack_card (N := 1) hp.pos (fun i => {u k i}) (fun _ => rfl) 0 a
  have rj := separated_blocks hq.pos gap _ _ (card v) (card w) 0 b he j (by omega) (by omega)
  have e := separated_blocks (N := 1) hp.pos (by omega) _ _ (fun _ => rfl) (fun _ => rfl)
    0 a rj i (by omega) (by omega)
  simpa using e

/-- All three exponents are arbitrary. Only the two base primes have a separation
condition. In particular the peeling prime need not be the largest prime. -/
theorem so_three_separated_base (p q r a b c : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hr3 : 3 ≤ r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (gap : p^a < q-1) (D E : Finset ℕ)
    (hD : D ⊆ (p^a*q^b*r^c).properDivisors) (hE : E ⊆ (p^a*q^b*r^c).properDivisors)
    (hs : ordinarySpectrum (p^a*q^b*r^c) D = ordinarySpectrum (p^a*q^b*r^c) E) : D=E := by
  exact so_three_of_labels p q r a b c hp hq hr hpq hpr hqr hr3
    (fun v w _ => separated_labels p a q b hp hq hp3 gap v w) D E hD hE hs

#print axioms so_three_separated_base

private def Rect (u : Grid) := ∀ j i, 1 < i ∨ 1 < j → u j i = 0

private theorem base_add (p q j i : ℕ) (u v : Grid) :
    value p q (fun y x => u y x + v y x) j i = value p q u j i + value p q v j i := by
  simp [value, ray_add]

private theorem mod_two (p q : ℕ) (hp : (p:ZMod 2) ≠ 0) (hq : (q:ZMod 2) ≠ 0)
    (u v : Grid) (hu : Rect u) (hv : Rect v)
    (eq : ∀ j ≤ 1, ∀ i ≤ 1, value p q u j i ≡ value p q v j i [ZMOD 2]) :
    ∀ j i, u j i ≡ v j i [ZMOD 2] := by
  intro j i
  by_cases e : i≤1 ∧ j≤1
  · have rz (w : Grid) (hw : Rect w) (k) : ray p (w 2) k=0 := by
      rw [show w 2 = fun _ => 0 from funext fun i => hw _ _ (by omega), ray_zero]
    have inner (k) (hk : k≤1) := recover_base q 1 2 hq _ _ (rz u hu k) (rz v hv k)
      (fun j hj => eq j hj k hk)
    exact recover_base p 1 2 hp _ _ (hu j 2 (by omega)) (hv j 2 (by omega))
      (fun k hk => inner k hk j e.2) i e.1
  · rw [hu _ _ (by omega), hv _ _ (by omega)]

private theorem pq_gap (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p)
    (lt : p < q) : p < q-1 := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨l,hl⟩ := hq.odd_of_ne_two (by omega)
  omega

/-- Two distinct odd primes to the first power and a third odd prime to any power.
The third prime may lie on either side of the two base primes. -/
theorem so_odd_pq_prime_power (p q r c : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hr3 : 3 ≤ r) (hpr : p ≠ r) (hqr : q ≠ r)
    (D E : Finset ℕ) (hD : D ⊆ (p*q*r^c).properDivisors) (hE : E ⊆ (p*q*r^c).properDivisors)
    (hs : ordinarySpectrum (p*q*r^c) D = ordinarySpectrum (p*q*r^c) E) : D=E := by
  apply so_three_separated_base p q r 1 1 c hp hq hr hp3 hr3 hpq.ne hpr hqr
    (by simpa using pq_gap p q hp hq hp3 hpq) D E
  all_goals simpa

#print axioms so_odd_pq_prime_power

private theorem unpack {x y a b W : ℤ} (hx : 0 ≤ x ∧ x < W) (hy : 0 ≤ y ∧ y < W)
    (eq : x+W*a=y+W*b) : x=y ∧ a=b := by
  have rem := congrArg (· % W) eq
  simp [Int.add_emod, Int.emod_eq_of_lt hx.1 hx.2, Int.emod_eq_of_lt hy.1 hy.2] at rem
  exact ⟨rem, mul_left_cancel₀ (by omega : W ≠ 0) (add_left_cancel (rem ▸ eq))⟩

private theorem degree_bits (p q : ℕ) (hp3 : 3 ≤ p) (gap : p < q-1)
    (u v : Grid) (hu : Rect u) (hv : Rect v)
    (bu : ∀ j i, 0 ≤ u j i ∧ u j i ≤ 1) (bv : ∀ j i, 0 ≤ v j i ∧ v j i ≤ 1)
    (eq : value p q u 1 1 = value p q v 1 1) : u=v := by
  let rowSum (w : Grid) j := w j 0+((p:ℤ)-1)*w j 1
  have expand (w : Grid) (hw : Rect w) :
      value p q w 1 1 = rowSum w 0 + ((q:ℤ)-1)*rowSum w 1 := by
    simp [value,ray,accum,rowSum,hw _ 2 (by omega),hw 2 0 (by omega),hw 2 1 (by omega)]
  rw [expand u hu, expand v hv] at eq
  have bound (w : Grid) (bw : ∀ j i, 0 ≤ w j i ∧ w j i ≤ 1) (j) :
      0 ≤ rowSum w j ∧ rowSum w j < (q:ℤ)-1 := by
    have b0 := bw j 0; have b1 := bw j 1
    have alt : w j 1=0 ∨ w j 1=1 := by omega
    rcases alt with h|h <;> simp [rowSum,h] <;> omega
  have rows := unpack (bound u bu 0) (bound v bv 0) eq
  have entry (j) (hj : j≤1) : u j 0=v j 0 ∧ u j 1=v j 1 := by
    have rj : rowSum u j=rowSum v j := by interval_cases j <;> tauto
    have := bu j 0; have := bv j 0
    exact unpack (by omega) (by omega) rj
  funext j i
  by_cases e : i≤1 ∧ j≤1
  · have := entry j e.2
    have hi := e.1
    interval_cases i <;> tauto
  · rw [hu _ _ (by omega), hv _ _ (by omega)]

private theorem four_bands (p q : ℕ) (f : Cube) (hf : Bounded 1 1 2 f) (j i : ℕ) :
    transform p q 2 f 0 j i = value p q (f 0) j i - value p q (f 1) j i ∧
    transform p q 2 f 1 j i = value p q (f 0) j i + value p q (f 1) j i - 2*value p q (f 2) j i ∧
    transform p q 2 f 2 j i = value p q (f 0) j i + value p q (f 1) j i + 2*value p q (f 2) j i := by
  have hz : f 3 = fun _ _ => 0 := funext fun j => funext fun i => hf.2 _ _ _ (by omega)
  simp [transform,ray,accum,hz,base_zero]

private theorem stack_four (p q : ℕ) (f : Cube) :
    stack p 1 q 1 2 f 0 2 =
    2 • histogram p 1 q 1 (transform p q 2 f 0) +
    (histogram p 1 q 1 (transform p q 2 f 1) + histogram p 1 q 1 (transform p q 2 f 2)) := by
  simp [stack,layers]

private theorem four_recover (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (lt : p < q)
    (f g : Cube) (hf : Bounded 1 1 2 f) (hg : Bounded 1 1 2 g)
    (eq : stack p 1 q 1 2 f 0 2 = stack p 1 q 1 2 g 0 2) :
    ∀ k, k≤2 → ∀ j i, f k j i = g k j i := by
  have gap := pq_gap p q hp hq hp3 lt
  have labels := separated_labels p 1 q 1 hp hq hp3 (by simpa using gap)
  have rect (w : Cube) (hw : Bounded 1 1 2 w) (k) : Rect (w k) :=
    fun j i out => hw.2 k j i (by omega)
  have hp' : (p:ZMod 2) ≠ 0 := fun e => (by omega : p ≠ 2)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp ((ZMod.natCast_eq_zero_iff ..).mp e)).symm
  have hq' : (q:ZMod 2) ≠ 0 := fun e => (by omega : q ≠ 2)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp ((ZMod.natCast_eq_zero_iff ..).mp e)).symm
  have maxf := greatest p 1 q 1 2 2 hp.two_le hq.two_le (by decide) f hf
  rw [eq] at maxf
  have K := maxf.unique (greatest p 1 q 1 2 2 hp.two_le hq.two_le (by decide) g hg)
  have residues0 := residues p 1 q 1 2 (by decide) (keep := fun _ _ => True)
    (fun v w _ he j hj i hi _ => labels v w he j hj i hi) f g 0 2 eq K
  let delta (w : Cube) : Grid := fun j i => w 0 j i - w 1 j i
  let pairSum (w : Cube) : Grid := fun j i => w 0 j i + w 1 j i
  have dr (w : Cube) (hw : Bounded 1 1 2 w) : Rect (delta w) :=
    fun j i out => by simp [delta, rect w hw 0 j i out, rect w hw 1 j i out]
  have parity := mod_two p q hp' hq' (delta f) (delta g) (dr f hf) (dr g hg)
    (by intro j hj i hi
        simpa [delta, base_sub, (four_bands p q f hf j i).1, (four_bands p q g hg j i).1]
          using residues0 j hj i hi trivial)
  rw [stack_four, stack_four] at eq
  have top1 : transform p q 2 f 1 1 1 = transform p q 2 g 1 1 1 := by
    by_contra ne
    obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ := hq.odd_of_ne_two (by omega)
    let z := transform p q 2 f 1 1 1
    have parts (v : Grid) : ∃ k, (histogram p 1 q 1 v).count z =
        ({v 1 1} : Multiset ℤ).count z + 2*k := by
      rw [four p q hp hq, show p-1=2*a by omega, show q-1=2*b by omega]
      simp only [Multiset.count_add, Multiset.count_nsmul]
      refine ⟨2*a*b*({v 0 0} : Multiset ℤ).count z +
        b*({v 0 1} : Multiset ℤ).count z + a*({v 1 0} : Multiset ℤ).count z, ?_⟩
      ring
    have hc := congrArg (Multiset.count z) eq
    simp only [Multiset.count_add, Multiset.count_nsmul] at hc
    obtain ⟨A,hA⟩ := parts (transform p q 2 f 1)
    obtain ⟨B,hB⟩ := parts (transform p q 2 f 2)
    obtain ⟨C,hC⟩ := parts (transform p q 2 g 1)
    obtain ⟨D,hD⟩ := parts (transform p q 2 g 2)
    rw [hA,hB,hC,hD,K] at hc
    have nz : z ≠ transform p q 2 g 1 1 1 := ne
    have yes : z = transform p q 2 f 1 1 1 := rfl
    simp only [Multiset.count_singleton, ite_eq_left yes, ite_eq_right nz] at hc
    omega
  have F := four_bands p q f hf 1 1
  have G := four_bands p q g hg 1 1
  have k2 : f 2=g 2 := degree_bits p q hp3 gap _ _ (rect f hf 2) (rect g hg 2)
    (hf.1 2) (hg.1 2) (by linarith only [F.2.1,F.2.2,G.2.1,G.2.2,K,top1])
  have mass : value p q (pairSum f) 1 1 = value p q (pairSum g) 1 1 := by
    simp only [pairSum,base_add]; linarith only [F.2.1,F.2.2,G.2.1,G.2.2,K,top1]
  let half (w : Cube) : Grid := fun j i => pairSum w j i / 2
  have hrct (w : Cube) (hw : Bounded 1 1 2 w) : Rect (half w) :=
    fun j i out => by simp [half,pairSum,rect w hw 0 j i out,rect w hw 1 j i out]
  have hbound (w : Cube) (hw : Bounded 1 1 2 w) (j i) :
      0 ≤ half w j i ∧ half w j i ≤ 1 := by
    have := hw.1 0 j i; have := hw.1 1 j i
    dsimp [half,pairSum]; omega
  have diff (j i) : pairSum f j i - pairSum g j i =
      (half f j i-half g j i)+(half f j i-half g j i) := by
    have := (parity j i).eq
    dsimp [delta] at this
    dsimp [half,pairSum]; omega
  have mapDiff := congrArg (fun u => value p q u 1 1) (funext fun j => funext (diff j))
  simp only [base_sub,base_add,mass,sub_self] at mapDiff
  have eqHalf := degree_bits p q hp3 gap _ _ (hrct f hf) (hrct g hg)
    (hbound f hf) (hbound g hg) (by omega)
  have total : pairSum f = pairSum g := by
    funext j i; have := diff j i; rw [eqHalf] at this; omega
  have sums (j i) := congrArg (fun u => value p q u j i) total
  simp only [pairSum,base_add] at sums
  have upper (k) (hk : k=1 ∨ k=2) : transform p q 2 f k = transform p q 2 g k := by
    funext j i
    have X := four_bands p q f hf j i; have Y := four_bands p q g hg j i
    rcases hk with h|h <;> subst k
    · rw [X.2.1,Y.2.1,k2,sums]
    · rw [X.2.2,Y.2.2,k2,sums]
  rw [upper 1 (Or.inl rfl), upper 2 (Or.inr rfl)] at eq
  have low := labels _ _ ((nsmul_right_injective (by decide : 2 ≠ 0)) (add_right_cancel eq))
  have zeroth := mod_two p q hp' hq' _ _ (rect f hf 0) (rect g hg 0)
    (by intro j hj i hi
        apply congrArg (fun z : ℤ => z % 2)
        have e := low j hj i hi
        rw [(four_bands p q f hf j i).1,(four_bands p q g hg j i).1] at e
        linarith only [e, sums j i])
  intro k hk j i
  have e := (zeroth j i).eq
  have := hf.1 0 j i; have := hg.1 0 j i
  have s := congrFun (congrFun total j) i
  dsimp [pairSum] at s
  interval_cases k
  · omega
  · omega
  · rw [k2]

/-- The binary peeling prime with exponent two. -/
theorem so_four_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (lt : p < q)
    (D E : Finset ℕ) (hD : D ⊆ (4*p*q).properDivisors) (hE : E ⊆ (4*p*q).properDivisors)
    (hs : ordinarySpectrum (4*p*q) D = ordinarySpectrum (4*p*q) E) : D=E := by
  have form : 4*p*q=p^1*q^1*2^2 := by ring
  rw [form] at hD hE hs
  have pq := (Nat.coprime_primes hp hq).mpr lt.ne
  have p2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega : p≠2)
  have q2 := (Nat.coprime_primes hq Nat.prime_two).mpr (by omega : q≠2)
  rw [bridge p 1 q 1 2 2 hp hq Nat.prime_two pq p2 q2 D hD,
    bridge p 1 q 1 2 2 hp hq Nat.prime_two pq p2 q2 E hE] at hs
  have all := four_recover p q hp hq hp3 lt _ _ (bits_bounded p 1 q 1 2 2 D)
    (bits_bounded p 1 q 1 2 2 E) hs
  exact bits_ext p 1 q 1 2 2 hp hq Nat.prime_two D E hD hE fun k _ hk j _ i _ => all k hk j i

#print axioms so_four_pq
end SoThree
