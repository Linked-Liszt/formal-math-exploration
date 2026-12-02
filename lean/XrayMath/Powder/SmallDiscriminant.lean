import XrayMath.Powder.Targets

namespace XrayMath.Powder

/-- One square plus the binary Eisenstein norm. -/
def eisensteinTernary (x y z : ℤ) := x^2-x*y+y^2+z^2

/- A superbase has four vectors summing to zero. Its six edge weights are
the negatives of their pairwise products for the doubled Gram matrix.
The cofactor of its Laplacian is the spanning-tree polynomial. -/
private structure Net where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

private def trees {R : Type*} [CommSemiring R] (a b c d e f : R) :=
  a*b*c + a*b*e + a*b*f + a*c*d + a*c*f + a*d*e + a*d*f + a*e*f + b*c*d + b*c*e + b*d*e + b*d*f + b*e*f + c*d*e + c*d*f + c*e*f

private def Net.disc (g : Net) := trees g.a g.b g.c g.d g.e g.f
private def Net.cost (g : Net) := g.a+g.b+g.c+g.d+g.e+g.f
private def Net.val (g : Net) (x y z t : ℤ) :=
  g.a*(x-y)^2 + g.b*(x-z)^2 + g.c*(x-t)^2 +
  g.d*(y-z)^2 + g.e*(y-t)^2 + g.f*(z-t)^2

private structure Fits (g : Net) (D n : ℤ) : Prop where
  disc : g.disc = D
  positive : ∀ x y z t, 0 ≤ g.val x y z t
  even : ∀ x y z t, Even (g.val x y z t)
  rep : ∃ x y z t, g.val x y z t = 2*n

private theorem Fits.cost_nonneg {g : Net} {D n} (h : Fits g D n) : 0 ≤ g.cost := by
  have h₁ := h.positive 1 0 0 0
  have h₂ := h.positive 0 1 0 0
  have h₃ := h.positive 0 0 1 0
  have h₄ := h.positive 0 0 0 1
  unfold Net.val at *
  unfold Net.cost
  linarith

private def Least (g : Net) (D n : ℤ) := Fits g D n ∧ ∀ h, Fits h D n → g.cost ≤ h.cost

private theorem least_exists {D n : ℤ} {g : Net} (h : Fits g D n) : ∃ r, Least r D n := by
  classical
  let P (k : ℕ) := ∃ r : Net, Fits r D n ∧ r.cost.toNat = k
  have hex : ∃ k, P k := ⟨_, g, h, rfl⟩
  obtain ⟨r,hr,he⟩ := Nat.find_spec hex
  refine ⟨r, hr, fun s hs => ?_⟩
  have hmin := Nat.find_min' hex (show P s.cost.toNat from ⟨s, hs, rfl⟩)
  have := hr.cost_nonneg
  have := hs.cost_nonneg
  omega

/-- Flip the first superbase vector and add it to the third and fourth. -/
private def Net.flip (g : Net) : Net :=
  ⟨-g.a, g.a+g.c, g.a+g.b, g.a+g.d, g.a+g.e, g.f-g.a⟩

private theorem flip_val (g : Net) (x y z t : ℤ) :
    g.flip.val x y z t = g.val (-x+z+t) y z t := by
  unfold Net.flip Net.val
  ring

private theorem first_nonneg {g : Net} {D n} (h : Least g D n) : 0 ≤ g.a := by
  have hf : Fits g.flip D n := by
    refine ⟨?_, fun x y z t => ?_, fun x y z t => ?_, ?_⟩
    · rw [← h.1.disc]
      unfold Net.disc Net.flip trees
      ring
    · rw [flip_val]; apply h.1.positive
    · rw [flip_val]; apply h.1.even
    · obtain ⟨x,y,z,t,hn⟩ := h.1.rep
      refine ⟨-x+z+t,y,z,t,?_⟩
      rw [flip_val, show -(-x+z+t)+z+t = x by ring, hn]
  have := h.2 _ hf
  dsimp [Net.cost, Net.flip] at this
  omega

private def Net.swapXY (g : Net) : Net := ⟨g.a, g.d, g.e, g.b, g.c, g.f⟩

private theorem Least.swapXY {g : Net} {D n} (h : Least g D n) : Least g.swapXY D n := by
  have hv (x y z t : ℤ) : g.swapXY.val x y z t = g.val y x z t := by
    unfold Net.swapXY Net.val
    ring
  constructor
  · refine ⟨?_, fun x y z t => ?_, fun x y z t => ?_, ?_⟩
    · rw [← h.1.disc]; unfold Net.disc Net.swapXY trees; ring
    · rw [hv]; apply h.1.positive
    · rw [hv]; apply h.1.even
    · obtain ⟨x,y,z,t,hn⟩ := h.1.rep
      exact ⟨y,x,z,t, by rw [hv, hn]⟩
  · intro k hk
    calc
      _ = g.cost := by unfold Net.cost Net.swapXY; ring
      _ ≤ _ := h.2 k hk

private def Net.swapYZ (g : Net) : Net := ⟨g.b, g.a, g.c, g.d, g.f, g.e⟩

private theorem Least.swapYZ {g : Net} {D n} (h : Least g D n) : Least g.swapYZ D n := by
  have hv (x y z t : ℤ) : g.swapYZ.val x y z t = g.val x z y t := by
    unfold Net.swapYZ Net.val
    ring
  constructor
  · refine ⟨?_, fun x y z t => ?_, fun x y z t => ?_, ?_⟩
    · rw [← h.1.disc]; unfold Net.disc Net.swapYZ trees; ring
    · rw [hv]; apply h.1.positive
    · rw [hv]; apply h.1.even
    · obtain ⟨x,y,z,t,hn⟩ := h.1.rep
      exact ⟨x,z,y,t, by rw [hv, hn]⟩
  · intro k hk
    calc
      _ = g.cost := by unfold Net.cost Net.swapYZ; ring
      _ ≤ _ := h.2 k hk

private def Net.swapZT (g : Net) : Net := ⟨g.a, g.c, g.b, g.e, g.d, g.f⟩

private theorem Least.swapZT {g : Net} {D n} (h : Least g D n) : Least g.swapZT D n := by
  have hv (x y z t : ℤ) : g.swapZT.val x y z t = g.val x y t z := by
    unfold Net.swapZT Net.val
    ring
  constructor
  · refine ⟨?_, fun x y z t => ?_, fun x y z t => ?_, ?_⟩
    · rw [← h.1.disc]; unfold Net.disc Net.swapZT trees; ring
    · rw [hv]; apply h.1.positive
    · rw [hv]; apply h.1.even
    · obtain ⟨x,y,z,t,hn⟩ := h.1.rep
      exact ⟨x,y,t,z, by rw [hv, hn]⟩
  · intro k hk
    calc
      _ = g.cost := by unfold Net.cost Net.swapZT; ring
      _ ≤ _ := h.2 k hk

private def clip (k : ℕ) : ℕ :=
  if k ≤ 4 then k else if k % 2 = 0 then 4 else 3
private theorem clip_le (k : ℕ) : clip k ≤ k := by unfold clip; split_ifs <;> omega
private theorem clip_small (k : ℕ) : clip k < 5 := by unfold clip; split_ifs <;> omega
private theorem clip_pos (k : ℕ) : 0 < clip k ↔ 0 < k := by unfold clip; split_ifs <;> omega
private theorem clip_parity (k : ℕ) : clip k % 2 = k % 2 := by unfold clip; split_ifs <;> omega
private theorem clip_eq {k : ℕ} (h : clip k ≤ 2) : clip k = k := by
  unfold clip at *; split_ifs at * <;> omega

private def evenDegrees (a b c d e f : ℕ) :=
  (a+b+c)%2=0 ∧ (a+d+e)%2=0 ∧ (b+d+f)%2=0 ∧ (c+e+f)%2=0

private instance (a b c d e f : ℕ) : Decidable (evenDegrees a b c d e f) := by
  unfold evenDegrees; infer_instance

private theorem clip_degrees {a b c d e f : ℕ} (h : evenDegrees a b c d e f) :
    evenDegrees (clip a) (clip b) (clip c) (clip d) (clip e) (clip f) := by
  unfold evenDegrees at *
  have := clip_parity a
  have := clip_parity b
  have := clip_parity c
  have := clip_parity d
  have := clip_parity e
  have := clip_parity f
  omega

-- The bound is 5^6. Parity discards most tuples before the tree sum is needed.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem clipped_bound :
    ∀ a b c d e f : Fin 5, evenDegrees a b c d e f →
    0 < trees a.val b.val c.val d.val e.val f.val →
    trees a.val b.val c.val d.val e.val f.val ≤ 8 →
    a.val ≤ 2 ∧ b.val ≤ 2 ∧ c.val ≤ 2 ∧ d.val ≤ 2 ∧ e.val ≤ 2 ∧ f.val ≤ 2 := by
  decide +kernel

private theorem weights_bound {a b c d e f : ℕ} (he : evenDegrees a b c d e f)
    (hp : 0 < trees a b c d e f) (hb : trees a b c d e f ≤ 8) :
    a < 3 ∧ b < 3 ∧ c < 3 ∧ d < 3 ∧ e < 3 ∧ f < 3 := by
  have prod_pos (i j : ℕ) : 0 < i*j ↔ 0 < i ∧ 0 < j := by simp [Nat.pos_iff_ne_zero, not_or]
  have hp' : 0 < trees (clip a) (clip b) (clip c) (clip d) (clip e) (clip f) := by
    simpa only [trees, Nat.add_pos_iff_pos_or_pos, prod_pos, clip_pos] using hp
  have hb' : trees (clip a) (clip b) (clip c) (clip d) (clip e) (clip f) ≤ 8 := by
    refine le_trans ?_ hb
    unfold trees
    gcongr <;> apply clip_le
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := clipped_bound
    ⟨_,clip_small a⟩ ⟨_,clip_small b⟩ ⟨_,clip_small c⟩
    ⟨_,clip_small d⟩ ⟨_,clip_small e⟩ ⟨_,clip_small f⟩ (clip_degrees he) hp' hb'
  exact ⟨by simpa [clip_eq ha] using Nat.lt_succ_of_le ha,
    by simpa [clip_eq hb] using Nat.lt_succ_of_le hb,
    by simpa [clip_eq hc] using Nat.lt_succ_of_le hc,
    by simpa [clip_eq hd] using Nat.lt_succ_of_le hd,
    by simpa [clip_eq he] using Nat.lt_succ_of_le he,
    by simpa [clip_eq hf] using Nat.lt_succ_of_le hf⟩

private def Little (D n : ℤ) : Prop :=
  (D = 6 → Represents eisensteinTernary n) ∧
  (D = 8 → ∃ x y z : ℤ, x^2+y^2+z^2 = n)

set_option synthInstance.maxSize 4096 in
private theorem cases6 : ∀ a b c d e f : Fin 3, evenDegrees a b c d e f →
    trees a.val b.val c.val d.val e.val f.val = 6 →
    (a.val = 0 ∧ b.val = 0 ∧ c.val = 2 ∧ d.val = 1 ∧ e.val = 1 ∧ f.val = 1) ∨
    (a.val = 0 ∧ b.val = 1 ∧ c.val = 1 ∧ d.val = 0 ∧ e.val = 2 ∧ f.val = 1) ∨
    (a.val = 0 ∧ b.val = 1 ∧ c.val = 1 ∧ d.val = 2 ∧ e.val = 0 ∧ f.val = 1) ∨
    (a.val = 0 ∧ b.val = 2 ∧ c.val = 0 ∧ d.val = 1 ∧ e.val = 1 ∧ f.val = 1) ∨
    (a.val = 1 ∧ b.val = 0 ∧ c.val = 1 ∧ d.val = 0 ∧ e.val = 1 ∧ f.val = 2) ∨
    (a.val = 1 ∧ b.val = 0 ∧ c.val = 1 ∧ d.val = 2 ∧ e.val = 1 ∧ f.val = 0) ∨
    (a.val = 1 ∧ b.val = 1 ∧ c.val = 0 ∧ d.val = 1 ∧ e.val = 0 ∧ f.val = 2) ∨
    (a.val = 1 ∧ b.val = 1 ∧ c.val = 0 ∧ d.val = 1 ∧ e.val = 2 ∧ f.val = 0) ∨
    (a.val = 1 ∧ b.val = 1 ∧ c.val = 2 ∧ d.val = 1 ∧ e.val = 0 ∧ f.val = 0) ∨
    (a.val = 1 ∧ b.val = 2 ∧ c.val = 1 ∧ d.val = 0 ∧ e.val = 1 ∧ f.val = 0) ∨
    (a.val = 2 ∧ b.val = 0 ∧ c.val = 0 ∧ d.val = 1 ∧ e.val = 1 ∧ f.val = 1) ∨
    (a.val = 2 ∧ b.val = 1 ∧ c.val = 1 ∧ d.val = 0 ∧ e.val = 0 ∧ f.val = 1) := by decide +kernel

set_option synthInstance.maxSize 4096 in
private theorem cases8 : ∀ a b c d e f : Fin 3, evenDegrees a b c d e f →
    trees a.val b.val c.val d.val e.val f.val = 8 →
    (a.val = 0 ∧ b.val = 0 ∧ c.val = 2 ∧ d.val = 0 ∧ e.val = 2 ∧ f.val = 2) ∨
    (a.val = 0 ∧ b.val = 0 ∧ c.val = 2 ∧ d.val = 2 ∧ e.val = 0 ∧ f.val = 2) ∨
    (a.val = 0 ∧ b.val = 0 ∧ c.val = 2 ∧ d.val = 2 ∧ e.val = 2 ∧ f.val = 0) ∨
    (a.val = 0 ∧ b.val = 2 ∧ c.val = 0 ∧ d.val = 0 ∧ e.val = 2 ∧ f.val = 2) ∨
    (a.val = 0 ∧ b.val = 2 ∧ c.val = 0 ∧ d.val = 2 ∧ e.val = 0 ∧ f.val = 2) ∨
    (a.val = 0 ∧ b.val = 2 ∧ c.val = 0 ∧ d.val = 2 ∧ e.val = 2 ∧ f.val = 0) ∨
    (a.val = 0 ∧ b.val = 2 ∧ c.val = 2 ∧ d.val = 0 ∧ e.val = 2 ∧ f.val = 0) ∨
    (a.val = 0 ∧ b.val = 2 ∧ c.val = 2 ∧ d.val = 2 ∧ e.val = 0 ∧ f.val = 0) ∨
    (a.val = 2 ∧ b.val = 0 ∧ c.val = 0 ∧ d.val = 0 ∧ e.val = 2 ∧ f.val = 2) ∨
    (a.val = 2 ∧ b.val = 0 ∧ c.val = 0 ∧ d.val = 2 ∧ e.val = 0 ∧ f.val = 2) ∨
    (a.val = 2 ∧ b.val = 0 ∧ c.val = 0 ∧ d.val = 2 ∧ e.val = 2 ∧ f.val = 0) ∨
    (a.val = 2 ∧ b.val = 0 ∧ c.val = 2 ∧ d.val = 0 ∧ e.val = 0 ∧ f.val = 2) ∨
    (a.val = 2 ∧ b.val = 0 ∧ c.val = 2 ∧ d.val = 2 ∧ e.val = 0 ∧ f.val = 0) ∨
    (a.val = 2 ∧ b.val = 2 ∧ c.val = 0 ∧ d.val = 0 ∧ e.val = 0 ∧ f.val = 2) ∨
    (a.val = 2 ∧ b.val = 2 ∧ c.val = 0 ∧ d.val = 0 ∧ e.val = 2 ∧ f.val = 0) ∨
    (a.val = 2 ∧ b.val = 2 ∧ c.val = 2 ∧ d.val = 0 ∧ e.val = 0 ∧ f.val = 0) := by decide +kernel

private theorem classify {g : Net} {D n : ℤ} (h : Least g D n) (hD : D = 6 ∨ D = 8) :
    Little D n := by
  obtain ⟨a,b,c,d,e,f⟩ := g
  have ha := first_nonneg h
  have hb := first_nonneg h.swapYZ
  have hc := first_nonneg h.swapZT.swapYZ
  have hd := first_nonneg h.swapXY.swapYZ
  have he := first_nonneg h.swapZT.swapXY.swapYZ
  have hf := first_nonneg h.swapYZ.swapXY.swapZT.swapYZ
  dsimp [Net.swapXY, Net.swapYZ, Net.swapZT] at ha hb hc hd he hf
  have h₁ := h.1.even 1 0 0 0
  have h₂ := h.1.even 0 1 0 0
  have h₃ := h.1.even 0 0 1 0
  have h₄ := h.1.even 0 0 0 1
  have hdet := h.1.disc
  obtain ⟨x,y,z,t,hn⟩ := h.1.rep
  dsimp [Net.val] at hn h₁ h₂ h₃ h₄
  norm_num at h₁ h₂ h₃ h₄
  dsimp [Net.disc] at hdet
  lift a to ℕ using ha
  lift b to ℕ using hb
  lift c to ℕ using hc
  lift d to ℕ using hd
  lift e to ℕ using he
  lift f to ℕ using hf
  have hEven : evenDegrees a b c d e f := by
    obtain ⟨_,h₁⟩ := h₁
    obtain ⟨_,h₂⟩ := h₂
    obtain ⟨_,h₃⟩ := h₃
    obtain ⟨_,h₄⟩ := h₄
    unfold evenDegrees
    omega
  have hdisc : (trees a b c d e f : ℤ) = D := hdet
  have hcast : ((trees a b c d e f : ℕ) : ℤ) = D := by
    simpa only [trees, Nat.cast_add, Nat.cast_mul] using hdisc
  obtain ⟨la,lb,lc,ld,le,lf⟩ := weights_bound hEven (by omega) (by omega)
  constructor
  · intro hD'
    have hc := cases6 ⟨_,la⟩ ⟨_,lb⟩ ⟨_,lc⟩ ⟨_,ld⟩ ⟨_,le⟩ ⟨_,lf⟩ hEven (by dsimp; omega)
    dsimp only at hc
    rcases hc with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    · refine ⟨y-t, z-t, x-t, ?_⟩
      unfold eisensteinTernary
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-t, z-t, y-t, ?_⟩
      unfold eisensteinTernary
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-t, z-t, y-z, ?_⟩
      unfold eisensteinTernary
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨y-t, z-t, x-z, ?_⟩
      unfold eisensteinTernary
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-t, y-t, z-t, ?_⟩
      unfold eisensteinTernary
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-t, y-t, y-z, ?_⟩
      unfold eisensteinTernary
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-z, y-z, z-t, ?_⟩
      unfold eisensteinTernary
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-z, y-z, y-t, ?_⟩
      unfold eisensteinTernary
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-z, y-z, x-t, ?_⟩
      unfold eisensteinTernary
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-t, y-t, x-z, ?_⟩
      unfold eisensteinTernary
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨y-t, z-t, x-y, ?_⟩
      unfold eisensteinTernary
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-t, z-t, x-y, ?_⟩
      unfold eisensteinTernary
      push_cast at hn
      nlinarith only [hn]
  · intro hD'
    have hc := cases8 ⟨_,la⟩ ⟨_,lb⟩ ⟨_,lc⟩ ⟨_,ld⟩ ⟨_,le⟩ ⟨_,lf⟩ hEven (by dsimp; omega)
    dsimp only at hc
    rcases hc with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    · refine ⟨x-t, y-t, z-t, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-t, y-z, z-t, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-t, y-z, y-t, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-z, y-t, z-t, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-z, y-z, z-t, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-z, y-z, y-t, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-z, x-t, y-t, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-z, x-t, y-z, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-y, y-t, z-t, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-y, y-z, z-t, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-y, y-z, y-t, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-y, x-t, z-t, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-y, x-t, y-z, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-y, x-z, z-t, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-y, x-z, y-t, ?_⟩
      push_cast at hn
      nlinarith only [hn]
    · refine ⟨x-y, x-z, x-t, ?_⟩
      push_cast at hn
      nlinarith only [hn]

/-- A positive integral ternary with doubled determinant six takes its values
in the Eisenstein ternary. Doubled determinant eight gives three squares. -/
theorem smallDiscriminant_proved (a b c r s t n : ℤ)
    (hq : ∀ x y z, 0 ≤ tern a b c r s t x y z)
    (hn : Represents (tern a b c r s t) n) :
    let D := 8*a*b*c+2*r*s*t-2*(a*r^2+b*s^2+c*t^2)
    (D = 6 → Represents eisensteinTernary n) ∧
    (D = 8 → ∃ x y z : ℤ, x^2+y^2+z^2=n) := by
  dsimp only
  let D := 8*a*b*c+2*r*s*t-2*(a*r^2+b*s^2+c*t^2)
  change Little D n
  by_cases hD : D = 6 ∨ D = 8
  · let g : Net := ⟨-t,-s,2*a+s+t,-r,2*b+r+t,2*c+r+s⟩
    have hv (x y z w : ℤ) : g.val x y z w = 2*tern a b c r s t (x-w) (y-w) (z-w) := by
      dsimp [g, Net.val, tern]; ring
    have hg : Fits g D n := by
      refine ⟨?_, fun x y z w => ?_, fun x y z w => ?_, ?_⟩
      · dsimp [g, Net.disc, trees, D]; ring
      · rw [hv]; exact mul_nonneg (by decide) (hq ..)
      · rw [hv]; exact even_two_mul _
      · obtain ⟨x,y,z,hn⟩ := hn
        exact ⟨x,y,z,0, by simp [hv, hn]⟩
    obtain ⟨g',hg'⟩ := least_exists hg
    exact classify hg' hD
  · exact ⟨fun h => False.elim (hD (.inl h)), fun h => False.elim (hD (.inr h))⟩

#print axioms smallDiscriminant_proved
end XrayMath.Powder
