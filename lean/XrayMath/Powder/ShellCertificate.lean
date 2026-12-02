import XrayMath.Powder.Targets

namespace XrayMath.Powder.ShellCertificate

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  r : ℤ
  s : ℤ
  t : ℤ
  deriving DecidableEq

def Form.eval {R : Type*} [CommRing R] (q : Form) (x y z : R) : R :=
  q.a*x^2+q.b*y^2+q.c*z^2+q.r*y*z+q.s*x*z+q.t*x*y

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ

def Row.dot {R : Type*} [CommRing R] (v : Row) (x y z : R) : R := v.a*x+v.b*y+v.c*z

structure Transfer where
  u : Row
  v : Row
  w : Row

def identityAt (f g : Form) (k b : ℤ) (t : Transfer) (x y z : ℤ) : Prop :=
  k*g.eval (t.u.dot x y z) (t.v.dot x y z) (t.w.dot x y z) = b*f.eval x y z

instance (f g : Form) (k b : ℤ) (t : Transfer) (x y z : ℤ) :
    Decidable (identityAt f g k b t x y z) := by unfold identityAt; infer_instance

def Gram (f g : Form) (k b : ℤ) (t : Transfer) : Prop :=
  identityAt f g k b t 1 0 0 ∧ identityAt f g k b t 0 1 0 ∧
  identityAt f g k b t 0 0 1 ∧ identityAt f g k b t 1 1 0 ∧
  identityAt f g k b t 1 0 1 ∧ identityAt f g k b t 0 1 1

instance (f g : Form) (k b : ℤ) (t : Transfer) : Decidable (Gram f g k b t) := by
  unfold Gram; infer_instance

private theorem polarize {f g : Form} {k b : ℤ} {t : Transfer} (h : Gram f g k b t)
    (x y z : ℤ) : identityAt f g k b t x y z := by
  obtain ⟨h₁,h₂,h₃,h₁₂,h₁₃,h₂₃⟩ := h
  unfold identityAt Form.eval Row.dot at *
  linear_combination (x^2-x*y-x*z)*h₁ + (y^2-x*y-y*z)*h₂ +
    (z^2-x*z-y*z)*h₃ + x*y*h₁₂ + x*z*h₁₃ + y*z*h₂₃

def Hits {R : Type*} [CommRing R] (ts : List Transfer) (x y z : R) : Prop :=
  ∃ t ∈ ts, t.u.dot x y z = 0 ∧ t.v.dot x y z = 0 ∧ t.w.dot x y z = 0

instance {R : Type*} [CommRing R] [DecidableEq R] (ts : List Transfer) (x y z : R) :
    Decidable (Hits ts x y z) := by unfold Hits; infer_instance

private theorem row_smul {R : Type*} [CommRing R] (r : Row) (a x y z : R) :
    r.dot (a*x) (a*y) (a*z) = a*r.dot x y z := by unfold Row.dot; ring

theorem form_smul {R : Type*} [CommRing R] (f : Form) (a x y z : R) :
    f.eval (a*x) (a*y) (a*z) = a^2*f.eval x y z := by unfold Form.eval; ring

private theorem hits_smul {R : Type*} [CommRing R] {ts : List Transfer} (a x y z : R)
    (h : Hits ts x y z) : Hits ts (a*x) (a*y) (a*z) := by
  obtain ⟨t,ht,hu,hv,hw⟩ := h
  exact ⟨t,ht,by simp [row_smul,hu],by simp [row_smul,hv],by simp [row_smul,hw]⟩

/-- Over a field the congruences only need checking on projective lines and at zero. -/
theorem projective {R : Type*} [Field R] (f : Form) (ts : List Transfer)
    (h₁ : ∀ y z : R, f.eval 1 y z = 0 → Hits ts 1 y z)
    (h₂ : ∀ z : R, f.eval 0 1 z = 0 → Hits ts 0 1 z)
    (h₃ : ∀ z : R, f.eval 0 0 z = 0 → Hits ts 0 0 z)
    (x y z : R) (h : f.eval x y z = 0) : Hits ts x y z := by
  have cancel (a b : R) (ha : a ≠ 0) : a*(b/a) = b := by field_simp
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y; exact h₃ z h
    · have he := form_smul f y 0 1 (z/y)
      simp [cancel y _ hy] at he
      have hz := h₂ (z/y) (by rw [h] at he; exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hy))
      simpa [cancel y _ hy] using hits_smul y 0 1 (z/y) hz
  · have he := form_smul f x 1 (y/x) (z/x)
    simp [cancel x _ hx] at he
    have hz := h₁ (y/x) (z/x) (by rw [h] at he; exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hx))
    simpa [cancel x _ hx] using hits_smul x 1 (y/x) (z/x) hz

theorem cast_eval {R : Type*} [CommRing R] (f : Form) (x y z : ℤ) :
    ((f.eval x y z : ℤ) : R) = f.eval (x:R) (y:R) (z:R) := by simp [Form.eval]

private theorem divide_row {d : ℕ} (r : Row) (x y z : ℤ)
    (h : r.dot (x : ZMod d) y z = 0) : (d:ℤ) ∣ r.dot x y z :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [Row.dot] using h)

theorem liftShell (f g : Form) (d : ℕ) (k l : ℤ) (ts : List Transfer)
    (hd : d ≠ 0) (hk : k ≠ 0) (laws : ∀ t ∈ ts, Gram f g k (l*d^2) t)
    {x y z n : ℤ} (hs : f.eval x y z = k*n) (hit : Hits ts (x:ZMod d) y z) :
    Represents g.eval (l*n) := by
  obtain ⟨t,ht,hu,hv,hw⟩ := hit
  obtain ⟨u,eu⟩ := divide_row t.u _ _ _ hu
  obtain ⟨v,ev⟩ := divide_row t.v _ _ _ hv
  obtain ⟨w,ew⟩ := divide_row t.w _ _ _ hw
  have law := polarize (laws t ht) x y z
  unfold identityAt at law
  rw [eu,ev,ew,form_smul,hs] at law
  refine ⟨u,v,w,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hk (pow_ne_zero 2 (by exact_mod_cast hd : (d:ℤ) ≠ 0)))
  linear_combination law

/-- A shell may split among several integral classes at a determinant prime. -/
def Family (qs : List Form) (n : ℤ) := ∃ g ∈ qs, Represents g.eval n

theorem liftFamily (f : Form) (d : ℕ) (k : ℤ) (qs : List Form) (ts : List (Form × Transfer))
    (hd : d ≠ 0) (hk : k ≠ 0)
    (laws : ∀ e ∈ ts, e.1 ∈ qs ∧ Gram f e.1 k ((d:ℤ)^2) e.2)
    {x y z n : ℤ} (hs : f.eval x y z = k*n)
    (hit : Hits (ts.map Prod.snd) (x:ZMod d) y z) : Family qs n := by
  obtain ⟨t,ht,hu,hv,hw⟩ := hit
  obtain ⟨⟨g,t'⟩,he,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hg,law⟩ := laws _ he
  refine ⟨g,hg,?_⟩
  simpa only [one_mul] using liftShell f g d k 1 [t'] hd hk
    (by simpa only [List.mem_singleton, forall_eq, one_mul] using law) hs
    ⟨t',by simp,hu,hv,hw⟩

def movesFrom (source : Form) (ts : List (Form × Transfer)) : List Transfer :=
  ((ts.filter fun e => decide (e.1=source)).map Prod.snd)

theorem lowerFamily (qs : List Form) (g : Form) (d : ℕ) (l : ℤ) (rs : List ℕ)
    (ts : List (Form × Transfer)) (hd : 0 < d)
    (laws : ∀ e ∈ ts, Gram e.1 g 1 (l*d^2) e.2)
    (inc : ∀ f ∈ qs, ∀ x y z : ZMod d, (f.eval x y z).val ∈ rs →
      Hits (movesFrom f ts) x y z)
    {n : ℤ} (hn : (n%d).toNat ∈ rs) (h : Family qs n) : Represents g.eval (l*n) := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨f,hf,x,y,z,he⟩ := h
  apply liftShell f g d 1 l (movesFrom f ts) hd.ne' one_ne_zero _ (by simpa using he)
  · apply inc f hf
    rw [← cast_eval, he]
    have hv := ZMod.val_intCast (n:=d) n
    rwa [show (n : ZMod d).val = (n%d).toNat by omega]
  · intro t ht
    obtain ⟨⟨f',u⟩,hmem,rfl⟩ := List.mem_map.mp ht
    rw [List.mem_filter] at hmem
    obtain ⟨hmem,hf'⟩ := hmem
    have hfg : f'=f := of_decide_eq_true hf'
    subst f'
    exact laws _ hmem

end XrayMath.Powder.ShellCertificate
