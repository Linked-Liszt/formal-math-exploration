import Mathlib

namespace PointXRays
abbrev Pt := Int × Int

def area (a b c : Pt) : Int :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def mapTriangle (p q r z : Pt) : Pt :=
  (p.1 + z.1 * (q.1-p.1) + z.2 * (r.1-p.1),
   p.2 + z.1 * (q.2-p.2) + z.2 * (r.2-p.2))

theorem affine_area (p q r a b c : Pt) :
    area (mapTriangle p q r a) (mapTriangle p q r b) (mapTriangle p q r c) =
    area p q r * area a b c := by
  unfold area mapTriangle
  dsimp
  ring

theorem affine_incidence (p q r a b c : Pt) (h : area p q r ≠ 0) :
    area (mapTriangle p q r a) (mapTriangle p q r b) (mapTriangle p q r c) = 0 ↔
    area a b c = 0 := by
  rw [affine_area, mul_eq_zero]
  simp [h]

#print axioms affine_area
#print axioms affine_incidence

def edges (v : List Pt) := v.zip (v.drop 1 ++ v.take 1)

-- Each cyclic edge is supporting, and touches just its two endpoints.
def strictHull (v : List Pt) := v.Nodup ∧ v.length ≥ 3 ∧
  (edges v).all (fun (a,b) => v.all (fun q =>
    q == a || q == b || decide (0 < area a b q))) = true

def certificate (r b s v : List Pt) : Prop :=
  strictHull v ∧ (v.length = (r ++ b).length ∧ (v.all fun q => (r ++ b).contains q) = true ∧ (r ++ b).Nodup) ∧ (v ++ s).Nodup ∧
  (s.all fun p => s.all fun q => p == q ||
    ((s.all fun z => z == p || z == q || area p q z != 0) &&
     ((v.all fun z => decide (0 < area p q z)) ||
      (v.all fun z => decide (area p q z < 0))))) = true ∧
  (s.all fun p => v.all fun q =>
    (r.countP fun z => area p q z == 0) ==
    (b.countP fun z => area p q z == 0)) = true

def threeR : List Pt := [
  (15, 18),
  (40, 45),
  (7, 8)]

def threeB : List Pt := [
  (10, 12),
  (8, 9),
  (105, 120)]

def threeS : List Pt := [
  (0, 0),
  (1, 0),
  (0, 1)]

def threeV : List Pt := [
  (7, 8),
  (8, 9),
  (40, 45),
  (105, 120),
  (15, 18),
  (10, 12)]

theorem three_geometry :
    threeS.length = 3 ∧ threeR.length = 3 ∧ threeB.length = 3 ∧
    certificate threeR threeB threeS threeV := by
  unfold certificate strictHull
  decide +kernel

#print axioms three_geometry

-- One sliding block uses the nine-point theorem twice. The latter is a hypothesis.
theorem cubic_blocks (A D : ℤ → Prop)
    (start : A 0 ∧ A 1 ∧ A 2 ∧ D 0 ∧ D 1 ∧ D 2)
    (nextD : ∀ t : ℤ, A t → A (t+1) → A (t+2) → D (-t) → D (-t+1) → D (-t+2) → D (-t-1))
    (nextA : ∀ t : ℤ, A (t+1) → A (t+2) → D (-t-1) → D (-t) → D (-t+1) → A (t+3)) :
    ∀ n : ℕ, A (n:ℤ) ∧ A (n+1:ℤ) ∧ A (n+2:ℤ) ∧ D (-(n:ℤ)) ∧ D (-(n:ℤ)+1) ∧ D (-(n:ℤ)+2) := by
  intro n
  induction n with
  | zero => simpa using start
  | succ n ih =>
    obtain ⟨a,b,c,d,e,f⟩ := ih
    have g := nextD n a b c d e f
    have h := nextA n b c g d e
    push_cast
    refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
    · convert c using 1; ring
    · convert h using 1; ring
    · convert g using 1; ring
    · convert d using 1; ring
    · convert e using 1; ring

#print axioms cubic_blocks

theorem octagon_identity (u v w z : ℚ) :
    u*(z-w)*(w*(v-1)-z*(u-1))*v - z*(v-u)*(u*(z-1)-v*(w-1))*w =
    -(u*z-v*w)*(-u*v*w+u*v*z-u*w*z+u*w+v*w*z-v*z) := by ring

#print axioms octagon_identity
def cross (u v : ℝ × ℝ) : ℝ := u.1*v.2-u.2*v.1

theorem antipodal_pairs (c e u w : ℝ × ℝ)
    (hp : cross (c+u) (e+w) = 0) (hm : cross (c-u) (e-w) = 0) :
    cross u w = -cross c e := by
  unfold cross at *
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hp hm
  linarith only [hp, hm]

#print axioms antipodal_pairs

end PointXRays
