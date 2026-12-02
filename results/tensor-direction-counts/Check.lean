import Mathlib

namespace D4
def quad (a b c d e f x y z : ℝ) :=
  a*x^2 + b*y^2 + c*z^2 + d*x*y + e*y*z + f*x*z

-- Two detector planes x=0,y=0 share the z frequency line.
theorem two_planes (a b c d e f : ℝ) :
    ((∀ y z, quad a b c d e f 0 y z = 0) ∧
     (∀ x z, quad a b c d e f x 0 z = 0)) ↔
    a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 ∧ f = 0 := by
  constructor
  · rintro ⟨p,q⟩
    have h := p 1 0
    have i := p 0 1
    have j := p 1 1
    have k := q 1 0
    have m := q 1 1
    simp [quad] at h i j k m
    exact ⟨k,h,i,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    simp [quad]

-- The third plane x=y also contains that frequency line.
theorem third_plane (a b c d e f : ℝ)
    (p : ∀ y z, quad a b c d e f 0 y z = 0)
    (q : ∀ x z, quad a b c d e f x 0 z = 0)
    (r : ∀ t z, quad a b c d e f t t z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := (two_planes ..).mp ⟨p,q⟩
  have := r 1 0
  simpa [quad] using this

#print axioms two_planes
#print axioms third_plane
end D4
