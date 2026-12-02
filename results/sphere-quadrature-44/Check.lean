import Mathlib

namespace SphereQuadrature

/-- The five signed-permutation invariant moments of the 8+12+24 ansatz.
The third representative may even have three arbitrary real squared coordinates. -/
theorem noOctahedral44 (a b w i j k : ℝ) (unitSum : i+j+k=1)
    (t s : ℝ) (ht : t=i*j+j*k+k*i) (hs : s=i*j*k)
    (mass : a+b+w=1) (mx : a/3+b/4+w*t=1/5)
    (my : a/27+w*s=1/105) (mxx : a/9+b/16+w*t^2=1/21)
    (mxy : a/81+w*t*s=1/385) : False := by
  have A : w*(t-1/3)*(t-1/4)=1/70 := by
    linear_combination mxx - (7/12)*mx + (1/12)*mass
  have B : w*(t-1/3)*s= -2/3465 := by linear_combination mxy - (1/3)*my
  have C : w*(s-(4/9)*(t-1/4))=2/63 := by
    linear_combination my - (4/9)*mx + (1/9)*mass
  have tx : t=19/165 := by
    linear_combination (63/2)*(B - (4/9)*A - (t-1/3)*C)
  have sy : s=89/16335 := by
    linear_combination 70*((t-1/4)*B - s*A) - (4/99)*tx
  have disc : (i-j)^2*(j-k)^2*(k-i)^2 =
      t^2-4*t^3-4*s-27*s^2+18*t*s := by
    rw [ht, hs]
    linear_combination (i*j+j*k+k*i)^2*(i+j+k+1)*unitSum -
      4*(i*j*k)*((i+j+k)^2+(i+j+k)+1)*unitSum + 18*(i*j+j*k+k*i)*(i*j*k)*unitSum
  rw [tx, sy] at disc
  have pos : 0 ≤ (i-j)^2*(j-k)^2*(k-i)^2 := by positivity
  linarith

#print axioms noOctahedral44
end SphereQuadrature
