import Mathlib

namespace ChordQuadrilateral

/-- End lengths are d-y and d+y; the middle length is d+1. The two
alternatives are upper bounds for the wasted area of explicit enclosures.
The case d ≥ 1 uses the separate enclosure with wasted area 1. -/
theorem three_line_waste (d y : ℝ) (hy : 0 ≤ y) (hyd : y ≤ d) (hd : d < 1) :
    let A := (d - y)^2 / (2 * (1 + y))
    let B := (d + y)^2 / (2 * (1 - y))
    3 * (A + B) ≤ 1 + 2*d ∨ 3 * (A + 1/2) ≤ 1 + 2*d := by
  dsimp only
  have hp : 0 < 1 + y := by linarith
  have hm : 0 < 1 - y := by linarith
  have hd0 : 0 ≤ d := hy.trans hyd
  by_cases h : 1 - d ≤ 2 * (1 + 2*d) * y
  · right
    have hs := mul_nonneg (sub_nonneg.mpr hyd) (show 0 ≤ 1 - (d-y) by linarith)
    field_simp [ne_of_gt hp]
    nlinarith
  · left
    have h₁ : 0 ≤ 2*(1+2*d)*y := by positivity
    have h₂ : 0 ≤ 1-d := by linarith
    have hs := mul_self_le_mul_self h₁ (le_of_lt (lt_of_not_ge h))
    have h₃ : (1-d)^2 ≤ (1-d)*(1+3*d)*(1+2*d) := by
      have h₄ := mul_nonneg h₂ (show 0 ≤ 6*d + 6*d^2 by positivity)
      nlinarith
    have ht : 4*(1+2*d)*y^2 ≤ (1-d)*(1+3*d) := by
      apply le_of_mul_le_mul_right (a := 1+2*d)
      · nlinarith
      · positivity
    field_simp [ne_of_gt hp, ne_of_gt hm]
    nlinarith

abbrev Vec := ℤ × ℤ

def det (p q : Vec) : ℤ := p.1 * q.2 - p.2 * q.1

def hexagon : List Vec := [(-1,-1),(0,-1),(1,0),(1,1),(0,1),(-1,0)]

/-- Both orientations, in counterclockwise order. -/
def normals : List Vec :=
  [(1,0),(1,1),(0,1),(-1,2),(-1,1),(-2,1),
   (-1,0),(-1,-1),(0,-1),(1,-2),(1,-1),(2,-1)]

def dot (p q : Vec) : ℤ := p.1 * q.1 + p.2 * q.2

def support (n : Vec) : ℤ := hexagon.foldl (fun h v => max h (dot n v)) 0

/-- Every ordered chord has a listed outer normal in its clockwise
perpendicular direction (and reversing the chord supplies the other sign). -/
theorem directions_cover :
    hexagon.all (fun p => hexagon.all (fun q => p == q ||
      normals.any (fun n =>
        let perp : Vec := (q.2-p.2, p.1-q.1)
        det n perp == 0 && decide (0 < dot n perp)))) = true := by decide

theorem directions_are_chords :
    normals.all (fun n => hexagon.any (fun p => hexagon.any (fun q =>
      let perp : Vec := (q.2-p.2, p.1-q.1)
      det n perp == 0 && decide (0 < dot n perp)))) = true := by decide

/-- Six times the intersection point; positive determinants in this
particular list divide six, as checked below. -/
def meet6 (p q : Vec) : Vec :=
  let k := 6 / det p q
  (k * (support p * q.2 - p.2 * support q),
   k * (p.1 * support q - support p * q.1))

theorem integral_scaling :
    normals.all (fun p => normals.all (fun q =>
      decide (0 < det p q) == false || 6 % det p q == 0)) = true := by decide

def shoelace2 (v : List Vec) : ℤ :=
  ((v.zip (v.drop 1 ++ v.take 1)).map (fun (p,q) => det p q)).sum

def square : List Vec := [(-1,-1),(1,-1),(1,1),(-1,1)]

theorem square_upper_certificate :
    shoelace2 hexagon = 6 ∧ shoelace2 square = 8 ∧
    hexagon.all (fun p => decide (-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1)) = true ∧
    ([(1,0),(0,1),(-1,0),(0,-1)] : List Vec).all normals.contains = true := by decide

def area_check : List Vec → Bool
  | [a,b,c] =>
    if 0 < det a b ∧ 0 < det b c ∧ 0 < det c a then
      let x := meet6 a b
      let y := meet6 b c
      let z := meet6 c a
      decide (8 * 36 ≤ det x y + det y z + det z x)
    else true
  | [a,b,c,d] =>
    if 0 < det a b ∧ 0 < det b c ∧ 0 < det c d ∧ 0 < det d a then
      let x := meet6 a b
      let y := meet6 b c
      let z := meet6 c d
      let w := meet6 d a
      decide (8 * 36 ≤ det x y + det y z + det z w + det w x)
    else true
  | _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hexagon_area_lower_bound :
    ((normals.sublistsLen 3 ++ normals.sublistsLen 4).all area_check) = true := by
  decide

#print axioms three_line_waste
#print axioms directions_cover
#print axioms directions_are_chords
#print axioms square_upper_certificate
#print axioms integral_scaling
#print axioms hexagon_area_lower_bound

end ChordQuadrilateral
