import Mathlib

/-! Finite steps of the endpoint symmetry obstruction and the translation
    rigidity lemma. The geometric and arithmetic reductions are in PROOF.md. -/
namespace NineDirectionGhost

/-- Which label occurs on each side of a positive scale ratio? -/
def incidence (a b j : Fin 3) : Int :=
  (if a = j then 1 else 0) - (if b = j then 1 else 0)

theorem ratio_labels_unique :
    ∀ a b c d : Fin 3, a ≠ b →
      (∀ j : Fin 3, incidence a b j = incidence c d j) → a = c ∧ b = d := by
  decide +kernel

/-- The largest of the three positive labels has the opposite sign. -/
def labelSign (a : Fin 3) : Bool := a = 2

def countLargest (a b c : Fin 3) : Nat :=
  (if a = 2 then 1 else 0) + (if b = 2 then 1 else 0) + (if c = 2 then 1 else 0)

theorem cycle_parity :
    ∀ a b c d e f : Fin 3, countLargest a b c = countLargest d e f →
      xor (xor (labelSign a) (labelSign b)) (labelSign c) =
      xor (xor (labelSign d) (labelSign e)) (labelSign f) := by
  decide +kernel

theorem no_opposite_triangle :
    ∀ s t u a b c d e f : Bool, xor (xor a b) c = xor (xor d e) f →
      xor s a ≠ xor t d → xor t b ≠ xor u e → xor u c = xor s f := by
  decide +kernel

/-- Four or more radii among five hexagons, with a repeated radius. -/
theorem four_radii (a b c d : Nat) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (h : a + b + c + d = 5) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 2 := by omega

/-- With at most three radii, there is either one radius or a group of one or two. -/
theorem few_radii (groups minSize : Nat) (h : 2 ≤ groups)
    (hmin : groups * minSize ≤ 5) : minSize ≤ 2 := by nlinarith

/-- Layer lower bounds for one through three moving translations. Inputs
    6,10,12,15 are the previously established planar bounds, used on paper. -/
theorem layer_table :
    (2 * 12 > 17 ∧ 3 * 10 > 17 ∧ 4 * 6 > 17) ∧
    (2 * 15 > 19 ∧ 3 * 12 > 19 ∧ 4 * 10 > 19) := by decide

/-- Occupied orbits have size six, apart from at most one fixed site. -/
theorem support_orbit_count (k e : Nat) (he : e ≤ 1) :
    6*k+e ≠ 32 ∧ 6*k+e ≠ 34 := by omega

/-- There must be three internal pairs when each pair of groups meets at most once. -/
theorem triangle_edges (a b c outside : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (ho : outside ≤ 3) (h : 2*(a+b+c)+outside = 9) :
    a = 1 ∧ b = 1 ∧ c = 1 := by omega

private def entry (row : Fin 27) (place : Nat) : Int :=
  (↑(row.val / place % 3) : Int) - 1

private def determinant (a b c : Fin 27) : Int :=
  entry a 1 * (entry b 3 * entry c 9 - entry b 9 * entry c 3) +
  entry a 3 * (entry b 9 * entry c 1 - entry b 1 * entry c 9) +
  entry a 9 * (entry b 1 * entry c 3 - entry b 3 * entry c 1)

/- The balanced ternary row coding covers all 3-by-3 collision bases. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem determinant_bound : ∀ a b c : Fin 27, (determinant a b c).natAbs ≤ 4 := by
  decide +kernel

/-- N is a per-colour size in dimension three. k is the largest
    coplanar direction count. Inputs are the hull and planar layer bounds. -/
theorem nine_spanning_table (k N : Nat) (hk : 2 ≤ k) (hm : k ≤ 8)
    (hull : k + 72 ≤ N*k)
    (layers : (10-k) * ([0,1,2,3,4,6,6,10,12].getD k 0) ≤ N) : 24 ≤ N := by
  interval_cases k <;> norm_num at * <;> omega

theorem ten_spanning_table (k N : Nat) (hk : 2 ≤ k) (hm : k ≤ 9)
    (hull : k + 90 ≤ N*k)
    (layers : (11-k) * ([0,1,2,3,4,6,6,10,12,15].getD k 0) ≤ N) : 28 ≤ N := by
  interval_cases k <;> norm_num at * <;> omega

theorem minor_heights : 7^7 < 908^2 ∧ 8^8 = 4096^2 := by decide

theorem cyclic_parameters :
    (9 = 8*(2-1)+1 ∧ 20 < 2^8) ∧ (9 = 4*(3-1)+1 ∧ 20 < 3^4) ∧
    (9 = 2*(5-1)+1 ∧ 20 < 5^2) ∧ (9 = 1*(7-1)+3 ∧ 20/7 = 2) := by decide

theorem two_residues :
    ∀ a b c d : Fin 7, a+b = c+d → a*a+b*b = c*c+d*d →
      (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by decide +kernel

#print axioms cyclic_parameters
#print axioms two_residues
#print axioms nine_spanning_table
#print axioms ten_spanning_table
#print axioms minor_heights
#print axioms determinant_bound
#print axioms triangle_edges
#print axioms support_orbit_count
#print axioms ratio_labels_unique
#print axioms cycle_parity
#print axioms no_opposite_triangle
#print axioms four_radii
#print axioms few_radii
#print axioms layer_table
end NineDirectionGhost
