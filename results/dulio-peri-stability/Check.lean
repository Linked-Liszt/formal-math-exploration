import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

/-! Coordinate specialization of Dulio–Peri, Definitions 1–3.
    The two points representing a box are its lower-left and upper-right
    lattice corners. Both belong to the set for every inscribed piece.
    No fixed ambient search box occurs in the predicates. -/
namespace DulioPeri
abbrev Point := ℤ × ℤ
abbrev LatticeSet := Finset Point
abbrev Box := Point × Point

def filled (b : Box) : LatticeSet :=
  (Finset.Icc b.1.1 b.2.1) ×ˢ (Finset.Icc b.1.2 b.2.2)

def wide (b : Box) : Prop := b.1.1 < b.2.1
def tall (b : Box) : Prop := b.1.2 < b.2.2
instance (b : Box) : Decidable (wide b) := inferInstanceAs (Decidable (_ < _))
instance (b : Box) : Decidable (tall b) := inferInstanceAs (Decidable (_ < _))

def xin (p : Point) (b : Box) : Bool := decide (b.1.1 ≤ p.1 ∧ p.1 ≤ b.2.1)
def yin (p : Point) (b : Box) : Bool := decide (b.1.2 ≤ p.2 ∧ p.2 ≤ b.2.2)

def inscribed (s : LatticeSet) (b : Box) : Bool :=
  decide (filled b ⊆ s) &&
    if wide b ∧ tall b then decide (∀ p ∈ s, xin p b || yin p b)
    else if wide b ∧ b.1.2 = b.2.2 then decide (∀ p ∈ s, xin p b)
    else if tall b ∧ b.1.1 = b.2.1 then decide (∀ p ∈ s, yin p b)
    else false

def pieces (s : LatticeSet) := (s ×ˢ s).filter (fun b => inscribed s b = true)

def subbox (b c : Box) : Bool :=
  xin b.1 c && yin b.1 c && xin b.2 c && yin b.2 c

def maximalAreas (ps : Finset Box) := ps.filter fun b =>
  wide b ∧ tall b ∧ ∀ c ∈ ps, subbox b c = true → b = c

def inOpenStrip (p : Point) (b : Box) : Bool :=
  (!xin p b && decide (b.1.2 < p.2 ∧ p.2 < b.2.2)) ||
  (!yin p b && decide (b.1.1 < p.1 ∧ p.1 < b.2.1))

def cornersFree (b c : Box) : Bool :=
  inOpenStrip b.1 c && inOpenStrip b.2 c &&
  inOpenStrip (b.1.1, b.2.2) c && inOpenStrip (b.2.1, b.1.2) c

def strict (s : LatticeSet) : Bool := Id.run do
  let ps := pieces s
  let ms := maximalAreas ps
  return decide ((∀ p ∈ s, ∃ b ∈ ps, xin p b && yin p b) ∧
    ms.Nonempty ∧ ∀ b ∈ ms, ∀ c ∈ ms, b ≠ c → cornersFree b c = true)

def projError (coord : Point → ℤ) (s t : LatticeSet) : ℕ :=
  ∑ i ∈ (s ∪ t).image coord,
    let a := (s.filter fun p => coord p = i).card
    let b := (t.filter fun p => coord p = i).card
    (a - b) + (b - a)

def E : LatticeSet := {(1,0), (2,0), (0,1), (1,1), (2,1)}
def F : LatticeSet := {(3,0), (1,1), (2,1), (3,1), (0,2), (1,2), (2,2), (3,2)}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem candidate : strict E = true ∧ strict F = true ∧
    projError Prod.snd E F + projError Prod.fst E F < ((E \ F) ∪ (F \ E)).card := by
  decide
#print axioms candidate
end DulioPeri
