import Mathlib

namespace ClarkeQuestions

/-- Sum a weight over triples of nonnegative integers adding to k. -/
def layers (w : Nat → Nat → Nat → Nat) (k : Nat) : Int :=
  ((List.range (k+1)).map fun a =>
    ((List.range (k-a+1)).map fun b => w a b (k-a-b)).sum).sum

def total := layers fun a b c => (a+1)^2*(b+1)*(c+1) + a^2*b*c

def fixed := layers fun a b c =>
  if a%2 == b%2 && b%2 == c%2 then a + (1-a%2) else 0

/-- Multiply a counting series sampled at scale m by the given denominator. -/
def numerator (count : Nat → Int) (m : Nat) (den : List Int) (i : Nat) : Int :=
  ((List.range (i+1)).map fun j => den[j]?.getD 0 * count (m*(i-j))).sum

-- Coefficients of (1-t)^7 and (1-t)^4 (1+t)^3 = (1-t)(1-t^2)^3.
def ordinary (m : Nat) := numerator total m [1,-7,21,-35,35,-21,7,-1]
def signedEval (m : Nat) := numerator fixed m [1,-1,-3,3,3,-3,-1,1]

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem base_tables :
    (List.range 7).map (ordinary 1) = [1,1,0,1,1,0,0] ∧
    (List.range 7).map (signedEval 1) = [1,-1,2,-1,1,0,0] := by decide

theorem triple_tables :
    (List.range 7).map (ordinary 3) = [1,106,728,1246,728,106,1] ∧
    (List.range 7).map (signedEval 3) = [1,0,26,0,26,0,1] := by decide

theorem witness_bound :
    ordinary 1 2 < |signedEval 1 2| ∧
    ∀ i : Fin 7, |signedEval 3 i.val| ≤ ordinary 3 i.val := by decide

#print axioms base_tables
#print axioms triple_tables
#print axioms witness_bound

end ClarkeQuestions
