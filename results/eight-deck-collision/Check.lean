import Mathlib

namespace EightDeck

/-- Number of embeddings of the pattern as a scattered subword.
At the first position we can skip the symbol or use it for the first match.
Both lists here are read from the same end. -/
def occurrences : List Bool → List Bool → Nat
  | [], _ => 1
  | _ :: _, [] => 0
  | a :: p, b :: w =>
    occurrences (a :: p) w + (if a = b then occurrences p w else 0)
termination_by p w => p.length + w.length

/-- All suffix counts, including the empty suffix. -/
def extend (a : Bool) : List Bool → List Nat → List Nat
  | b :: w, _ :: v :: vs =>
    let rest := extend a w (v :: vs)
    (rest.head! + (if a = b then v else 0)) :: rest
  | _, _ => [0]

def table (w : List Bool) : List Bool → List Nat
  | [] => List.replicate (w.length + 1) 1
  | a :: p => extend a w (table w p)

def suffixCounts (p : List Bool) : List Bool → List Nat
  | [] => [occurrences p []]
  | b :: w => occurrences p (b :: w) :: suffixCounts p w

private theorem suffix_head (p w : List Bool) :
    (suffixCounts p w).head! = occurrences p w := by
  cases w <;> rfl

private theorem extend_spec (a : Bool) (p w : List Bool) :
    extend a w (suffixCounts p w) = suffixCounts (a :: p) w := by
  induction w with
  | nil => simp [extend, suffixCounts, occurrences]
  | cons b w ih =>
    have h : ∀ x xs, suffixCounts p w = x :: xs →
        extend a (b :: w) (suffixCounts p (b :: w)) =
        suffixCounts (a :: p) (b :: w) := by
      intro x xs hx
      have hv := suffix_head p w
      rw [hx] at hv
      simp only [List.head!_cons] at hv
      simp only [suffixCounts, hx, extend]
      rw [← hx, ih, suffix_head, hv, occurrences]
    cases w with
    | nil => exact h _ _ rfl
    | cons c v => exact h _ _ rfl

private theorem table_spec (p w : List Bool) : table w p = suffixCounts p w := by
  induction p with
  | nil =>
    induction w with
    | nil => simp [table, suffixCounts, occurrences]
    | cons b w ih =>
      simpa [table, suffixCounts, occurrences, List.replicate_succ] using
        congrArg (List.cons 1) ih
  | cons a p ih => simp only [table, ih, extend_spec]

def patterns : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (patterns n).map (false :: ·) ++ (patterns n).map (true :: ·)

private theorem listed {p : List Bool} : p ∈ patterns p.length := by
  induction p with
  | nil => simp [patterns]
  | cons b p ih => cases b <;> simp [patterns, ih]

private theorem same {x y : List Bool} {k : Nat}
    (h : (patterns k).all (fun p => (table x p).head! == (table y p).head!)) :
    ∀ p : List Bool, p.length = k → occurrences p x = occurrences p y := by
  intro p hp
  have hm := listed (p := p)
  rw [hp] at hm
  have he := List.all_eq_true.mp h p hm
  simpa only [beq_iff_eq, table_spec, suffix_head] using he

def left67 : List Bool := "1000101011000100101100100011010100010101100010011010010001101010001".toList.map (· == '1')
def right67 : List Bool := "0110001001101000101100010101100010100011010100011010001011001000110".toList.map (· == '1')
def word109 : List Bool := "1000110101010110001110001101010101100011010101010101010101100011100011010101010110001101010101011000111000110".toList.map (· == '1')

theorem witness67 : left67.length = 67 ∧ right67.length = 67 ∧ left67 ≠ right67 ∧
    ∀ p : List Bool, p.length = 8 → occurrences p left67 = occurrences p right67 := by
  exact ⟨by decide, by decide, by decide, same (by decide +kernel)⟩

theorem witness109 : word109.length = 109 ∧ word109 ≠ word109.reverse ∧
    ∀ p : List Bool, p.length = 9 → occurrences p word109 = occurrences p word109.reverse := by
  exact ⟨by decide, by decide, same (by decide +kernel)⟩

theorem palindromes67 : left67 = left67.reverse ∧ right67 = right67.reverse := by decide

theorem reversal109Eight : ∀ p : List Bool, p.length = 8 →
    occurrences p word109 = occurrences p word109.reverse :=
  same (by decide +kernel)

/-- Complementation followed by exchanging the two words normalizes the
second pair to start with one, as in the census. -/
def complement (w : List Bool) := w.map Bool.not

theorem complementary67 : ∀ p : List Bool, p.length = 8 →
    occurrences p (complement right67) = occurrences p (complement left67) :=
  same (by decide +kernel)

theorem complementary109 : ∀ p : List Bool, p.length = 9 →
    occurrences p (complement word109.reverse) = occurrences p (complement word109) :=
  same (by decide +kernel)

#print axioms complementary67
#print axioms complementary109
#print axioms palindromes67
#print axioms reversal109Eight
#print axioms witness67
#print axioms witness109
end EightDeck
