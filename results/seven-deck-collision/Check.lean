import Mathlib

namespace SevenDeck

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

def firstWord : List Bool :=
  "100011001100010011010010001100110001011000100110".toList.map (· == '1')

theorem witness48 : firstWord.length = 48 ∧ firstWord ≠ firstWord.reverse ∧
    ∀ p : List Bool, p.length = 7 →
      occurrences p firstWord = occurrences p firstWord.reverse := by
  have eqs : (patterns 7).all (fun p =>
      (table firstWord p).head! == (table firstWord.reverse p).head!) := by decide +kernel
  refine ⟨by decide, by decide, ?_⟩
  intro p hp
  have hm := listed (p := p)
  rw [hp] at hm
  have he := List.all_eq_true.mp eqs p hm
  simpa only [beq_iff_eq, table_spec, suffix_head] using he

#print axioms witness48
end SevenDeck
