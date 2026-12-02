import Mathlib

abbrev Color := Fin 3
abbrev Word (n : Nat) := Fin n → Color
def total {n} (s : Word n) (i : Color) : ℕ := ∑ x, if s x = i then 1 else 0
def C {n} [NeZero n] (s : Word n) (i j : Color) (t : Fin n) : ℕ :=
  ∑ x, if s x = i ∧ s (x+t) = j then 1 else 0

private theorem rowSum {n} [NeZero n] (s : Word n) (i : Color) (t : Fin n) :
    C s i 0 t + C s i 1 t + C s i 2 t = total s i := by
  unfold C total
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  generalize s (x+t) = j
  fin_cases j <;> by_cases h : s x = i <;> simp [h]

private theorem reverseLag {n} [NeZero n] (s : Word n) (i j : Color) (t : Fin n) :
    C s i j t = C s j i (-t) := by
  have h := Equiv.sum_comp (Equiv.addRight t)
    (fun x : Fin n => if s x = j ∧ s (x + -t) = i then (1 : ℕ) else 0)
  simpa [C, and_comm, Equiv.coe_addRight] using h

theorem threeSuffice {n} [NeZero n] (s u : Word n) (sizes : total s = total u)
    (a : C s 0 0 = C u 0 0) (b : C s 0 1 = C u 0 1) (d : C s 1 1 = C u 1 1) :
    C s = C u := by
  have flip (i j : Color) (h : C s i j = C u i j) : C s j i = C u j i := by
    funext t
    rw [reverseLag s j i, reverseLag u j i, h]
  have lastCol (i : Color) (h : C s i 0 = C u i 0) (k : C s i 1 = C u i 1) :
      C s i 2 = C u i 2 := by
    funext t
    have hs := rowSum s i t
    rw [h, k, sizes] at hs
    have hu := rowSum u i t
    omega
  have ba := flip 0 1 b
  have e := lastCol 0 a b
  have f := lastCol 1 ba d
  have g := flip 0 2 e
  have h := flip 1 2 f
  have k := lastCol 2 g h
  funext i j
  fin_cases i <;> fin_cases j <;> assumption

def channel : Fin 6 → Color × Color := ![(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
def agrees {n} [NeZero n] (s u : Word n) (a : Fin 6) : Prop :=
  C s (channel a).1 (channel a).2 = C u (channel a).1 (channel a).2

def failsFor (a b : Fin 6) : Prop := ∃ n, ∃ _hn : NeZero n, ∃ s u : Word n,
  total s = total u ∧ (∀ i, total s i > 0) ∧ agrees s u a ∧ agrees s u b ∧ C s ≠ C u

private theorem witness01 : failsFor 0 1 := by
  refine ⟨6, inferInstance, ![0,1,1,0,2,2], ![0,1,2,0,2,1], ?_⟩
  unfold agrees
  decide +kernel

private theorem witness02 : failsFor 0 2 := by
  refine ⟨6, inferInstance, ![0,1,1,0,2,2], ![0,1,2,0,2,1], ?_⟩
  unfold agrees
  decide +kernel

private theorem witness03 : failsFor 0 3 := by
  refine ⟨3, inferInstance, ![0,1,2], ![0,2,1], ?_⟩
  unfold agrees
  decide +kernel

private theorem witness04 : failsFor 0 4 := by
  refine ⟨5, inferInstance, ![0,1,2,2,1], ![0,2,1,1,2], ?_⟩
  unfold agrees
  decide +kernel

private theorem witness05 : failsFor 0 5 := by
  refine ⟨3, inferInstance, ![0,1,2], ![0,2,1], ?_⟩
  unfold agrees
  decide +kernel

private theorem witness12 : failsFor 1 2 := by
  refine ⟨6, inferInstance, ![0,1,1,0,2,2], ![0,1,2,0,2,1], ?_⟩
  unfold agrees
  decide +kernel

private theorem witness13 : failsFor 1 3 := by
  refine ⟨6, inferInstance, ![1,0,0,1,2,2], ![1,0,2,1,2,0], ?_⟩
  unfold agrees
  decide +kernel

private theorem witness14 : failsFor 1 4 := by
  refine ⟨6, inferInstance, ![1,0,0,1,2,2], ![1,0,2,1,2,0], ?_⟩
  unfold agrees
  decide +kernel

private theorem witness15 : failsFor 1 5 := by
  refine ⟨5, inferInstance, ![2,0,1,1,0], ![2,1,0,0,1], ?_⟩
  unfold agrees
  decide +kernel

private theorem witness23 : failsFor 2 3 := by
  refine ⟨5, inferInstance, ![1,0,2,2,0], ![1,2,0,0,2], ?_⟩
  unfold agrees
  decide +kernel

private theorem witness24 : failsFor 2 4 := by
  refine ⟨6, inferInstance, ![2,0,0,2,1,1], ![2,0,1,2,1,0], ?_⟩
  unfold agrees
  decide +kernel

private theorem witness25 : failsFor 2 5 := by
  refine ⟨6, inferInstance, ![2,0,0,2,1,1], ![2,0,1,2,1,0], ?_⟩
  unfold agrees
  decide +kernel

private theorem witness34 : failsFor 3 4 := by
  refine ⟨6, inferInstance, ![1,0,0,1,2,2], ![1,0,2,1,2,0], ?_⟩
  unfold agrees
  decide +kernel

private theorem witness35 : failsFor 3 5 := by
  refine ⟨3, inferInstance, ![0,1,2], ![0,2,1], ?_⟩
  unfold agrees
  decide +kernel

private theorem witness45 : failsFor 4 5 := by
  refine ⟨6, inferInstance, ![2,0,0,2,1,1], ![2,0,1,2,1,0], ?_⟩
  unfold agrees
  decide +kernel

theorem twoFail (a b : Fin 6) (h : a < b) : failsFor a b := by
  fin_cases a <;> fin_cases b <;> first
    | exact False.elim ((by decide : ¬ _) h)
    | exact witness01
    | exact witness02
    | exact witness03
    | exact witness04
    | exact witness05
    | exact witness12
    | exact witness13
    | exact witness14
    | exact witness15
    | exact witness23
    | exact witness24
    | exact witness25
    | exact witness34
    | exact witness35
    | exact witness45

#print axioms threeSuffice
#print axioms twoFail
