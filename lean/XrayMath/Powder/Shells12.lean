import XrayMath.Powder.ShellCertificate

-- Certificates from checks/POW_class_shells.py.
namespace XrayMath.Powder.Shells12
open ShellCertificate

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def A : Form := ⟨4,6,7,3,2,3⟩
def B : Form := ⟨4,4,6,0,-3,-2⟩
def SuperA : Form := ⟨1,3,6,-3,0,0⟩
def SuperB : Form := ⟨1,3,4,-3,-1,0⟩
def A1 : Form := ⟨1,6,24,-3,0,0⟩
def A2 : Form := ⟨1,7,22,-5,-1,1⟩
def AClasses : List Form := [A, A1, A2]

private def ALines : List (Form × Transfer) := [
  (A, ⟨⟨1,-2,0⟩,⟨0,0,3⟩,⟨-1,-1,0⟩⟩),
  (A, ⟨⟨1,2,0⟩,⟨0,0,-3⟩,⟨-1,1,0⟩⟩),
  (A1, ⟨⟨3,0,0⟩,⟨0,-1,3⟩,⟨0,-1,0⟩⟩)]

private theorem ALinesLaw : ∀ e ∈ ALines, e.1 ∈ AClasses ∧ Gram SuperA e.1 1 (3^2) e.2 := by decide +kernel

theorem AFamily (m : ℤ) (hu : m%3=1) (h : Represents SuperA.eval (1*m)) : Family AClasses m := by
  obtain ⟨x,y,z,h⟩ := h
  apply liftFamily SuperA 3 1 AClasses ALines (by decide) (by decide) ALinesLaw h
  apply (by decide +kernel : ∀ i j k : ZMod 3, SuperA.eval i j k=1 → Hits (ALines.map Prod.snd) i j k)
  rw [← cast_eval,h,one_mul]
  exact (ZMod.intCast_eq_intCast_iff _ 1 3).mpr hu

private def ADyadicMoves : List (Form × Transfer) := [
  (A, ⟨⟨16,0,0⟩,⟨0,16,0⟩,⟨0,0,16⟩⟩),
  (A1, ⟨⟨8,-4,12⟩,⟨0,16,-16⟩,⟨0,-8,-24⟩⟩),
  (A1, ⟨⟨8,6,-8⟩,⟨0,-8,32⟩,⟨0,-12,-16⟩⟩),
  (A1, ⟨⟨8,-4,-10⟩,⟨0,16,8⟩,⟨0,-8,28⟩⟩),
  (A1, ⟨⟨8,5,8⟩,⟨0,-4,-32⟩,⟨0,-14,16⟩⟩),
  (A1, ⟨⟨8,6,5⟩,⟨0,-8,-28⟩,⟨0,-12,22⟩⟩),
  (A2, ⟨⟨8,8,-16⟩,⟨0,0,32⟩,⟨0,-16,0⟩⟩),
  (A2, ⟨⟨8,0,8⟩,⟨-4,-8,28⟩,⟨0,16,0⟩⟩),
  (A2, ⟨⟨8,3,9⟩,⟨0,12,-28⟩,⟨0,-14,-10⟩⟩),
  (A2, ⟨⟨8,-3,-5⟩,⟨0,12,20⟩,⟨0,10,-26⟩⟩)]

private theorem ADyadicMovesLaw : ∀ e ∈ ADyadicMoves, Gram e.1 A 1 (1*16^2) e.2 := by decide +kernel
private theorem ADyadicMovesCover : ∀ f ∈ AClasses, ∀ i j k : ZMod 16, (f.eval i j k).val ∈ ([0, 4] : List ℕ) →
    Hits (movesFrom f ADyadicMoves) i j k := by decide +kernel

theorem ADyadic (m : ℤ) (hr : (m%16).toNat ∈ ([0, 4] : List ℕ)) (h : Family AClasses m) : Represents A.eval (1*m) :=
  lowerFamily AClasses A 16 1 [0, 4] ADyadicMoves (by decide) ADyadicMovesLaw ADyadicMovesCover hr h

private def AScale25Moves : List (Form × Transfer) := [
  (A, ⟨⟨5,0,0⟩,⟨0,5,0⟩,⟨0,0,5⟩⟩),
  (A1, ⟨⟨1,1,-12⟩,⟨-2,-2,-1⟩,⟨1,-4,3⟩⟩),
  (A2, ⟨⟨0,5,-10⟩,⟨2,1,3⟩,⟨-1,2,6⟩⟩)]

private theorem AScale25MovesLaw : ∀ e ∈ AScale25Moves, Gram e.1 A 1 (25*1^2) e.2 := by decide +kernel
private theorem AScale25MovesCover : ∀ f ∈ AClasses, ∀ i j k : ZMod 1, (f.eval i j k).val ∈ ([0] : List ℕ) →
    Hits (movesFrom f AScale25Moves) i j k := by decide +kernel

theorem AScale25 (m : ℤ) (h : Family AClasses m) : Represents A.eval (25*m) :=
  lowerFamily AClasses A 1 25 [0] AScale25Moves (by decide) AScale25MovesLaw AScale25MovesCover (by simp) h

private def AScale49Moves : List (Form × Transfer) := [
  (A, ⟨⟨7,0,0⟩,⟨0,7,0⟩,⟨0,0,7⟩⟩),
  (A1, ⟨⟨3,3,8⟩,⟨-2,-2,11⟩,⟨1,-6,-2⟩⟩),
  (A2, ⟨⟨1,0,16⟩,⟨-3,0,1⟩,⟨0,-7,0⟩⟩)]

private theorem AScale49MovesLaw : ∀ e ∈ AScale49Moves, Gram e.1 A 1 (49*1^2) e.2 := by decide +kernel
private theorem AScale49MovesCover : ∀ f ∈ AClasses, ∀ i j k : ZMod 1, (f.eval i j k).val ∈ ([0] : List ℕ) →
    Hits (movesFrom f AScale49Moves) i j k := by decide +kernel

theorem AScale49 (m : ℤ) (h : Family AClasses m) : Represents A.eval (49*m) :=
  lowerFamily AClasses A 1 49 [0] AScale49Moves (by decide) AScale49MovesLaw AScale49MovesCover (by simp) h

def B1 : Form := ⟨1,4,22,-2,-1,1⟩
def BClasses : List Form := [B, B1]

private def BLines : List (Form × Transfer) := [
  (B, ⟨⟨1,-1,2⟩,⟨1,2,-1⟩,⟨1,-1,-1⟩⟩),
  (B, ⟨⟨1,1,-3⟩,⟨1,-2,0⟩,⟨1,1,0⟩⟩),
  (B1, ⟨⟨3,1,-1⟩,⟨0,-1,-2⟩,⟨0,1,-1⟩⟩)]

private theorem BLinesLaw : ∀ e ∈ BLines, e.1 ∈ BClasses ∧ Gram SuperB e.1 1 (3^2) e.2 := by decide +kernel

theorem BFamily (m : ℤ) (hu : m%3=1) (h : Represents SuperB.eval (1*m)) : Family BClasses m := by
  obtain ⟨x,y,z,h⟩ := h
  apply liftFamily SuperB 3 1 BClasses BLines (by decide) (by decide) BLinesLaw h
  apply (by decide +kernel : ∀ i j k : ZMod 3, SuperB.eval i j k=1 → Hits (BLines.map Prod.snd) i j k)
  rw [← cast_eval,h,one_mul]
  exact (ZMod.intCast_eq_intCast_iff _ 1 3).mpr hu

private def BDyadicMoves : List (Form × Transfer) := [
  (B, ⟨⟨16,0,0⟩,⟨0,16,0⟩,⟨0,0,16⟩⟩),
  (B1, ⟨⟨8,0,-16⟩,⟨0,-16,0⟩,⟨0,0,-32⟩⟩),
  (B1, ⟨⟨8,8,8⟩,⟨0,16,0⟩,⟨0,0,32⟩⟩)]

private theorem BDyadicMovesLaw : ∀ e ∈ BDyadicMoves, Gram e.1 B 1 (1*16^2) e.2 := by decide +kernel
private theorem BDyadicMovesCover : ∀ f ∈ BClasses, ∀ i j k : ZMod 16, (f.eval i j k).val ∈ ([0, 4] : List ℕ) →
    Hits (movesFrom f BDyadicMoves) i j k := by decide +kernel

theorem BDyadic (m : ℤ) (hr : (m%16).toNat ∈ ([0, 4] : List ℕ)) (h : Family BClasses m) : Represents B.eval (1*m) :=
  lowerFamily BClasses B 16 1 [0, 4] BDyadicMoves (by decide) BDyadicMovesLaw BDyadicMovesCover hr h

private def BScale25Moves : List (Form × Transfer) := [
  (B, ⟨⟨5,0,0⟩,⟨0,5,0⟩,⟨0,0,5⟩⟩),
  (B1, ⟨⟨1,-1,11⟩,⟨2,-2,-3⟩,⟨-1,-4,4⟩⟩)]

private theorem BScale25MovesLaw : ∀ e ∈ BScale25Moves, Gram e.1 B 1 (25*1^2) e.2 := by decide +kernel
private theorem BScale25MovesCover : ∀ f ∈ BClasses, ∀ i j k : ZMod 1, (f.eval i j k).val ∈ ([0] : List ℕ) →
    Hits (movesFrom f BScale25Moves) i j k := by decide +kernel

theorem BScale25 (m : ℤ) (h : Family BClasses m) : Represents B.eval (25*m) :=
  lowerFamily BClasses B 1 25 [0] BScale25Moves (by decide) BScale25MovesLaw BScale25MovesCover (by simp) h

private def BScale49Moves : List (Form × Transfer) := [
  (B, ⟨⟨7,0,0⟩,⟨0,7,0⟩,⟨0,0,7⟩⟩),
  (B1, ⟨⟨1,-2,16⟩,⟨0,-7,0⟩,⟨3,1,-1⟩⟩)]

private theorem BScale49MovesLaw : ∀ e ∈ BScale49Moves, Gram e.1 B 1 (49*1^2) e.2 := by decide +kernel
private theorem BScale49MovesCover : ∀ f ∈ BClasses, ∀ i j k : ZMod 1, (f.eval i j k).val ∈ ([0] : List ℕ) →
    Hits (movesFrom f BScale49Moves) i j k := by decide +kernel

theorem BScale49 (m : ℤ) (h : Family BClasses m) : Represents B.eval (49*m) :=
  lowerFamily BClasses B 1 49 [0] BScale49Moves (by decide) BScale49MovesLaw BScale49MovesCover (by simp) h

end XrayMath.Powder.Shells12
