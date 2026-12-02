import Mathlib

namespace ReconstructionFirst
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- A trie of trace multiplicities, branching by first retained symbol. -/
inductive Trie where
  | zero
  | node (emptyCount : Nat) (starts0 starts1 : Trie)
open Trie

def plus : Trie → Trie → Trie
  | zero, b => b
  | a, zero => a
  | node x a b, node y c d => node (x+y) (plus a c) (plus b d)

def masks : List Bool → Trie
  | [] => node 1 zero zero
  | b :: bs =>
    let t := masks bs
    plus t (if b then node 0 zero t else node 0 t zero)

def mass : Trie → Nat
  | zero => 0
  | node x a b => x + mass a + mass b

def l1 : Trie → Trie → Nat
  | zero, v => mass v
  | u, zero => mass u
  | node x a b, node y c d => (x-y)+(y-x)+l1 a c+l1 b d

def discrepancy (x y : String) : Nat :=
  l1 (masks (x.toList.map (· == '1'))) (masks (y.toList.map (· == '1')))

theorem traceEleven :
    discrepancy "00000010000" "00000100000" = 504 ∧
    discrepancy "00000100001" "00001000001" = 504 := by decide +kernel
theorem traceTwelve : discrepancy "000000100000" "000001000000" = 924 := by decide +kernel
theorem traceThirteen :
    discrepancy "0000000100000" "0000001000000" = 1848 ∧
    discrepancy "0000001000001" "0000010000001" = 1848 := by decide +kernel

theorem traceFourteen : discrepancy "00000001000000" "00000010000000" = 3432 := by decide +kernel
theorem traceFifteen :
    discrepancy "000000001000000" "000000010000000" = 6864 ∧
    discrepancy "000000010000001" "000000100000001" = 6864 := by decide +kernel

/-- Restrict the histogram to traces with at most the given number of bits. -/
def trimDepth : Nat → Trie → Trie
  | _, zero => zero
  | 0, node v _ _ => node v zero zero
  | n+1, node v a b => node v (trimDepth n a) (trimDepth n b)

def masksNine : List Bool → Trie
  | [] => node 1 zero zero
  | b :: bs =>
    let t := masksNine bs
    let u := trimDepth 8 t
    plus t (if b then node 0 zero u else node 0 u zero)

def oldWitness := "1000110101010110001110001101010101100011010101010101010101100011100011010101010110001101010101011000111000110".toList.map (· == '1')

/-- The previously reported 109-bit upper witness, checked through every degree ≤ 9. -/
theorem priorNine109 : oldWitness.length = 109 ∧ oldWitness ≠ oldWitness.reverse ∧
    l1 (masksNine oldWitness) (masksNine oldWitness.reverse) = 0 := by decide +kernel

inductive Tree where
  | leaf (label : Nat)
  | fork (left right : Tree)
deriving DecidableEq
open ReconstructionFirst.Tree

def leaves : Tree → List Nat
  | leaf a => [a]
  | fork a b => leaves a ++ leaves b

def restrictTree (keep : Nat → Bool) : Tree → Option Tree
  | leaf a => if keep a then some (leaf a) else none
  | fork a b => match restrictTree keep a, restrictTree keep b with
    | some x, some y => some (fork x y)
    | x, none => x
    | none, y => y

/-- A self-delimiting labelled tree code. 0 denotes fork, positive tokens are leaves. -/
def code (rename : Nat → Nat) : Tree → List Nat
  | leaf x => [rename x + 1]
  | fork a b =>
    let u := code rename a
    let v := code rename b
    if u ≤ v then 0 :: (u ++ v) else 0 :: (v ++ u)

def insertCode (x : List Nat) : List (List Nat) → List (List Nat)
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertCode x ys

def sorted (xs : List (List Nat)) := xs.foldr insertCode []

def setDeck (k : Nat) (t : Tree) : List (List Nat) :=
  (sorted (((leaves t).sublistsLen k).filterMap fun xs =>
      (restrictTree (xs.contains ·) t).map (code (fun _ => 0)))).eraseDups

def sevenA := fork (fork (fork (fork (fork (leaf 0) (leaf 1)) (leaf 2))
  (fork (leaf 3) (leaf 4))) (leaf 5)) (leaf 6)
def sevenB := fork (fork (fork (fork (fork (leaf 0) (leaf 1)) (leaf 2)) (leaf 3))
  (fork (leaf 4) (leaf 5))) (leaf 6)

theorem treeCollision : code (fun _ => 0) sevenA ≠ code (fun _ => 0) sevenB ∧
    setDeck 5 sevenA = setDeck 5 sevenB ∧ setDeck 6 sevenA ≠ setDeck 6 sevenB := by
  decide +kernel

/-- Grow every shape by expanding a leaf into a cherry with one fresh label. -/
def grow (fresh : Nat) : Tree → List Tree
  | leaf x => [fork (leaf x) (leaf fresh)]
  | fork a b => ((grow fresh a).map (fork · b)) ++ ((grow fresh b).map (fork a))

def shapeKey := code (fun _ => 0)

def census : Nat → List Tree
  | 0 => [leaf 0]
  | n+1 =>
    ((census n).flatMap (grow (n+1))).foldl (fun acc t =>
      if acc.any (fun u => shapeKey u == shapeKey t) then acc else t :: acc) []

theorem sevenTreeCensus :
    (census 6).length = 11 ∧
    (((census 6).map (setDeck 6)).eraseDups).length = 11 ∧
    (((census 6).map (setDeck 5)).eraseDups).length < 11 := by decide +kernel

/-- Each planar embedding of the left tree gives a labelling by traversal rank. -/
def traversals : Tree → List (List Nat)
  | leaf x => [[x]]
  | fork a b => (traversals a).flatMap fun u =>
      (traversals b).flatMap fun v => [u ++ v, v ++ u]

def tangleCode (l r : Tree) : List Nat :=
  ((traversals l).map fun xs => code xs.idxOf l ++ code xs.idxOf r).min?.getD []

def tangleDeck (l r : Tree) : List (List Nat) :=
  sorted ((leaves l).filterMap fun i => do
    let a ← restrictTree (· != i) l
    let b ← restrictTree (· != i) r
    return tangleCode a b)

-- Figure 8 in top-to-bottom order, with matching labels shared across sides.
def figLeft := fork (fork (leaf 1) (fork (leaf 2) (leaf 3)))
                    (fork (leaf 4) (fork (leaf 5) (leaf 6)))
def figRight (i j : Nat) := fork (leaf 2) (fork (leaf 5)
  (fork (fork (leaf i) (leaf 4)) (fork (leaf j) (leaf 6))))

theorem figureEight :
    tangleCode figLeft (figRight 1 3) ≠ tangleCode figLeft (figRight 3 1) ∧
    tangleDeck figLeft (figRight 1 3) = tangleDeck figLeft (figRight 3 1) := by
  decide +kernel

#print axioms traceEleven
#print axioms traceTwelve
#print axioms traceThirteen
#print axioms traceFourteen
#print axioms traceFifteen
#print axioms priorNine109
#print axioms sevenTreeCensus
#print axioms treeCollision
#print axioms figureEight
end ReconstructionFirst
