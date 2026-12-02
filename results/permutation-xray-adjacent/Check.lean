import Mathlib

namespace PermutationXray

def values : Fin 9 → Fin 9 := ![5,3,8,1,7,0,6,4,2]

def witness : Equiv.Perm (Fin 9) where
  toFun := values
  invFun := values
  left_inv := by decide
  right_inv := by decide

private def rows := List.finRange 9

def sums (p : Equiv.Perm (Fin 9)) : List ℕ :=
  rows.map fun i => i.val + (p i).val

-- At each row consume an unused column and one copy of its required sum.
private def solutions : List (Fin 9) → List (Fin 9) → List ℕ → List (List (Fin 9))
  | [], _, _ => [[]]
  | i :: is, cs, ss => cs.flatMap fun j =>
      if i.val + j.val ∈ ss then
        (solutions is (cs.erase j) (ss.erase (i.val + j.val))).map (j :: ·)
      else []

private theorem complete (p : Equiv.Perm (Fin 9)) (rs cs : List (Fin 9)) (ss : List ℕ)
    (hc : (rs.map p).Perm cs)
    (hs : (rs.map fun i => i.val + (p i).val).Perm ss) :
    rs.map p ∈ solutions rs cs ss := by
  induction rs generalizing cs ss with
  | nil => simp [solutions]
  | cons i rs ih =>
    simp only [List.map_cons] at hc hs ⊢
    have hj := hc.mem_iff.mp List.mem_cons_self
    have hk := hs.mem_iff.mp List.mem_cons_self
    apply List.mem_flatMap.mpr
    refine ⟨p i, hj, ?_⟩
    simp only [hk, ite_true]
    apply List.mem_map.mpr
    refine ⟨rs.map p, ih _ _ ?_ ?_, rfl⟩
    · simpa using hc.erase (p i)
    · simpa using hs.erase (i.val + (p i).val)

theorem unique_of_same_xray (p : Equiv.Perm (Fin 9))
    (h : (sums p : Multiset ℕ) = (sums witness : Multiset ℕ)) : p = witness := by
  have hc : (rows.map p).Perm rows := by
    apply List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map p.injective)
      (List.nodup_finRange _) |>.mpr
    simpa [Function.Surjective] using p.surjective
  have hm := complete p rows rows (sums witness) hc (Quotient.exact h)
  have cert : solutions rows rows (sums witness) = [rows.map witness] := by decide +kernel
  rw [cert, List.mem_singleton] at hm
  apply Equiv.ext
  intro i
  have hv := congrArg (fun l : List (Fin 9) => l[i.val]?) hm
  simpa [rows] using hv

theorem three_adjacent :
    (sums witness).count 10 = 2 ∧ (sums witness).count 11 = 2 ∧
    (sums witness).count 12 = 1 := by decide

#print axioms unique_of_same_xray
#print axioms three_adjacent
end PermutationXray

namespace PermutationXray

-- One-line notation at arbitrary order, using zero-based entries.
def sortedBins (p : List ℕ) :=
  (p.zipIdx.map (fun (j,i) => i+j)).insertionSort (· ≤ ·)

private def triple (bins : List ℕ) : Bool :=
  bins.any fun k => (k+1) ∈ bins && (k+2) ∈ bins

private def smallCheck (n : ℕ) : Bool :=
  let data := (List.range n).permutations'.map fun p => (p, sortedBins p)
  data.all fun (p,bins) =>
    !triple bins || data.any fun (q,bs) => q != p && bs == bins

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem smallCert : ∀ n : Fin 7, smallCheck n := by decide +kernel

theorem no_small_counterexample (n : ℕ) (hn : n ≤ 6) (p : List ℕ)
    (hp : p.Perm (List.range n)) (k : ℕ)
    (h0 : k ∈ sortedBins p) (h1 : k+1 ∈ sortedBins p) (h2 : k+2 ∈ sortedBins p) :
    ∃ q : List ℕ, q.Perm (List.range n) ∧ q ≠ p ∧ sortedBins q = sortedBins p := by
  have cert := smallCert ⟨n,by omega⟩
  simp only [smallCheck,List.all_eq_true,List.mem_map,Prod.forall] at cert
  have hit := cert p (sortedBins p) ⟨p,List.mem_permutations'.mpr hp,rfl⟩
  have ht : triple (sortedBins p) := List.any_eq_true.mpr ⟨k,h0,by simp [h1,h2]⟩
  simp [ht] at hit
  obtain ⟨q,hq,ha,hb⟩ := hit
  exact ⟨q,hq,ha,hb⟩

#print axioms no_small_counterexample
end PermutationXray
