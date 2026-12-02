import Mathlib

namespace HexagonalShadows

abbrev Point := ℚ × ℚ × ℚ
abbrev Face := Point × List Nat
abbrev Flag := Nat × Nat × Nat -- face, start vertex, end vertex
abbrev Edge := Nat × Nat

def dot (p q : Point) : ℚ := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

def cross (p q : Point) : Point :=
  (p.2.1*q.2.2 - p.2.2*q.2.1, p.2.2*q.1 - p.1*q.2.2, p.1*q.2.1 - p.2.1*q.1)

def sides (ids : List Nat) : List Edge := ids.zip (ids.drop 1 ++ ids.take 1)

structure Solid where
  vertices : List Point
  faces : List Face
  edges : List Edge
  pairs : List (Flag × Flag)

def indices (s : Solid) := List.range s.vertices.length

def normal (s : Solid) (i : Nat) := s.faces[i]!.1

def tangent (s : Solid) (f : Flag) :=
  s.vertices[f.2.2]! - s.vertices[f.2.1]!

-- A strict exposing functional for each listed point.
def exposed (s : Solid) : Bool := (indices s).all fun i =>
  let w := ((s.faces.filter fun f => i ∈ f.2).map Prod.fst).sum
  (indices s).all fun j => i == j || dot w s.vertices[j]! < dot w s.vertices[i]!

-- Support equality exactly on the listed vertices. Every oriented side
-- has the other face vertices strictly on its left with this outward normal.
def supported (s : Solid) (f : Face) : Bool := Id.run do
  let (n, ids) := f
  let h := dot n s.vertices[ids.head!]!
  return ids.length ≥ 3 && ids.Nodup && ids.all (· < s.vertices.length) &&
    (indices s).all (fun i => if ids.contains i then dot n s.vertices[i]! == h
                              else dot n s.vertices[i]! < h) &&
    (sides ids).all fun (a,b) => ids.all fun j =>
      j == a || j == b || 0 < dot n (cross (s.vertices[b]! - s.vertices[a]!)
                                            (s.vertices[j]! - s.vertices[a]!))

def flags (s : Solid) : List Flag := (List.range s.faces.length).flatMap fun i =>
  (sides s.faces[i]!.2).map fun (a,b) => (i,a,b)

def undirected (f : Flag) : Edge := (min f.2.1 f.2.2, max f.2.1 f.2.2)

-- Two distinct supporting facets at every listed ridge. Together with
-- ridge-connectivity of a polytope's facets this certifies exhaustion on paper.
def closed (s : Solid) : Bool :=
  let fs := flags s
  s.edges.Nodup && fs.all (fun f => s.edges.contains (undirected f)) &&
    s.edges.all fun e =>
      let incident := fs.filter fun f => undirected f == e
      incident.length == 2 && (incident.map Prod.fst).Nodup &&
        cross (normal s incident[0]!.1) (normal s incident[1]!.1) != 0

def compensated (s : Solid) : Bool :=
  let listed := s.pairs.flatMap fun (f,g) => [f,g]
  listed.Nodup && listed.length == (flags s).length &&
    (flags s).all listed.contains && s.pairs.all fun (f,g) =>
      cross (normal s f.1) (normal s g.1) == 0 &&
      cross (tangent s f) (tangent s g) == 0 && dot (tangent s f) (tangent s g) < 0

def sixAt (s : Solid) (d : Point) : Bool :=
  s.faces.all (fun f => dot f.1 d != 0) &&
    (s.edges.filter fun e =>
      let fs := (flags s).filter fun f => undirected f == e
      dot (normal s fs[0]!.1) d * dot (normal s fs[1]!.1) d < 0).length == 6

def certificate (s : Solid) : Prop :=
  exposed s = true ∧ s.faces.all (supported s) = true ∧ closed s = true ∧
  compensated s = true ∧ sixAt s (1,2,4) = true

instance (s : Solid) : Decidable (certificate s) := by unfold certificate; infer_instance

def aligned : Solid where
  vertices := [
    (0, 0, 0), (1, 0, 1), (0, 0, 2), (1, 1, 0),
    (2, 1, 1), (1, 1, 2), (0, 2, 0), (1, 2, 1),
    (0, 2, 2)]
  faces := [
    ((-1, 0, 0), [0, 2, 8, 6]), ((0, -1, 0), [0, 1, 2]),
    ((0, 0, -1), [0, 6, 3]), ((0, 0, 1), [2, 5, 8]),
    ((0, 1, 0), [6, 8, 7]), ((1, -1, -1), [0, 3, 4, 1]),
    ((1, -1, 1), [1, 4, 5, 2]), ((1, 1, -1), [3, 6, 7, 4]),
    ((1, 1, 1), [4, 7, 8, 5])]
  edges := [
    (0, 1), (0, 2), (0, 3), (0, 6),
    (1, 2), (1, 4), (2, 5), (2, 8),
    (3, 4), (3, 6), (4, 5), (4, 7),
    (5, 8), (6, 7), (6, 8), (7, 8)]
  pairs := [
    ((0, 0, 2), (0, 8, 6)), ((0, 2, 8), (0, 6, 0)),
    ((1, 0, 1), (4, 7, 6)), ((2, 0, 6), (3, 8, 2)),
    ((2, 6, 3), (3, 5, 8)), ((3, 2, 5), (2, 3, 0)),
    ((4, 6, 8), (1, 2, 0)), ((4, 8, 7), (1, 1, 2)),
    ((5, 0, 3), (5, 4, 1)), ((5, 3, 4), (5, 1, 0)),
    ((6, 1, 4), (6, 5, 2)), ((6, 2, 1), (6, 4, 5)),
    ((7, 6, 7), (7, 4, 3)), ((7, 7, 4), (7, 3, 6)),
    ((8, 8, 5), (8, 4, 7)), ((8, 5, 4), (8, 7, 8))]

theorem aligned_certificate : certificate aligned := by decide +kernel
#print axioms aligned_certificate

def tied : Solid where
  vertices := [
    (0, 0, 0), (1, 0, 0), (0, 0, 2), (2, 1, 0),
    (1, 1, 2), (0, 2, 0), (1, 2, 0), (0, 2, 2)]
  faces := [
    ((-1, 0, 0), [0, 2, 7, 5]), ((0, -1, 0), [0, 1, 2]),
    ((0, 0, -1), [0, 5, 6, 3, 1]), ((0, 0, 1), [2, 4, 7]),
    ((0, 1, 0), [5, 7, 6]), ((2, -2, 1), [1, 3, 4, 2]),
    ((2, 2, 1), [3, 6, 7, 4])]
  edges := [
    (0, 1), (0, 2), (0, 5), (1, 2),
    (1, 3), (2, 4), (2, 7), (3, 4),
    (3, 6), (4, 7), (5, 6), (5, 7),
    (6, 7)]
  pairs := [
    ((0, 0, 2), (0, 7, 5)), ((0, 2, 7), (0, 5, 0)),
    ((1, 0, 1), (4, 6, 5)), ((2, 0, 5), (3, 7, 2)),
    ((2, 5, 6), (2, 1, 0)), ((2, 6, 3), (3, 4, 7)),
    ((3, 2, 4), (2, 3, 1)), ((4, 5, 7), (1, 2, 0)),
    ((4, 7, 6), (1, 1, 2)), ((5, 1, 3), (5, 4, 2)),
    ((5, 2, 1), (5, 3, 4)), ((6, 7, 4), (6, 3, 6)),
    ((6, 4, 3), (6, 6, 7))]

theorem tied_certificate : certificate tied := by decide +kernel
#print axioms tied_certificate

-- (number of upper affine pieces, number of lower affine pieces, tied ends).
-- Every nondegenerate triangle has exactly one of these three profiles.
def profiles : List (Nat × Nat × Nat) := [(2,1,0), (1,2,0), (1,1,1)]

-- Paper bridge: the roof and floor have g quadrilaterals in total.
-- There are four side walls with 12 + 2*t sides in total when t ≤ 1.
def triangleSumCounts (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let g := a.1*b.1 + a.2.1*b.2.1
  let t := a.2.2 + b.2.2
  (4+g+t, 2*g+6+t, 4+g)

theorem triangle_sum_count_cases :
    ((profiles.flatMap fun a =>
      (profiles.filter fun b => a.2.2 + b.2.2 ≤ 1).map (triangleSumCounts a)).toFinset) =
      ({(9,16,9), (8,14,8), (8,13,7)} : Finset (Nat × Nat × Nat)) := by decide

#print axioms triangle_sum_count_cases

end HexagonalShadows
