"""Generate standalone Lean code from exact integer certificates."""
import json
from pathlib import Path
from verify import hull
root=Path(__file__).parent
preamble="""import Mathlib

namespace PointXRays
abbrev Pt := Int × Int

def area (a b c : Pt) : Int :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def mapTriangle (p q r z : Pt) : Pt :=
  (p.1 + z.1 * (q.1-p.1) + z.2 * (r.1-p.1),
   p.2 + z.1 * (q.2-p.2) + z.2 * (r.2-p.2))

theorem affine_area (p q r a b c : Pt) :
    area (mapTriangle p q r a) (mapTriangle p q r b) (mapTriangle p q r c) =
    area p q r * area a b c := by
  unfold area mapTriangle
  dsimp
  ring

theorem affine_incidence (p q r a b c : Pt) (h : area p q r ≠ 0) :
    area (mapTriangle p q r a) (mapTriangle p q r b) (mapTriangle p q r c) = 0 ↔
    area a b c = 0 := by
  rw [affine_area, mul_eq_zero]
  simp [h]

#print axioms affine_area
#print axioms affine_incidence

def edges (v : List Pt) := v.zip (v.drop 1 ++ v.take 1)

-- Each cyclic edge is supporting, and touches just its two endpoints.
def strictHull (v : List Pt) := v.Nodup ∧ v.length ≥ 3 ∧
  (edges v).all (fun (a,b) => v.all (fun q =>
    q == a || q == b || decide (0 < area a b q))) = true

def certificate (r b s v : List Pt) : Prop :=
  strictHull v ∧ v.Perm (r ++ b) ∧ (v ++ s).Nodup ∧
  (s.all fun p => s.all fun q => p == q ||
    ((s.all fun z => z == p || z == q || area p q z != 0) &&
     ((v.all fun z => decide (0 < area p q z)) ||
      (v.all fun z => decide (area p q z < 0))))) = true ∧
  (s.all fun p => v.all fun q =>
    (r.countP fun z => area p q z == 0) ==
    (b.countP fun z => area p q z == 0)) = true

"""
# Use computable multiset equality in place of proof search for List.Perm.
preamble=preamble.replace('v.Perm (r ++ b)', '(v.length = (r ++ b).length ∧ (v.all fun q => (r ++ b).contains q) = true ∧ (r ++ b).Nodup)')
out=preamble
for name in ['three','seven','twelve']:
    obj=json.loads((root/f'{name}.json').read_text())
    r,b,s=([tuple(q) for q in obj[k]] for k in ['red','blue','sources'])
    for label,points in zip('RBSV',(r,b,s,hull(r+b))):
        out+=f'def {name}{label} : List Pt := [\n  '+',\n  '.join(str(q) for q in points)+']\n\n'
    n=len(s)
    out+=f"""theorem {name}_geometry :
    {name}S.length = {n} ∧ {name}R.length = {n} ∧ {name}B.length = {n} ∧
    certificate {name}R {name}B {name}S {name}V := by
  unfold certificate strictHull
  decide +kernel

#print axioms {name}_geometry

"""
(root/'Check.lean').write_text(out+'end PointXRays\n')
