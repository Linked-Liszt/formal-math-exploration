import Mathlib

namespace PublishedClaimAudits

/-- Four labelled points. Each row sums the values at its two endpoints. -/
def rows : List (List Int) :=
  [[1,1,0,0], [1,0,1,0], [1,0,0,1], [0,1,1,0], [0,1,0,1], [0,0,1,1]]

/-- Laplace expansion along the first row (input square in the use below). -/
def det : List (List Int) → Int
  | [] => 1
  | r :: rs => ((List.range r.length).map fun j =>
      (-1 : Int)^j * r[j]! * det (rs.map (·.eraseIdx j))).sum
termination_by m => m.length

theorem fourPointBases :
    ((rows.sublistsLen 4).filter fun m => det m != 0).length = 12 := by decide +kernel

/-- Number of connected odd-unicyclic graphs on a prescribed label set,
as evaluated by the cycle and forest formula in PROOF.md. -/
def connected (n : Nat) : Nat :=
  ((List.range (n+1)).map fun k =>
    if 3 ≤ k ∧ k % 2 = 1 then
      n.choose k * ((k-1).factorial / 2) *
        (if k = n then 1 else k * n^(n-k-1)) else 0).sum

/-- Add the component containing the least label. Index zero is the empty graph. -/
def totals (n : Nat) : List Nat :=
  (List.range n).foldl (fun acc m =>
    acc ++ [((List.range (m+1)).map fun j =>
      m.choose j * connected (j+1) * acc[m-j]!).sum]) [1]

theorem countsAtEightAndSixteen :
    (totals 16)[8]! = 937440 ∧ (totals 16)[16]! = 984014621487058560 := by decide +kernel

#print axioms fourPointBases
#print axioms countsAtEightAndSixteen
end PublishedClaimAudits

namespace PublishedClaimAudits

/-- Bridge from the corrected upper polynomials on printed p. 25 to the
determinant and adjugate used in the two-hidden-vertex proof. -/
theorem upperBlockPolynomials (d e g h i j k l o p q : ℚ) :
    let gamma := g*h*l*q*(d*e+d*j+d*k+e*i+e*j+i*j+i*k+j*k)
    let delta := g*h*l*q*(d*p+i*p+e*o+k*o+j*o+j*p+o*p)
    let left := d+i+j+o
    let right := e+k+j+p
    gamma + delta = g*h*l*q*(left*right-j^2) ∧
    gamma + (d+i)*g*h*l*p*q = g*h*l*q*(right*(d+i)+j*(e+k)) ∧
    gamma + (e+k)*g*h*l*o*q = g*h*l*q*(j*(d+i)+left*(e+k)) := by
  dsimp
  exact ⟨by ring, by ring, by ring⟩

/-- Corresponding lower polynomials, with port order n,m. -/
theorem lowerBlockPolynomials (a b g h l m n q : ℚ) :
    let alpha := g*m*n+g*m*q+g*n*q+m*n*q
    let beta := q*(a*b+a*g+a*h+a*n+b*g+b*l+b*m+g*h+g*l+h*l+h*m+l*n)
    let s := alpha+beta
    let left := b+h+n+g
    let right := a+l+m+g
    s-g*m*n = q*(left*right-g^2) ∧
    s-q*(right*(b+h)+g*(a+l)) = alpha+(a+l)*n*q ∧
    s-q*(g*(b+h)+left*(a+l)) = alpha+(b+h)*m*q := by
  dsimp
  exact ⟨by ring, by ring, by ring⟩

#print axioms upperBlockPolynomials
#print axioms lowerBlockPolynomials
end PublishedClaimAudits
