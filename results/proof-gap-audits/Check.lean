import Mathlib

/- Finite arithmetic cores. See PROOF.md for the detector and harmonic identifications. -/
namespace ProofGap
open Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Three times D₃(t/2), indexed by t modulo 6.
def kernel3 (t : ℤ) : ℤ := ![3,2,0,-1,0,2] (Fin.ofNat 6 (t % 6).toNat)
def cube (j : Fin 8) : ℤ × ℤ × ℤ :=
  ((j.val / 4 : ℕ) - (1 : ℤ), ((j.val / 2 % 2 : ℕ) : ℤ)-1, ((j.val % 2 : ℕ) : ℤ)-1)
def project2 (f : Fin 8 → ℤ) (v u w : Fin 3) : ℤ :=
  ∑ j, let (x,y,z) := cube j
       let (h,k) := if v = 0 then (-2*y,-2*z) else
                    if v = 1 then (2*x-2*y,x-2*z) else (-2*x,-2*z)
       f j * kernel3 (2*((u.val : ℤ)-1)+h) * kernel3 (2*((w.val : ℤ)-1)+k)
def f2 : Fin 8 → ℤ := ![-4,-1,2,0,2,0,-1,2]
def g2 : Fin 8 → ℤ := ![0,-1,-2,0,-2,0,3,2]
theorem three_signs : ∀ v u w, project2 g2 v u w =
    (if v = 1 then -1 else 1) * project2 f2 v u w := by decide +kernel

-- Three u-sites at z=0. l and r represent the two copies of the same
-- reflection-orbit mask character, recorded here as a single variable h.
theorem twin_marginal (h c : ℂ) :
    2*h + c + 2*h = 3*h + c + h := by ring
theorem twin_exit (m m' a : ℂ) (hm : m * star m = 1) :
    m * star (a * m' * m) = star (a*m') := by
  rw [star_mul, ← mul_assoc, hm, one_mul]
theorem twin_distinct : ¬ ∃ t : ℂ, t * 1 = -1 ∧ t * 2 = 2 := by
  rintro ⟨t,ht,h⟩
  rw [mul_one] at ht
  norm_num [ht] at h

-- Binary forms identified by their exponents of the first variable.
def first : Fin 4 → ℕ := ![2,1,0,2]
def second : Fin 4 → ℕ := ![0,3,4,2]
def cubicRows (starOnly : Bool) : Finset ℕ :=
  ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
    (fun p => starOnly = false ∨ p.1 = 0 ∨ p.2 = 0)).image
       (fun p => first p.1 + second p.2)
-- This particular specialization omits high exponents in the star.
theorem cubic_example : (cubicRows true).card = 6 ∧
    (cubicRows false).card = 7 := by decide +kernel

theorem central_wrap : Complex.exp (2 * Real.pi * Complex.I) = Complex.exp 0 := by
  rw [Complex.exp_two_pi_mul_I, Complex.exp_zero]

#print axioms three_signs
#print axioms twin_marginal
#print axioms twin_exit
#print axioms twin_distinct
#print axioms cubic_example
#print axioms central_wrap
end ProofGap

namespace RankThree
open Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def selected : Fin 27 → Fin 50 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,21,25,26,30,31,35,40]
def entry (i : Fin 50) (v : Fin 27) : ZMod 11 :=
  let j := ((i.val % 25 / 5 : ℕ) : ℤ)-2
  let k := ((i.val % 5 : ℕ) : ℤ)-2
  let x := ((v.val / 9 : ℕ) : ℤ)-1
  let y := ((v.val / 3 % 3 : ℕ) : ℤ)-1
  let z := ((v.val % 3 : ℕ) : ℤ)-1
  let b : ℤ := if i.val < 25 then -1 else 0
  (2 : ZMod 11)^((((-j+b*k)*x-2*(j*y+k*z)) % 10).toNat)
def sample : Matrix (Fin 27) (Fin 27) (ZMod 11) := fun i j => entry (selected i) j
def undo : Matrix (Fin 27) (Fin 27) (ZMod 11) := ![![8,7,0,0,4,6,7,2,9,4,8,10,5,6,1,1,0,10,1,0,0,6,0,3,0,5,7],![4,6,5,9,0,2,3,8,10,0,7,5,6,2,0,1,7,4,5,0,0,9,0,10,0,2,5],![6,6,10,7,6,6,0,8,6,6,7,3,3,2,7,0,3,1,6,0,0,8,0,4,0,3,2],![4,10,4,3,8,9,3,5,7,3,8,8,6,5,0,7,10,1,5,3,8,9,0,10,0,2,5],![8,1,4,9,4,5,5,4,9,10,9,9,5,9,2,0,2,7,7,3,5,9,7,0,8,3,10],![10,6,3,6,9,3,9,10,1,8,10,8,8,9,4,7,8,10,5,8,0,1,3,4,5,10,0],![6,6,10,5,10,6,0,2,0,2,7,9,3,1,7,2,9,2,6,7,4,8,0,4,0,3,2],![10,9,9,8,7,3,9,9,0,0,1,9,8,7,4,7,9,1,5,7,8,2,1,9,5,8,10],![4,5,0,7,7,3,7,10,0,3,1,4,4,10,2,8,4,5,8,4,0,0,2,5,10,2,6],![9,6,4,8,3,10,8,8,6,6,5,4,3,9,5,6,5,10,1,3,6,9,0,4,0,6,10],![8,3,4,0,0,1,5,4,8,7,6,9,8,7,5,10,9,7,4,6,2,1,0,8,0,5,5],![3,4,3,1,10,6,0,9,3,1,5,2,4,0,1,1,9,7,4,10,2,6,0,6,0,3,10],![8,10,9,2,8,5,5,2,10,2,1,0,8,6,5,8,7,8,4,9,7,1,0,8,0,5,5],![5,3,7,4,3,2,4,2,2,2,4,7,3,9,2,4,6,10,5,7,6,6,0,6,0,3,10],![4,10,0,0,7,4,10,7,8,7,7,3,7,5,6,8,6,10,5,8,6,1,0,5,0,7,2],![3,4,3,7,0,6,0,5,7,7,5,6,4,7,1,6,5,0,4,9,7,6,0,6,0,3,10],![4,8,9,9,8,6,10,10,5,7,9,0,7,4,6,10,9,0,5,7,6,1,0,5,0,7,2],![8,0,6,1,5,5,9,0,4,8,5,9,9,2,8,1,9,0,5,8,6,9,0,3,0,3,9],![1,5,2,4,7,0,8,0,2,8,3,4,7,5,6,1,3,4,4,5,8,6,4,9,3,3,9],![2,5,3,4,3,4,5,8,0,7,2,0,4,9,8,9,2,4,3,2,4,1,8,9,6,2,7],![2,1,9,3,0,10,0,5,3,4,10,6,2,9,3,10,3,3,1,4,9,8,0,1,0,5,10],![2,3,2,6,0,3,5,2,8,7,6,6,4,10,8,5,5,3,3,8,4,0,10,4,6,4,8],![8,2,2,8,2,3,5,2,4,5,7,5,7,4,10,2,2,5,6,1,2,4,9,5,1,7,3],![5,3,7,3,4,8,1,7,9,4,1,8,9,1,10,9,6,9,0,2,10,9,0,8,0,7,3],![2,1,9,10,4,10,0,4,8,2,10,7,2,3,3,3,9,9,1,0,0,8,0,1,0,5,10],![5,4,0,5,6,7,1,5,8,3,8,10,9,1,10,7,7,9,0,0,0,9,0,8,0,7,3],![4,4,8,3,7,10,2,5,6,9,2,3,10,1,8,10,0,4,7,0,0,6,0,9,0,1,2]]
theorem leftInverse : undo * sample = 1 := by decide +kernel
theorem injective : Function.Injective sample.mulVec := by
  intro x y h
  have h' := congrArg undo.mulVec h
  simpa only [mulVec_mulVec, leftInverse, one_mulVec] using h'
#print axioms injective
end RankThree

namespace Padded
/- Each base-512 digit is an element of F_q, q ≤ 89. The high bit of
each biased digit detects a required subtraction without a carry. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def plus (q unit r s : Nat) : Nat :=
  let t := r+s
  let flags := ((t+(256-q)*unit) &&& (256*unit)) >>> 8
  t-q*flags

def scale (q unit r : Nat) : Nat → Nat
  | 0 => 0
  | a+1 =>
    let half := scale q unit (plus q unit r r) ((a+1)/2)
    if (a+1)%2 = 1 then plus q unit half r else half
termination_by a => a

def pack (n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldr (fun i acc => f i + 512*acc) 0

-- Remove the first nonzero pivot, normalize, clear the digit in every remaining row.
def pivots (q unit : Nat) (col : Nat) (rows : List Nat) : Nat → Bool
  | 0 => true
  | fuel+1 =>
    let coeff := fun r : Nat => (r >>> (9*col)) % 512
    let (pre, tail) := rows.span (fun r => coeff r == 0)
    match tail with
    | [] => false
    | h :: rest =>
      let v := scale q unit h ((coeff h)^(q-2)%q)
      let next := rest.map fun r =>
        if coeff r == 0 then r else plus q unit r (scale q unit v (q-coeff r))
      pivots q unit (col+1) (pre++next) fuel

def centered (i size : Nat) : Int := (i : Int)-(size/2 : Nat)
def full (n d q root : Nat) (slopes : List (Int × Int)) : Bool := Id.run do
  let p := 2*n-1
  let size := n^3
  let order := p*d
  let powers := ((List.range order).map (fun i => root^i%q)).toArray
  let rows := slopes.flatMap fun (a,b) => (List.range (p*p)).map fun t =>
    let j := centered (t/p) p
    let k := centered (t%p) p
    pack size fun i =>
      let x := centered (i/(n*n)) n
      let y := centered (i/n%n) n
      let z := centered (i%n) n
      let e := (a*j+b*k)*x-(d : Int)*(j*y+k*z)
      powers[(e % (order : Int)).toNat]!
  return pivots q (pack size fun _ => 1) 0 rows size

theorem small_two : full 2 2 7 3 [(0,0),(1,0)] = true := by decide +kernel
#print axioms small_two
theorem four : full 4 2 29 4 [(-1,-1),(-1,1)] = true := by decide +kernel
#print axioms four
theorem five : full 5 4 37 2 [(-3,-3),(-3,-2)] = true := by decide +kernel
#print axioms five
end Padded
def selected6 : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226]
def selected7 : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,299,300,301,302,303,304,312,313,314,315,316,317,325,326,327,328,329,330,339,340,341,342,343,344,345,346,347,348,349,351,353,354,355,356,357,358,359,360,361,363,364,365,367,368,369,370,371,372,373,375,376,377,378,379,381,382,383,384,385,387,388,389,390,391,392,393,395,396,397,399,400,401,402,403,404,405,406,407,409,411,412,413,414,415,416,417,418,419,420,421,423,424,425,426,427,428,429,430,431,432,433,435,437,438,439,440,441,442,443,444,445,447,448,449,451,452,453,454,455,456,457,459,460,461,462,463,465,466,467,468,469,471,472,473,474,475,476,477]

namespace Cert
open Padded
def coeff (n d q root : Nat) (slopes : Array (Int × Int)) (row col : Nat) : Nat :=
  let p := 2*n-1
  let (a,b) := slopes[row/(p*p)]!
  let j := centered (row/p%p) p
  let k := centered (row%p) p
  let x := centered (col/(n*n)) n
  let y := centered (col/n%n) n
  let z := centered (col%n) n
  let exponent := (a*j+b*k)*x-(d:Int)*(j*y+k*z)
  root^((exponent % ((p*d : Nat) : Int)).toNat) % q

/- Certificate synthesis runs during elaboration. The checker below only trusts
the resulting natural-number literals after multiplying them by the stated rows. -/
def synthesize (N q : Nat) (row : Nat → Nat → Nat) : Array Nat := Id.run do
  let unit := pack (2*N) fun _ => 1
  let mut mat := ((List.range N).map fun i =>
    pack N (row i) + (1 <<< (9*(N+i)))).toArray
  for k in [:N] do
    let digit := fun r : Nat => (r >>> (9*k)) % 512
    let mut pivot := k
    for i in [k:N] do
      if digit mat[i]! != 0 then
        pivot := i
        break
    mat := mat.swapIfInBounds k pivot
    let normalized := scale q unit mat[k]! ((digit mat[k]!)^(q-2)%q)
    mat := mat.set! k normalized
    for i in [:N] do
      if i != k then
        let a := digit mat[i]!
        if a != 0 then mat := mat.set! i (plus q unit mat[i]! (scale q unit normalized (q-a)))
  return mat.map fun r =>
    (List.range N).foldr (fun i acc => ((r >>> (9*(N+i)))%512) + (acc <<< 22)) 0

def e6 (i j : Nat) := coeff 6 4 89 9 #[(-1,1),(-2,1)] selected6[i]! j
def e7 (i j : Nat) := coeff 7 4 53 2 #[(0,2),(-2,2),(-1,1)] selected7[i]! j

open Lean Elab Term in
elab "rightInverse% " n:num : term => do
  let table := if n.getNat == 6 then synthesize 216 89 e6 else synthesize 343 53 e7
  let terms := table.map (fun x => Syntax.mkNumLit (toString x))
  elabTerm (← `(#[$[$terms],*])) (some (mkApp (mkConst ``Array [.zero]) (mkConst ``Nat)))

def inverse6 : Array Nat := rightInverse% 6
def inverse7 : Array Nat := rightInverse% 7
def checkRow (N q : Nat) (entry : Nat → Nat → Nat) (inverse : Array Nat) (i : Nat) : Bool :=
  let dot := (List.range N).foldl (fun acc k => acc + entry i k * inverse[k]!) 0
  (List.range N).all fun j => (((dot >>> (22*j)) % (2^22)) % q) == (if i=j then 1 else 0)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def bounded (N q : Nat) (w : Array Nat) : Bool :=
  w.size == N && w.all fun r => r >>> (22*N) == 0 &&
    (List.range N).all fun j => ((r >>> (22*j)) % (2^22)) < q
theorem bounds6 : bounded 216 89 inverse6 = true := by decide +kernel
theorem bounds7 : bounded 343 53 inverse7 = true := by decide +kernel
#print axioms bounds6
#print axioms bounds7
theorem rows6_0 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+0)) = true := by decide +kernel
theorem rows6_12 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+12)) = true := by decide +kernel
theorem rows6_24 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+24)) = true := by decide +kernel
theorem rows6_36 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+36)) = true := by decide +kernel
theorem rows6_48 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+48)) = true := by decide +kernel
theorem rows6_60 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+60)) = true := by decide +kernel
theorem rows6_72 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+72)) = true := by decide +kernel
theorem rows6_84 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+84)) = true := by decide +kernel
theorem rows6_96 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+96)) = true := by decide +kernel
theorem rows6_108 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+108)) = true := by decide +kernel
theorem rows6_120 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+120)) = true := by decide +kernel
theorem rows6_132 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+132)) = true := by decide +kernel
theorem rows6_144 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+144)) = true := by decide +kernel
theorem rows6_156 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+156)) = true := by decide +kernel
theorem rows6_168 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+168)) = true := by decide +kernel
theorem rows6_180 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+180)) = true := by decide +kernel
theorem rows6_192 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+192)) = true := by decide +kernel
theorem rows6_204 : ((List.range 12).all fun i => checkRow 216 89 e6 inverse6 (i+204)) = true := by decide +kernel
#print axioms rows6_0
theorem rows7_0 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+0)) = true := by decide +kernel
theorem rows7_12 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+12)) = true := by decide +kernel
theorem rows7_24 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+24)) = true := by decide +kernel
theorem rows7_36 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+36)) = true := by decide +kernel
theorem rows7_48 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+48)) = true := by decide +kernel
theorem rows7_60 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+60)) = true := by decide +kernel
theorem rows7_72 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+72)) = true := by decide +kernel
theorem rows7_84 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+84)) = true := by decide +kernel
theorem rows7_96 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+96)) = true := by decide +kernel
theorem rows7_108 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+108)) = true := by decide +kernel
theorem rows7_120 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+120)) = true := by decide +kernel
theorem rows7_132 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+132)) = true := by decide +kernel
theorem rows7_144 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+144)) = true := by decide +kernel
theorem rows7_156 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+156)) = true := by decide +kernel
theorem rows7_168 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+168)) = true := by decide +kernel
theorem rows7_180 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+180)) = true := by decide +kernel
theorem rows7_192 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+192)) = true := by decide +kernel
theorem rows7_204 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+204)) = true := by decide +kernel
theorem rows7_216 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+216)) = true := by decide +kernel
theorem rows7_228 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+228)) = true := by decide +kernel
theorem rows7_240 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+240)) = true := by decide +kernel
theorem rows7_252 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+252)) = true := by decide +kernel
theorem rows7_264 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+264)) = true := by decide +kernel
theorem rows7_276 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+276)) = true := by decide +kernel
theorem rows7_288 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+288)) = true := by decide +kernel
theorem rows7_300 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+300)) = true := by decide +kernel
theorem rows7_312 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+312)) = true := by decide +kernel
theorem rows7_324 : ((List.range 12).all fun i => checkRow 343 53 e7 inverse7 (i+324)) = true := by decide +kernel
theorem rows7_336 : ((List.range 7).all fun i => checkRow 343 53 e7 inverse7 (i+336)) = true := by decide +kernel
#print axioms rows7_0

private theorem outsideBlock {P : Nat → Bool} {start len k : Nat}
    (h : ((List.range len).all fun i => P (i+start)) = true)
    (bad : P k ≠ true) : k < start ∨ start+len ≤ k := by
  by_contra! hn
  have mem : k-start ∈ List.range len := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp h (k-start) mem
  change P (k-start+start) = true at ok
  rw [show k-start+start=k by omega] at ok
  exact bad ok

theorem rightInverse6 (k : Fin 216) : checkRow 216 89 e6 inverse6 k = true := by
  by_contra bad
  have hk := k.isLt
  have h0 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_0 bad
  have h12 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_12 bad
  have h24 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_24 bad
  have h36 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_36 bad
  have h48 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_48 bad
  have h60 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_60 bad
  have h72 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_72 bad
  have h84 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_84 bad
  have h96 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_96 bad
  have h108 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_108 bad
  have h120 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_120 bad
  have h132 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_132 bad
  have h144 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_144 bad
  have h156 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_156 bad
  have h168 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_168 bad
  have h180 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_180 bad
  have h192 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_192 bad
  have h204 := outsideBlock (P := checkRow 216 89 e6 inverse6) rows6_204 bad
  omega
#print axioms rightInverse6
theorem rightInverse7 (k : Fin 343) : checkRow 343 53 e7 inverse7 k = true := by
  by_contra bad
  have hk := k.isLt
  have h0 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_0 bad
  have h12 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_12 bad
  have h24 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_24 bad
  have h36 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_36 bad
  have h48 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_48 bad
  have h60 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_60 bad
  have h72 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_72 bad
  have h84 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_84 bad
  have h96 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_96 bad
  have h108 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_108 bad
  have h120 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_120 bad
  have h132 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_132 bad
  have h144 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_144 bad
  have h156 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_156 bad
  have h168 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_168 bad
  have h180 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_180 bad
  have h192 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_192 bad
  have h204 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_204 bad
  have h216 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_216 bad
  have h228 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_228 bad
  have h240 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_240 bad
  have h252 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_252 bad
  have h264 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_264 bad
  have h276 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_276 bad
  have h288 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_288 bad
  have h300 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_300 bad
  have h312 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_312 bad
  have h324 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_324 bad
  have h336 := outsideBlock (P := checkRow 343 53 e7 inverse7) rows7_336 bad
  omega
#print axioms rightInverse7
end Cert

namespace Axial
noncomputable section
open Finset
def rev (u : Fin 3) : Fin 3 := ![2,1,0] u
def A (u z : Fin 3) : ℂ :=
  if u = 1 then 1 else if z = 1 then 2 else 0
def B (u z : Fin 3) : ℂ :=
  if z = 1 then ![1,1,3] u else A u z
def twin (F m : Fin 3 → Fin 3 → ℂ) (u z : Fin 3) : ℂ :=
  star (F (rev u) (rev z) * m (rev u) (rev z) * m u z)
theorem original_margins (z : Fin 3) :
    ∑ u, A u z = ∑ u, B u z := by
  fin_cases z <;> norm_num [Fin.sum_univ_three,A,B]
theorem reflected_margins (m : Fin 3 → Fin 3 → ℂ) (z : Fin 3) :
    ∑ u, twin A m u z = ∑ u, twin B m u z := by
  fin_cases z <;> norm_num [Fin.sum_univ_three,A,B,twin,rev,star_mul]
  simp [map_ofNat]
  ring
theorem sum_seven : (∑ z, ∑ u, A u z) = 7 := by norm_num [Fin.sum_univ_three,A]
theorem unequal : A ≠ B := by
  intro h
  have h' := congrFun (congrFun h 0) 1
  norm_num [A,B] at h'
#print axioms original_margins
#print axioms reflected_margins
#print axioms sum_seven
#print axioms unequal
end
end Axial

namespace BandDesign
def allowed (i e : ℕ) : Prop := e=0 ∨ e=i ∨ e=2*i
/-- Multiplication of the three chosen binary forms in each band covers every target monomial. -/
theorem covers (l e : ℕ) (hl : 2 ≤ l) (he : e ≤ 2*l) :
    ∃ i j a b : ℕ, 0 < i ∧ 0 < j ∧ i+j=l ∧ allowed i a ∧ allowed j b ∧ a+b=e := by
  by_cases hz : e=0
  · exact ⟨1,l-1,0,0,by omega,by omega,by omega,Or.inl rfl,Or.inl rfl,by omega⟩
  by_cases htop : e=2*l
  · exact ⟨1,l-1,2,2*(l-1),by omega,by omega,by omega,
      Or.inr (Or.inr rfl),Or.inr (Or.inr rfl),by omega⟩
  by_cases hlt : e < l
  · exact ⟨e,l-e,e,0,by omega,by omega,by omega,Or.inr (Or.inl rfl),Or.inl rfl,by omega⟩
  by_cases heq : e=l
  · exact ⟨1,l-1,1,l-1,by omega,by omega,by omega,
      Or.inr (Or.inl rfl),Or.inr (Or.inl rfl),by omega⟩
  exact ⟨2*l-e,e-l,2*l-e,2*(e-l),by omega,by omega,by omega,
    Or.inr (Or.inl rfl),Or.inr (Or.inr rfl),by omega⟩
#print axioms covers
end BandDesign

theorem opposite_quadratures (a b : ℝ) :
    Complex.normSq ⟨a,b⟩ = Complex.normSq ⟨a,-b⟩ := by
  simp [Complex.normSq_apply]
#print axioms opposite_quadratures
