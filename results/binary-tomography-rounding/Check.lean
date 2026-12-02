import Mathlib

namespace BinaryTomography

abbrev Pixel := Fin 63
abbrev Line := Fin 92
abbrev Image := Pixel → ℚ

/-- Flatten (x,y) to 9*x+y. Within each of the four views, order the
nonempty lines by increasing a*y-b*x. The first two blocks have 9 and 7 lines. -/
def pixels (r : Line) : List Pixel := match r.val with
  | 0 => [0, 9, 18, 27, 36, 45, 54]
  | 1 => [1, 10, 19, 28, 37, 46, 55]
  | 2 => [2, 11, 20, 29, 38, 47, 56]
  | 3 => [3, 12, 21, 30, 39, 48, 57]
  | 4 => [4, 13, 22, 31, 40, 49, 58]
  | 5 => [5, 14, 23, 32, 41, 50, 59]
  | 6 => [6, 15, 24, 33, 42, 51, 60]
  | 7 => [7, 16, 25, 34, 43, 52, 61]
  | 8 => [8, 17, 26, 35, 44, 53, 62]
  | 9 => [54, 55, 56, 57, 58, 59, 60, 61, 62]
  | 10 => [45, 46, 47, 48, 49, 50, 51, 52, 53]
  | 11 => [36, 37, 38, 39, 40, 41, 42, 43, 44]
  | 12 => [27, 28, 29, 30, 31, 32, 33, 34, 35]
  | 13 => [18, 19, 20, 21, 22, 23, 24, 25, 26]
  | 14 => [9, 10, 11, 12, 13, 14, 15, 16, 17]
  | 15 => [0, 1, 2, 3, 4, 5, 6, 7, 8]
  | 16 => [54]
  | 17 => [55]
  | 18 => [45]
  | 19 => [56]
  | 20 => [46]
  | 21 => [36, 57]
  | 22 => [47]
  | 23 => [37, 58]
  | 24 => [27, 48]
  | 25 => [38, 59]
  | 26 => [28, 49]
  | 27 => [18, 39, 60]
  | 28 => [29, 50]
  | 29 => [19, 40, 61]
  | 30 => [9, 30, 51]
  | 31 => [20, 41, 62]
  | 32 => [10, 31, 52]
  | 33 => [0, 21, 42]
  | 34 => [11, 32, 53]
  | 35 => [1, 22, 43]
  | 36 => [12, 33]
  | 37 => [2, 23, 44]
  | 38 => [13, 34]
  | 39 => [3, 24]
  | 40 => [14, 35]
  | 41 => [4, 25]
  | 42 => [15]
  | 43 => [5, 26]
  | 44 => [16]
  | 45 => [6]
  | 46 => [17]
  | 47 => [7]
  | 48 => [8]
  | 49 => [54]
  | 50 => [55]
  | 51 => [45]
  | 52 => [56]
  | 53 => [46]
  | 54 => [36]
  | 55 => [57]
  | 56 => [47]
  | 57 => [37]
  | 58 => [27, 58]
  | 59 => [48]
  | 60 => [38]
  | 61 => [28, 59]
  | 62 => [18, 49]
  | 63 => [39]
  | 64 => [29, 60]
  | 65 => [19, 50]
  | 66 => [9, 40]
  | 67 => [30, 61]
  | 68 => [20, 51]
  | 69 => [10, 41]
  | 70 => [0, 31, 62]
  | 71 => [21, 52]
  | 72 => [11, 42]
  | 73 => [1, 32]
  | 74 => [22, 53]
  | 75 => [12, 43]
  | 76 => [2, 33]
  | 77 => [23]
  | 78 => [13, 44]
  | 79 => [3, 34]
  | 80 => [24]
  | 81 => [14]
  | 82 => [4, 35]
  | 83 => [25]
  | 84 => [15]
  | 85 => [5]
  | 86 => [26]
  | 87 => [16]
  | 88 => [6]
  | 89 => [17]
  | 90 => [7]
  | _ => [8]

def sumOn : List Pixel → Image →ₗ[ℚ] ℚ
  | [] => 0
  | i :: rest => LinearMap.proj i + sumOn rest

def W : Image →ₗ[ℚ] (Line → ℚ) := LinearMap.pi fun r => sumOn (pixels r)

def ghost (i : Pixel) : ℚ := match i.val with
  | 0 | 10 | 22 | 30 | 32 | 40 | 52 | 62 => 1
  | 1 | 9 | 21 | 41 | 53 | 61 => -1
  | 31 => -2
  | _ => 0

def binary (i : Pixel) : ℚ := if ghost i > 0 then 1 else 0

theorem binary_values (i : Pixel) : binary i = 0 ∨ binary i = 1 := by
  unfold binary
  split <;> simp

def central : Image := binary - (4/9 : ℚ) • ghost

def dualNumerator (r : Line) : ℚ := match r.val with
  | 60 => -62
  | 61 => -56
  | 62 => -46
  | 63 => -42
  | 64 => -36
  | 65 => -30
  | 66 => -21
  | 57 => -20
  | 67 => -16
  | 68 => -15
  | 69 => -11
  | 54 | 58 => -10
  | 9 | 10 => -6
  | 72 => -5
  | 70 => -4
  | 71 => -1
  | 16 | 17 | 18 | 20 => 2
  | 0 | 1 => 4
  | 33 | 34 | 74 => 5
  | 19 | 21 | 22 | 24 => 6
  | 32 => 12
  | 31 => 15
  | 23 => 16
  | 30 => 21
  | 29 => 26
  | 28 => 36
  | 27 => 42
  | 26 => 52
  | 25 => 62
  | _ => 0

/-- Backprojection with the transposed line-incidence matrix. -/
def backproject (v : Line → ℚ) (i : Pixel) : ℚ :=
  ((List.finRange 92).map fun r => if i ∈ pixels r then v r else 0).sum

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def view (r : Line) : Fin 4 :=
  if r.val < 9 then 0 else if r.val < 16 then 1 else if r.val < 49 then 2 else 3

def intercept (v : Fin 4) (i : Pixel) : ℤ :=
  let x : ℤ := i.val / 9
  let y : ℤ := i.val % 9
  match v.val with
  | 0 => y
  | 1 => -x
  | 2 => 2*y - 3*x
  | _ => 3*y - 4*x

/-- Every pixel has a line in each view, and the tabulated rows consist
exactly of all pixels with the same intercept in that view. -/
theorem lineGeometry :
    (∀ (v : Fin 4) (i : Pixel), (((List.finRange 92).filter (fun r => view r == v)).flatMap
        pixels).count i = 1) ∧
    (∀ r : Line, pixels r = (List.finRange 63).filter (fun j =>
        intercept (view r) j == intercept (view r) (pixels r).head!)) := by
  constructor
  · intro v
    fin_cases v <;> decide +kernel
  · intro r
    fin_cases r <;> decide +kernel

theorem rowSpaceCertificate :
    ∀ i, backproject (fun r => dualNumerator r / 9) i = central i := by decide +kernel

theorem ghostInvisible : W ghost = 0 := by
  funext r
  exact (by decide +kernel : ∀ s : Line, W ghost s = 0) r

theorem centralFeasible : W central = W binary := by
  simp [central, ghostInvisible]

/-- Peeling certificate. Each displayed row has only one coordinate whose
vanishing has not already been established. -/
private theorem pinned (d : Image) (hd : W d = 0) (h0 : d 0 = 0) : d = 0 := by
  have h54 : d 54 = 0 := by
    have e : d 54 + (0) = 0 := congrFun hd 16
    simpa only [add_zero, zero_add] using e
  have h55 : d 55 = 0 := by
    have e : d 55 + (0) = 0 := congrFun hd 17
    simpa only [add_zero, zero_add] using e
  have h45 : d 45 = 0 := by
    have e : d 45 + (0) = 0 := congrFun hd 18
    simpa only [add_zero, zero_add] using e
  have h56 : d 56 = 0 := by
    have e : d 56 + (0) = 0 := congrFun hd 19
    simpa only [add_zero, zero_add] using e
  have h46 : d 46 = 0 := by
    have e : d 46 + (0) = 0 := congrFun hd 20
    simpa only [add_zero, zero_add] using e
  have h47 : d 47 = 0 := by
    have e : d 47 + (0) = 0 := congrFun hd 22
    simpa only [add_zero, zero_add] using e
  have h15 : d 15 = 0 := by
    have e : d 15 + (0) = 0 := congrFun hd 42
    simpa only [add_zero, zero_add] using e
  have h16 : d 16 = 0 := by
    have e : d 16 + (0) = 0 := congrFun hd 44
    simpa only [add_zero, zero_add] using e
  have h6 : d 6 = 0 := by
    have e : d 6 + (0) = 0 := congrFun hd 45
    simpa only [add_zero, zero_add] using e
  have h17 : d 17 = 0 := by
    have e : d 17 + (0) = 0 := congrFun hd 46
    simpa only [add_zero, zero_add] using e
  have h7 : d 7 = 0 := by
    have e : d 7 + (0) = 0 := congrFun hd 47
    simpa only [add_zero, zero_add] using e
  have h8 : d 8 = 0 := by
    have e : d 8 + (0) = 0 := congrFun hd 48
    simpa only [add_zero, zero_add] using e
  have h36 : d 36 = 0 := by
    have e : d 36 + (0) = 0 := congrFun hd 54
    simpa only [add_zero, zero_add] using e
  have h57 : d 57 = 0 := by
    have e : d 36 + (d 57 + (0)) = 0 := congrFun hd 21
    simpa only [h36, add_zero, zero_add] using e
  have h37 : d 37 = 0 := by
    have e : d 37 + (0) = 0 := congrFun hd 57
    simpa only [add_zero, zero_add] using e
  have h58 : d 58 = 0 := by
    have e : d 37 + (d 58 + (0)) = 0 := congrFun hd 23
    simpa only [h37, add_zero, zero_add] using e
  have h27 : d 27 = 0 := by
    have e : d 27 + (d 58 + (0)) = 0 := congrFun hd 58
    simpa only [h58, add_zero, zero_add] using e
  have h48 : d 48 = 0 := by
    have e : d 27 + (d 48 + (0)) = 0 := congrFun hd 24
    simpa only [h27, add_zero, zero_add] using e
  have h38 : d 38 = 0 := by
    have e : d 38 + (0) = 0 := congrFun hd 60
    simpa only [add_zero, zero_add] using e
  have h59 : d 59 = 0 := by
    have e : d 38 + (d 59 + (0)) = 0 := congrFun hd 25
    simpa only [h38, add_zero, zero_add] using e
  have h28 : d 28 = 0 := by
    have e : d 28 + (d 59 + (0)) = 0 := congrFun hd 61
    simpa only [h59, add_zero, zero_add] using e
  have h49 : d 49 = 0 := by
    have e : d 28 + (d 49 + (0)) = 0 := congrFun hd 26
    simpa only [h28, add_zero, zero_add] using e
  have h18 : d 18 = 0 := by
    have e : d 18 + (d 49 + (0)) = 0 := congrFun hd 62
    simpa only [h49, add_zero, zero_add] using e
  have h9 : d 9 = 0 := by
    have e : d 0 + (d 9 + (d 18 + (d 27 + (d 36 + (d 45 + (d 54 + (0))))))) = 0 := congrFun hd 0
    simpa only [h0, h18, h27, h36, h45, h54, add_zero, zero_add] using e
  have h39 : d 39 = 0 := by
    have e : d 39 + (0) = 0 := congrFun hd 63
    simpa only [add_zero, zero_add] using e
  have h60 : d 60 = 0 := by
    have e : d 18 + (d 39 + (d 60 + (0))) = 0 := congrFun hd 27
    simpa only [h18, h39, add_zero, zero_add] using e
  have h29 : d 29 = 0 := by
    have e : d 29 + (d 60 + (0)) = 0 := congrFun hd 64
    simpa only [h60, add_zero, zero_add] using e
  have h50 : d 50 = 0 := by
    have e : d 29 + (d 50 + (0)) = 0 := congrFun hd 28
    simpa only [h29, add_zero, zero_add] using e
  have h19 : d 19 = 0 := by
    have e : d 19 + (d 50 + (0)) = 0 := congrFun hd 65
    simpa only [h50, add_zero, zero_add] using e
  have h40 : d 40 = 0 := by
    have e : d 9 + (d 40 + (0)) = 0 := congrFun hd 66
    simpa only [h9, add_zero, zero_add] using e
  have h61 : d 61 = 0 := by
    have e : d 19 + (d 40 + (d 61 + (0))) = 0 := congrFun hd 29
    simpa only [h19, h40, add_zero, zero_add] using e
  have h62 : d 62 = 0 := by
    have e : d 54 + (d 55 + (d 56 + (d 57 + (d 58 + (d 59 + (d 60 + (d 61 + (d 62 + (0))))))))) = 0 := congrFun hd 9
    simpa only [h54, h55, h56, h57, h58, h59, h60, h61, add_zero, zero_add] using e
  have h30 : d 30 = 0 := by
    have e : d 30 + (d 61 + (0)) = 0 := congrFun hd 67
    simpa only [h61, add_zero, zero_add] using e
  have h51 : d 51 = 0 := by
    have e : d 9 + (d 30 + (d 51 + (0))) = 0 := congrFun hd 30
    simpa only [h9, h30, add_zero, zero_add] using e
  have h20 : d 20 = 0 := by
    have e : d 20 + (d 51 + (0)) = 0 := congrFun hd 68
    simpa only [h51, add_zero, zero_add] using e
  have h41 : d 41 = 0 := by
    have e : d 20 + (d 41 + (d 62 + (0))) = 0 := congrFun hd 31
    simpa only [h20, h62, add_zero, zero_add] using e
  have h10 : d 10 = 0 := by
    have e : d 10 + (d 41 + (0)) = 0 := congrFun hd 69
    simpa only [h41, add_zero, zero_add] using e
  have h1 : d 1 = 0 := by
    have e : d 1 + (d 10 + (d 19 + (d 28 + (d 37 + (d 46 + (d 55 + (0))))))) = 0 := congrFun hd 1
    simpa only [h10, h19, h28, h37, h46, h55, add_zero, zero_add] using e
  have h31 : d 31 = 0 := by
    have e : d 0 + (d 31 + (d 62 + (0))) = 0 := congrFun hd 70
    simpa only [h0, h62, add_zero, zero_add] using e
  have h52 : d 52 = 0 := by
    have e : d 10 + (d 31 + (d 52 + (0))) = 0 := congrFun hd 32
    simpa only [h10, h31, add_zero, zero_add] using e
  have h53 : d 53 = 0 := by
    have e : d 45 + (d 46 + (d 47 + (d 48 + (d 49 + (d 50 + (d 51 + (d 52 + (d 53 + (0))))))))) = 0 := congrFun hd 10
    simpa only [h45, h46, h47, h48, h49, h50, h51, h52, add_zero, zero_add] using e
  have h21 : d 21 = 0 := by
    have e : d 21 + (d 52 + (0)) = 0 := congrFun hd 71
    simpa only [h52, add_zero, zero_add] using e
  have h42 : d 42 = 0 := by
    have e : d 0 + (d 21 + (d 42 + (0))) = 0 := congrFun hd 33
    simpa only [h0, h21, add_zero, zero_add] using e
  have h11 : d 11 = 0 := by
    have e : d 11 + (d 42 + (0)) = 0 := congrFun hd 72
    simpa only [h42, add_zero, zero_add] using e
  have h2 : d 2 = 0 := by
    have e : d 2 + (d 11 + (d 20 + (d 29 + (d 38 + (d 47 + (d 56 + (0))))))) = 0 := congrFun hd 2
    simpa only [h11, h20, h29, h38, h47, h56, add_zero, zero_add] using e
  have h32 : d 32 = 0 := by
    have e : d 11 + (d 32 + (d 53 + (0))) = 0 := congrFun hd 34
    simpa only [h11, h53, add_zero, zero_add] using e
  have h22 : d 22 = 0 := by
    have e : d 22 + (d 53 + (0)) = 0 := congrFun hd 74
    simpa only [h53, add_zero, zero_add] using e
  have h43 : d 43 = 0 := by
    have e : d 1 + (d 22 + (d 43 + (0))) = 0 := congrFun hd 35
    simpa only [h1, h22, add_zero, zero_add] using e
  have h44 : d 44 = 0 := by
    have e : d 36 + (d 37 + (d 38 + (d 39 + (d 40 + (d 41 + (d 42 + (d 43 + (d 44 + (0))))))))) = 0 := congrFun hd 11
    simpa only [h36, h37, h38, h39, h40, h41, h42, h43, add_zero, zero_add] using e
  have h23 : d 23 = 0 := by
    have e : d 2 + (d 23 + (d 44 + (0))) = 0 := congrFun hd 37
    simpa only [h2, h44, add_zero, zero_add] using e
  have h12 : d 12 = 0 := by
    have e : d 12 + (d 43 + (0)) = 0 := congrFun hd 75
    simpa only [h43, add_zero, zero_add] using e
  have h3 : d 3 = 0 := by
    have e : d 3 + (d 12 + (d 21 + (d 30 + (d 39 + (d 48 + (d 57 + (0))))))) = 0 := congrFun hd 3
    simpa only [h12, h21, h30, h39, h48, h57, add_zero, zero_add] using e
  have h33 : d 33 = 0 := by
    have e : d 12 + (d 33 + (0)) = 0 := congrFun hd 36
    simpa only [h12, add_zero, zero_add] using e
  have h24 : d 24 = 0 := by
    have e : d 6 + (d 15 + (d 24 + (d 33 + (d 42 + (d 51 + (d 60 + (0))))))) = 0 := congrFun hd 6
    simpa only [h6, h15, h33, h42, h51, h60, add_zero, zero_add] using e
  have h13 : d 13 = 0 := by
    have e : d 13 + (d 44 + (0)) = 0 := congrFun hd 78
    simpa only [h44, add_zero, zero_add] using e
  have h4 : d 4 = 0 := by
    have e : d 4 + (d 13 + (d 22 + (d 31 + (d 40 + (d 49 + (d 58 + (0))))))) = 0 := congrFun hd 4
    simpa only [h13, h22, h31, h40, h49, h58, add_zero, zero_add] using e
  have h14 : d 14 = 0 := by
    have e : d 9 + (d 10 + (d 11 + (d 12 + (d 13 + (d 14 + (d 15 + (d 16 + (d 17 + (0))))))))) = 0 := congrFun hd 14
    simpa only [h9, h10, h11, h12, h13, h15, h16, h17, add_zero, zero_add] using e
  have h5 : d 5 = 0 := by
    have e : d 5 + (d 14 + (d 23 + (d 32 + (d 41 + (d 50 + (d 59 + (0))))))) = 0 := congrFun hd 5
    simpa only [h14, h23, h32, h41, h50, h59, add_zero, zero_add] using e
  have h34 : d 34 = 0 := by
    have e : d 13 + (d 34 + (0)) = 0 := congrFun hd 38
    simpa only [h13, add_zero, zero_add] using e
  have h25 : d 25 = 0 := by
    have e : d 7 + (d 16 + (d 25 + (d 34 + (d 43 + (d 52 + (d 61 + (0))))))) = 0 := congrFun hd 7
    simpa only [h7, h16, h34, h43, h52, h61, add_zero, zero_add] using e
  have h35 : d 35 = 0 := by
    have e : d 27 + (d 28 + (d 29 + (d 30 + (d 31 + (d 32 + (d 33 + (d 34 + (d 35 + (0))))))))) = 0 := congrFun hd 12
    simpa only [h27, h28, h29, h30, h31, h32, h33, h34, add_zero, zero_add] using e
  have h26 : d 26 = 0 := by
    have e : d 8 + (d 17 + (d 26 + (d 35 + (d 44 + (d 53 + (d 62 + (0))))))) = 0 := congrFun hd 8
    simpa only [h8, h17, h35, h44, h53, h62, add_zero, zero_add] using e
  funext i
  fin_cases i <;> assumption

theorem binaryUnique (x : Image) (hx : ∀ i, x i = 0 ∨ x i = 1)
    (data : W x = W binary) : x = binary := by
  let a := x 0 - binary 0
  let d := x - binary - a • ghost
  have hz : d 0 = 0 := by
    change x 0 - binary 0 - a * 1 = 0
    simp [a]
  have hker : W d = 0 := by simp [d, data, ghostInvisible]
  have h := pinned d hker hz
  have ed := congrFun h 31
  change x 31 - 0 - a * (-2) = 0 at ed
  have ha : a = 0 := by
    change x 0 - 1 = 0
    change x 31 - 0 - (x 0 - 1) * (-2) = 0 at ed
    rcases hx 0 with H | H <;> rcases hx 31 with K | K <;> linarith
  simpa [d, ha, sub_eq_zero] using h

/-- Equality can occur only at the central reconstruction. -/
theorem centralMinimum (x : Image) (data : W x = W binary) :
    dotProduct central central ≤ dotProduct x x ∧
    (dotProduct central central = dotProduct x x → x = central) := by
  let a := x 0 - central 0
  let d := x - central - a • ghost
  have hz : d 0 = 0 := by
    change x 0 - central 0 - a * 1 = 0
    simp [a]
  have hd : W d = 0 := by simp [d, data, centralFeasible, ghostInvisible]
  have eqn := pinned d hd hz
  change x - central - a • ghost = 0 at eqn
  have hx : x = central + a • ghost := by
    calc
      x = x - central - a • ghost + (central + a • ghost) := by abel
      _ = _ := by rw [eqn, zero_add]
  have cg : dotProduct central ghost = 0 := by decide +kernel
  have gc : dotProduct ghost central = 0 := by decide +kernel
  have gg : dotProduct ghost ghost = 18 := by decide +kernel
  rw [hx]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    cg, gc, gg, smul_eq_mul, mul_zero, add_zero, zero_add]
  constructor
  · nlinarith [sq_nonneg a]
  · intro h
    have ha : a = 0 := by nlinarith [sq_nonneg a]
    simp [ha]

theorem wrongPixel : binary 31 = 0 ∧ central 31 = 8/9 ∧
    (if central 31 < 1/2 then (0:ℚ) else 1) ≠ binary 31 := by decide +kernel

theorem coefficientMismatch :
    round (central 31) = 1 ∧
    central 31 - (round (central 31) : ℚ) = -1/9 ∧
    central 31 - (round (central 31) : ℚ) ≠ -4/9 := by decide +kernel

#print axioms coefficientMismatch
#print axioms lineGeometry
#print axioms centralMinimum
#print axioms binary_values
#print axioms binaryUnique
#print axioms ghostInvisible
#print axioms centralFeasible
#print axioms rowSpaceCertificate
#print axioms wrongPixel

end BinaryTomography
