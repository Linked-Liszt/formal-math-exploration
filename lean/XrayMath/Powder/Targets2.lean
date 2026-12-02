/-
Powder ladder, second batch of target statements (lead LAT-02).

Numbering S1..S15 follows Ju, arXiv 2002.02205, Table 1.1; tuples as audited against both Ju's and
Oishi-Tomiyasu's tables in the lead file, and checked numerically to agree up to 30,000
(checks/ternary_family_check.py).

STATUS OF THIS FILE: statements only. Every `Prop` definition below is a target, not a result.
Do not edit a statement; prove each under a new name in a separate file.

S4, S7, S8: proved on paper by Ju (2020). S9: open. S1, S2, S3, S10..S15: open, and the two
determinants in each pair do not differ by a rational square, which rules out the transfer
method used for S5 and S6.
-/
import XrayMath.Powder.Targets

namespace XrayMath.Powder

/-! ### Ju's other proved sets -/
def s4a := tern 4 7 25 (-4) (-2) (-2)
def s4b := tern 4 7 7 5 2 2
def s4_sameLines : Prop := SameLines s4a s4b

def s7a := tern 2 4 8 4 1 1
def s7b := tern 2 2 4 (-1) (-2) 0
def s7_sameLines : Prop := SameLines s7a s7b

def s8a := tern 5 5 8 0 (-4) (-3)
def s8b := tern 5 7 7 6 1 5
def s8_sameLines : Prop := SameLines s8a s8b

/-! ### Open sets with non-square determinant ratio -/
def s1a := tern 5 8 8 (-5) (-1) (-4)
def s1b := tern 5 5 8 (-1) (-4) (-2)
def s1_sameLines : Prop := SameLines s1a s1b

def s2a := tern 3 4 7 (-1) 0 0
def s2b := tern 3 4 7 4 3 3
def s2_sameLines : Prop := SameLines s2a s2b

def s3a := tern 1 4 7 (-1) 0 0
def s3b := tern 1 4 5 (-1) (-1) 0
def s3_sameLines : Prop := SameLines s3a s3b

def s10a := tern 5 5 8 (-1) (-2) (-4)
def s10b := tern 5 5 6 0 (-3) (-2)
def s10_sameLines : Prop := SameLines s10a s10b

def s11a := tern 2 4 7 0 (-1) (-1)
def s11b := tern 2 4 7 4 2 1
def s11_sameLines : Prop := SameLines s11a s11b

def s12a := tern 4 6 7 3 2 3
def s12b := tern 4 4 6 0 (-3) (-2)
def s12_sameLines : Prop := SameLines s12a s12b

def s13a := tern 5 12 28 0 (-4) (-4)
def s13b := tern 5 12 24 (-8) 0 (-4)
def s13c := tern 5 12 21 (-4) (-2) (-4)
def s13d := tern 5 12 12 0 (-4) (-4)
def s13_ab : Prop := SameLines s13a s13b
def s13_ac : Prop := SameLines s13a s13c
def s13_ad : Prop := SameLines s13a s13d

def s14a := tern 3 5 7 (-2) 0 (-2)
def s14b := tern 3 5 6 0 (-2) (-2)
def s14c := tern 3 5 6 4 2 2
def s14d := tern 3 3 5 (-2) (-2) 0
def s14_ab : Prop := SameLines s14a s14b
def s14_ac : Prop := SameLines s14a s14c
def s14_ad : Prop := SameLines s14a s14d

def s15a := tern 3 5 5 5 2 3
def s15b := tern 3 3 5 (-1) (-2) (-1)
def s15c := tern 3 3 5 2 3 1
def s15d := tern 3 3 3 1 1 3
def s15_ab : Prop := SameLines s15a s15b
def s15_ac : Prop := SameLines s15a s15c
def s15_ad : Prop := SameLines s15a s15d

end XrayMath.Powder
