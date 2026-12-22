/-
  File: YatesMAJ4Round8.lean
  Target: Lean 4.36.0 core only (zero external imports)
  STATUS: UNCOMPILED
  Description:
    Exact integer and cross-multiplied rational arithmetic for MAJ_4^+ and
    MAJ_4^0 on simple 4-regular signed graphs (read-2, overlap-1):
      1. Exact 16-input truth tables.
      2. Exact Fourier numerator sums (scaled by 16), Parseval checks, and
         variance numerators (scaled by 64).
      3. Cross-multiplied universal Var(T)/k bounds for 4-regular signed graphs.
      4. Exhaustive K_5 (k = 5, |E| = 10) Var(T) exact numerators over 64.
  Proof tactics used: rfl, decide, omega.
-/

namespace YatesMAJ4Round8

/-- Map Boolean input to {-1, +1}. -/
def sgn (b : Bool) : Int :=
  if b then 1 else -1

/-- MAJ_4^+(x) = +1 iff sum(x) >= 0, else -1. -/
def maj4Plus (a b c d : Bool) : Int :=
  if sgn a + sgn b + sgn c + sgn d >= 0 then 1 else -1

/-- MAJ_4^0(x) = sgn(sum(x)) in {-1, 0, +1}. -/
def maj4Zero (a b c d : Bool) : Int :=
  let s := sgn a + sgn b + sgn c + sgn d
  if s > 0 then 1 else if s < 0 then -1 else 0

/-- All 16 Boolean 4-tuples in binary lexicographic order. -/
def inputs4 : List (Bool × Bool × Bool × Bool) :=
  [ (false, false, false, false), (false, false, false, true),
    (false, false, true,  false), (false, false, true,  true),
    (false, true,  false, false), (false, true,  false, true),
    (false, true,  true,  false), (false, true,  true,  true),
    (true,  false, false, false), (true,  false, false, true),
    (true,  false, true,  false), (true,  false, true,  true),
    (true,  true,  false, false), (true,  true,  false, true),
    (true,  true,  true,  false), (true,  true,  true,  true) ]

/-- Structural sum of an integer list. -/
def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

/-! ## 1. Exact 16-input truth tables -/

theorem inputs4_length : inputs4.length = 16 := by rfl

def maj4PlusTable : List Int :=
  inputs4.map (fun (a, b, c, d) => maj4Plus a b c d)

def maj4ZeroTable : List Int :=
  inputs4.map (fun (a, b, c, d) => maj4Zero a b c d)

theorem maj4PlusTable_eq :
    maj4PlusTable = [-1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1] := by
  rfl

theorem maj4ZeroTable_eq :
    maj4ZeroTable = [-1, -1, -1, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 1, 1, 1] := by
  rfl

/-! ## 2. Exact Fourier numerator sums (scaled by 16) and Var (scaled by 64) -/

def sumMaj4Plus : Int :=
  sumList (inputs4.map (fun (a, b, c, d) => maj4Plus a b c d))

def sumSqMaj4Plus : Int :=
  sumList (inputs4.map (fun (a, b, c, d) =>
    let v := maj4Plus a b c d
    v * v))

def c1NumMaj4Plus : Int :=
  sumList (inputs4.map (fun (a, b, c, d) => maj4Plus a b c d * sgn a))

def c2NumMaj4Plus : Int :=
  sumList (inputs4.map (fun (a, b, c, d) => maj4Plus a b c d * sgn a * sgn b))

def c3NumMaj4Plus : Int :=
  sumList (inputs4.map (fun (a, b, c, d) => maj4Plus a b c d * sgn a * sgn b * sgn c))

def c4NumMaj4Plus : Int :=
  sumList (inputs4.map (fun (a, b, c, d) => maj4Plus a b c d * sgn a * sgn b * sgn c * sgn d))

/-- Since 256 * Var = 16 * sum(f^2) - (sum f)^2, dividing by 4 gives 64 * Var. -/
def var64Maj4Plus : Int :=
  (16 * sumSqMaj4Plus - sumMaj4Plus * sumMaj4Plus) / 4

def sumMaj4Zero : Int :=
  sumList (inputs4.map (fun (a, b, c, d) => maj4Zero a b c d))

def sumSqMaj4Zero : Int :=
  sumList (inputs4.map (fun (a, b, c, d) =>
    let v := maj4Zero a b c d
    v * v))

def c1NumMaj4Zero : Int :=
  sumList (inputs4.map (fun (a, b, c, d) => maj4Zero a b c d * sgn a))

def c2NumMaj4Zero : Int :=
  sumList (inputs4.map (fun (a, b, c, d) => maj4Zero a b c d * sgn a * sgn b))

def c3NumMaj4Zero : Int :=
  sumList (inputs4.map (fun (a, b, c, d) => maj4Zero a b c d * sgn a * sgn b * sgn c))

def c4NumMaj4Zero : Int :=
  sumList (inputs4.map (fun (a, b, c, d) => maj4Zero a b c d * sgn a * sgn b * sgn c * sgn d))

def var64Maj4Zero : Int :=
  (16 * sumSqMaj4Zero - sumMaj4Zero * sumMaj4Zero) / 4

-- MAJ_4^+: E = 6/16 = 3/8, c1 = 6/16 = 3/8, c2 = -2/16 = -1/8, c3 = -2/16 = -1/8, c4 = 6/16 = 3/8, Var = 55/64
theorem maj4Plus_sum_eq    : sumMaj4Plus = 6 := by decide
theorem maj4Plus_sumSq_eq  : sumSqMaj4Plus = 16 := by decide
theorem maj4Plus_c1Num_eq  : c1NumMaj4Plus = 6 := by decide
theorem maj4Plus_c2Num_eq  : c2NumMaj4Plus = -2 := by decide
theorem maj4Plus_c3Num_eq  : c3NumMaj4Plus = -2 := by decide
theorem maj4Plus_c4Num_eq  : c4NumMaj4Plus = 6 := by decide
theorem maj4Plus_var64_eq  : var64Maj4Plus = 55 := by decide

-- MAJ_4^0: E = 0, c1 = 6/16 = 3/8, c2 = 0, c3 = -2/16 = -1/8, c4 = 0, Var = 40/64 = 5/8
theorem maj4Zero_sum_eq    : sumMaj4Zero = 0 := by decide
theorem maj4Zero_sumSq_eq  : sumSqMaj4Zero = 10 := by decide
theorem maj4Zero_c1Num_eq  : c1NumMaj4Zero = 6 := by decide
theorem maj4Zero_c2Num_eq  : c2NumMaj4Zero = 0 := by decide
theorem maj4Zero_c3Num_eq  : c3NumMaj4Zero = -2 := by decide
theorem maj4Zero_c4Num_eq  : c4NumMaj4Zero = 0 := by decide
theorem maj4Zero_var64_eq  : var64Maj4Zero = 40 := by decide

-- Reduced rational cross-multiplication check: 40/64 = 5/8
theorem maj4Zero_var_reduced : 40 * 8 = 5 * 64 := by decide

-- Parseval identities scaled by 256: sum_S (16 * c_S)^2 = 16 * sum(f^2)
theorem maj4Plus_parseval :
    sumMaj4Plus * sumMaj4Plus
    + 4 * (c1NumMaj4Plus * c1NumMaj4Plus)
    + 6 * (c2NumMaj4Plus * c2NumMaj4Plus)
    + 4 * (c3NumMaj4Plus * c3NumMaj4Plus)
    + c4NumMaj4Plus * c4NumMaj4Plus
    = 16 * sumSqMaj4Plus := by
  decide

theorem maj4Zero_parseval :
    sumMaj4Zero * sumMaj4Zero
    + 4 * (c1NumMaj4Zero * c1NumMaj4Zero)
    + 6 * (c2NumMaj4Zero * c2NumMaj4Zero)
    + 4 * (c3NumMaj4Zero * c3NumMaj4Zero)
    + c4NumMaj4Zero * c4NumMaj4Zero
    = 16 * sumSqMaj4Zero := by
  decide

/-- Cross-term covariance coefficient scaled by 64: (c1Num^2) / 4 = 9 for c1Num = 6. -/
def covCross64 (c1Num : Int) : Int :=
  (c1Num * c1Num) / 4

theorem covCross64_maj4Plus : covCross64 c1NumMaj4Plus = 9 := by decide
theorem covCross64_maj4Zero : covCross64 c1NumMaj4Zero = 9 := by decide
theorem two_covCross64_eq_18 : 2 * covCross64 6 = 18 := by decide

/-! ## 3. Cross-multiplied universal Var(T)/k bounds (4-regular, |E| = 2k) -/

theorem maj4Plus_lower_num : var64Maj4Plus - 2 * 18 = 19 := by decide
theorem maj4Plus_upper_num : var64Maj4Plus + 2 * 18 = 91 := by decide

theorem maj4Zero_lower_num : var64Maj4Zero - 2 * 18 = 4 := by decide
theorem maj4Zero_upper_num : var64Maj4Zero + 2 * 18 = 76 := by decide

-- Reduced rational cross-multiplication checks for MAJ_4^0 bounds: 4/64 = 1/16, 76/64 = 19/16
theorem maj4Zero_lower_reduced : 4 * 16 = 1 * 64 := by decide
theorem maj4Zero_upper_reduced : 76 * 16 = 19 * 64 := by decide

/-- For any k vertices and edge-sign sum S with -2k <= S <= 2k:
    19k <= 64 * Var(T) <= 91k for MAJ_4^+. -/
theorem maj4Plus_universal_bounds (k S : Int)
    (hS_lo : -2 * k ≤ S) (hS_hi : S ≤ 2 * k) :
    19 * k ≤ k * 55 + 18 * S ∧ k * 55 + 18 * S ≤ 91 * k := by
  omega

/-- For any k vertices and edge-sign sum S with -2k <= S <= 2k:
    4k <= 64 * Var(T) <= 76k for MAJ_4^0. -/
theorem maj4Zero_universal_bounds (k S : Int)
    (hS_lo : -2 * k ≤ S) (hS_hi : S ≤ 2 * k) :
    4 * k ≤ k * 40 + 18 * S ∧ k * 40 + 18 * S ≤ 76 * k := by
  omega

/-! ## 4. Exhaustive K_5 (k = 5, |E| = 10) exact 64 * Var(T) numerators -/

/-- Exact 64 * Var(T) for a K_5 edge-signing with signed edge sum S = plusCount - minusCount. -/
def k5Var64 (var64 edgeSignSum : Int) : Int :=
  5 * var64 + 18 * edgeSignSum

-- MAJ_4^+ on K_5
theorem k5_maj4Plus_all_plus  : k5Var64 var64Maj4Plus (10 - 0) = 455 := by decide
theorem k5_maj4Plus_all_minus : k5Var64 var64Maj4Plus (0 - 10) = 95 := by decide
theorem k5_maj4Plus_balanced  : k5Var64 var64Maj4Plus (5 - 5)  = 275 := by decide
theorem k5_maj4Plus_mixed_7_3 : k5Var64 var64Maj4Plus (7 - 3)  = 347 := by decide

-- MAJ_4^0 on K_5
theorem k5_maj4Zero_all_plus  : k5Var64 var64Maj4Zero (10 - 0) = 380 := by decide
theorem k5_maj4Zero_all_minus : k5Var64 var64Maj4Zero (0 - 10) = 20 := by decide
theorem k5_maj4Zero_balanced  : k5Var64 var64Maj4Zero (5 - 5)  = 200 := by decide
theorem k5_maj4Zero_mixed_7_3 : k5Var64 var64Maj4Zero (7 - 3)  = 272 := by decide

-- Cross-multiplied reduced fraction checks for MAJ_4^0 on K_5
theorem k5_maj4Zero_all_plus_reduced  : 380 * 16 = 95 * 64 := by decide
theorem k5_maj4Zero_all_minus_reduced : 20 * 16  = 5 * 64  := by decide
theorem k5_maj4Zero_balanced_reduced  : 200 * 8  = 25 * 64 := by decide
theorem k5_maj4Zero_mixed_7_3_reduced : 272 * 4  = 17 * 64 := by decide

/-- Every K_5 signing (p + m = 10, p >= 0, m >= 0) respects the universal bounds. -/
theorem k5_maj4Plus_in_bounds (p m : Int)
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hsum : p + m = 10) :
    95 ≤ 5 * 55 + 18 * (p - m) ∧ 5 * 55 + 18 * (p - m) ≤ 455 := by
  omega

theorem k5_maj4Zero_in_bounds (p m : Int)
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hsum : p + m = 10) :
    20 ≤ 5 * 40 + 18 * (p - m) ∧ 5 * 40 + 18 * (p - m) ≤ 380 := by
  omega


#print axioms maj4Zero_var_reduced
#print axioms covCross64_maj4Plus
#print axioms covCross64_maj4Zero
#print axioms two_covCross64_eq_18
#print axioms maj4Zero_lower_reduced
#print axioms maj4Zero_upper_reduced
#print axioms k5_maj4Zero_all_plus_reduced
#print axioms k5_maj4Zero_all_minus_reduced
#print axioms k5_maj4Zero_balanced_reduced
#print axioms k5_maj4Zero_mixed_7_3_reduced

end YatesMAJ4Round8

#print axioms YatesMAJ4Round8.inputs4_length
#print axioms YatesMAJ4Round8.maj4PlusTable_eq
#print axioms YatesMAJ4Round8.maj4ZeroTable_eq
#print axioms YatesMAJ4Round8.maj4Plus_sum_eq
#print axioms YatesMAJ4Round8.maj4Plus_sumSq_eq
#print axioms YatesMAJ4Round8.maj4Plus_c1Num_eq
#print axioms YatesMAJ4Round8.maj4Plus_c2Num_eq
#print axioms YatesMAJ4Round8.maj4Plus_c3Num_eq
#print axioms YatesMAJ4Round8.maj4Plus_c4Num_eq
#print axioms YatesMAJ4Round8.maj4Plus_var64_eq
#print axioms YatesMAJ4Round8.maj4Zero_sum_eq
#print axioms YatesMAJ4Round8.maj4Zero_sumSq_eq
#print axioms YatesMAJ4Round8.maj4Zero_c1Num_eq
#print axioms YatesMAJ4Round8.maj4Zero_c2Num_eq
#print axioms YatesMAJ4Round8.maj4Zero_c3Num_eq
#print axioms YatesMAJ4Round8.maj4Zero_c4Num_eq
#print axioms YatesMAJ4Round8.maj4Zero_var64_eq
#print axioms YatesMAJ4Round8.maj4Plus_parseval
#print axioms YatesMAJ4Round8.maj4Zero_parseval
#print axioms YatesMAJ4Round8.maj4Plus_lower_num
#print axioms YatesMAJ4Round8.maj4Plus_upper_num
#print axioms YatesMAJ4Round8.maj4Zero_lower_num
#print axioms YatesMAJ4Round8.maj4Zero_upper_num
#print axioms YatesMAJ4Round8.maj4Plus_universal_bounds
#print axioms YatesMAJ4Round8.maj4Zero_universal_bounds
#print axioms YatesMAJ4Round8.k5_maj4Plus_all_plus
#print axioms YatesMAJ4Round8.k5_maj4Plus_all_minus
#print axioms YatesMAJ4Round8.k5_maj4Plus_balanced
#print axioms YatesMAJ4Round8.k5_maj4Plus_mixed_7_3
#print axioms YatesMAJ4Round8.k5_maj4Zero_all_plus
#print axioms YatesMAJ4Round8.k5_maj4Zero_all_minus
#print axioms YatesMAJ4Round8.k5_maj4Zero_balanced
#print axioms YatesMAJ4Round8.k5_maj4Zero_mixed_7_3
#print axioms YatesMAJ4Round8.k5_maj4Plus_in_bounds
#print axioms YatesMAJ4Round8.k5_maj4Zero_in_bounds
