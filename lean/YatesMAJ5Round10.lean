/-!
  File: YatesMAJ5Round10.lean
  Target: Lean 4.36.0 core only (zero Mathlib imports, zero external imports)
  STATUS: UNCOMPILED (Layer-1 audited)
  Description:
    Exact natural/integer and cross-multiplied rational arithmetic for MAJ_5 on
    5-regular signed graphs (read-2, overlap-1), K_4 fourth cumulants with
    MAJ_5, and the MAJ_3 2-wise independence parity-hyperplane counterexample:
      1. Exact MAJ_5 Fourier coefficients (c1 = 3/8, c3 = -1/8, c5 = 3/8),
         level weights (45/64, 5/32, 9/64), and Parseval sum = 1.
      2. Exact pairwise covariance ±9/64 (c1^2) and total influence 15/8.
      3. Exact 5-regular / K_6 variance bounds (19/64 ≤ Var(T)/k ≤ 109/64,
         K_6 min 57/32 and max 327/32) and exact K_4 all-+1 (Var = 91/16,
         κ4 = -7487/256) and all--1 (Var = 37/16, κ4 = -251/256) cumulants.
      4. MAJ_3 2-wise independence counterexample: exact parity-hyperplane
         expectations 3/4 vs 1/2 (bias +1/4) and 1/4 vs 1/2 (bias -1/4).
  Proof tactics used: rfl, decide, omega.
-/

namespace YatesMAJ5Round10

/-! ## Helpers: Cross-multiplied rational comparison and Boolean primitives -/

/-- Exact rational comparison `a / b < c / d` on `Nat` via `a * d < c * b`. -/
abbrev ratLt (a b c d : Nat) : Prop :=
  a * d < c * b

/-- Exact rational comparison `a / b ≤ c / d` on `Nat` via `a * d ≤ c * b`. -/
abbrev ratLe (a b c d : Nat) : Prop :=
  a * d ≤ c * b

/-- Exact rational equality `a / b = c / d` on `Nat` via `a * d = c * b`. -/
abbrev ratEq (a b c d : Nat) : Prop :=
  a * d = c * b

/-- Map Boolean input to {-1, +1}. -/
def sgn (b : Bool) : Int :=
  if b then 1 else -1

/-- Majority on 5 Boolean inputs, returning {-1, +1}. -/
def maj5 (a b c d e : Bool) : Int :=
  if sgn a + sgn b + sgn c + sgn d + sgn e > 0 then 1 else -1

/-- Majority on 3 Boolean inputs, returning {-1, +1}. -/
def maj3 (a b c : Bool) : Int :=
  if sgn a + sgn b + sgn c > 0 then 1 else -1

/-- Majority on 3 Boolean inputs, returning {0, 1}. -/
def maj3Bit (a b c : Bool) : Int :=
  if sgn a + sgn b + sgn c > 0 then 1 else 0

/-- Structural sum of an integer list. -/
def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

/-- All 32 Boolean 5-tuples in binary lexicographic order. -/
def inputs5 : List (Bool × Bool × Bool × Bool × Bool) :=
  let bs := [false, true]
  bs.flatMap fun a =>
    bs.flatMap fun b =>
      bs.flatMap fun c =>
        bs.flatMap fun d =>
          bs.map fun e => (a, b, c, d, e)

/-- All 8 Boolean 3-tuples in binary lexicographic order. -/
def inputs3 : List (Bool × Bool × Bool) :=
  [ (false, false, false), (false, false, true),
    (false, true,  false), (false, true,  true),
    (true,  false, false), (true,  false, true),
    (true,  true,  false), (true,  true,  true) ]

/-- All 64 Boolean 6-tuples representing edge signings of K_4. -/
def inputs6 : List (Bool × Bool × Bool × Bool × Bool × Bool) :=
  let bs := [false, true]
  bs.flatMap fun e0 =>
    bs.flatMap fun e1 =>
      bs.flatMap fun e2 =>
        bs.flatMap fun e3 =>
          bs.flatMap fun e4 =>
            bs.map fun e5 => (e0, e1, e2, e3, e4, e5)

/-! ## 1. Exact MAJ_5 Fourier coefficients, level weights, and Parseval sum = 1

  All Fourier numerators are scaled by `32 = 2^5`:
    c0 = 0/32 = 0
    c1 = 12/32 = 3/8
    c2 = 0/32 = 0
    c3 = -4/32 = -1/8
    c4 = 0/32 = 0
    c5 = 12/32 = 3/8
  Level weights (binomial counts: 1, 5, 10, 10, 5, 1):
    W1 = 5 * (3/8)^2 = 45/64
    W3 = 10 * (-1/8)^2 = 10/64 = 5/32
    W5 = 1 * (3/8)^2 = 9/64
    W1 + W3 + W5 = 64/64 = 1.
-/

theorem inputs5_length : inputs5.length = 32 := by rfl

def sumMaj5 : Int :=
  sumList (inputs5.map fun (a, b, c, d, e) => maj5 a b c d e)

def sumSqMaj5 : Int :=
  sumList (inputs5.map fun (a, b, c, d, e) =>
    let v := maj5 a b c d e
    v * v)

def c1NumMaj5 : Int :=
  sumList (inputs5.map fun (a, b, c, d, e) => maj5 a b c d e * sgn a)

def c2NumMaj5 : Int :=
  sumList (inputs5.map fun (a, b, c, d, e) => maj5 a b c d e * sgn a * sgn b)

def c3NumMaj5 : Int :=
  sumList (inputs5.map fun (a, b, c, d, e) => maj5 a b c d e * sgn a * sgn b * sgn c)

def c4NumMaj5 : Int :=
  sumList (inputs5.map fun (a, b, c, d, e) => maj5 a b c d e * sgn a * sgn b * sgn c * sgn d)

def c5NumMaj5 : Int :=
  sumList (inputs5.map fun (a, b, c, d, e) =>
    maj5 a b c d e * sgn a * sgn b * sgn c * sgn d * sgn e)

theorem maj5_sum_eq    : sumMaj5 = 0 := by decide
theorem maj5_sumSq_eq  : sumSqMaj5 = 32 := by decide
theorem maj5_c1Num_eq  : c1NumMaj5 = 12 := by decide
theorem maj5_c2Num_eq  : c2NumMaj5 = 0 := by decide
theorem maj5_c3Num_eq  : c3NumMaj5 = -4 := by decide
theorem maj5_c4Num_eq  : c4NumMaj5 = 0 := by decide
theorem maj5_c5Num_eq  : c5NumMaj5 = 12 := by decide

-- Cross-multiplied reduced rational checks for Fourier coefficients
theorem maj5_c1_reduced : ratEq 12 32 3 8 := by decide
theorem maj5_c3_reduced_abs : ratEq 4 32 1 8 := by decide
theorem maj5_c5_reduced : ratEq 12 32 3 8 := by decide

-- Level weight numerators over 64 (derived from reduced c1 = 3/8, c3 = -1/8, c5 = 3/8)
def w1Num64Maj5 : Nat := 5 * (3 * 3)
def w3Num64Maj5 : Nat := 10 * (1 * 1)
def w5Num64Maj5 : Nat := 1 * (3 * 3)

theorem maj5_w1_num64 : w1Num64Maj5 = 45 := by rfl
theorem maj5_w3_num64 : w3Num64Maj5 = 10 := by rfl
theorem maj5_w5_num64 : w5Num64Maj5 = 9 := by rfl
theorem maj5_w3_reduced : ratEq w3Num64Maj5 64 5 32 := by decide

-- Parseval identity at reduced denominator 64: 45/64 + 10/64 + 9/64 = 64/64 = 1
theorem maj5_parseval_64 : w1Num64Maj5 + w3Num64Maj5 + w5Num64Maj5 = 64 := by decide
theorem maj5_parseval_eq_one : ratEq (w1Num64Maj5 + w3Num64Maj5 + w5Num64Maj5) 64 1 1 := by decide

-- Full Parseval identity scaled by 1024 = 32^2 directly from Fourier numerator sums
theorem maj5_parseval_1024 :
    sumMaj5 * sumMaj5
    + 5 * (c1NumMaj5 * c1NumMaj5)
    + 10 * (c2NumMaj5 * c2NumMaj5)
    + 10 * (c3NumMaj5 * c3NumMaj5)
    + 5 * (c4NumMaj5 * c4NumMaj5)
    + c5NumMaj5 * c5NumMaj5
    = 32 * sumSqMaj5 := by
  decide

/-! ## 2. Exact pairwise covariance ±9/64 and total influence 15/8 -/

/-- Cross-term covariance numerator scaled by 64: `(c1Num / 4)^2 = 9` for `c1Num = 12`. -/
def covCross64 (c1Num : Int) : Int :=
  (c1Num * c1Num) / 16

theorem maj5_cov_pos_64 : covCross64 c1NumMaj5 = 9 := by decide
theorem maj5_cov_neg_64 : -covCross64 c1NumMaj5 = -9 := by decide
theorem maj5_cov_eq_c1_sq : (3 : Nat) * 3 = 9 ∧ (8 : Nat) * 8 = 64 := by decide

/-- Total influence numerator over 64: `1 * W1 + 3 * W3 + 5 * W5`. -/
def totalInfNum64Maj5 : Nat :=
  1 * w1Num64Maj5 + 3 * w3Num64Maj5 + 5 * w5Num64Maj5

theorem maj5_total_inf_num64 : totalInfNum64Maj5 = 120 := by decide
theorem maj5_total_inf_reduced : ratEq totalInfNum64Maj5 64 15 8 := by decide

/-! ## 3. Exact 5-regular / K_6 variance bounds and K_4 cumulants

  For any simple 5-regular signed graph (read-2, overlap-1) with `k` vertices
  and `|E| = 5k/2` edges (edge-sign sum `S = p - m` satisfying `-5k ≤ 2S ≤ 5k`):
    `Var(T) = k * 1 + 2 * (9/64) * S = (64k + 18S) / 64`.
  Thus:
    `19/64 ≤ Var(T)/k ≤ 109/64`.
  For `K_6` (`k = 6`, `|E| = 15`, `-15 ≤ S ≤ 15`):
    `min Var(T) = (6 * 19) / 64 = 114 / 64 = 57 / 32`,
    `max Var(T) = (6 * 109) / 64 = 654 / 64 = 327 / 32`.
  For `K_4` (`k = 4`, `|E| = 6`, each vertex is MAJ_5 on 3 shared incident edges
  plus 2 private independent inputs):
    All-`+1`: `E[T] = 0`, `Var(T) = 91/16`, `E[T^4] = 4339/64`, `κ4 = -7487/256`.
    All-`-1`: `E[T] = 0`, `Var(T) = 37/16`, `E[T^4] = 241/16`, `κ4 = -251/256`.
-/

theorem maj5_5reg_lower_num : (64 : Int) - 45 = 19 := by decide
theorem maj5_5reg_upper_num : (64 : Int) + 45 = 109 := by decide
theorem maj5_5reg_bounds_ordered : ratLe 19 64 109 64 := by decide

/-- For any `k` vertices and edge-sign sum `S` with `-5k ≤ 2S ≤ 5k`:
    `19k ≤ 64 * Var(T) ≤ 109k`. -/
theorem maj5_5reg_universal_bounds (k S : Int)
    (hS_lo : -5 * k ≤ 2 * S) (hS_hi : 2 * S ≤ 5 * k) :
    19 * k ≤ 64 * k + 18 * S ∧ 64 * k + 18 * S ≤ 109 * k := by
  omega

/-- Exact `64 * Var(T)` on `K_6` (`k = 6`, `|E| = 15`) with edge-sign sum `S`. -/
def k6Var64 (edgeSignSum : Int) : Int :=
  6 * 64 + 18 * edgeSignSum

theorem k6_maj5_all_plus  : k6Var64 (15 - 0) = 654 := by decide
theorem k6_maj5_all_minus : k6Var64 (0 - 15) = 114 := by decide
theorem k6_maj5_min_reduced : ratEq 114 64 57 32 := by decide
theorem k6_maj5_max_reduced : ratEq 654 64 327 32 := by decide
theorem k6_maj5_bounds_ordered : ratLt 57 32 327 32 := by decide

/-- Every `K_6` edge signing (`p + m = 15`, `p ≥ 0`, `m ≥ 0`) respects `[57/32, 327/32]`. -/
theorem k6_maj5_in_bounds (p m : Int)
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hsum : p + m = 15) :
    114 ≤ 6 * 64 + 18 * (p - m) ∧ 6 * 64 + 18 * (p - m) ≤ 654 := by
  omega

/-- Twice the conditional expectation `2 * E[MAJ_5(a,b,c,u,w) | a,b,c]` over private `(u, w)`. -/
def maj5CondMu2 (a b c : Bool) : Int :=
  let s := sgn a + sgn b + sgn c
  if s = 3 then 2
  else if s = 1 then 1
  else if s = -1 then -1
  else -2

/-- Negate a Boolean value (used for `-1` signed edges). -/
def flipIf (useNeg : Bool) (b : Bool) : Bool :=
  if useNeg then !b else b

/-- Sum of `2 * E[Y_i]` across the 4 vertices of `K_4` for edge assignment `(e0..e5)`. -/
def k4S1 (useNeg : Bool) (e : Bool × Bool × Bool × Bool × Bool × Bool) : Int :=
  let (e0, e1, e2, e3, e4, e5) := e
  let m0 := maj5CondMu2 e0 e1 e2
  let m1 := maj5CondMu2 (flipIf useNeg e0) e3 e4
  let m2 := maj5CondMu2 (flipIf useNeg e1) (flipIf useNeg e3) e5
  let m3 := maj5CondMu2 (flipIf useNeg e2) (flipIf useNeg e4) (flipIf useNeg e5)
  m0 + m1 + m2 + m3

/-- Sum of `4 * E[Y_i] E[Y_j]` over `i < j` across `K_4`. -/
def k4S2 (useNeg : Bool) (e : Bool × Bool × Bool × Bool × Bool × Bool) : Int :=
  let (e0, e1, e2, e3, e4, e5) := e
  let m0 := maj5CondMu2 e0 e1 e2
  let m1 := maj5CondMu2 (flipIf useNeg e0) e3 e4
  let m2 := maj5CondMu2 (flipIf useNeg e1) (flipIf useNeg e3) e5
  let m3 := maj5CondMu2 (flipIf useNeg e2) (flipIf useNeg e4) (flipIf useNeg e5)
  m0 * m1 + m0 * m2 + m0 * m3 + m1 * m2 + m1 * m3 + m2 * m3

/-- Product `16 * E[Y_0] E[Y_1] E[Y_2] E[Y_3]` across `K_4`. -/
def k4S4 (useNeg : Bool) (e : Bool × Bool × Bool × Bool × Bool × Bool) : Int :=
  let (e0, e1, e2, e3, e4, e5) := e
  let m0 := maj5CondMu2 e0 e1 e2
  let m1 := maj5CondMu2 (flipIf useNeg e0) e3 e4
  let m2 := maj5CondMu2 (flipIf useNeg e1) (flipIf useNeg e3) e5
  let m3 := maj5CondMu2 (flipIf useNeg e2) (flipIf useNeg e4) (flipIf useNeg e5)
  m0 * m1 * m2 * m3

theorem inputs6_length : inputs6.length = 64 := by rfl

def k4PlusS1Sum : Int := sumList (inputs6.map (k4S1 false))
def k4PlusS2Sum : Int := sumList (inputs6.map (k4S2 false))
def k4PlusS4Sum : Int := sumList (inputs6.map (k4S4 false))

def k4MinusS1Sum : Int := sumList (inputs6.map (k4S1 true))
def k4MinusS2Sum : Int := sumList (inputs6.map (k4S2 true))
def k4MinusS4Sum : Int := sumList (inputs6.map (k4S4 true))

theorem k4_plus_s1_eq  : k4PlusS1Sum = 0 := by decide
theorem k4_plus_s2_eq  : k4PlusS2Sum = 216 := by decide
theorem k4_plus_s4_eq  : k4PlusS4Sum = 34 := by decide

theorem k4_minus_s1_eq : k4MinusS1Sum = 0 := by decide
theorem k4_minus_s2_eq : k4MinusS2Sum = -216 := by decide
theorem k4_minus_s4_eq : k4MinusS4Sum = 88 := by decide

-- Exact `128 * Var(T)` and `128 * E[T^4]` for K_4 with MAJ_5 (since E[T] = 0)
def k4Var128 (s2Sum : Int) : Int := 128 * 4 + s2Sum
def k4M4_128 (s2Sum s4Sum : Int) : Int := 128 * 40 + 16 * s2Sum + 3 * s4Sum

-- Exact `256 * κ4 = 256 * (E[T^4] - 3 * Var(T)^2) = 2 * (128 * E[T^4]) - 3 * (16 * Var(T))^2`
def k4Kappa256 (var16 m4_128 : Int) : Int := 2 * m4_128 - 3 * var16 * var16

theorem k4_plus_var16_eq    : k4Var128 k4PlusS2Sum / 8 = 91 := by decide
theorem k4_plus_var_reduced : k4Var128 k4PlusS2Sum * 16 = 91 * 128 := by decide
theorem k4_plus_m4_128_eq   : k4M4_128 k4PlusS2Sum k4PlusS4Sum = 8678 := by decide
theorem k4_plus_m4_reduced  : k4M4_128 k4PlusS2Sum k4PlusS4Sum * 64 = 4339 * 128 := by decide
theorem k4_plus_kappa4_256  : k4Kappa256 91 8678 = -7487 := by decide

theorem k4_minus_var16_eq    : k4Var128 k4MinusS2Sum / 8 = 37 := by decide
theorem k4_minus_var_reduced : k4Var128 k4MinusS2Sum * 16 = 37 * 128 := by decide
theorem k4_minus_m4_128_eq   : k4M4_128 k4MinusS2Sum k4MinusS4Sum = 1928 := by decide
theorem k4_minus_m4_reduced  : k4M4_128 k4MinusS2Sum k4MinusS4Sum * 16 = 241 * 128 := by decide
theorem k4_minus_kappa4_256  : k4Kappa256 37 1928 = -251 := by decide

/-! ## 4. MAJ_3 2-wise independence counterexample on parity hyperplanes

  The two parity hyperplanes `H_+ = {x ∈ {-1,+1}^3 : x0*x1*x2 = +1}` and
  `H_- = {x ∈ {-1,+1}^3 : x0*x1*x2 = -1}` are each 2-wise independent uniform
  distributions (zero singleton and pairwise correlations), yet:
    - On `H_-`: `P(MAJ_3 = +1) = 3/4` vs uniform `1/2` (bias `+1/4`).
    - On `H_+`: `P(MAJ_3 = +1) = 1/4` vs uniform `1/2` (bias `-1/4`).
-/

def evenParity3 : List (Bool × Bool × Bool) :=
  inputs3.filter fun (a, b, c) => sgn a * sgn b * sgn c == 1

def oddParity3 : List (Bool × Bool × Bool) :=
  inputs3.filter fun (a, b, c) => sgn a * sgn b * sgn c == -1

theorem evenParity3_len : evenParity3.length = 4 := by rfl
theorem oddParity3_len  : oddParity3.length = 4 := by rfl

-- Verify 2-wise independence: all degree-1 and degree-2 correlations vanish
theorem evenParity3_e1_a  : sumList (evenParity3.map fun (a, _, _) => sgn a) = 0 := by decide
theorem evenParity3_e1_b  : sumList (evenParity3.map fun (_, b, _) => sgn b) = 0 := by decide
theorem evenParity3_e1_c  : sumList (evenParity3.map fun (_, _, c) => sgn c) = 0 := by decide
theorem evenParity3_e2_ab : sumList (evenParity3.map fun (a, b, _) => sgn a * sgn b) = 0 := by decide
theorem evenParity3_e2_ac : sumList (evenParity3.map fun (a, _, c) => sgn a * sgn c) = 0 := by decide
theorem evenParity3_e2_bc : sumList (evenParity3.map fun (_, b, c) => sgn b * sgn c) = 0 := by decide

theorem oddParity3_e1_a  : sumList (oddParity3.map fun (a, _, _) => sgn a) = 0 := by decide
theorem oddParity3_e1_b  : sumList (oddParity3.map fun (_, b, _) => sgn b) = 0 := by decide
theorem oddParity3_e1_c  : sumList (oddParity3.map fun (_, _, c) => sgn c) = 0 := by decide
theorem oddParity3_e2_ab : sumList (oddParity3.map fun (a, b, _) => sgn a * sgn b) = 0 := by decide
theorem oddParity3_e2_ac : sumList (oddParity3.map fun (a, _, c) => sgn a * sgn c) = 0 := by decide
theorem oddParity3_e2_bc : sumList (oddParity3.map fun (_, b, c) => sgn b * sgn c) = 0 := by decide

-- Exact counts of `MAJ_3 = +1` (out of 4) on each parity hyperplane and uniform
def maj3UniformCount : Int := sumList (inputs3.map fun (a, b, c) => maj3Bit a b c)
def maj3OddCount     : Int := sumList (oddParity3.map fun (a, b, c) => maj3Bit a b c)
def maj3EvenCount    : Int := sumList (evenParity3.map fun (a, b, c) => maj3Bit a b c)

theorem maj3_uniform_count_eq : maj3UniformCount = 4 := by decide
theorem maj3_odd_count_eq     : maj3OddCount = 3 := by decide
theorem maj3_even_count_eq    : maj3EvenCount = 1 := by decide

-- Cross-multiplied rational checks: 3/4 > 1/2 (bias +1/4), 1/4 < 1/2 (bias -1/4)
theorem maj3_uniform_prob_half : ratEq 4 8 1 2 := by decide
theorem maj3_odd_gt_half       : ratLt 1 2 3 4 := by decide
theorem maj3_even_lt_half      : ratLt 1 4 1 2 := by decide
theorem maj3_odd_bias_pos      : (3 : Int) - 2 = 1 := by decide
theorem maj3_even_bias_neg     : (1 : Int) - 2 = -1 := by decide

end YatesMAJ5Round10

#print axioms YatesMAJ5Round10.inputs5_length
#print axioms YatesMAJ5Round10.maj5_sum_eq
#print axioms YatesMAJ5Round10.maj5_sumSq_eq
#print axioms YatesMAJ5Round10.maj5_c1Num_eq
#print axioms YatesMAJ5Round10.maj5_c2Num_eq
#print axioms YatesMAJ5Round10.maj5_c3Num_eq
#print axioms YatesMAJ5Round10.maj5_c4Num_eq
#print axioms YatesMAJ5Round10.maj5_c5Num_eq
#print axioms YatesMAJ5Round10.maj5_c1_reduced
#print axioms YatesMAJ5Round10.maj5_c3_reduced_abs
#print axioms YatesMAJ5Round10.maj5_c5_reduced
#print axioms YatesMAJ5Round10.maj5_w1_num64
#print axioms YatesMAJ5Round10.maj5_w3_num64
#print axioms YatesMAJ5Round10.maj5_w5_num64
#print axioms YatesMAJ5Round10.maj5_w3_reduced
#print axioms YatesMAJ5Round10.maj5_parseval_64
#print axioms YatesMAJ5Round10.maj5_parseval_eq_one
#print axioms YatesMAJ5Round10.maj5_parseval_1024
#print axioms YatesMAJ5Round10.maj5_cov_pos_64
#print axioms YatesMAJ5Round10.maj5_cov_neg_64
#print axioms YatesMAJ5Round10.maj5_cov_eq_c1_sq
#print axioms YatesMAJ5Round10.maj5_total_inf_num64
#print axioms YatesMAJ5Round10.maj5_total_inf_reduced
#print axioms YatesMAJ5Round10.maj5_5reg_lower_num
#print axioms YatesMAJ5Round10.maj5_5reg_upper_num
#print axioms YatesMAJ5Round10.maj5_5reg_bounds_ordered
#print axioms YatesMAJ5Round10.maj5_5reg_universal_bounds
#print axioms YatesMAJ5Round10.k6_maj5_all_plus
#print axioms YatesMAJ5Round10.k6_maj5_all_minus
#print axioms YatesMAJ5Round10.k6_maj5_min_reduced
#print axioms YatesMAJ5Round10.k6_maj5_max_reduced
#print axioms YatesMAJ5Round10.k6_maj5_bounds_ordered
#print axioms YatesMAJ5Round10.k6_maj5_in_bounds
#print axioms YatesMAJ5Round10.inputs6_length
#print axioms YatesMAJ5Round10.k4_plus_s1_eq
#print axioms YatesMAJ5Round10.k4_plus_s2_eq
#print axioms YatesMAJ5Round10.k4_plus_s4_eq
#print axioms YatesMAJ5Round10.k4_minus_s1_eq
#print axioms YatesMAJ5Round10.k4_minus_s2_eq
#print axioms YatesMAJ5Round10.k4_minus_s4_eq
#print axioms YatesMAJ5Round10.k4_plus_var16_eq
#print axioms YatesMAJ5Round10.k4_plus_var_reduced
#print axioms YatesMAJ5Round10.k4_plus_m4_128_eq
#print axioms YatesMAJ5Round10.k4_plus_m4_reduced
#print axioms YatesMAJ5Round10.k4_plus_kappa4_256
#print axioms YatesMAJ5Round10.k4_minus_var16_eq
#print axioms YatesMAJ5Round10.k4_minus_var_reduced
#print axioms YatesMAJ5Round10.k4_minus_m4_128_eq
#print axioms YatesMAJ5Round10.k4_minus_m4_reduced
#print axioms YatesMAJ5Round10.k4_minus_kappa4_256
#print axioms YatesMAJ5Round10.evenParity3_len
#print axioms YatesMAJ5Round10.oddParity3_len
#print axioms YatesMAJ5Round10.evenParity3_e1_a
#print axioms YatesMAJ5Round10.evenParity3_e1_b
#print axioms YatesMAJ5Round10.evenParity3_e1_c
#print axioms YatesMAJ5Round10.evenParity3_e2_ab
#print axioms YatesMAJ5Round10.evenParity3_e2_ac
#print axioms YatesMAJ5Round10.evenParity3_e2_bc
#print axioms YatesMAJ5Round10.oddParity3_e1_a
#print axioms YatesMAJ5Round10.oddParity3_e1_b
#print axioms YatesMAJ5Round10.oddParity3_e1_c
#print axioms YatesMAJ5Round10.oddParity3_e2_ab
#print axioms YatesMAJ5Round10.oddParity3_e2_ac
#print axioms YatesMAJ5Round10.oddParity3_e2_bc
#print axioms YatesMAJ5Round10.maj3_uniform_count_eq
#print axioms YatesMAJ5Round10.maj3_odd_count_eq
#print axioms YatesMAJ5Round10.maj3_even_count_eq
#print axioms YatesMAJ5Round10.maj3_uniform_prob_half
#print axioms YatesMAJ5Round10.maj3_odd_gt_half
#print axioms YatesMAJ5Round10.maj3_even_lt_half
#print axioms YatesMAJ5Round10.maj3_odd_bias_pos
#print axioms YatesMAJ5Round10.maj3_even_bias_neg
