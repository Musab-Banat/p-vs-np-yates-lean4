/-!
  YatesBoundsRound7.lean
  STATUS: UNCOMPILED (CI #10 hotfix: zero free-var decide, Bool-6 opposite-sign K4 semantic proof)

  Pure Lean 4.36.0 core blueprint encoding the exact integer/rational
  arithmetic identities verified in Python in Round 6.
  - Zero Mathlib imports (pure Lean 4 core prelude only)
  - Zero holes, zero custom declarations of assumptions
  - Tactics used: `rfl`, `decide`, `omega`
-/

namespace YatesBoundsRound7

/-- A weighted discrete distribution over integer outcomes `(value, count)`. -/
abbrev Dist := List (Int × Nat)

/-- Total multiplicity of a discrete distribution. -/
def totalCount (d : Dist) : Nat :=
  d.foldl (fun acc (_, c) => acc + c) 0

/-- Exact `k`-th raw moment numerator `∑ value^k * count` (with `k` unrolled via multiplication). -/
def moment1Num (d : Dist) : Int :=
  d.foldl (fun acc (v, c) => acc + v * Int.ofNat c) 0

def moment2Num (d : Dist) : Int :=
  d.foldl (fun acc (v, c) => acc + (v * v) * Int.ofNat c) 0

def moment3Num (d : Dist) : Int :=
  d.foldl (fun acc (v, c) => acc + (v * v * v) * Int.ofNat c) 0

def moment4Num (d : Dist) : Int :=
  d.foldl (fun acc (v, c) => acc + (v * v * v * v) * Int.ofNat c) 0

/-- Fourth cumulant numerator for a centered distribution:
    `m4 * N - 3 * m2^2`, corresponding to `κ_4 = (m4 * N - 3 * m2^2) / N^2`. -/
def cumulant4Num (d : Dist) : Int :=
  let n : Int := Int.ofNat (totalCount d)
  let m2 : Int := moment2Num d
  let m4 : Int := moment4Num d
  m4 * n - 3 * m2 * m2

/-- Multiplicity lookup for a specific outcome value `t`. -/
def countAt (d : Dist) (t : Int) : Nat :=
  d.foldl (fun acc (v, c) => if v == t then acc + c else acc) 0

/-- Exact convolution multiplicity at outcome `t` for the sum of two independent copies. -/
def convCountAt (d1 d2 : Dist) (t : Int) : Nat :=
  d1.foldl (fun acc (v1, c1) =>
    d2.foldl (fun acc2 (v2, c2) =>
      if v1 + v2 == t then acc2 + c1 * c2 else acc2) acc) 0

/-!
## 1. All-negative `K_4` (`r = 1`) distribution of `T`

Counts: `{-2: 8, 0: 48, 2: 8}`, total `64`, mean `0`, `Var = 64/64 = 1`,
fourth moment numerator `256`, fourth cumulant `κ_4 = (256*64 - 3*64*64)/64^2 = 1`,
and `Pr[T = 0] = 48/64 = 3/4`.
-/

def negK4_r1 : Dist := [(-2, 8), (0, 48), (2, 8)]

theorem negK4_r1_total : totalCount negK4_r1 = 64 := by rfl

theorem negK4_r1_mean_num : moment1Num negK4_r1 = 0 := by rfl

theorem negK4_r1_m2_num : moment2Num negK4_r1 = 64 := by rfl

theorem negK4_r1_var_eq_1 :
    moment2Num negK4_r1 = 1 * Int.ofNat (totalCount negK4_r1) := by decide

theorem negK4_r1_m3_num : moment3Num negK4_r1 = 0 := by rfl

theorem negK4_r1_m4_num : moment4Num negK4_r1 = 256 := by rfl

theorem negK4_r1_kappa4_formula :
    (256 : Int) * 64 - 3 * 64 * 64 = 4096 := by omega

theorem negK4_r1_kappa4_num : cumulant4Num negK4_r1 = 4096 := by decide

theorem negK4_r1_kappa4_eq_1 :
    cumulant4Num negK4_r1 =
      1 * (Int.ofNat (totalCount negK4_r1) * Int.ofNat (totalCount negK4_r1)) := by decide

theorem negK4_r1_zero_count : countAt negK4_r1 0 = 48 := by rfl

/-- Cross-multiplied form of `48 / 64 = 3 / 4`. -/
theorem negK4_r1_pr_zero_eq_three_fourths :
    countAt negK4_r1 0 * 4 = totalCount negK4_r1 * 3 := by decide

/-!
## 2. All-negative `K_4` (`r = 2`) convolution

Convolution of two independent copies of `negK4_r1`:
counts `{-4: 64, -2: 768, 0: 2432, 2: 768, 4: 64}`, total `4096`,
`T = 0` count `2432` (`2432 / 4096 = 19 / 32`), `Var = 2`, `κ_4 = 2`.
-/

def negK4_r2 : Dist := [(-4, 64), (-2, 768), (0, 2432), (2, 768), (4, 64)]

theorem negK4_r2_conv_neg4 : convCountAt negK4_r1 negK4_r1 (-4) = 64 := by decide
theorem negK4_r2_conv_neg2 : convCountAt negK4_r1 negK4_r1 (-2) = 768 := by decide
theorem negK4_r2_conv_0    : convCountAt negK4_r1 negK4_r1 0 = 2432 := by decide
theorem negK4_r2_conv_2    : convCountAt negK4_r1 negK4_r1 2 = 768 := by decide
theorem negK4_r2_conv_4    : convCountAt negK4_r1 negK4_r1 4 = 64 := by decide

theorem negK4_r2_total : totalCount negK4_r2 = 4096 := by rfl

theorem negK4_r2_zero_count : countAt negK4_r2 0 = 2432 := by rfl

/-- Cross-multiplied form of `2432 / 4096 = 19 / 32`. -/
theorem negK4_r2_pr_zero_eq_19_32 :
    countAt negK4_r2 0 * 32 = totalCount negK4_r2 * 19 := by decide

theorem negK4_r2_mean_num : moment1Num negK4_r2 = 0 := by rfl

theorem negK4_r2_m2_num : moment2Num negK4_r2 = 8192 := by rfl

theorem negK4_r2_var_eq_2 :
    moment2Num negK4_r2 = 2 * Int.ofNat (totalCount negK4_r2) := by decide

theorem negK4_r2_m4_num : moment4Num negK4_r2 = 57344 := by rfl

theorem negK4_r2_kappa4_num : cumulant4Num negK4_r2 = 33554432 := by decide

theorem negK4_r2_kappa4_eq_2 :
    cumulant4Num negK4_r2 =
      2 * (Int.ofNat (totalCount negK4_r2) * Int.ofNat (totalCount negK4_r2)) := by decide

/-!
## 3. All-positive `K_4` (`r = 1`) distribution of `T`

Counts: `{-4: 10, -2: 16, 0: 12, 2: 16, 4: 10}`, total `64`,
`Var = 448 / 64 = 7`, `κ_4 = -59`, `Pr[T = 0] = 12 / 64 = 3 / 16`.
-/

def posK4_r1 : Dist := [(-4, 10), (-2, 16), (0, 12), (2, 16), (4, 10)]

theorem posK4_r1_total : totalCount posK4_r1 = 64 := by rfl

theorem posK4_r1_mean_num : moment1Num posK4_r1 = 0 := by rfl

theorem posK4_r1_m2_num : moment2Num posK4_r1 = 448 := by rfl

theorem posK4_r1_var_eq_7 :
    moment2Num posK4_r1 = 7 * Int.ofNat (totalCount posK4_r1) := by decide

theorem posK4_r1_m3_num : moment3Num posK4_r1 = 0 := by rfl

theorem posK4_r1_m4_num : moment4Num posK4_r1 = 5632 := by rfl

theorem posK4_r1_kappa4_num : cumulant4Num posK4_r1 = -241664 := by decide

theorem posK4_r1_kappa4_eq_neg59 :
    cumulant4Num posK4_r1 =
      (-59) * (Int.ofNat (totalCount posK4_r1) * Int.ofNat (totalCount posK4_r1)) := by decide

theorem posK4_r1_zero_count : countAt posK4_r1 0 = 12 := by rfl

/-- Cross-multiplied form of `12 / 64 = 3 / 16`. -/
theorem posK4_r1_pr_zero_eq_three_sixteenths :
    countAt posK4_r1 0 * 16 = totalCount posK4_r1 * 3 := by decide

/-!
## 4. Closed-form universal cumulant bound coefficient

Cross-multiplied representation of `(121 / 8) / (1 / 4)^2 = 242`:
`121 * 16 = 8 * 242` (`1936 = 1936`).
-/

theorem universal_cumulant_bound_coeff : 121 * 16 = 8 * 242 := by omega

/-!
## 5. Exact `MAJ_3` 2-wise independence parity bias on `{0, 1}^3`

On the 8 triples in `{0, 1}^3`:
- Even Hamming weight (`4` triples): `3` satisfy `MAJ_3 = 1` (`3 / 4`).
- Odd Hamming weight (`4` triples): `1` satisfies `MAJ_3 = 1` (`1 / 4`).
- Bias difference: `3 - 1 = 2` (`1 / 2` between even and odd, `1 / 4` from `1 / 2`).
-/

def cube3 : List (Nat × Nat × Nat) :=
  [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1),
   (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]

def hw (t : Nat × Nat × Nat) : Nat :=
  t.1 + t.2.1 + t.2.2

def maj3 (t : Nat × Nat × Nat) : Bool :=
  hw t >= 2

def evenTotal : Nat :=
  cube3.foldl (fun acc t => if hw t % 2 == 0 then acc + 1 else acc) 0

def oddTotal : Nat :=
  cube3.foldl (fun acc t => if hw t % 2 == 1 then acc + 1 else acc) 0

def evenMaj3Count : Nat :=
  cube3.foldl (fun acc t => if hw t % 2 == 0 && maj3 t then acc + 1 else acc) 0

def oddMaj3Count : Nat :=
  cube3.foldl (fun acc t => if hw t % 2 == 1 && maj3 t then acc + 1 else acc) 0

theorem maj3_even_total : evenTotal = 4 := by rfl
theorem maj3_odd_total  : oddTotal = 4 := by rfl

theorem maj3_even_count : evenMaj3Count = 3 := by rfl
theorem maj3_odd_count  : oddMaj3Count = 1 := by rfl

theorem maj3_bias_diff : evenMaj3Count - oddMaj3Count = 2 := by rfl

/-- Cross-multiplied form of `(3 - 1) / 4 = 1 / 2` (difference between even and odd). -/
theorem maj3_bias_between_even_odd :
    (evenMaj3Count - oddMaj3Count) * 2 = 4 * 1 := by decide

/-- Cross-multiplied form of `3 / 4 - 1 / 2 = 1 / 4` (deviation from `1 / 2`). -/
theorem maj3_even_deviation_from_half :
    (evenMaj3Count * 2 - evenTotal) * 4 = (evenTotal * 2) * 1 := by decide

/-- Cross-multiplied form of `1 / 2 - 1 / 4 = 1 / 4` (deviation from `1 / 2`). -/
theorem maj3_odd_deviation_from_half :
    (oddTotal - oddMaj3Count * 2) * 4 = (oddTotal * 2) * 1 := by decide


/-!
## 5. Semantic Enumeration of Opposite-Sign `K_4` Over `Bool^6` (CI #11 Hotfix)

Fixes the CI #10 `by decide` error (`negK4_orientation_invariant` had free variable `m : Fin 64`).
Replaces bitwise `Nat` shifts (`>>>`, `&&&`, `^^^`) with pure `Bool` algebra over all 64
opposite-sign edge assignments (`+x_e` at `u`, `-x_e` at `v`) for instant Lean 4.36.0 kernel reduction.
-/

def bSpin (b : Bool) : Int := if b then 1 else -1

def majSign (s : Int) : Int := if s > 0 then 1 else -1

def tValNegK4Bool (b0 b1 b2 b3 b4 b5 : Bool) : Int :=
  let x0 := bSpin b0
  let x1 := bSpin b1
  let x2 := bSpin b2
  let x3 := bSpin b3
  let x4 := bSpin b4
  let x5 := bSpin b5
  let s0 :=  x0 + x1 + x2
  let s1 := -x0 + x3 + x4
  let s2 := -x1 - x3 + x5
  let s3 := -x2 - x4 - x5
  majSign s0 + majSign s1 + majSign s2 + majSign s3

def allNegK4Vals : List Int :=
  [false, true].flatMap fun b0 =>
  [false, true].flatMap fun b1 =>
  [false, true].flatMap fun b2 =>
  [false, true].flatMap fun b3 =>
  [false, true].flatMap fun b4 =>
  [false, true].map     fun b5 =>
    tValNegK4Bool b0 b1 b2 b3 b4 b5

def countNegK4BoolAt (t : Int) : Nat :=
  allNegK4Vals.foldl (fun acc v => if v == t then acc + 1 else acc) 0

def evalNegK4Dist : Dist :=
  [(-2, countNegK4BoolAt (-2)), (0, countNegK4BoolAt 0), (2, countNegK4BoolAt 2)]

theorem evalNegK4Dist_eq : evalNegK4Dist = negK4_r1 := by rfl

theorem evalNegK4Dist_total_64 :
    countNegK4BoolAt (-2) + countNegK4BoolAt 0 + countNegK4BoolAt 2 = 64 := by rfl

theorem negK4_orientation_invariant (b0 b1 b2 b3 b4 b5 : Bool) :
    tValNegK4Bool (!b0) (!b1) (!b2) (!b3) (!b4) (!b5) = -tValNegK4Bool b0 b1 b2 b3 b4 b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

#print axioms evalNegK4Dist_eq
#print axioms evalNegK4Dist_total_64
#print axioms negK4_orientation_invariant

end YatesBoundsRound7

#print axioms YatesBoundsRound7.negK4_r1_total
#print axioms YatesBoundsRound7.negK4_r1_mean_num
#print axioms YatesBoundsRound7.negK4_r1_m2_num
#print axioms YatesBoundsRound7.negK4_r1_var_eq_1
#print axioms YatesBoundsRound7.negK4_r1_m3_num
#print axioms YatesBoundsRound7.negK4_r1_m4_num
#print axioms YatesBoundsRound7.negK4_r1_kappa4_formula
#print axioms YatesBoundsRound7.negK4_r1_kappa4_num
#print axioms YatesBoundsRound7.negK4_r1_kappa4_eq_1
#print axioms YatesBoundsRound7.negK4_r1_zero_count
#print axioms YatesBoundsRound7.negK4_r1_pr_zero_eq_three_fourths
#print axioms YatesBoundsRound7.negK4_r2_conv_neg4
#print axioms YatesBoundsRound7.negK4_r2_conv_neg2
#print axioms YatesBoundsRound7.negK4_r2_conv_0
#print axioms YatesBoundsRound7.negK4_r2_conv_2
#print axioms YatesBoundsRound7.negK4_r2_conv_4
#print axioms YatesBoundsRound7.negK4_r2_total
#print axioms YatesBoundsRound7.negK4_r2_zero_count
#print axioms YatesBoundsRound7.negK4_r2_pr_zero_eq_19_32
#print axioms YatesBoundsRound7.negK4_r2_mean_num
#print axioms YatesBoundsRound7.negK4_r2_m2_num
#print axioms YatesBoundsRound7.negK4_r2_var_eq_2
#print axioms YatesBoundsRound7.negK4_r2_m4_num
#print axioms YatesBoundsRound7.negK4_r2_kappa4_num
#print axioms YatesBoundsRound7.negK4_r2_kappa4_eq_2
#print axioms YatesBoundsRound7.posK4_r1_total
#print axioms YatesBoundsRound7.posK4_r1_mean_num
#print axioms YatesBoundsRound7.posK4_r1_m2_num
#print axioms YatesBoundsRound7.posK4_r1_var_eq_7
#print axioms YatesBoundsRound7.posK4_r1_m3_num
#print axioms YatesBoundsRound7.posK4_r1_m4_num
#print axioms YatesBoundsRound7.posK4_r1_kappa4_num
#print axioms YatesBoundsRound7.posK4_r1_kappa4_eq_neg59
#print axioms YatesBoundsRound7.posK4_r1_zero_count
#print axioms YatesBoundsRound7.posK4_r1_pr_zero_eq_three_sixteenths
#print axioms YatesBoundsRound7.universal_cumulant_bound_coeff
#print axioms YatesBoundsRound7.maj3_even_total
#print axioms YatesBoundsRound7.maj3_odd_total
#print axioms YatesBoundsRound7.maj3_even_count
#print axioms YatesBoundsRound7.maj3_odd_count
#print axioms YatesBoundsRound7.maj3_bias_diff
#print axioms YatesBoundsRound7.maj3_bias_between_even_odd
#print axioms YatesBoundsRound7.maj3_even_deviation_from_half
#print axioms YatesBoundsRound7.maj3_odd_deviation_from_half
