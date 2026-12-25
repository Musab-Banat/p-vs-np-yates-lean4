/-!
  File: YatesMcDiarmidRound11.lean
  Target: Lean 4.36.0 core only (zero Mathlib imports, zero external imports)
  STATUS: UNCOMPILED (Layer-1 audited)
  Description:
    Exact natural/integer and cross-multiplied rational arithmetic for Round 11
    (McDiarmid bounded-difference concentration and 3-partition exponent bounds
    on m-regular read-2 multigraphs):
      1. Bounded-difference & regularity identities: for any m-regular read-2
         multigraph with k * m = 2 * n, c_v = m implies k * m^2 = 2 * m * n,
         and (epsSq * 2 * k^2 * m^2) / (4 * k * m^2) = (epsSq * k) / 2
         (denominator cancellation independent of m), with concrete instances
         for m ∈ {3, 4, 5}.
      2. Expected 3-partition exponents (scaled by 9):
         internal 1 + 1 + 1 = 3 (3 * 1/9), cross 2 + 2 + 2 = 6 (3 * 2/9),
         incident 1 + 2 + 2 = 5 (inc_i = 5/9), total 3 + 6 = 9.
      3. Comparison vs. matrix-multiplication exponent ω bound:
         with ω ≤ 2371339 / 1000000, prove 2 * 2371339 < 5 * 1000000
         (so 2ω/9 < 5/9).
      4. Memory gap: 4 * (1/9) = 4/9 (4 vs. 1 over common denominator 9).
      5. Exact small-graph counterexample rational inequalities (clearing
         denominators):
           - K_{2,2,2} (n = 12): 592888 / 1000000 > 5 / 9
           - K_{4,4}   (n = 16): 5 / 8 > 5 / 9
           - K_{5,5}   (n = 25): 16 / 25 > 5 / 9
  Proof tactics used: rfl, decide, omega, rw, calc.
-/

namespace YatesMcDiarmidRound11

/-! ## Helpers: Cross-multiplied rational predicates on `Nat` -/

/-- Exact rational comparison `a / b < c / d` on `Nat` via `a * d < c * b`. -/
abbrev ratLt (a b c d : Nat) : Prop :=
  a * d < c * b

/-- Exact rational comparison `a / b ≤ c / d` on `Nat` via `a * d ≤ c * b`. -/
abbrev ratLe (a b c d : Nat) : Prop :=
  a * d ≤ c * b

/-- Exact rational equality `a / b = c / d` on `Nat` via `a * d = c * b`. -/
abbrev ratEq (a b c d : Nat) : Prop :=
  a * d = c * b

/-- Exact rational strict inequality `a / b > c / d` on `Nat` via `a * d > c * b`. -/
abbrev ratGt (a b c d : Nat) : Prop :=
  a * d > c * b

/-! ## 1. Bounded-difference & regularity identities

  For any `m`-regular read-2 multigraph on `k` constraints and `n` variables
  with handshaking identity `k * m = 2 * n`:
    - Setting `c_v = m` gives `k * m^2 = 2 * m * n`.
    - McDiarmid exponent cancellation (independent of `m`):
        `(epsSq * 2 * k^2 * m^2) / (4 * k * m^2) = (epsSq * k) / 2`.
  We prove both the cross-multiplied identity (valid for all `Nat`) and the
  exact `Nat` division identity (for `k > 0`, `m > 0`), plus concrete
  instances for `m ∈ {3, 4, 5}`.
-/

/-- From `k * m = 2 * n` and `c_v = m`, deduce `k * m^2 = 2 * m * n`. -/
theorem regularity_sq_identity (k m n cv : Nat)
    (hreg : k * m = 2 * n) (hcv : cv = m) :
    k * (cv * cv) = 2 * m * n := by
  rw [hcv]
  calc
    k * (m * m) = (k * m) * m := by rw [← Nat.mul_assoc]
    _ = (2 * n) * m := by rw [hreg]
    _ = 2 * (n * m) := by rw [Nat.mul_assoc]
    _ = 2 * (m * n) := by rw [Nat.mul_comm n m]
    _ = 2 * m * n := by rw [← Nat.mul_assoc]

/-- Algebraic factorization of the McDiarmid numerator:
    `epsSq * (2 * k * k * m * m) = (epsSq * k) * (2 * k * m * m)`. -/
theorem mcdiarmid_num_factor (epsSq k m : Nat) :
    epsSq * (2 * k * k * m * m) = (epsSq * k) * (2 * k * m * m) := by
  calc
    epsSq * (2 * k * k * m * m)
        = epsSq * (((2 * k) * k) * (m * m)) := by
            rw [Nat.mul_assoc (2 * k * k) m m]
    _   = epsSq * ((k * (2 * k)) * (m * m)) := by
            rw [Nat.mul_comm (2 * k) k]
    _   = epsSq * (k * ((2 * k) * (m * m))) := by
            rw [Nat.mul_assoc k (2 * k) (m * m)]
    _   = (epsSq * k) * ((2 * k) * (m * m)) := by
            rw [← Nat.mul_assoc]
    _   = (epsSq * k) * (2 * k * m * m) := by
            rw [← Nat.mul_assoc (2 * k) m m]

/-- Algebraic factorization of the McDiarmid denominator:
    `4 * k * m * m = 2 * (2 * k * m * m)`. -/
theorem mcdiarmid_den_factor (k m : Nat) :
    4 * k * m * m = 2 * (2 * k * m * m) := by
  have h4 : (4 : Nat) = 2 * 2 := by rfl
  rw [h4]
  calc
    2 * 2 * k * m * m
        = 2 * (2 * k) * m * m := by rw [Nat.mul_assoc 2 2 k]
    _   = 2 * ((2 * k) * m) * m := by rw [Nat.mul_assoc 2 (2 * k) m]
    _   = 2 * (((2 * k) * m) * m) := by rw [Nat.mul_assoc 2 (2 * k * m) m]

/-- Cross-multiplied McDiarmid cancellation identity (valid for all `Nat`, independent of `m`). -/
theorem mcdiarmid_exponent_cross (epsSq k m : Nat) :
    ratEq (epsSq * (2 * k * k * m * m)) (4 * k * m * m) (epsSq * k) 2 := by
  unfold ratEq
  rw [mcdiarmid_num_factor epsSq k m, mcdiarmid_den_factor k m]
  calc
    (epsSq * k) * (2 * k * m * m) * 2
        = (epsSq * k) * ((2 * k * m * m) * 2) := by rw [Nat.mul_assoc]
    _   = (epsSq * k) * (2 * (2 * k * m * m)) := by
            rw [Nat.mul_comm (2 * k * m * m) 2]

/-- Exact `Nat` division McDiarmid cancellation identity for `k > 0` and `m > 0`. -/
theorem mcdiarmid_exponent_div (epsSq k m : Nat) (hk : 0 < k) (hm : 0 < m) :
    (epsSq * (2 * k * k * m * m)) / (4 * k * m * m) = (epsSq * k) / 2 := by
  have h2k : 0 < 2 * k := Nat.mul_pos (by decide : 0 < 2) hk
  have h2km : 0 < 2 * k * m := Nat.mul_pos h2k hm
  have hpos : 0 < 2 * k * m * m := Nat.mul_pos h2km hm
  rw [mcdiarmid_num_factor epsSq k m, mcdiarmid_den_factor k m]
  exact Nat.mul_div_mul_right (epsSq * k) 2 hpos

/-- Direct rewrite showing the cancellation in `m = 3, k = 4, n = 6` (`4 * 3 = 2 * 6`). -/
theorem reg_m3_k4_n6 : 4 * 3 = 2 * 6 := by rfl
theorem reg_sq_m3_k4_n6 : 4 * (3 * 3) = 2 * 3 * 6 := by decide
theorem mcdiarmid_cross_m3_k4 :
    ratEq (1 * (2 * 4 * 4 * 3 * 3)) (4 * 4 * 3 * 3) (1 * 4) 2 := by decide
theorem mcdiarmid_div_m3_k4 :
    (1 * (2 * 4 * 4 * 3 * 3)) / (4 * 4 * 3 * 3) = 2 := by decide

/-- Direct rewrite showing the cancellation in `m = 4, k = 4, n = 8` (`4 * 4 = 2 * 8`). -/
theorem reg_m4_k4_n8 : 4 * 4 = 2 * 8 := by rfl
theorem reg_sq_m4_k4_n8 : 4 * (4 * 4) = 2 * 4 * 8 := by decide
theorem mcdiarmid_cross_m4_k4 :
    ratEq (1 * (2 * 4 * 4 * 4 * 4)) (4 * 4 * 4 * 4) (1 * 4) 2 := by decide
theorem mcdiarmid_div_m4_k4 :
    (1 * (2 * 4 * 4 * 4 * 4)) / (4 * 4 * 4 * 4) = 2 := by decide

/-- Direct rewrite showing the cancellation in `m = 5, k = 4, n = 10` (`4 * 5 = 2 * 10`). -/
theorem reg_m5_k4_n10 : 4 * 5 = 2 * 10 := by rfl
theorem reg_sq_m5_k4_n10 : 4 * (5 * 5) = 2 * 5 * 10 := by decide
theorem mcdiarmid_cross_m5_k4 :
    ratEq (1 * (2 * 4 * 4 * 5 * 5)) (4 * 4 * 5 * 5) (1 * 4) 2 := by decide
theorem mcdiarmid_div_m5_k4 :
    (1 * (2 * 4 * 4 * 5 * 5)) / (4 * 4 * 5 * 5) = 2 := by decide

/-- Additional minimal even-k instances (`k = 2`) for `m ∈ {3, 4, 5}`. -/
theorem reg_sq_m3_k2_n3 : 2 * (3 * 3) = 2 * 3 * 3 := by decide
theorem reg_sq_m4_k2_n4 : 2 * (4 * 4) = 2 * 4 * 4 := by decide
theorem reg_sq_m5_k2_n5 : 2 * (5 * 5) = 2 * 5 * 5 := by decide

/-- Cross-multiplied cancellation is invariant across `m = 3, 4, 5` for fixed `k = 4, epsSq = 1`. -/
theorem mcdiarmid_m3_eq_m4_k4 :
    ratEq (1 * (2 * 4 * 4 * 3 * 3)) (4 * 4 * 3 * 3)
          (1 * (2 * 4 * 4 * 4 * 4)) (4 * 4 * 4 * 4) := by decide

theorem mcdiarmid_m4_eq_m5_k4 :
    ratEq (1 * (2 * 4 * 4 * 4 * 4)) (4 * 4 * 4 * 4)
          (1 * (2 * 4 * 4 * 5 * 5)) (4 * 4 * 5 * 5) := by decide

/-! ## 2. Expected 3-partition exponents (scaled by 9)

  Over a uniformly random 3-partition of the variable set:
    - Each internal part contributes `1/9` (3 parts: `1 + 1 + 1 = 3`, i.e., `3/9 = 1/3`).
    - Each cross pair contributes `2/9` (3 pairs: `2 + 2 + 2 = 6`, i.e., `6/9 = 2/3`).
    - Each single part's incident weight is `inc_i = 1/9 + 2/9 + 2/9 = 5/9`.
    - Total probability / exponent sum: `3/9 + 6/9 = 9/9 = 1`.
-/

def partInternalScaled : Nat := 1
def partCrossScaled    : Nat := 2
def partDen            : Nat := 9

def internalTotalScaled : Nat := partInternalScaled + partInternalScaled + partInternalScaled
def crossTotalScaled    : Nat := partCrossScaled + partCrossScaled + partCrossScaled
def incidentScaled      : Nat := partInternalScaled + partCrossScaled + partCrossScaled
def totalScaled         : Nat := internalTotalScaled + crossTotalScaled

theorem internal_sum_eq_3   : internalTotalScaled = 3 := by rfl
theorem cross_sum_eq_6      : crossTotalScaled = 6 := by rfl
theorem incident_sum_eq_5   : incidentScaled = 5 := by rfl
theorem total_sum_eq_9      : totalScaled = 9 := by rfl

theorem internal_rat_eq_1_3 : ratEq internalTotalScaled partDen 1 3 := by decide
theorem cross_rat_eq_2_3    : ratEq crossTotalScaled partDen 2 3 := by decide
theorem total_rat_eq_1      : ratEq totalScaled partDen 1 1 := by decide

/-- Double-counting check: summing `inc_i = 5/9` over 3 parts counts internal once and cross twice. -/
theorem incident_double_count : 3 * incidentScaled = internalTotalScaled + 2 * crossTotalScaled := by
  decide

/-! ## 3. Comparison vs. matrix-multiplication exponent `ω` bound

  With the current best upper bound `ω ≤ 2371339 / 1000000`:
    `2 * 2371339 = 4742678 < 5000000 = 5 * 1000000`,
  hence `2ω / 9 < 5 / 9` with exact scaled margin `256896 / 9000000`.
-/

def omegaNum : Nat := 2371339
def omegaDen : Nat := 1000000

theorem two_omega_lt_five_scaled : 2 * omegaNum < 5 * omegaDen := by decide
theorem two_omega_margin_scaled  : 5 * omegaDen - 2 * omegaNum = 256896 := by rfl
theorem two_omega_div9_lt_5_9    : ratLt (2 * omegaNum) (9 * omegaDen) 5 9 := by decide

/-- Parametric monotonicity: any `w ≤ 2371339` satisfies `2 * w < 5 * 1000000`. -/
theorem two_w_lt_five_of_le (w : Nat) (hw : w ≤ omegaNum) :
    2 * w < 5 * omegaDen := by
  unfold omegaNum omegaDen at *
  omega

/-! ## 4. Memory gap

  Comparing `4 * (1/9) = 4/9` against `1/9` over common denominator `9`.
-/

def memGapLoNum : Nat := 1
def memGapHiNum : Nat := 4 * memGapLoNum

theorem mem_gap_hi_eq_4      : memGapHiNum = 4 := by rfl
theorem mem_gap_rat_eq_4_9   : ratEq (4 * memGapLoNum) partDen 4 9 := by decide
theorem mem_gap_lt_4_9       : ratLt memGapLoNum partDen memGapHiNum partDen := by decide
theorem mem_gap_diff_num     : memGapHiNum - memGapLoNum = 3 := by rfl
theorem mem_gap_diff_eq_1_3  : ratEq (memGapHiNum - memGapLoNum) partDen 1 3 := by decide

/-! ## 5. Exact small-graph counterexample rational inequalities

  Clearing denominators against the threshold `5/9`:
    - `K_{2,2,2}` (`n = 12`): `592888 / 1000000 > 5 / 9`
      (`592888 * 9 = 5335992 > 5000000 = 5 * 1000000`, margin `335992`).
    - `K_{4,4}` (`n = 16`): `5 / 8 > 5 / 9`
      (`5 * 9 = 45 > 40 = 5 * 8`, margin `5`).
    - `K_{5,5}` (`n = 25`): `16 / 25 > 5 / 9`
      (`16 * 9 = 144 > 125 = 5 * 25`, margin `19`).
  Moreover, the three counterexamples are strictly ordered:
    `5/9 < 592888/1000000 < 5/8 < 16/25`.
-/

def k222Num : Nat := 592888
def k222Den : Nat := 1000000

def k44Num : Nat := 5
def k44Den : Nat := 8

def k55Num : Nat := 16
def k55Den : Nat := 25

theorem k222_gt_5_9_cleared : k222Num * 9 > 5 * k222Den := by decide
theorem k222_gt_5_9         : ratGt k222Num k222Den 5 9 := by decide
theorem k222_margin         : k222Num * 9 - 5 * k222Den = 335992 := by rfl

theorem k44_gt_5_9_cleared  : k44Num * 9 > 5 * k44Den := by decide
theorem k44_gt_5_9          : ratGt k44Num k44Den 5 9 := by decide
theorem k44_margin          : k44Num * 9 - 5 * k44Den = 5 := by rfl

theorem k55_gt_5_9_cleared  : k55Num * 9 > 5 * k55Den := by decide
theorem k55_gt_5_9          : ratGt k55Num k55Den 5 9 := by decide
theorem k55_margin          : k55Num * 9 - 5 * k55Den = 19 := by rfl

/-- Strict ordering among the counterexamples above `5/9`:
    `5/9 < 0.592888 < 5/8 < 16/25`. -/
theorem counterexample_k222_lt_k44 : ratLt k222Num k222Den k44Num k44Den := by decide
theorem counterexample_k44_lt_k55  : ratLt k44Num k44Den k55Num k55Den := by decide

end YatesMcDiarmidRound11

#print axioms YatesMcDiarmidRound11.regularity_sq_identity
#print axioms YatesMcDiarmidRound11.mcdiarmid_num_factor
#print axioms YatesMcDiarmidRound11.mcdiarmid_den_factor
#print axioms YatesMcDiarmidRound11.mcdiarmid_exponent_cross
#print axioms YatesMcDiarmidRound11.mcdiarmid_exponent_div
#print axioms YatesMcDiarmidRound11.reg_m3_k4_n6
#print axioms YatesMcDiarmidRound11.reg_sq_m3_k4_n6
#print axioms YatesMcDiarmidRound11.mcdiarmid_cross_m3_k4
#print axioms YatesMcDiarmidRound11.mcdiarmid_div_m3_k4
#print axioms YatesMcDiarmidRound11.reg_m4_k4_n8
#print axioms YatesMcDiarmidRound11.reg_sq_m4_k4_n8
#print axioms YatesMcDiarmidRound11.mcdiarmid_cross_m4_k4
#print axioms YatesMcDiarmidRound11.mcdiarmid_div_m4_k4
#print axioms YatesMcDiarmidRound11.reg_m5_k4_n10
#print axioms YatesMcDiarmidRound11.reg_sq_m5_k4_n10
#print axioms YatesMcDiarmidRound11.mcdiarmid_cross_m5_k4
#print axioms YatesMcDiarmidRound11.mcdiarmid_div_m5_k4
#print axioms YatesMcDiarmidRound11.reg_sq_m3_k2_n3
#print axioms YatesMcDiarmidRound11.reg_sq_m4_k2_n4
#print axioms YatesMcDiarmidRound11.reg_sq_m5_k2_n5
#print axioms YatesMcDiarmidRound11.mcdiarmid_m3_eq_m4_k4
#print axioms YatesMcDiarmidRound11.mcdiarmid_m4_eq_m5_k4
#print axioms YatesMcDiarmidRound11.internal_sum_eq_3
#print axioms YatesMcDiarmidRound11.cross_sum_eq_6
#print axioms YatesMcDiarmidRound11.incident_sum_eq_5
#print axioms YatesMcDiarmidRound11.total_sum_eq_9
#print axioms YatesMcDiarmidRound11.internal_rat_eq_1_3
#print axioms YatesMcDiarmidRound11.cross_rat_eq_2_3
#print axioms YatesMcDiarmidRound11.total_rat_eq_1
#print axioms YatesMcDiarmidRound11.incident_double_count
#print axioms YatesMcDiarmidRound11.two_omega_lt_five_scaled
#print axioms YatesMcDiarmidRound11.two_omega_margin_scaled
#print axioms YatesMcDiarmidRound11.two_omega_div9_lt_5_9
#print axioms YatesMcDiarmidRound11.two_w_lt_five_of_le
#print axioms YatesMcDiarmidRound11.mem_gap_hi_eq_4
#print axioms YatesMcDiarmidRound11.mem_gap_rat_eq_4_9
#print axioms YatesMcDiarmidRound11.mem_gap_lt_4_9
#print axioms YatesMcDiarmidRound11.mem_gap_diff_num
#print axioms YatesMcDiarmidRound11.mem_gap_diff_eq_1_3
#print axioms YatesMcDiarmidRound11.k222_gt_5_9_cleared
#print axioms YatesMcDiarmidRound11.k222_gt_5_9
#print axioms YatesMcDiarmidRound11.k222_margin
#print axioms YatesMcDiarmidRound11.k44_gt_5_9_cleared
#print axioms YatesMcDiarmidRound11.k44_gt_5_9
#print axioms YatesMcDiarmidRound11.k44_margin
#print axioms YatesMcDiarmidRound11.k55_gt_5_9_cleared
#print axioms YatesMcDiarmidRound11.k55_gt_5_9
#print axioms YatesMcDiarmidRound11.k55_margin
#print axioms YatesMcDiarmidRound11.counterexample_k222_lt_k44
#print axioms YatesMcDiarmidRound11.counterexample_k44_lt_k55
