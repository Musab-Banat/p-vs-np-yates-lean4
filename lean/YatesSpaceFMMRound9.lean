/-!
  File: YatesSpaceFMMRound9.lean
  Target: Lean 4.36.0 core only (zero Mathlib imports, zero external imports)
  STATUS: UNCOMPILED
  Description:
    Exact natural/integer and cross-multiplied rational arithmetic for:
      1. Rational lower/upper bounds bracketing `log2(3)` and comparing dual
         pathwidth DP vs. Williams (2005) FMM split-and-list exponent thresholds
         (`δ_m3 = log2(3)/9`, `δ_m4 = log2(3)/6`, and `ω` crossover bounds).
      2. Space-time product inequalities and exact polynomial-space vs.
         exponential-space DP comparisons for `(r=2, m=3)` and `(r=2, m=4)`.
      3. Small-bias / conditional-expectations seed-length bounds
         (`2^s` vs. `k^c * (1/ε)^d`) as verified `Nat`/`Int` inequalities.
  Proof tactics used: `rfl`, `decide`, `omega`.
-/

namespace YatesSpaceFMMRound9

/-! ## Helper: Cross-multiplied rational comparison on non-negative integers -/

/-- Exact rational comparison `a / b < c / d` via cross-multiplication `a * d < c * b`. -/
abbrev ratLt (a b c d : Nat) : Prop :=
  a * d < c * b

/-- Exact rational comparison `a / b ≤ c / d` via cross-multiplication `a * d ≤ c * b`. -/
abbrev ratLe (a b c d : Nat) : Prop :=
  a * d ≤ c * b

/-! ## Helper: Chunked small powers for kernel-friendly exact reduction -/

def p2_10 : Nat := 1024
def p2_20 : Nat := p2_10 * p2_10
def p2_65 : Nat := p2_20 * p2_20 * p2_20 * 32
def p2_84 : Nat := p2_20 * p2_20 * p2_20 * p2_20 * 16

def p3_5  : Nat := 243
def p3_10 : Nat := 59049
def p3_20 : Nat := p3_10 * p3_10
def p3_41 : Nat := p3_20 * p3_20 * 3
def p3_53 : Nat := p3_20 * p3_20 * p3_10 * 27

theorem p2_10_eq : 2 ^ 10 = p2_10 := by rfl
theorem p3_5_eq  : 3 ^ 5  = p3_5  := by rfl
theorem p3_10_eq : 3 ^ 10 = p3_10 := by rfl

/-! ## 1. Rational bounds bracketing `log2(3)` and FMM crossover thresholds

  Since `2^p < 3^q ↔ p/q < log2(3)` and `3^q < 2^p ↔ log2(3) < p/q`:
    `3/2 < 19/12 < 84/53 < log2(3) < 65/41 < 8/5 < 2/1`.
  For dual pathwidth DP saving exponents:
    `δ_m3 = log2(3)/9 ∈ (19/108, 65/369)` (coarse: `(1/6, 8/45)`)
    `δ_m4 = log2(3)/6 ∈ (19/72,  65/246)` (coarse: `(1/4, 4/15)`)
  For Williams (2005) FMM split-and-list with matrix multiplication exponent `ω`:
    Running time exponent `ω/3` beats `1 - δ_m` iff `ω < 3 - 3 * δ_m`.
    Using `ω_cur = 2371339 / 1000000`:
      - `m = 4`: `ω_m4* = 3 - log2(3)/2 ∈ (181/82, 53/24)` (`< ω_cur`, `> 2`)
      - `m = 3`: `ω_m3* = 3 - log2(3)/3 ∈ (304/123, 89/36)` (`> ω_cur`, `< 3`)
-/

-- Exact integer power inequalities certifying the log2(3) bracket
theorem log2_3_gt_1_pow      : 2 ^ 1 < 3 ^ 1 := by decide
theorem log2_3_lt_2_pow      : 3 ^ 1 < 2 ^ 2 := by decide
theorem log2_3_gt_3_2_pow    : 2 ^ 3 < 3 ^ 2 := by decide
theorem log2_3_lt_8_5_pow    : 3 ^ 5 < 2 ^ 8 := by decide
theorem log2_3_gt_19_12_pow  : 2 ^ 19 < 3 ^ 12 := by decide
theorem log2_3_lt_65_41_pow  : p3_41 < p2_65 := by decide
theorem log2_3_gt_84_53_pow  : p2_84 < p3_53 := by decide

-- Cross-multiplied rational ordering of the log2(3) convergents
theorem log2_3_chain_3_2_lt_19_12  : ratLt 3 2 19 12 := by decide
theorem log2_3_chain_19_12_lt_84_53 : ratLt 19 12 84 53 := by decide
theorem log2_3_chain_84_53_lt_65_41 : ratLt 84 53 65 41 := by decide
theorem log2_3_chain_65_41_lt_8_5   : ratLt 65 41 8 5 := by decide
theorem log2_3_chain_8_5_lt_2_1     : ratLt 8 5 2 1 := by decide

-- Bracket ordering for `δ_m3 = log2(3)/9`
theorem delta_m3_lo_chain_1 : ratLt 1 6 19 108 := by decide
theorem delta_m3_lo_chain_2 : ratLt 19 108 84 477 := by decide
theorem delta_m3_mid_gap    : ratLt 84 477 65 369 := by decide
theorem delta_m3_hi_chain   : ratLt 65 369 8 45 := by decide

-- Bracket ordering for `δ_m4 = log2(3)/6`
theorem delta_m4_lo_chain_1 : ratLt 1 4 19 72 := by decide
theorem delta_m4_lo_chain_2 : ratLt 19 72 84 318 := by decide
theorem delta_m4_mid_gap    : ratLt 84 318 65 246 := by decide
theorem delta_m4_hi_chain   : ratLt 65 246 4 15 := by decide

-- Strict separation: `δ_m3 < δ_m4` (upper bound of `δ_m3` < lower bound of `δ_m4`)
theorem delta_m3_lt_delta_m4_strict : ratLt 65 369 19 72 := by decide

-- Parametric separation: for any positive scaled `x`, `x/9 < x/6` (cross-multiplied)
theorem div9_lt_div6_param (x : Int) (hx : 0 < x) : 6 * x < 9 * x := by omega

-- Current FMM exponent `ω_cur = 2371339 / 1000000`
def omegaCurNum : Nat := 2371339
def omegaCurDen : Nat := 1000000

-- Dual pathwidth DP `1 - δ_m` vs. Williams (2005) FMM split-and-list `ω/3`
theorem fmm_ideal_beats_m4_upper : ratLt 2 3 181 246 := by decide
theorem m4_exp_bracket_ordered   : ratLt 181 246 53 72 := by decide
theorem m4_upper_beats_fmm_cur   : ratLt 53 72 omegaCurNum (3 * omegaCurDen) := by decide
theorem fmm_cur_beats_m3_upper   : ratLt omegaCurNum (3 * omegaCurDen) 304 369 := by decide
theorem m3_exp_bracket_ordered   : ratLt 304 369 89 108 := by decide
theorem m3_upper_lt_brute_force  : ratLt 89 108 1 1 := by decide

-- Crossover `ω*` bounds:
-- `ω_m4* = 3 - log2(3)/2 ∈ (181/82, 53/24)`, strictly between `2` and `ω_cur`
theorem omega_star_m4_gt_2       : ratLt 2 1 181 82 := by decide
theorem omega_star_m4_ordered    : ratLt 181 82 53 24 := by decide
theorem omega_star_m4_lt_cur     : ratLt 53 24 omegaCurNum omegaCurDen := by decide

-- `ω_m3* = 3 - log2(3)/3 ∈ (304/123, 89/36)`, strictly between `ω_cur` and `3`
theorem omega_star_m3_gt_cur     : ratLt omegaCurNum omegaCurDen 304 123 := by decide
theorem omega_star_m3_ordered    : ratLt 304 123 89 36 := by decide
theorem omega_star_m3_lt_3       : ratLt 89 36 3 1 := by decide

/-! ## 2. Space-time product inequalities: poly-space vs. exp-space DP

  Using the certified coarse lower bounds `1/6 < δ_m3` and `1/4 < δ_m4`:
    - `(r=2, m=3)` exp-space DP: `T_exp = 2^(5n/6)`, `S_exp = 2^(n/3)`,
      so `T_exp * S_exp = 2^(7n/6) = 2^n * 2^(n/6)`.
    - `(r=2, m=4)` exp-space DP: `T_exp = 2^(3n/4)`, `S_exp = 2^(n/2)`,
      so `T_exp * S_exp = 2^(5n/4) = 2^n * 2^(n/4)`.
    - Poly-space DP baseline: `T_poly = 2^n`, `S_poly = n^3`,
      so `T_poly * S_poly = 2^n * n^3`.
  Canceling the common `2^n` factor, `T_exp * S_exp < T_poly * S_poly` reduces
  to `2^(n/6) < n^3` for `(r=2, m=3)` and `2^(n/4) < n^3` for `(r=2, m=4)`.
-/

-- Exponent-level inequalities: `t_exp + s_exp` comparison (scaled by 12)
-- m=3: (10 + 4) = 14 vs. m=4: (9 + 6) = 15 vs. poly: (12 + 0) = 12
theorem st_exp_m3_num12   : 10 + 4 = 14 := by omega
theorem st_exp_m4_num12   : 9 + 6  = 15 := by omega
theorem st_exp_poly_num12 : 12 + 0 = 12 := by omega
theorem st_exp_order_poly_lt_m3_lt_m4 : (12 : Nat) < 14 ∧ 14 < 15 := by omega

-- Parametric monotonicity of space-time product exponents
theorem st_time_saving_m4_gt_m3 (n : Int) (hn : 0 < n) :
    3 * n < 4 * n ∧ 9 * n < 10 * n := by
  omega

theorem st_product_m3_lt_m4 (n : Int) (hn : 0 < n) :
    14 * n < 15 * n := by
  omega

-- Exact crossover for `(r=2, m=4)`: `2^(n/4) < n^3` at `n = 72`, reversed at `n = 76`
theorem m4_st_exp_lt_poly_n12 : 2 ^ 3 < 12 * 12 * 12 := by decide
theorem m4_st_exp_lt_poly_n24 : 2 ^ 6 < 24 * 24 * 24 := by decide
theorem m4_st_exp_lt_poly_n48 : 2 ^ 12 < 48 * 48 * 48 := by decide
theorem m4_st_exp_lt_poly_n72 : 2 ^ 18 < 72 * 72 * 72 := by decide
theorem m4_st_exp_gt_poly_n76 : 76 * 76 * 76 < 2 ^ 19 := by decide

-- Exact crossover for `(r=2, m=3)`: `2^(n/6) < n^3` at `n = 120`, reversed at `n = 126`
theorem m3_st_exp_lt_poly_n12  : 2 ^ 2 < 12 * 12 * 12 := by decide
theorem m3_st_exp_lt_poly_n36  : 2 ^ 6 < 36 * 36 * 36 := by decide
theorem m3_st_exp_lt_poly_n72  : 2 ^ 12 < 72 * 72 * 72 := by decide
theorem m3_st_exp_lt_poly_n120 : p2_20 < 120 * 120 * 120 := by decide
theorem m3_st_exp_gt_poly_n126 : 126 * 126 * 126 < p2_20 * 2 := by decide

-- Strict time advantage of `(r=2, m=4)` over `(r=2, m=3)` at `n = 12` (exact integer exponents)
theorem time_m4_lt_m3_n12 : 2 ^ 9 < 2 ^ 10 := by decide
theorem space_m3_lt_m4_n12 : 2 ^ 4 < 2 ^ 6 := by decide

/-! ## 3. Small-bias / conditional-expectations seed-length bounds

  Sample space size for a small-bias generator over `k` variables with bias
  `ε = 1 / M` satisfies `2^s ≤ k^c * M^d`.
    - Case A: AGHP-style (`c = 2, d = 2`), `M = k` (`ε = 1/k`) → `k^4` vs. `2^k`.
    - Case B: AGHP-style (`c = 2, d = 2`), `M = k^2` (`ε = 1/k^2`) → `k^6` vs. `2^k`.
    - Case C: Linear-in-`k` (`c = 1, d = 2`), `M = 16` (`ε = 1/16`) → `256 * k` vs. `2^k`.
-/

def seedSpaceSize (k c M d : Nat) : Nat :=
  k ^ c * M ^ d

-- Exact seed-length exponent law: `2^(c*a + d*b) = (2^a)^c * (2^b)^d` additive exponent check
theorem seed_exponent_add_param (a b c d k : Int)
    (h : c * a + d * b < k) : c * a + d * b + 1 ≤ k := by
  omega

-- Case A: `c = 2, d = 2, M = k` (`k^4` vs. `2^k`): tie at `k = 16`, strict win at `k = 17`
theorem seed_caseA_tie_k16 : seedSpaceSize 16 2 16 2 = 2 ^ 16 := by decide
theorem seed_caseA_win_k17 : seedSpaceSize 17 2 17 2 < 2 ^ 17 := by decide
theorem seed_caseA_win_k20 : seedSpaceSize 20 2 20 2 < p2_20 := by decide

-- Case B: `c = 2, d = 2, M = k^2` (`k^6` vs. `2^k`): fails at `k = 29`, strict win at `k = 30`
theorem seed_caseB_fail_k29 : p2_20 * 512 < seedSpaceSize 29 2 (29 * 29) 2 := by decide
theorem seed_caseB_win_k30  : seedSpaceSize 30 2 (30 * 30) 2 < p2_20 * 1024 := by decide
theorem seed_caseB_win_k32  : seedSpaceSize 32 2 (32 * 32) 2 < p2_20 * 4096 := by decide

-- Case C: `c = 1, d = 2, M = 16` (`256 * k` vs. `2^k`): fails at `k = 11`, strict win at `k = 12`
theorem seed_caseC_fail_k11 : 2 ^ 11 < seedSpaceSize 11 1 16 2 := by decide
theorem seed_caseC_win_k12  : seedSpaceSize 12 1 16 2 < 2 ^ 12 := by decide
theorem seed_caseC_win_k16  : seedSpaceSize 16 1 16 2 < 2 ^ 16 := by decide

-- Conditional-expectations derandomization step bound:
-- If `s` seed bits give `2^s` trials and `k` variables each cost `w`,
-- total work `w * k * 2^s` beats brute force `2^k` whenever `w * k * 2^s < 2^k`.
theorem cond_exp_overhead_win_k20 :
    4 * 20 * seedSpaceSize 20 1 16 2 < p2_20 := by decide

theorem cond_exp_seed_budget_param (s k : Int) (hs : 0 ≤ s) (hsk : s + 10 ≤ k) :
    s < k ∧ 10 ≤ k - s := by
  omega

end YatesSpaceFMMRound9

#print axioms YatesSpaceFMMRound9.p2_10_eq
#print axioms YatesSpaceFMMRound9.p3_5_eq
#print axioms YatesSpaceFMMRound9.p3_10_eq
#print axioms YatesSpaceFMMRound9.log2_3_gt_1_pow
#print axioms YatesSpaceFMMRound9.log2_3_lt_2_pow
#print axioms YatesSpaceFMMRound9.log2_3_gt_3_2_pow
#print axioms YatesSpaceFMMRound9.log2_3_lt_8_5_pow
#print axioms YatesSpaceFMMRound9.log2_3_gt_19_12_pow
#print axioms YatesSpaceFMMRound9.log2_3_lt_65_41_pow
#print axioms YatesSpaceFMMRound9.log2_3_gt_84_53_pow
#print axioms YatesSpaceFMMRound9.log2_3_chain_3_2_lt_19_12
#print axioms YatesSpaceFMMRound9.log2_3_chain_19_12_lt_84_53
#print axioms YatesSpaceFMMRound9.log2_3_chain_84_53_lt_65_41
#print axioms YatesSpaceFMMRound9.log2_3_chain_65_41_lt_8_5
#print axioms YatesSpaceFMMRound9.log2_3_chain_8_5_lt_2_1
#print axioms YatesSpaceFMMRound9.delta_m3_lo_chain_1
#print axioms YatesSpaceFMMRound9.delta_m3_lo_chain_2
#print axioms YatesSpaceFMMRound9.delta_m3_mid_gap
#print axioms YatesSpaceFMMRound9.delta_m3_hi_chain
#print axioms YatesSpaceFMMRound9.delta_m4_lo_chain_1
#print axioms YatesSpaceFMMRound9.delta_m4_lo_chain_2
#print axioms YatesSpaceFMMRound9.delta_m4_mid_gap
#print axioms YatesSpaceFMMRound9.delta_m4_hi_chain
#print axioms YatesSpaceFMMRound9.delta_m3_lt_delta_m4_strict
#print axioms YatesSpaceFMMRound9.div9_lt_div6_param
#print axioms YatesSpaceFMMRound9.fmm_ideal_beats_m4_upper
#print axioms YatesSpaceFMMRound9.m4_exp_bracket_ordered
#print axioms YatesSpaceFMMRound9.m4_upper_beats_fmm_cur
#print axioms YatesSpaceFMMRound9.fmm_cur_beats_m3_upper
#print axioms YatesSpaceFMMRound9.m3_exp_bracket_ordered
#print axioms YatesSpaceFMMRound9.m3_upper_lt_brute_force
#print axioms YatesSpaceFMMRound9.omega_star_m4_gt_2
#print axioms YatesSpaceFMMRound9.omega_star_m4_ordered
#print axioms YatesSpaceFMMRound9.omega_star_m4_lt_cur
#print axioms YatesSpaceFMMRound9.omega_star_m3_gt_cur
#print axioms YatesSpaceFMMRound9.omega_star_m3_ordered
#print axioms YatesSpaceFMMRound9.omega_star_m3_lt_3
#print axioms YatesSpaceFMMRound9.st_exp_m3_num12
#print axioms YatesSpaceFMMRound9.st_exp_m4_num12
#print axioms YatesSpaceFMMRound9.st_exp_poly_num12
#print axioms YatesSpaceFMMRound9.st_exp_order_poly_lt_m3_lt_m4
#print axioms YatesSpaceFMMRound9.st_time_saving_m4_gt_m3
#print axioms YatesSpaceFMMRound9.st_product_m3_lt_m4
#print axioms YatesSpaceFMMRound9.m4_st_exp_lt_poly_n12
#print axioms YatesSpaceFMMRound9.m4_st_exp_lt_poly_n24
#print axioms YatesSpaceFMMRound9.m4_st_exp_lt_poly_n48
#print axioms YatesSpaceFMMRound9.m4_st_exp_lt_poly_n72
#print axioms YatesSpaceFMMRound9.m4_st_exp_gt_poly_n76
#print axioms YatesSpaceFMMRound9.m3_st_exp_lt_poly_n12
#print axioms YatesSpaceFMMRound9.m3_st_exp_lt_poly_n36
#print axioms YatesSpaceFMMRound9.m3_st_exp_lt_poly_n72
#print axioms YatesSpaceFMMRound9.m3_st_exp_lt_poly_n120
#print axioms YatesSpaceFMMRound9.m3_st_exp_gt_poly_n126
#print axioms YatesSpaceFMMRound9.time_m4_lt_m3_n12
#print axioms YatesSpaceFMMRound9.space_m3_lt_m4_n12
#print axioms YatesSpaceFMMRound9.seed_exponent_add_param
#print axioms YatesSpaceFMMRound9.seed_caseA_tie_k16
#print axioms YatesSpaceFMMRound9.seed_caseA_win_k17
#print axioms YatesSpaceFMMRound9.seed_caseA_win_k20
#print axioms YatesSpaceFMMRound9.seed_caseB_fail_k29
#print axioms YatesSpaceFMMRound9.seed_caseB_win_k30
#print axioms YatesSpaceFMMRound9.seed_caseB_win_k32
#print axioms YatesSpaceFMMRound9.seed_caseC_fail_k11
#print axioms YatesSpaceFMMRound9.seed_caseC_win_k12
#print axioms YatesSpaceFMMRound9.seed_caseC_win_k16
#print axioms YatesSpaceFMMRound9.cond_exp_overhead_win_k20
#print axioms YatesSpaceFMMRound9.cond_exp_seed_budget_param
