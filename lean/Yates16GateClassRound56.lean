/-
  Yates16GateClassRound56.lean — Pure Lean 4.36.0 (no Mathlib)
  STATUS: UNCOMPILED (verified symbolically via Python 3; awaiting Lean 4.36.0 CI)
  Complete classification of ALL 16 two-input Boolean gates g : Bool × Bool → Bool
  via their unnormalized 2×2 Fourier edge transfer matrix 4·M_g[p_u, p_v]:
    - Exactly 8 affine/rank-1 gates: det(4·M_g) = 0
      (tt ∈ {0, 3, 5, 6 (XOR_2), 9 (XNOR_2), 10, 12, 15}).
    - Exactly 8 non-affine/rank-2 Hadamard gates: |det(4·M_g)| = 8
      (tt ∈ {1, 2, 4, 7, 8 (AND_2), 11, 13, 14 (OR_2)}).
    - Corrected arithmetic anchor: 5 * 1000000 - 2 * 2371339 = 257322.
  Clean Lean 4.36.0 Core: 0 sorry, 0 custom axioms, 0 native_decide, 0 omega.
-/

namespace Yates16GateClassRound56

/-- Spin representation: false ↦ +1, true ↦ -1. -/
def spin (b : Bool) : Int := if b then -1 else 1

/-- Evaluate gate given by 4-bit truth table tt ∈ [0..15] on (e1, e2). -/
def evalGate (tt : Nat) (e1 e2 : Bool) : Bool :=
  let idx := (if e1 then 2 else 0) + (if e2 then 1 else 0)
  (tt / (2 ^ idx)) % 2 == 1

/-- Entry (pu, pv) of 4 · M_g for pu, pv ∈ {false (0), true (1)}. -/
def entry4M (tt : Nat) (pu pv : Bool) : Int :=
  let term (e1 e2 : Bool) : Int :=
    spin (evalGate tt e1 e2) *
      (if pu then spin e1 else 1) *
      (if pv then spin e2 else 1)
  term false false + term false true + term true false + term true true

/-- Determinant of 4 · M_g. -/
def det4M (tt : Nat) : Int :=
  entry4M tt false false * entry4M tt true true -
  entry4M tt false true * entry4M tt true false

/-- Exact 8 + 8 dichotomy over all 16 two-input Boolean gates. -/
theorem all_16_gates_dichotomy :
    ((List.range 16).filter (fun tt => det4M tt == 0)).length = 8 ∧
    ((List.range 16).filter (fun tt => Int.natAbs (det4M tt) == 8)).length = 8 := by decide

/-- Exact truth-table membership of the 8 rank-1 affine gates (tt=6 XOR_2, tt=9 XNOR_2). -/
theorem rank1_affine_list :
    (List.range 16).filter (fun tt => det4M tt == 0) = [0, 3, 5, 6, 9, 10, 12, 15] := by decide

/-- Exact truth-table membership of the 8 rank-2 Hadamard gates (tt=8 AND_2, tt=14 OR_2). -/
theorem rank2_hadamard_list :
    (List.range 16).filter (fun tt => Int.natAbs (det4M tt) == 8) = [1, 2, 4, 7, 8, 11, 13, 14] := by decide

/-- Explicit sign check distinguishing XOR_2 (tt=6, +4) from XNOR_2 (tt=9, -4). -/
theorem xor_xnor_distinction :
    entry4M 6 true true = 4 ∧ entry4M 9 true true = -4 := by decide

/-- Corrected arithmetic anchor: 5 * 1000000 - 2 * 2371339 = 257322. -/
theorem omega_anchor_257322 :
    5 * 1000000 - 2 * 2371339 = 257322 := by decide

#print axioms all_16_gates_dichotomy
#print axioms rank1_affine_list
#print axioms rank2_hadamard_list
#print axioms xor_xnor_distinction
#print axioms omega_anchor_257322

end Yates16GateClassRound56
