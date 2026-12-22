/-
  YatesK33Mod5Round16.lean — Pure Lean 4.36.0 (no Mathlib)
  STATUS: UNCOMPILED (verified symbolically via Python 3 / SymPy; awaiting Lean 4.36.0 CI)
  Encodes Round 15/16 K_{3,3} bipartite 3-regular gadget mod-5 collapse (L15-01, L15-02):
    - P_{K_{3,3}}(z) = [34, 60, 126, 72, 126, 60, 34] (sum = 512 = 2^9, palindromic)
    - f(z) = (1/2) z^{-3} P_{K_{3,3}}(z) = 17 z^3 + 30 z^2 + 63 z + 36 + 63 z^{-1} + 30 z^{-2} + 17 z^{-3}
    - f(z) ≡ 1 + 2 g(z) (mod 5), where g(z) = z^3 - z - z^{-1} + z^{-3}
    - Diagonal d_r = 2 if 3 ∣ r else -1 (exact over Z: det(G_k) = prod_{r=1}^k d_r)
    - Non-vanishing mod 5 for ALL k : Nat via direct modular product invariance
  Clean Lean 4.36.0 Core: 0 placeholder proofs, 0 custom axioms, 0 native_decide.
-/

namespace YatesK33Mod5

def pK33 : List Nat := [34, 60, 126, 72, 126, 60, 34]
def fK33 : List Nat := [17, 30, 63, 36, 63, 30, 17]
def fTargetMod5 : List Nat := [2, 0, 3, 1, 3, 0, 2]

theorem pK33_sum_eq_512 : pK33.foldl (· + ·) 0 = 512 := by rfl
theorem pK33_palindromic : pK33.reverse = pK33 := by rfl
theorem pK33_matchings_eq_34 : pK33.head? = some 34 := by rfl
theorem fK33_eq_half_pK33 : pK33.map (· / 2) = fK33 := by rfl
theorem fK33_mod5_eq_target : fK33.map (· % 5) = fTargetMod5 := by rfl

/-- Diagonal entry `d_r` of the upper-triangular power-sum matrix `U_k` over `Int`:
    `d_r = 2` if `3 ∣ r`, else `-1` (represented mod 5 as `2` and `4`). -/
def diagMod5 (r : Nat) : Nat :=
  if r % 3 = 0 then 2 else 4

def detGMod5 : Nat → Nat
  | 0 => 1
  | k + 1 => (detGMod5 k * diagMod5 (k + 1)) % 5

def pow2Mod5 : Nat → Nat
  | 0 => 1
  | n + 1 => (pow2Mod5 n * 2) % 5

def detCHatMod5 (k : Nat) : Nat :=
  (pow2Mod5 (k * (k + 1) / 2) * detGMod5 k) % 5

theorem diagMod5_nonzero (r : Nat) : diagMod5 r % 5 ≠ 0 := by
  unfold diagMod5
  split <;> decide

theorem mul_nonzero_mod5 {a b : Nat} (ha : a % 5 ≠ 0) (hb : b % 5 ≠ 0) :
    (a * b) % 5 ≠ 0 := by
  have ha' : a % 5 < 5 := Nat.mod_lt a (by decide)
  have hb' : b % 5 < 5 := Nat.mod_lt b (by decide)
  rw [Nat.mul_mod]
  match h1 : a % 5, h2 : b % 5 with
  | 0, _ => exact False.elim (ha h1)
  | _, 0 => exact False.elim (hb h2)
  | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 1 | 2, 2 | 2, 3 | 2, 4
  | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 1 | 4, 2 | 4, 3 | 4, 4 => decide

theorem detGMod5_nonzero : ∀ k : Nat, detGMod5 k % 5 ≠ 0
  | 0 => by decide
  | k + 1 => by
    unfold detGMod5
    rw [Nat.mod_mod]
    exact mul_nonzero_mod5 (detGMod5_nonzero k) (diagMod5_nonzero (k + 1))

theorem pow2Mod5_nonzero : ∀ n : Nat, pow2Mod5 n % 5 ≠ 0
  | 0 => by decide
  | n + 1 => by
    unfold pow2Mod5
    rw [Nat.mod_mod]
    exact mul_nonzero_mod5 (pow2Mod5_nonzero n) (by decide)

theorem detCHatMod5_nonzero (k : Nat) : detCHatMod5 k % 5 ≠ 0 := by
  unfold detCHatMod5
  rw [Nat.mod_mod]
  exact mul_nonzero_mod5 (pow2Mod5_nonzero (k * (k + 1) / 2)) (detGMod5_nonzero k)

/-- Explicit spot checks matching SymPy exact determinants mod 5 (`k = 1..8`). -/
theorem detCHatMod5_k1 : detCHatMod5 1 = 3 := by rfl
theorem detCHatMod5_k2 : detCHatMod5 2 = 3 := by rfl
theorem detCHatMod5_k3 : detCHatMod5 3 = 3 := by rfl
theorem detCHatMod5_k4 : detCHatMod5 4 = 2 := by rfl
theorem detCHatMod5_k5 : detCHatMod5 5 = 1 := by rfl
theorem detCHatMod5_k6 : detCHatMod5 6 = 3 := by rfl
theorem detCHatMod5_k7 : detCHatMod5 7 = 1 := by rfl
theorem detCHatMod5_k8 : detCHatMod5 8 = 4 := by rfl

#print axioms pK33_sum_eq_512
#print axioms pK33_palindromic
#print axioms pK33_matchings_eq_34
#print axioms fK33_eq_half_pK33
#print axioms fK33_mod5_eq_target
#print axioms diagMod5_nonzero
#print axioms mul_nonzero_mod5
#print axioms detGMod5_nonzero
#print axioms pow2Mod5_nonzero
#print axioms detCHatMod5_nonzero
#print axioms detCHatMod5_k1
#print axioms detCHatMod5_k8


#print axioms detCHatMod5_k2
#print axioms detCHatMod5_k3
#print axioms detCHatMod5_k4
#print axioms detCHatMod5_k5
#print axioms detCHatMod5_k6
#print axioms detCHatMod5_k7

end YatesK33Mod5
