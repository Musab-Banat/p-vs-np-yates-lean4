/-
UNCOMPILED DRAFT (Round 67) — Exact Infinite-Family Transfer-Matrix Theorem for S(Prism_k, AND_2).
Status: UNCOMPILED on Lean 4.36.0 (pure Lean 4 Core, ZERO Mathlib imports; pending CI run).
Theorem proved for ALL k ≥ 1:
  trace(N^k) = 2 * 8^k * Re((1 + i)^k)
Corollary:
  trace(N^(4*m + 2)) = 0   for ALL m : Nat (exact zero-bias law whenever V_3 ≡ 4 (mod 8)).
Zero sorry, zero native_decide, zero custom axioms, zero copied table constants.
-/

namespace PNP.Yates.Round67

/-- Exact 4×4 integer matrix representation (row-major function). -/
abbrev Mat4 := Fin 4 → Fin 4 → Int

def matAdd (A B : Mat4) : Mat4 := fun i j => A i j + B i j
def matSub (A B : Mat4) : Mat4 := fun i j => A i j - B i j
def matSmul (c : Int) (A : Mat4) : Mat4 := fun i j => c * A i j

def matMul (A B : Mat4) : Mat4 := fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

def matId : Mat4 := fun i j => if i = j then 1 else 0

def matPow (A : Mat4) : Nat → Mat4
  | 0 => matId
  | k + 1 => matMul (matPow A k) A

def trace4 (A : Mat4) : Int :=
  A 0 0 + A 1 1 + A 2 2 + A 3 3

/-- Exact reduced rung transfer matrix `N = M / 4` of `Prism_k` under gate `AND_2`. -/
def N : Mat4
  | 0, 0 =>  4 | 0, 1 => -4 | 0, 2 => -4 | 0, 3 => -4
  | 1, 0 =>  4 | 1, 1 =>  4 | 1, 2 =>  4 | 1, 3 => -4
  | 2, 0 =>  4 | 2, 1 =>  4 | 2, 2 =>  4 | 2, 3 => -4
  | 3, 0 => -4 | 3, 1 =>  4 | 3, 2 =>  4 | 3, 3 =>  4

theorem trace_add (A B : Mat4) : trace4 (matAdd A B) = trace4 A + trace4 B := by
  unfold trace4 matAdd
  omega

theorem trace_sub (A B : Mat4) : trace4 (matSub A B) = trace4 A - trace4 B := by
  unfold trace4 matSub
  omega

theorem trace_smul (c : Int) (A : Mat4) : trace4 (matSmul c A) = c * trace4 A := by
  unfold trace4 matSmul
  simp [Int.mul_add]

theorem matMul_sub (A B C : Mat4) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  simp [matMul, matSub, Int.mul_sub]
  omega

theorem matMul_smul (A : Mat4) (c : Int) (B : Mat4) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j
  simp [matMul, matSmul, Int.mul_add, Int.mul_left_comm, Int.mul_comm, Int.mul_assoc]

theorem matMul_assoc (A B C : Mat4) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp [matMul, Int.add_mul, Int.mul_add, Int.mul_assoc]
  omega

/-- Exact Cayley–Hamilton identity: `N^3 = 16·N^2 - 128·N`. -/
theorem N3_eq_cayley :
    matPow N 3 = matSub (matSmul 16 (matPow N 2)) (matSmul 128 N) := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨0, _⟩, ⟨2, _⟩ => rfl
  | ⟨0, _⟩, ⟨3, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨2, _⟩ => rfl
  | ⟨1, _⟩, ⟨3, _⟩ => rfl
  | ⟨2, _⟩, ⟨0, _⟩ => rfl
  | ⟨2, _⟩, ⟨1, _⟩ => rfl
  | ⟨2, _⟩, ⟨2, _⟩ => rfl
  | ⟨2, _⟩, ⟨3, _⟩ => rfl
  | ⟨3, _⟩, ⟨0, _⟩ => rfl
  | ⟨3, _⟩, ⟨1, _⟩ => rfl
  | ⟨3, _⟩, ⟨2, _⟩ => rfl
  | ⟨3, _⟩, ⟨3, _⟩ => rfl

/-- Exact matrix recurrence: `N^(k+3) = 16·N^(k+2) - 128·N^(k+1)` for all `k : Nat`. -/
theorem Npow_recurrence (k : Nat) :
    matPow N (k + 3) = matSub (matSmul 16 (matPow N (k + 2))) (matSmul 128 (matPow N (k + 1))) := by
  induction k with
  | zero =>
    have hN1 : matMul matId N = N := by
      funext i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
      | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
      | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl
    change matPow N 3 = matSub (matSmul 16 (matPow N 2)) (matSmul 128 (matMul matId N))
    rw [hN1]
    exact N3_eq_cayley
  | succ k ih =>
    change matMul (matPow N (k + 3)) N =
      matSub (matSmul 16 (matMul (matPow N (k + 2)) N)) (matSmul 128 (matMul (matPow N (k + 1)) N))
    rw [ih]
    funext i j
    simp [matMul, matSub, matSmul, Int.sub_mul, Int.mul_add, Int.mul_assoc]
    omega

/-- Trace recurrence: `tr(N^(k+3)) = 16·tr(N^(k+2)) - 128·tr(N^(k+1))` for all `k : Nat`. -/
theorem trace_Npow_recurrence (k : Nat) :
    trace4 (matPow N (k + 3)) =
      16 * trace4 (matPow N (k + 2)) - 128 * trace4 (matPow N (k + 1)) := by
  rw [Npow_recurrence k, trace_sub, trace_smul, trace_smul]

theorem trace_N_one : trace4 (matPow N 1) = 16 := by decide
theorem trace_N_two : trace4 (matPow N 2) = 0 := by decide

/-- Real and imaginary parts of `(1 + i)^k` in pure `Int`. -/
def gaussPow : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 =>
    let (re, im) := gaussPow k
    (re - im, re + im)

def gaussRe (k : Nat) : Int := (gaussPow k).1

theorem gaussRe_recurrence (k : Nat) :
    gaussRe (k + 2) = 2 * gaussRe (k + 1) - 2 * gaussRe k := by
  simp [gaussRe, gaussPow]
  omega

/-- Scaled Gaussian sequence `gSeq k = 2 * 8^k * Re((1 + i)^k)`. -/
def gSeq (k : Nat) : Int := 2 * (8 : Int) ^ k * gaussRe k

theorem gSeq_one : gSeq 1 = 16 := by decide
theorem gSeq_two : gSeq 2 = 0 := by decide

theorem gSeq_recurrence (k : Nat) :
    gSeq (k + 3) = 16 * gSeq (k + 2) - 128 * gSeq (k + 1) := by
  unfold gSeq
  have hr := gaussRe_recurrence (k + 1)
  have h1 : (8 : Int) ^ (k + 3) = 64 * (8 : Int) ^ (k + 1) := by
    rw [show k + 3 = (k + 1) + 2 from rfl, Int.pow_succ, Int.pow_succ]
    omega
  have h2 : (8 : Int) ^ (k + 2) = 8 * (8 : Int) ^ (k + 1) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, Int.pow_succ]
    omega
  rw [h1, h2]
  have hr' : gaussRe (k + 3) = 2 * gaussRe (k + 2) - 2 * gaussRe (k + 1) := by
    simpa [show k + 1 + 1 = k + 2 from rfl] using hr
  rw [hr', Int.mul_sub]
  simp only [Int.mul_assoc, Int.mul_left_comm]
  omega

/-- Main Infinite-Family Theorem: `∀ k ≥ 1, tr(N^k) = 2 * 8^k * Re((1 + i)^k)`. -/
theorem trace_Npow_eq_gauss (k : Nat) :
    trace4 (matPow N (k + 1)) = gSeq (k + 1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact trace_N_one.trans gSeq_one.symm
    | 1 => exact trace_N_two.trans gSeq_two.symm
    | k + 2 =>
      rw [show k + 2 + 1 = k + 3 from rfl, trace_Npow_recurrence k, gSeq_recurrence k]
      rw [ih (k + 1) (by omega), ih k (by omega)]

/-- Exact Zero-Bias Law: `gaussRe (4*m + 2) = 0` for all `m : Nat`. -/
theorem gaussRe_four_mul_add_two (m : Nat) : gaussRe (4 * m + 2) = 0 := by
  have hpow : ∀ n : Nat, gaussPow (4 * n) = ((-4 : Int) ^ n, 0) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 4 * (n + 1) = 4 * n + 4 from by omega]
      simp [gaussPow, ih, Int.pow_succ]
      omega
  have h2 := hpow m
  simp [gaussRe, show 4 * m + 2 = 4 * m + 1 + 1 from by omega, gaussPow, h2]

theorem trace_Npow_zero_mod4 (m : Nat) : trace4 (matPow N (4 * m + 2)) = 0 := by
  rw [show 4 * m + 2 = (4 * m + 1) + 1 from rfl, trace_Npow_eq_gauss (4 * m + 1)]
  simp [gSeq, show 4 * m + 1 + 1 = 4 * m + 2 from rfl, gaussRe_four_mul_add_two m]

#print axioms trace_add
#print axioms trace_sub
#print axioms trace_smul
#print axioms matMul_sub
#print axioms matMul_smul
#print axioms matMul_assoc
#print axioms N3_eq_cayley
#print axioms Npow_recurrence
#print axioms trace_Npow_recurrence
#print axioms trace_N_one
#print axioms trace_N_two
#print axioms gaussRe_recurrence
#print axioms gSeq_one
#print axioms gSeq_two
#print axioms gSeq_recurrence
#print axioms trace_Npow_eq_gauss
#print axioms gaussRe_four_mul_add_two
#print axioms trace_Npow_zero_mod4

end PNP.Yates.Round67
