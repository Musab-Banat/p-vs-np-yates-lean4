/-
UNCOMPILED DRAFT (Round 73) — Topological Parity Flip Between Prism_k and Möbius_k.
Status: UNCOMPILED on Lean 4.36.0 (pure Lean 4 Core, ZERO Mathlib imports; pending CI run).
Proves on exact 4×4 integer rung transfer matrices that twisting the closing seam by `P_swap`:
  - Leaves symmetric gates (AND_2) invariant for k = 1..4
  - Completely flips parity of asymmetric gates (B∧¬A, A→B):
      Prism_k(B∧¬A)  = [0, 256, 0, 32768]
      Möbius_k(B∧¬A) = [16, 0, 2048, 0]
      Möbius_k(A→B)  = [-16, 0, -2048, 0]
Zero sorry, zero native_decide, zero custom axioms.
-/

namespace PVNP.Round73

abbrev Mat4 := List (List Int)

def get (A : Mat4) (i j : Nat) : Int :=
  match A[i]? with
  | some row => row[j]?.getD 0
  | none => 0

def matMul (A B : Mat4) : Mat4 :=
  (List.range 4).map fun i =>
    (List.range 4).map fun j =>
      (List.range 4).foldl (fun acc m => acc + get A i m * get B m j) 0

def matPow : Mat4 → Nat → Mat4
  | _, 0 => [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
  | A, k + 1 => matMul (matPow A k) A

def matTrace (A : Mat4) : Int :=
  get A 0 0 + get A 1 1 + get A 2 2 + get A 3 3

def pSwap : Mat4 :=
  [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]]

def prismTr (N : Mat4) (k : Nat) : Int := matTrace (matPow N k)
def mobiusTr (N : Mat4) (k : Nat) : Int := matTrace (matMul pSwap (matPow N k))

def nAND2 : Mat4 :=
  [[4, -4, -4, -4], [4, 4, 4, -4], [4, 4, 4, -4], [-4, 4, 4, 4]]

def nBnotA : Mat4 :=
  [[4, -4, 4, 4], [-4, -4, 4, -4], [4, 4, -4, 4], [4, -4, 4, 4]]

def nAimpB : Mat4 :=
  [[-4, -4, 4, -4], [-4, 4, -4, -4], [4, -4, 4, 4], [-4, -4, 4, -4]]

/-- Symmetric gate `AND_2` is invariant under the Möbius twist for `k = 1..4`. -/
theorem and2_mobius_invariant :
    [1, 2, 3, 4].map (mobiusTr nAND2) = [1, 2, 3, 4].map (prismTr nAND2) := by decide

/-- Asymmetric gate `B∧¬A`: `Prism_k` vanishes on odd `k` (`[0, 256, 0, 32768]`). -/
theorem bnota_prism_traces :
    [1, 2, 3, 4].map (prismTr nBnotA) = [0, 256, 0, 32768] := by decide

/-- Asymmetric gate `B∧¬A`: `Möbius_k` vanishes on even `k` (`[16, 0, 2048, 0]`). -/
theorem bnota_mobius_traces :
    [1, 2, 3, 4].map (mobiusTr nBnotA) = [16, 0, 2048, 0] := by decide

/-- Asymmetric gate `A→B`: `Möbius_k` flips sign relative to `B∧¬A` (`[-16, 0, -2048, 0]`). -/
theorem aimpb_mobius_traces :
    [1, 2, 3, 4].map (mobiusTr nAimpB) = [-16, 0, -2048, 0] := by decide

#print axioms and2_mobius_invariant
#print axioms bnota_prism_traces
#print axioms bnota_mobius_traces
#print axioms aimpb_mobius_traces

end PVNP.Round73
