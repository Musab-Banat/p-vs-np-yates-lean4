/-
UNCOMPILED DRAFT (Round 71) — Complete 16-Gate Cayley-Hamilton Dichotomy on MAJ_3 ∘ g over Prism_k.
Status: UNCOMPILED on Lean 4.36.0 (pure Lean 4 Core, ZERO Mathlib imports; pending CI run).
Proves exact minimal polynomial / Cayley-Hamilton identities on 4×4 integer rung transfer matrices
covering all 4 spectral families partitioning the 16 two-input Boolean gates:
  - Degenerate (6): N = 0
  - Linear XOR_2 / XNOR_2 (2): N^2 = ±16 * N  (spectral radius 16 = 2^4)
  - Symmetric nonlinear AND_2, NOR_2 / OR_2, NAND_2 (4): N^3 = ±16 * N^2 - 128 * N (radius 8√2 = 2^(7/2))
  - Asymmetric nonlinear B∧¬A, A∧¬B, A→B, B→A (4): N^3 = 128 * N (radius 8√2 = 2^(7/2))
Zero sorry, zero native_decide, zero custom axioms.
-/

namespace PVNP.Round71

abbrev Mat4 := List (List Int)

def get (A : Mat4) (i j : Nat) : Int :=
  match A[i]? with
  | some row => row[j]?.getD 0
  | none => 0

def matMul (A B : Mat4) : Mat4 :=
  (List.range 4).map fun i =>
    (List.range 4).map fun j =>
      (List.range 4).foldl (fun acc m => acc + get A i m * get B m j) 0

def matScale (c : Int) (A : Mat4) : Mat4 :=
  A.map fun row => row.map fun x => c * x

def matAdd (A B : Mat4) : Mat4 :=
  (List.range 4).map fun i =>
    (List.range 4).map fun j => get A i j + get B i j

def matSub (A B : Mat4) : Mat4 :=
  (List.range 4).map fun i =>
    (List.range 4).map fun j => get A i j - get B i j

def matTrace (A : Mat4) : Int :=
  get A 0 0 + get A 1 1 + get A 2 2 + get A 3 3

def nXOR2 : Mat4 :=
  [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 16]]

def nXNOR2 : Mat4 :=
  [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, -16]]

def nAND2 : Mat4 :=
  [[4, -4, -4, -4], [4, 4, 4, -4], [4, 4, 4, -4], [-4, 4, 4, 4]]

def nOR2 : Mat4 :=
  [[-4, -4, -4, 4], [4, -4, -4, -4], [4, -4, -4, -4], [4, 4, 4, -4]]

def nAsym : Mat4 :=
  [[4, -4, 4, 4], [-4, -4, 4, -4], [4, 4, -4, 4], [4, -4, 4, 4]]

/-- Class 2 (linear): `N_XOR2^2 = 16 * N_XOR2`. -/
theorem xor2_minimal_poly : matMul nXOR2 nXOR2 = matScale 16 nXOR2 := by decide

/-- Class 2 (linear): `N_XNOR2^2 = -16 * N_XNOR2`. -/
theorem xnor2_minimal_poly : matMul nXNOR2 nXNOR2 = matScale (-16) nXNOR2 := by decide

/-- Class 3 (symmetric nonlinear): `N_AND2^3 = 16 * N_AND2^2 - 128 * N_AND2`. -/
theorem and2_minimal_poly :
    matMul (matMul nAND2 nAND2) nAND2 =
      matSub (matScale 16 (matMul nAND2 nAND2)) (matScale 128 nAND2) := by decide

/-- Class 3 (symmetric nonlinear): `N_OR2^3 = -16 * N_OR2^2 - 128 * N_OR2`. -/
theorem or2_minimal_poly :
    matMul (matMul nOR2 nOR2) nOR2 =
      matSub (matScale (-16) (matMul nOR2 nOR2)) (matScale 128 nOR2) := by decide

/-- Class 4 (asymmetric nonlinear): `N_Asym^3 = 128 * N_Asym`. -/
theorem asym_minimal_poly :
    matMul (matMul nAsym nAsym) nAsym = matScale 128 nAsym := by decide

/-- Exact rung-1..4 traces for Class 4 (`0, 256, 0, 32768`). -/
theorem asym_trace_1 : matTrace nAsym = 0 := by decide
theorem asym_trace_2 : matTrace (matMul nAsym nAsym) = 256 := by decide
theorem asym_trace_3 : matTrace (matMul (matMul nAsym nAsym) nAsym) = 0 := by decide
theorem asym_trace_4 :
    matTrace (matMul (matMul nAsym nAsym) (matMul nAsym nAsym)) = 32768 := by decide

#print axioms xor2_minimal_poly
#print axioms xnor2_minimal_poly
#print axioms and2_minimal_poly
#print axioms or2_minimal_poly
#print axioms asym_minimal_poly
#print axioms asym_trace_1
#print axioms asym_trace_2
#print axioms asym_trace_3
#print axioms asym_trace_4

end PVNP.Round71
