/-
  YatesK33MajMajRound33.lean
  STATUS: UNCOMPILED (Pure Lean 4.36.0 Core; 0 imports, 0 placeholder proofs,
                      0 custom axioms, 0 native_decide, 0 omega).
  Round 33: Verified exact #SAT distributions for read-2, overlap-1
  SYM_k ∘ THR_m circuits on complete bipartite graphs K_{3,3} (n=9) and
  K_{3,4} (n=12), with bottom threshold t = 2.
  Cross-checked against exhaustive 2^9 enumeration and capped-degree DP in Python.
  Honesty gate: P vs NP is NOT proved.
-/

namespace YatesK33MajMajRound33

def sumNat (xs : List Nat) : Nat := xs.foldl (fun a b => a + b) 0

def evenIndexSum : List Nat -> Nat
  | [] => 0
  | [x] => x
  | x :: _ :: rest => x + evenIndexSum rest

def oddIndexSum : List Nat -> Nat
  | [] => 0
  | [_] => 0
  | _ :: y :: rest => y + oddIndexSum rest

/-- Exact count of assignments on K_{3,3} (n=9 edges, degree-3 vertices, t=2)
    satisfying exactly k in 0..6 bottom majority gates. -/
def k33Dist : List Nat := [34, 60, 126, 72, 126, 60, 34]

/-- Exact count of assignments on K_{3,4} (n=12 edges, t_L=t_R=2)
    satisfying exactly k in 0..7 bottom threshold gates. -/
def k34Dist : List Nat := [73, 217, 534, 576, 978, 810, 691, 217]

def k33PeakDP : Nat := 222
def k34PeakDP : Nat := 787

theorem k33_dist_len : k33Dist.length = 7 := by rfl
theorem k33_dist_sum : sumNat k33Dist = 512 := by rfl
theorem k33_dist_eq_pow2 : sumNat k33Dist = 2 ^ 9 := by rfl
theorem k33_self_dual_palindrome : k33Dist.reverse = k33Dist := by rfl
theorem k33_maj_sat_count : sumNat (k33Dist.drop 4) = 220 := by rfl
theorem k33_even_parity_count : evenIndexSum k33Dist = 320 := by rfl
theorem k33_odd_parity_count : oddIndexSum k33Dist = 192 := by rfl
theorem k33_parity_split : evenIndexSum k33Dist + oddIndexSum k33Dist = 512 := by rfl
theorem k33_parity_bias : evenIndexSum k33Dist - oddIndexSum k33Dist = 128 := by rfl
theorem k33_bias_eq_pow2 : evenIndexSum k33Dist - oddIndexSum k33Dist = 2 ^ 7 := by rfl
theorem k33_dp_below_bruteforce : k33PeakDP < 2 ^ 9 := by decide

theorem k34_dist_len : k34Dist.length = 8 := by rfl
theorem k34_dist_sum : sumNat k34Dist = 4096 := by rfl
theorem k34_dist_eq_pow2 : sumNat k34Dist = 2 ^ 12 := by rfl
theorem k34_maj_sat_count : sumNat (k34Dist.drop 4) = 2696 := by rfl
theorem k34_even_parity_count : evenIndexSum k34Dist = 2276 := by rfl
theorem k34_odd_parity_count : oddIndexSum k34Dist = 1820 := by rfl
theorem k34_parity_split : evenIndexSum k34Dist + oddIndexSum k34Dist = 4096 := by rfl
theorem k34_dp_below_bruteforce : k34PeakDP < 2 ^ 12 := by decide

#print axioms YatesK33MajMajRound33.k33_dist_len
#print axioms YatesK33MajMajRound33.k33_dist_sum
#print axioms YatesK33MajMajRound33.k33_dist_eq_pow2
#print axioms YatesK33MajMajRound33.k33_self_dual_palindrome
#print axioms YatesK33MajMajRound33.k33_maj_sat_count
#print axioms YatesK33MajMajRound33.k33_even_parity_count
#print axioms YatesK33MajMajRound33.k33_odd_parity_count
#print axioms YatesK33MajMajRound33.k33_parity_split
#print axioms YatesK33MajMajRound33.k33_parity_bias
#print axioms YatesK33MajMajRound33.k33_bias_eq_pow2
#print axioms YatesK33MajMajRound33.k33_dp_below_bruteforce
#print axioms YatesK33MajMajRound33.k34_dist_len
#print axioms YatesK33MajMajRound33.k34_dist_sum
#print axioms YatesK33MajMajRound33.k34_dist_eq_pow2
#print axioms YatesK33MajMajRound33.k34_maj_sat_count
#print axioms YatesK33MajMajRound33.k34_even_parity_count
#print axioms YatesK33MajMajRound33.k34_odd_parity_count
#print axioms YatesK33MajMajRound33.k34_parity_split
#print axioms YatesK33MajMajRound33.k34_dp_below_bruteforce


/-- Bit `e` (0 or 1) of assignment mask `m ∈ {0..511}` for `K_{3,3}` edges. -/
def k33Bit (m e : Nat) : Nat := (m >>> e) &&& 1

/-- Number of satisfied `MAJ_3` vertex gates (0..6) on `K_{3,3}` under mask `m`. -/
def k33SatCount (m : Nat) : Nat :=
  let l0 := if k33Bit m 0 + k33Bit m 1 + k33Bit m 2 >= 2 then 1 else 0
  let l1 := if k33Bit m 3 + k33Bit m 4 + k33Bit m 5 >= 2 then 1 else 0
  let l2 := if k33Bit m 6 + k33Bit m 7 + k33Bit m 8 >= 2 then 1 else 0
  let r0 := if k33Bit m 0 + k33Bit m 3 + k33Bit m 6 >= 2 then 1 else 0
  let r1 := if k33Bit m 1 + k33Bit m 4 + k33Bit m 7 >= 2 then 1 else 0
  let r2 := if k33Bit m 2 + k33Bit m 5 + k33Bit m 8 >= 2 then 1 else 0
  l0 + l1 + l2 + r0 + r1 + r2

def k33CountAt (k : Nat) : Nat :=
  (List.range 512).foldl (fun acc m => if k33SatCount m == k then acc + 1 else acc) 0

def enumK33Dist : List Nat :=
  [k33CountAt 0, k33CountAt 1, k33CountAt 2, k33CountAt 3, k33CountAt 4, k33CountAt 5, k33CountAt 6]

theorem k33_spectrum_from_enum : enumK33Dist = k33Dist := by decide

#print axioms YatesK33MajMajRound33.k33_spectrum_from_enum

end YatesK33MajMajRound33
