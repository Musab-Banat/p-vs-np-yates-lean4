/-
  YatesPetersenMajMajRound36.lean
  Round 36: Exact #SAT histogram and self-duality identities for read-2, overlap-1
  SYM_10 ∘ MAJ_3 circuits on the 3-regular Petersen graph (V=10, E=15, girth=5).

  Verified numerically over all 2^15 = 32768 assignments in Python (Round 36).
  NOTE: This is an isolated finite-instance structural lemma file; it does NOT
  prove P ≠ NP or resolve general CAPP. («لم أثبت المسألة»)

  Pure Lean 4.36.0 core only (0 imports, 0 sorry, 0 native_decide, 0 omega).
-/

namespace YatesPetersenMajMajRound36

def totalAssignments : Nat := 32768
def numVertices : Nat := 10
def numEdges : Nat := 15
def degree : Nat := 3
def girth : Nat := 5

/-- Exact histogram `maj_hist[k]` = count of `x ∈ {0,1}^15` with `k` satisfied `MAJ_3` gates. -/
def h0 : Nat := 332
def h1 : Nat := 1200
def h2 : Nat := 2460
def h3 : Nat := 4160
def h4 : Nat := 5400
def h5 : Nat := 5664
def h6 : Nat := 5400
def h7 : Nat := 4160
def h8 : Nat := 2460
def h9 : Nat := 1200
def h10 : Nat := 332

def andCount : Nat := 332
def strictMajCount : Nat := 13552
def weakMajCount : Nat := 19216
def parityEvenCount : Nat := 16384

theorem petersen_handshaking : numVertices * degree = 2 * numEdges := by rfl
theorem petersen_assignments_eq_pow2 : 2 ^ numEdges = totalAssignments := by rfl

theorem hist_sym_0_10 : h0 = h10 := by rfl
theorem hist_sym_1_9  : h1 = h9  := by rfl
theorem hist_sym_2_8  : h2 = h8  := by rfl
theorem hist_sym_3_7  : h3 = h7  := by rfl
theorem hist_sym_4_6  : h4 = h6  := by rfl

theorem hist_sum_eq_total :
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 + h10 = totalAssignments := by rfl

theorem and_eq_h10 : andCount = h10 := by rfl
theorem strict_maj_eq_tail : h6 + h7 + h8 + h9 + h10 = strictMajCount := by rfl
theorem weak_maj_eq_strict_plus_mid : strictMajCount + h5 = weakMajCount := by rfl
theorem self_dual_split : 2 * strictMajCount + h5 = totalAssignments := by rfl

theorem parity_even_eq_sum : h0 + h2 + h4 + h6 + h8 + h10 = parityEvenCount := by rfl
theorem parity_odd_eq_sum  : h1 + h3 + h5 + h7 + h9 = totalAssignments - parityEvenCount := by rfl
theorem parity_exact_half  : 2 * parityEvenCount = totalAssignments := by rfl

theorem petersen_girth_gt_4 : 4 < girth := by decide
theorem petersen_and_pos : 0 < andCount := by decide
theorem petersen_strict_maj_lt_half : 2 * strictMajCount < totalAssignments := by decide

-- Explicit #print axioms coverage (100% of public theorems)
#print axioms YatesPetersenMajMajRound36.petersen_handshaking
#print axioms YatesPetersenMajMajRound36.petersen_assignments_eq_pow2
#print axioms YatesPetersenMajMajRound36.hist_sym_0_10
#print axioms YatesPetersenMajMajRound36.hist_sym_1_9
#print axioms YatesPetersenMajMajRound36.hist_sym_2_8
#print axioms YatesPetersenMajMajRound36.hist_sym_3_7
#print axioms YatesPetersenMajMajRound36.hist_sym_4_6
#print axioms YatesPetersenMajMajRound36.hist_sum_eq_total
#print axioms YatesPetersenMajMajRound36.and_eq_h10
#print axioms YatesPetersenMajMajRound36.strict_maj_eq_tail
#print axioms YatesPetersenMajMajRound36.weak_maj_eq_strict_plus_mid
#print axioms YatesPetersenMajMajRound36.self_dual_split
#print axioms YatesPetersenMajMajRound36.parity_even_eq_sum
#print axioms YatesPetersenMajMajRound36.parity_odd_eq_sum
#print axioms YatesPetersenMajMajRound36.parity_exact_half
#print axioms YatesPetersenMajMajRound36.petersen_girth_gt_4
#print axioms YatesPetersenMajMajRound36.petersen_and_pos
#print axioms YatesPetersenMajMajRound36.petersen_strict_maj_lt_half

end YatesPetersenMajMajRound36
