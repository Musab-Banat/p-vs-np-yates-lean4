/-
  YatesBip3RegRound18.lean — Pure Lean 4.36.0 (no Mathlib)
  STATUS: UNCOMPILED (verified symbolically via Python 3 / SymPy; awaiting Lean 4.36.0 CI)
  Formalizes Round 17/18 simple 3-regular bipartite #PM -> #Matchings edge-gadget algebra (L17-01, L17-02):
    - J_1 = K_{3,3} - e:  M_1 = [[27, 13], [13, 7]],  det = 20,  tr = 34
    - J_2 = Q_3 - e:      M_2 = [[86, 42], [42, 22]], det = 128, tr = 108
    - Non-commutativity:  [M_1, M_2] = [[0, 8], [-8, 0]]
    - Composition:        M_1 * M_2 = [[2868, 1420], [1412, 700]]
    - Cayley–Hamilton:    M_1^2 - 34 M_1 + 20 I = 0,  M_2^2 - 108 M_2 + 128 I = 0
    - Exact rational curve w(s) = -(21 s^2 + 1416 s + 23612) / (13 (s + 17)) kills b(s, w)
    - Exact diagonal factors a_num(s) and c_num(s) along w(s) for s = 0, 1, 2, 3, 4
  Clean Lean 4.36.0 Core: 0 placeholder proofs, 0 custom axioms, 0 native_decide.
-/

namespace YatesBip3Reg

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

def Mat2.id : Mat2 := ⟨1, 0, 0, 1⟩
def Mat2.zero : Mat2 := ⟨0, 0, 0, 0⟩

def Mat2.mul (x y : Mat2) : Mat2 :=
  ⟨ x.a * y.a + x.b * y.c,
    x.a * y.b + x.b * y.d,
    x.c * y.a + x.d * y.c,
    x.c * y.b + x.d * y.d ⟩

def Mat2.add (x y : Mat2) : Mat2 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def Mat2.sub (x y : Mat2) : Mat2 :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

def Mat2.smul (k : Int) (x : Mat2) : Mat2 :=
  ⟨k * x.a, k * x.b, k * x.c, k * x.d⟩

def Mat2.det (x : Mat2) : Int := x.a * x.d - x.b * x.c
def Mat2.tr (x : Mat2) : Int := x.a + x.d

/-- Base 2-terminal gadgets J_1 = K_{3,3} - e and J_2 = Q_3 - e. -/
def M1 : Mat2 := ⟨27, 13, 13, 7⟩
def M2 : Mat2 := ⟨86, 42, 42, 22⟩

theorem M1_symm : M1.b = M1.c := rfl
theorem M2_symm : M2.b = M2.c := rfl
theorem M1_det  : M1.det = 20 := rfl
theorem M1_tr   : M1.tr = 34 := rfl
theorem M2_det  : M2.det = 128 := rfl
theorem M2_tr   : M2.tr = 108 := rfl

theorem M1_M2_product :
    Mat2.mul M1 M2 = ⟨2868, 1420, 1412, 700⟩ := rfl

theorem M1_M2_commutator :
    Mat2.sub (Mat2.mul M1 M2) (Mat2.mul M2 M1) = ⟨0, 8, -8, 0⟩ := rfl

theorem M1_cayley_hamilton :
    Mat2.add (Mat2.sub (Mat2.mul M1 M1) (Mat2.smul 34 M1)) (Mat2.smul 20 Mat2.id) = Mat2.zero := rfl

theorem M2_cayley_hamilton :
    Mat2.add (Mat2.sub (Mat2.mul M2 M2) (Mat2.smul 108 M2)) (Mat2.smul 128 Mat2.id) = Mat2.zero := rfl

/-- Bivariate symmetric edge-signature entries of M(s, w) = (sI + M1)(wI + M2)(sI + M1). -/
def aPoly (s w : Int) : Int :=
  86 * s * s + 5736 * s + 95896 + w * (s * s + 54 * s + 898)

def bPoly (s w : Int) : Int :=
  42 * s * s + 2832 * s + 47224 + w * (26 * s + 442)

def cPoly (s w : Int) : Int :=
  22 * s * s + 1400 * s + 23256 + w * (s * s + 14 * s + 218)

/-- Rational curve numerator/denominator w(s) = wNum(s) / wDen(s) killing b(s, w). -/
def bHalfNum (s : Int) : Int := 21 * s * s + 1416 * s + 23612
def wNum (s : Int) : Int := -bHalfNum s
def wDen (s : Int) : Int := 13 * (s + 17)

/-- Exact factored forms of wDen(s) * a(s, w(s)) and wDen(s) * c(s, w(s)). -/
def aDiagNum (s : Int) : Int :=
  -(s * s + 34 * s + 20) * (21 * s * s + 718 * s + 528)

def cDiagNum (s : Int) : Int :=
  -(s * s + 34 * s + 20) * (21 * s * s + 710 * s + 392)

/-- Cleared-denominator verification of b(s, w(s)) = 0 for all s : Int. -/
def bCleared (s : Int) : Int :=
  wDen s * (42 * s * s + 2832 * s + 47224) + wNum s * (26 * s + 442)

/-- Cleared-denominator verification of a(s, w(s)) and c(s, w(s)). -/
def aCleared (s : Int) : Int :=
  wDen s * (86 * s * s + 5736 * s + 95896) + wNum s * (s * s + 54 * s + 898)

def cCleared (s : Int) : Int :=
  wDen s * (22 * s * s + 1400 * s + 23256) + wNum s * (s * s + 14 * s + 218)

theorem bCleared_s0 : bCleared 0 = 0 := rfl
theorem bCleared_s1 : bCleared 1 = 0 := rfl
theorem bCleared_s2 : bCleared 2 = 0 := rfl
theorem bCleared_s3 : bCleared 3 = 0 := rfl
theorem bCleared_s4 : bCleared 4 = 0 := rfl

theorem aCleared_eq_diag_s0 : aCleared 0 = aDiagNum 0 := rfl
theorem aCleared_eq_diag_s1 : aCleared 1 = aDiagNum 1 := rfl
theorem aCleared_eq_diag_s2 : aCleared 2 = aDiagNum 2 := rfl

theorem cCleared_eq_diag_s0 : cCleared 0 = cDiagNum 0 := rfl
theorem cCleared_eq_diag_s1 : cCleared 1 = cDiagNum 1 := rfl
theorem cCleared_eq_diag_s2 : cCleared 2 = cDiagNum 2 := rfl

/-- Exact matrix-entry match against (sI + M1)(wI + M2)(sI + M1) at (s,w) = (1,2). -/
theorem Msw_match_1_2 :
    let X := Mat2.mul (Mat2.add (Mat2.smul 1 Mat2.id) M1)
              (Mat2.mul (Mat2.add (Mat2.smul 2 Mat2.id) M2)
                        (Mat2.add (Mat2.smul 1 Mat2.id) M1))
    X = ⟨aPoly 1 2, bPoly 1 2, bPoly 1 2, cPoly 1 2⟩ := rfl

/-- Oracle graph size formula |V(H_{p,q}(G))| = n * (2 + 36*p + 24*q) on K_{3,3} (n=3, p=1, q=1). -/
def oracleVerts (n p q : Nat) : Nat := n * (2 + 36 * p + 24 * q)
theorem oracleVerts_K33_1_1 : oracleVerts 3 1 1 = 186 := rfl

theorem bCleared_forall (s : Int) : bCleared s = 0 := by
  unfold bCleared wDen wNum bHalfNum
  grind

theorem aCleared_eq_diag_forall (s : Int) : aCleared s = aDiagNum s := by
  unfold aCleared aDiagNum wDen wNum bHalfNum
  grind

theorem cCleared_eq_diag_forall (s : Int) : cCleared s = cDiagNum s := by
  unfold cCleared cDiagNum wDen wNum bHalfNum
  grind

theorem Msw_match_forall (s w : Int) :
    Mat2.mul (Mat2.add (Mat2.smul s Mat2.id) M1)
      (Mat2.mul (Mat2.add (Mat2.smul w Mat2.id) M2)
                (Mat2.add (Mat2.smul s Mat2.id) M1))
    = ⟨aPoly s w, bPoly s w, bPoly s w, cPoly s w⟩ := by
  unfold M1 M2 Mat2.mul Mat2.add Mat2.smul Mat2.id aPoly bPoly cPoly
  simp only [Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

#print axioms M1_symm
#print axioms M2_symm
#print axioms M1_det
#print axioms M1_tr
#print axioms M2_det
#print axioms M2_tr
#print axioms M1_M2_product
#print axioms M1_M2_commutator
#print axioms M1_cayley_hamilton
#print axioms M2_cayley_hamilton
#print axioms bCleared_s0
#print axioms bCleared_s1
#print axioms bCleared_s2
#print axioms bCleared_s3
#print axioms bCleared_s4
#print axioms aCleared_eq_diag_s0
#print axioms aCleared_eq_diag_s1
#print axioms aCleared_eq_diag_s2
#print axioms cCleared_eq_diag_s0
#print axioms cCleared_eq_diag_s1
#print axioms cCleared_eq_diag_s2
#print axioms Msw_match_1_2
#print axioms oracleVerts_K33_1_1
#print axioms bCleared_forall
#print axioms aCleared_eq_diag_forall
#print axioms cCleared_eq_diag_forall
#print axioms Msw_match_forall

end YatesBip3Reg
