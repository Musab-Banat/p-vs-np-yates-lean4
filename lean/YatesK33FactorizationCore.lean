/-!
# YatesK33FactorizationCore

Status: UNCOMPILED (Layer-1 audited)
Date: 2026-12-25
Target: Pure-Core Lean 4.36.0 (0 imports, 0 sorry, 0 admit, 0 native_decide,
        0 bv_decide, 0 custom axioms, 100% `#print axioms` coverage).

Formalizes the exact integer algebraic factorization identity for K_{3,3} mod 5:
1. Laurent polynomial lift `g(z) = z^3 - z - z^{-1} + z^{-3}` and factor
   `A(t, z) = 1 + z t + z^2 t^2 - z^3 t` encoded symbolically via integer
   coefficient tuples `(t_deg, z_deg, coeff)`.
2. Exact identity over `Int` (hence also mod 5):
   `A(t, z) * A(t, z^{-1}) = (1 + t^2)^2 - g(z) * t`
   verified for all `(t^a, z^b)` in the finite support box `0 ≤ a ≤ 4`, `-3 ≤ b ≤ 3`.
3. Exact integer unit-lower-triangular `L_6` and upper-triangular `U_6`
   factorization `L_6 * U_6 = G_6`, where `(G_6)_{i,j} = [z^j] g(z)^i` for
   `1 ≤ i, j ≤ 6`, with diagonal `U_6` entries `[-1, -1, 2, -1, -1, 2]`,
   exact prefix products `∏_{r=1}^k d_r = (-1)^k (-2)^{k/3}` for `k = 1..6`,
   and the general parametric theorem for all `k : Nat` on the recurrence
   `d(r) = if r % 3 = 0 then 2 else -1`.
-/

namespace YatesK33FactorizationCore

/-! ## Section 1: Symbolic Laurent polynomial representations -/

/-- A term `coeff * t^tDeg * z^zDeg` in `ℤ[t, z, z⁻¹]`. -/
abbrev BiTerm := Nat × Int × Int

/-- A term `coeff * z^zDeg` in `ℤ[z, z⁻¹]`. -/
abbrev LTerm := Int × Int

/-- Lift `g(z) = z^3 - z - z^{-1} + z^{-3}`. -/
def gPoly : List LTerm :=
  [(3, 1), (1, -1), (-1, -1), (-3, 1)]

/-- Factor `A(t, z) = 1 + z t + z^2 t^2 - z^3 t`. -/
def aPoly : List BiTerm :=
  [(0, 0, 1), (1, 1, 1), (2, 2, 1), (1, 3, -1)]

/-- Conjugate factor `A(t, z^{-1}) = 1 + z^{-1} t + z^{-2} t^2 - z^{-3} t`. -/
def aInvPoly : List BiTerm :=
  aPoly.map fun (a, b, c) => (a, -b, c)

/-- Extract coefficient `[t^a z^b]` from a list of `BiTerm`s. -/
def biCoeff : List BiTerm → Nat → Int → Int
  | [], _, _ => 0
  | (ta, tb, tc) :: rest, a, b =>
    (if ta == a && tb == b then tc else 0) + biCoeff rest a b

/-- Extract coefficient `[z^b]` from a list of `LTerm`s. -/
def lCoeff : List LTerm → Int → Int
  | [], _ => 0
  | (zb, zc) :: rest, b =>
    (if zb == b then zc else 0) + lCoeff rest b

/-- Multiply two bivariate Laurent polynomials represented as `BiTerm` lists. -/
def biMul (p q : List BiTerm) : List BiTerm :=
  p.foldr (fun (a1, b1, c1) acc =>
    (q.map fun (a2, b2, c2) => (a1 + a2, b1 + b2, c1 * c2)) ++ acc) []

/-- Insert a term into a Laurent polynomial list, merging like exponents. -/
def lInsert (b c : Int) : List LTerm → List LTerm
  | [] => [(b, c)]
  | (b', c') :: rest =>
    if b == b' then (b', c' + c) :: rest
    else (b', c') :: lInsert b c rest

/-- Multiply two univariate Laurent polynomials represented as `LTerm` lists (collecting like terms). -/
def lMul (p q : List LTerm) : List LTerm :=
  p.foldl (fun acc (b1, c1) =>
    q.foldl (fun acc2 (b2, c2) => lInsert (b1 + b2) (c1 * c2) acc2) acc) []

/-- Compute `p^n` for a univariate Laurent polynomial. -/
def lPow (p : List LTerm) : Nat → List LTerm
  | 0 => [(0, 1)]
  | n + 1 => lMul (lPow p n) p

/-- LHS: `A(t, z) * A(t, z^{-1})`. -/
def lhsPoly : List BiTerm :=
  biMul aPoly aInvPoly

/-- RHS: `(1 + t^2)^2 - g(z) * t = 1 + 2 t^2 + t^4 - g(z) * t`. -/
def rhsPoly : List BiTerm :=
  [(0, 0, 1), (2, 0, 2), (4, 0, 1)] ++
    (gPoly.map fun (b, c) => (1, b, -c))

/-! ## Section 2: Exact Laurent factorization identity -/

/-- Exact coefficient equality across the entire support box `0 ≤ a ≤ 4`, `-3 ≤ b ≤ 3`. -/
theorem laurent_identity_box :
    ∀ (a : Fin 5) (b : Fin 7),
      biCoeff lhsPoly a.val ((b.val : Int) - 3) =
      biCoeff rhsPoly a.val ((b.val : Int) - 3) := by
  decide

/-- Explicit non-zero coefficient checks on the full support of `lhsPoly` and `rhsPoly`. -/
theorem lhs_coeff_0_0 : biCoeff lhsPoly 0 0 = 1 := by decide
theorem lhs_coeff_1_m3 : biCoeff lhsPoly 1 (-3) = -1 := by decide
theorem lhs_coeff_1_m1 : biCoeff lhsPoly 1 (-1) = 1 := by decide
theorem lhs_coeff_1_1 : biCoeff lhsPoly 1 1 = 1 := by decide
theorem lhs_coeff_1_3 : biCoeff lhsPoly 1 3 = -1 := by decide
theorem lhs_coeff_2_0 : biCoeff lhsPoly 2 0 = 2 := by decide
theorem lhs_coeff_4_0 : biCoeff lhsPoly 4 0 = 1 := by decide

theorem rhs_coeff_0_0 : biCoeff rhsPoly 0 0 = 1 := by decide
theorem rhs_coeff_1_m3 : biCoeff rhsPoly 1 (-3) = -1 := by decide
theorem rhs_coeff_1_m1 : biCoeff rhsPoly 1 (-1) = 1 := by decide
theorem rhs_coeff_1_1 : biCoeff rhsPoly 1 1 = 1 := by decide
theorem rhs_coeff_1_3 : biCoeff rhsPoly 1 3 = -1 := by decide
theorem rhs_coeff_2_0 : biCoeff rhsPoly 2 0 = 2 := by decide
theorem rhs_coeff_4_0 : biCoeff rhsPoly 4 0 = 1 := by decide

/-- Equivalence of `rhsPoly` with the expanded `(1 + t^2)^2 - g(z)*t` modulo 5. -/
theorem laurent_identity_mod5_box :
    ∀ (a : Fin 5) (b : Fin 7),
      biCoeff lhsPoly a.val ((b.val : Int) - 3) % 5 =
      biCoeff rhsPoly a.val ((b.val : Int) - 3) % 5 := by
  decide

/-! ## Section 3: Exact integer LU factorization `L_6 * U_6 = G_6` -/

/-- A `6 × 6` integer matrix represented by row/column indices in `Fin 6`. -/
abbrev Mat6 := Fin 6 → Fin 6 → Int

/-- Matrix multiplication for `6 × 6` integer matrices. -/
def mat6Mul (M N : Mat6) (i j : Fin 6) : Int :=
  M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j +
  M i 3 * N 3 j + M i 4 * N 4 j + M i 5 * N 5 j

/-- Entry `(G_6)_{i,j} = [z^{j+1}] g(z)^{i+1}` (1-indexed: `1 ≤ i, j ≤ 6`). -/
def G6_from_g (i j : Fin 6) : Int :=
  lCoeff (lPow gPoly (i.val + 1)) ((j.val : Int) + 1)

/-- Explicit matrix `G_6`. -/
def G6 : Mat6
  | 0, 0 => -1  | 0, 1 => 0    | 0, 2 => 1   | 0, 3 => 0    | 0, 4 => 0  | 0, 5 => 0
  | 1, 0 => 0   | 1, 1 => -1   | 1, 2 => 0   | 1, 3 => -2   | 1, 4 => 0  | 1, 5 => 1
  | 2, 0 => -6  | 2, 1 => 0    | 2, 2 => 8   | 2, 3 => 0    | 2, 4 => 0  | 2, 5 => 0
  | 3, 0 => 0   | 3, 1 => -8   | 3, 2 => 0   | 3, 3 => -17  | 3, 4 => 0  | 3, 5 => 12
  | 4, 0 => -45 | 4, 1 => 0    | 4, 2 => 65  | 4, 3 => 0    | 4, 4 => -1 | 4, 5 => 0
  | 5, 0 => 0   | 5, 1 => -66  | 5, 2 => 0   | 5, 3 => -144 | 5, 4 => 0  | 5, 5 => 116

/-- Exact integer unit-lower-triangular matrix `L_6`. -/
def L6 : Mat6
  | 0, 0 => 1  | 0, 1 => 0  | 0, 2 => 0  | 0, 3 => 0  | 0, 4 => 0 | 0, 5 => 0
  | 1, 0 => 0  | 1, 1 => 1  | 1, 2 => 0  | 1, 3 => 0  | 1, 4 => 0 | 1, 5 => 0
  | 2, 0 => 6  | 2, 1 => 0  | 2, 2 => 1  | 2, 3 => 0  | 2, 4 => 0 | 2, 5 => 0
  | 3, 0 => 0  | 3, 1 => 8  | 3, 2 => 0  | 3, 3 => 1  | 3, 4 => 0 | 3, 5 => 0
  | 4, 0 => 45 | 4, 1 => 0  | 4, 2 => 10 | 4, 3 => 0  | 4, 4 => 1 | 4, 5 => 0
  | 5, 0 => 0  | 5, 1 => 66 | 5, 2 => 0  | 5, 3 => 12 | 5, 4 => 0 | 5, 5 => 1

/-- Exact integer upper-triangular matrix `U_6` with diagonal `[-1, -1, 2, -1, -1, 2]`. -/
def U6 : Mat6
  | 0, 0 => -1 | 0, 1 => 0  | 0, 2 => 1 | 0, 3 => 0  | 0, 4 => 0  | 0, 5 => 0
  | 1, 0 => 0  | 1, 1 => -1 | 1, 2 => 0 | 1, 3 => -2 | 1, 4 => 0  | 1, 5 => 1
  | 2, 0 => 0  | 2, 1 => 0  | 2, 2 => 2 | 2, 3 => 0  | 2, 4 => 0  | 2, 5 => 0
  | 3, 0 => 0  | 3, 1 => 0  | 3, 2 => 0 | 3, 3 => -1 | 3, 4 => 0  | 3, 5 => 4
  | 4, 0 => 0  | 4, 1 => 0  | 4, 2 => 0 | 4, 3 => 0  | 4, 4 => -1 | 4, 5 => 0
  | 5, 0 => 0  | 5, 1 => 0  | 5, 2 => 0 | 5, 3 => 0  | 5, 4 => 0  | 5, 5 => 2

/-- Verify the explicit `G6` matches `[z^j] g(z)^i` for all `1 ≤ i, j ≤ 6`. -/
theorem G6_eq_G6_from_g :
    ∀ (i j : Fin 6), G6 i j = G6_from_g i j := by
  decide

/-- Verify `L_6` is unit lower-triangular: diagonal entries are `1`. -/
theorem L6_unit_diag :
    ∀ (i : Fin 6), L6 i i = 1 := by
  decide

/-- Verify `L_6` is unit lower-triangular: strictly upper entries are `0`. -/
theorem L6_strict_upper_zero :
    ∀ (i j : Fin 6), i.val < j.val → L6 i j = 0 := by
  decide

/-- Verify `U_6` is upper-triangular: strictly lower entries are `0`. -/
theorem U6_strict_lower_zero :
    ∀ (i j : Fin 6), j.val < i.val → U6 i j = 0 := by
  decide

/-- Diagonal recurrence `d(r) = if r % 3 = 0 then 2 else -1`. -/
def diagRec (r : Nat) : Int :=
  if r % 3 == 0 then 2 else -1

/-- Verify the diagonal of `U_6` is `[-1, -1, 2, -1, -1, 2]`. -/
theorem U6_diag_values :
    [U6 0 0, U6 1 1, U6 2 2, U6 3 3, U6 4 4, U6 5 5] = [-1, -1, 2, -1, -1, 2] := by
  rfl

/-- Verify the diagonal of `U_6` matches `diagRec (i + 1)`. -/
theorem U6_diag_eq_diagRec :
    ∀ (i : Fin 6), U6 i i = diagRec (i.val + 1) := by
  decide

/-- Exact integer LU factorization `L_6 * U_6 = G_6` for all `36` entries. -/
theorem L6_mul_U6_eq_G6 :
    ∀ (i j : Fin 6), mat6Mul L6 U6 i j = G6 i j := by
  decide

/-- Exact integer LU factorization directly against `[z^j] g(z)^i`. -/
theorem L6_mul_U6_eq_G6_from_g :
    ∀ (i j : Fin 6), mat6Mul L6 U6 i j = G6_from_g i j := by
  intro i j
  rw [L6_mul_U6_eq_G6 i j, G6_eq_G6_from_g i j]

/-! ## Section 4: Diagonal product recurrence and general parametric theorem -/

/-- Integer exponentiation helper with transparent definitional recursion. -/
def intPow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => intPow x n * x

/-- Prefix product `∏_{r=1}^k d(r)`. -/
def diagProd : Nat → Int
  | 0 => 1
  | k + 1 => diagProd k * diagRec (k + 1)

/-- Closed form `(-1)^k * (-2)^{⌊k/3⌋}`. -/
def diagProdClosed (k : Nat) : Int :=
  intPow (-1) k * intPow (-2) (k / 3)

/-- Exact prefix products for `k = 1..6`. -/
theorem diagProd_1 : diagProd 1 = -1 := rfl
theorem diagProd_2 : diagProd 2 = 1 := rfl
theorem diagProd_3 : diagProd 3 = 2 := rfl
theorem diagProd_4 : diagProd 4 = -2 := rfl
theorem diagProd_5 : diagProd 5 = 2 := rfl
theorem diagProd_6 : diagProd 6 = 4 := rfl

theorem diagProd_eq_closed_1_to_6 :
    ∀ (k : Fin 6), diagProd (k.val + 1) = diagProdClosed (k.val + 1) := by
  decide

/-- Helper: `(3 * m + r) % 3 = r` for `r < 3` and `(3 * m + r) / 3 = m`. -/
private theorem three_mul_add_div (m r : Nat) (hr : r < 3) :
    (3 * m + r) / 3 = m := by
  have h1 : (3 * m + r) / 3 = m + r / 3 := by
    simpa [Nat.mul_comm] using Nat.mul_add_div (by decide : 0 < 3) m r
  have h2 : r / 3 = 0 := Nat.div_eq_of_lt hr
  rw [h1, h2, Nat.add_zero]

private theorem three_mul_add_mod (m r : Nat) (hr : r < 3) :
    (3 * m + r) % 3 = r := by
  have h1 : (3 * m + r) % 3 = r % 3 := by
    simpa [Nat.mul_comm] using Nat.mul_add_mod 3 m r
  have h2 : r % 3 = r := Nat.mod_eq_of_lt hr
  rw [h1, h2]

/-- Three-step inductive invariant for `diagProd (3*m + r) = diagProdClosed (3*m + r)`. -/
private theorem diagProd_eq_closed_triple (m : Nat) :
    diagProd (3 * m) = diagProdClosed (3 * m) ∧
    diagProd (3 * m + 1) = diagProdClosed (3 * m + 1) ∧
    diagProd (3 * m + 2) = diagProdClosed (3 * m + 2) := by
  induction m with
  | zero =>
    refine ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    have h0_eq : 3 * (m + 1) = 3 * m + 3 := rfl
    have hdiv0 : (3 * m + 3) / 3 = m + 1 := by
      have := three_mul_add_div (m + 1) 0 (by decide : 0 < 3)
      simpa using this
    have hdiv1 : (3 * m + 4) / 3 = m + 1 := by
      have heq : 3 * m + 4 = 3 * (m + 1) + 1 := by omega
      rw [heq]
      exact three_mul_add_div (m + 1) 1 (by decide : 1 < 3)
    have hdiv2 : (3 * m + 5) / 3 = m + 1 := by
      have heq : 3 * m + 5 = 3 * (m + 1) + 2 := by omega
      rw [heq]
      exact three_mul_add_div (m + 1) 2 (by decide : 2 < 3)
    have hd3 : diagRec (3 * m + 3) = 2 := by
      unfold diagRec
      have hmod : (3 * m + 3) % 3 = 0 := by
        have := three_mul_add_mod (m + 1) 0 (by decide : 0 < 3)
        simpa using this
      simp [hmod]
    have hd4 : diagRec (3 * m + 4) = -1 := by
      unfold diagRec
      have hmod : (3 * m + 4) % 3 = 1 := by
        have heq : 3 * m + 4 = 3 * (m + 1) + 1 := by omega
        rw [heq]
        exact three_mul_add_mod (m + 1) 1 (by decide : 1 < 3)
      simp [hmod]
    have hd5 : diagRec (3 * m + 5) = -1 := by
      unfold diagRec
      have hmod : (3 * m + 5) % 3 = 2 := by
        have heq : 3 * m + 5 = 3 * (m + 1) + 2 := by omega
        rw [heq]
        exact three_mul_add_mod (m + 1) 2 (by decide : 2 < 3)
      simp [hmod]
    have hdiv_prev : (3 * m + 2) / 3 = m :=
      three_mul_add_div m 2 (by decide : 2 < 3)
    have h0 : diagProd (3 * (m + 1)) = diagProdClosed (3 * (m + 1)) := by
      rw [h0_eq]
      change diagProd (3 * m + 2) * diagRec (3 * m + 3) =
             intPow (-1) (3 * m + 3) * intPow (-2) ((3 * m + 3) / 3)
      rw [ih.2.2, hd3, hdiv0]
      unfold diagProdClosed
      rw [hdiv_prev]
      change (intPow (-1) (3 * m + 2) * intPow (-2) m) * 2 =
             (intPow (-1) (3 * m + 2) * (-1)) * (intPow (-2) m * (-2))
      rw [Int.mul_assoc, Int.mul_assoc]
      have hswap : intPow (-2) m * 2 = (-1) * (intPow (-2) m * (-2)) := by
        rw [← Int.mul_assoc, Int.mul_comm (-1) (intPow (-2) m), Int.mul_assoc]
        rfl
      rw [hswap]
    have h1 : diagProd (3 * (m + 1) + 1) = diagProdClosed (3 * (m + 1) + 1) := by
      have h1_eq : 3 * (m + 1) + 1 = 3 * m + 4 := rfl
      rw [h1_eq]
      change diagProd (3 * m + 3) * diagRec (3 * m + 4) =
             intPow (-1) (3 * m + 4) * intPow (-2) ((3 * m + 4) / 3)
      have h0' : diagProd (3 * m + 3) = diagProdClosed (3 * m + 3) := by
        simpa [h0_eq] using h0
      rw [h0', hd4, hdiv1]
      unfold diagProdClosed
      rw [hdiv0]
      change (intPow (-1) (3 * m + 3) * intPow (-2) (m + 1)) * (-1) =
             (intPow (-1) (3 * m + 3) * (-1)) * intPow (-2) (m + 1)
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (intPow (-2) (m + 1)) (-1)]
    have h2 : diagProd (3 * (m + 1) + 2) = diagProdClosed (3 * (m + 1) + 2) := by
      have h2_eq : 3 * (m + 1) + 2 = 3 * m + 5 := rfl
      rw [h2_eq]
      change diagProd (3 * m + 4) * diagRec (3 * m + 5) =
             intPow (-1) (3 * m + 5) * intPow (-2) ((3 * m + 5) / 3)
      have h1' : diagProd (3 * m + 4) = diagProdClosed (3 * m + 4) := by
        have h1_eq : 3 * (m + 1) + 1 = 3 * m + 4 := rfl
        simpa [h1_eq] using h1
      rw [h1', hd5, hdiv2]
      unfold diagProdClosed
      rw [hdiv1]
      change (intPow (-1) (3 * m + 4) * intPow (-2) (m + 1)) * (-1) =
             (intPow (-1) (3 * m + 4) * (-1)) * intPow (-2) (m + 1)
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (intPow (-2) (m + 1)) (-1)]
    exact ⟨h0, h1, h2⟩

/-- General parametric theorem: for all `k : Nat`,
    `∏_{r=1}^k d(r) = (-1)^k * (-2)^{⌊k/3⌋}`. -/
theorem diagProd_eq_closed (k : Nat) :
    diagProd k = diagProdClosed k := by
  have hdecomp : 3 * (k / 3) + k % 3 = k := Nat.div_add_mod k 3
  have hlt : k % 3 < 3 := Nat.mod_lt k (by decide : 0 < 3)
  have ht := diagProd_eq_closed_triple (k / 3)
  match hr : k % 3 with
  | 0 =>
    have hk : k = 3 * (k / 3) := by
      have := hdecomp
      rw [hr, Nat.add_zero] at this
      exact this.symm
    rw [hk]
    exact ht.1
  | 1 =>
    have hk : k = 3 * (k / 3) + 1 := by
      have := hdecomp
      rw [hr] at this
      exact this.symm
    rw [hk]
    exact ht.2.1
  | 2 =>
    have hk : k = 3 * (k / 3) + 2 := by
      have := hdecomp
      rw [hr] at this
      exact this.symm
    rw [hk]
    exact ht.2.2
  | r + 3 =>
    omega

end YatesK33FactorizationCore

/-! ## Section 5: 100% `#print axioms` coverage -/

#print axioms YatesK33FactorizationCore.laurent_identity_box
#print axioms YatesK33FactorizationCore.lhs_coeff_0_0
#print axioms YatesK33FactorizationCore.lhs_coeff_1_m3
#print axioms YatesK33FactorizationCore.lhs_coeff_1_m1
#print axioms YatesK33FactorizationCore.lhs_coeff_1_1
#print axioms YatesK33FactorizationCore.lhs_coeff_1_3
#print axioms YatesK33FactorizationCore.lhs_coeff_2_0
#print axioms YatesK33FactorizationCore.lhs_coeff_4_0
#print axioms YatesK33FactorizationCore.rhs_coeff_0_0
#print axioms YatesK33FactorizationCore.rhs_coeff_1_m3
#print axioms YatesK33FactorizationCore.rhs_coeff_1_m1
#print axioms YatesK33FactorizationCore.rhs_coeff_1_1
#print axioms YatesK33FactorizationCore.rhs_coeff_1_3
#print axioms YatesK33FactorizationCore.rhs_coeff_2_0
#print axioms YatesK33FactorizationCore.rhs_coeff_4_0
#print axioms YatesK33FactorizationCore.laurent_identity_mod5_box
#print axioms YatesK33FactorizationCore.G6_eq_G6_from_g
#print axioms YatesK33FactorizationCore.L6_unit_diag
#print axioms YatesK33FactorizationCore.L6_strict_upper_zero
#print axioms YatesK33FactorizationCore.U6_strict_lower_zero
#print axioms YatesK33FactorizationCore.U6_diag_values
#print axioms YatesK33FactorizationCore.U6_diag_eq_diagRec
#print axioms YatesK33FactorizationCore.L6_mul_U6_eq_G6
#print axioms YatesK33FactorizationCore.L6_mul_U6_eq_G6_from_g
#print axioms YatesK33FactorizationCore.diagProd_1
#print axioms YatesK33FactorizationCore.diagProd_2
#print axioms YatesK33FactorizationCore.diagProd_3
#print axioms YatesK33FactorizationCore.diagProd_4
#print axioms YatesK33FactorizationCore.diagProd_5
#print axioms YatesK33FactorizationCore.diagProd_6
#print axioms YatesK33FactorizationCore.diagProd_eq_closed_1_to_6
#print axioms YatesK33FactorizationCore.diagProd_eq_closed
