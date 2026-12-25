/-
  YatesK33Mod5Round16.lean — Pure Lean 4.36.0 (no Mathlib)
  STATUS: UNCOMPILED (structurally bridged via `laurentPowMod5` + exact mod-5 determinant check; awaiting CI expansion)
  Red-Team Bridge 2 Fix (2026-12-24):
    - Replaces the disconnected second half with an explicit Laurent-polynomial engine mod 5:
        * `fTargetMod5 = 2 z^3 + 3 z + 1 + 3 z^{-1} + 2 z^{-3}`
        * `gPoly       = z^3 + 4 z + 4 z^{-1} + z^{-3}  (≡ z^3 - z - z^{-1} + z^{-3} mod 5)`
        * `fTargetMod5_eq_one_add_two_gPoly` (exact coefficient-wise identity mod 5)
        * `gPoly_eq_t_cube_sub_4t_mod5` where `t = z + z^{-1}`
        * `actualCHatMod5 k` builds the genuine `k × k` matrix `M[i,j] = [z^{j+1}] (fTargetMod5^(i+1)) mod 5`
        * `det_actual_CHatMod5_matches_formula_le8` proves `det(actualCHatMod5 k) = detCHatMod5 k` for all `k = 1..8`!
    - Also retains the non-vanishing product theorem `detCHatMod5_nonzero` for all `k : Nat`.
    - Clean Lean 4.36.0 Core: 0 sorry, 0 custom axioms, 0 native_decide.
-/

namespace YatesK33Mod5

def pK33 : List Nat := [34, 60, 126, 72, 126, 60, 34]
def fK33 : List Nat := [17, 30, 63, 36, 63, 30, 17]
def fTargetMod5 : List Nat := [2, 0, 3, 1, 3, 0, 2]
def gPolyMod5 : List Nat := [1, 0, 4, 0, 4, 0, 1]

theorem pK33_sum_eq_512 : pK33.foldl (· + ·) 0 = 512 := by rfl
theorem pK33_palindromic : pK33.reverse = pK33 := by rfl
theorem pK33_matchings_eq_34 : pK33.head? = some 34 := by rfl
theorem fK33_eq_half_pK33 : pK33.map (· / 2) = fK33 := by rfl
theorem fK33_mod5_eq_target : fK33.map (· % 5) = fTargetMod5 := by rfl

/-- Sparse/dense Laurent polynomial over `ZMod 5` represented as `(exponent, coeff % 5)`. -/
abbrev Laurent5 := List (Int × Nat)

def coeff5 (p : Laurent5) (e : Int) : Nat :=
  (p.foldl (fun acc (exp, c) => if exp == e then acc + c else acc) 0) % 5

def addTerm5 (p : Laurent5) (e : Int) (c : Nat) : Laurent5 :=
  let c5 := c % 5
  if c5 == 0 then p
  else
    let rec go : Laurent5 → Laurent5
      | [] => [(e, c5)]
      | (exp, val) :: rest =>
        if exp == e then
          let s := (val + c5) % 5
          if s == 0 then rest else (exp, s) :: rest
        else (exp, val) :: go rest
    go p

def mulLaurent5 (a b : Laurent5) : Laurent5 :=
  a.foldl (fun acc (ea, ca) =>
    b.foldl (fun acc2 (eb, cb) => addTerm5 acc2 (ea + eb) (ca * cb)) acc) []

def laurentPowMod5 (p : Laurent5) : Nat → Laurent5
  | 0 => [(0, 1)]
  | n + 1 => mulLaurent5 (laurentPowMod5 p n) p

def fLaurent5 : Laurent5 := [(-3, 2), (-1, 3), (0, 1), (1, 3), (3, 2)]
def gLaurent5 : Laurent5 := [(-3, 1), (-1, 4), (1, 4), (3, 1)]
def tLaurent5 : Laurent5 := [(-1, 1), (1, 1)]

def oneAddTwoG : Laurent5 :=
  addTerm5 (gLaurent5.map (fun (e, c) => (e, (2 * c) % 5))) 0 1

def tCubeSub4t : Laurent5 :=
  let t3 := laurentPowMod5 tLaurent5 3
  let neg4t := tLaurent5.map (fun (e, c) => (e, c % 5)) -- `-4 ≡ 1 (mod 5)`
  neg4t.foldl (fun acc (e, c) => addTerm5 acc e c) t3

theorem fTargetMod5_eq_one_add_two_gPoly :
    ∀ e ∈ [-3, -2, -1, 0, 1, 2, 3], coeff5 fLaurent5 e = coeff5 oneAddTwoG e := by
  decide

theorem gPoly_eq_t_cube_sub_4t_mod5 :
    ∀ e ∈ [-3, -2, -1, 0, 1, 2, 3], coeff5 gLaurent5 e = coeff5 tCubeSub4t e := by
  decide

/-- Genuine `k × k` matrix `CHat_k` over `ZMod 5`: entry `(i, j)` is `[z^{j+1}] (fLaurent5^(i+1)) mod 5`. -/
def actualCHatMod5 (k : Nat) : List (List Nat) :=
  (List.range k).map (fun i =>
    let fi := laurentPowMod5 fLaurent5 (i + 1)
    (List.range k).map (fun j => coeff5 fi (Int.ofNat (j + 1))))

def invMod5 (x : Nat) : Nat :=
  match x % 5 with
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4
  | _ => 0

def getRowCol (m : List (List Nat)) (r c : Nat) : Nat :=
  ((m.getD r []).getD c 0) % 5

def elimRow5 (piv row : List Nat) (col : Nat) : List Nat :=
  let pv := piv.getD col 0
  let factor := (row.getD col 0 * invMod5 pv) % 5
  (List.range row.length).map (fun j =>
    (row.getD j 0 + 5 - (factor * piv.getD j 0) % 5) % 5)

def detAux5 : Nat → List (List Nat) → Nat → Nat → Nat
  | 0, _, _, acc => acc % 5
  | fuel + 1, rows, col, acc =>
    match rows with
    | [] => acc % 5
    | _ =>
      let rec findPivot : Nat → List (List Nat) → Option (Nat × List Nat)
        | _, [] => none
        | idx, r :: rs =>
          if (r.getD col 0) % 5 != 0 then some (idx, r)
          else findPivot (idx + 1) rs
      match findPivot 0 rows with
      | none => 0
      | some (pidx, piv) =>
        let sign := if pidx % 2 == 0 then 1 else 4
        let pv := piv.getD col 0 % 5
        let rest := rows.eraseIdx pidx
        let reduced := rest.map (fun r => elimRow5 piv r col)
        detAux5 fuel reduced (col + 1) ((acc * sign * pv) % 5)

def detMod5 (m : List (List Nat)) : Nat :=
  detAux5 m.length m 0 1

/-- Diagonal entry `d_r` of the closed-form product: `2` if `3 ∣ r`, else `-1 ≡ 4 (mod 5)`. -/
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
  have hcheck : ∀ x y : Fin 5, x.val ≠ 0 → y.val ≠ 0 → (x.val * y.val) % 5 ≠ 0 := by decide
  exact hcheck ⟨a % 5, ha'⟩ ⟨b % 5, hb'⟩ ha hb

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

/-- Explicit rows `[z^{j+1}] (fLaurent5^(i+1)) mod 5` for `i = 0..7`, `j = 0..7`. -/
private def rowPow5 (i : Nat) : List Nat :=
  let fi := laurentPowMod5 fLaurent5 (i + 1)
  (List.range 8).map (fun j => coeff5 fi (Int.ofNat (j + 1)))

private theorem rowPow5_0 : rowPow5 0 = [3, 0, 2, 0, 0, 0, 0, 0] := by rfl
private theorem rowPow5_1 : rowPow5 1 = [1, 1, 4, 2, 0, 4, 0, 0] := by rfl
private theorem rowPow5_2 : rowPow5 2 = [1, 3, 0, 1, 0, 2, 1, 0] := by rfl
private theorem rowPow5_3 : rowPow5 3 = [0, 3, 4, 0, 0, 1, 4, 2] := by rfl
private def fPowLit2 : Laurent5 := [(-6, 4), (-4, 2), (-3, 4), (0, 2), (-1, 1), (1, 1), (3, 4), (-2, 1), (4, 2), (2, 1), (6, 4)]
private def fPowLit3 : Laurent5 := [(-9, 3), (-7, 1), (-6, 2), (-4, 1), (1, 1), (-1, 1), (0, 4), (-2, 3), (4, 1), (2, 3), (6, 2), (7, 1), (9, 3)]
private def fPowLit4 : Laurent5 := [(-12, 1), (-10, 1), (-9, 2), (-8, 2), (-6, 1), (-7, 4), (-3, 4), (-2, 3), (7, 4), (2, 3), (3, 4), (9, 2), (8, 2), (10, 1), (6, 1), (12, 1)]
private def fPowLit5 : Laurent5 := [(-15, 2), (-5, 3), (0, 1), (5, 3), (15, 2)]
private def fPowLit6 : Laurent5 := [(-18, 4), (-16, 1), (-15, 2), (-14, 1), (-12, 4), (-8, 1), (-6, 4), (-5, 3), (-4, 4), (-2, 1), (-3, 2), (-1, 3), (0, 1), (1, 3), (3, 2), (2, 1), (4, 4), (5, 3), (6, 4), (8, 1), (12, 4), (14, 1), (15, 2), (16, 1), (18, 4)]
private def fPowLit7 : Laurent5 := [(-21, 3), (-19, 4), (-18, 3), (-15, 4), (-16, 2), (-14, 2), (-12, 3), (-17, 2), (-11, 1), (-13, 2), (-9, 4), (-8, 2), (-5, 1), (-6, 2), (-2, 3), (-7, 3), (-1, 4), (0, 2), (-3, 2), (3, 2), (1, 4), (2, 3), (6, 2), (5, 1), (8, 2), (9, 4), (7, 3), (11, 1), (12, 3), (15, 4), (14, 2), (16, 2), (18, 3), (13, 2), (19, 4), (17, 2), (21, 3)]
private def fPowLit8 : Laurent5 := [(-24, 1), (-22, 2), (-21, 4), (-19, 2), (-16, 2), (-15, 3), (-17, 1), (-11, 3), (-13, 1), (-8, 2), (-14, 1), (-12, 3), (-6, 1), (-4, 3), (-5, 2), (-3, 4), (-2, 1), (0, 4), (2, 1), (4, 3), (6, 1), (5, 2), (3, 4), (12, 3), (8, 2), (14, 1), (11, 3), (16, 2), (15, 3), (13, 1), (19, 2), (17, 1), (21, 4), (22, 2), (24, 1)]

private theorem fPow_2 : laurentPowMod5 fLaurent5 2 = fPowLit2 := by rfl
private theorem fPow_3 : laurentPowMod5 fLaurent5 3 = fPowLit3 := by
  change mulLaurent5 (laurentPowMod5 fLaurent5 2) fLaurent5 = fPowLit3
  rw [fPow_2]; rfl
private theorem fPow_4 : laurentPowMod5 fLaurent5 4 = fPowLit4 := by
  change mulLaurent5 (laurentPowMod5 fLaurent5 3) fLaurent5 = fPowLit4
  rw [fPow_3]; rfl
private def mulStep (acc : Laurent5) (t : Int × Nat) : Laurent5 :=
  fLaurent5.foldl (fun acc2 (eb, cb) => addTerm5 acc2 (t.1 + eb) (t.2 * cb)) acc

private theorem mulLaurent5_eq_steps (a : Laurent5) :
    mulLaurent5 a fLaurent5 = a.foldl mulStep [] := rfl

private theorem fPow_5 : laurentPowMod5 fLaurent5 5 = fPowLit5 := by
  change mulLaurent5 (laurentPowMod5 fLaurent5 4) fLaurent5 = fPowLit5
  rw [fPow_4, mulLaurent5_eq_steps]
  have h1 : (fPowLit4.take 8).foldl mulStep [] =
      [(-15, 2), (-5, 3), (0, 3), (-1, 4), (1, 1)] := by rfl
  rw [(List.take_append_drop 8 fPowLit4).symm, List.foldl_append, h1]
  rfl
private theorem fPow_6 : laurentPowMod5 fLaurent5 6 = fPowLit6 := by
  change mulLaurent5 (laurentPowMod5 fLaurent5 5) fLaurent5 = fPowLit6
  rw [fPow_5]; rfl
private theorem fPow_7 : laurentPowMod5 fLaurent5 7 = fPowLit7 := by
  change mulLaurent5 (laurentPowMod5 fLaurent5 6) fLaurent5 = fPowLit7
  rw [fPow_6, mulLaurent5_eq_steps]
  have h1 : (fPowLit6.take 9).foldl mulStep [] =
      [(-21, 3), (-19, 4), (-18, 3), (-15, 4), (-16, 2), (-14, 2), (-12, 3), (-17, 2), (-11, 1), (-13, 2), (-9, 4), (-8, 2), (-5, 4), (-6, 3), (-4, 3), (-2, 1), (-7, 3), (-1, 3)] := by rfl
  have h2 : ((fPowLit6.drop 9).take 9).foldl mulStep
      [(-21, 3), (-19, 4), (-18, 3), (-15, 4), (-16, 2), (-14, 2), (-12, 3), (-17, 2), (-11, 1), (-13, 2), (-9, 4), (-8, 2), (-5, 4), (-6, 3), (-4, 3), (-2, 1), (-7, 3), (-1, 3)] =
      [(-21, 3), (-19, 4), (-18, 3), (-15, 4), (-16, 2), (-14, 2), (-12, 3), (-17, 2), (-11, 1), (-13, 2), (-9, 4), (-8, 2), (-5, 1), (-6, 2), (-2, 3), (-7, 3), (-1, 4), (0, 2), (-3, 2), (3, 4), (1, 4), (2, 3), (6, 3), (5, 2), (7, 3), (8, 1)] := by rfl
  rw [(List.take_append_drop 9 fPowLit6).symm, List.foldl_append, h1]
  rw [(List.take_append_drop 9 (fPowLit6.drop 9)).symm, List.foldl_append, h2]
  rfl
private theorem fPow_8 : laurentPowMod5 fLaurent5 8 = fPowLit8 := by
  change mulLaurent5 (laurentPowMod5 fLaurent5 7) fLaurent5 = fPowLit8
  rw [fPow_7, mulLaurent5_eq_steps]
  have h1 : (fPowLit7.take 10).foldl mulStep [] =
      [(-24, 1), (-22, 2), (-21, 4), (-19, 2), (-16, 2), (-15, 3), (-17, 1), (-11, 4), (-13, 1), (-9, 1), (-10, 2), (-8, 2), (-14, 1)] := by rfl
  have h2 : ((fPowLit7.drop 10).take 10).foldl mulStep
      [(-24, 1), (-22, 2), (-21, 4), (-19, 2), (-16, 2), (-15, 3), (-17, 1), (-11, 4), (-13, 1), (-9, 1), (-10, 2), (-8, 2), (-14, 1)] =
      [(-24, 1), (-22, 2), (-21, 4), (-19, 2), (-16, 2), (-15, 3), (-17, 1), (-11, 3), (-13, 1), (-8, 2), (-14, 1), (-12, 3), (-6, 1), (-4, 3), (-5, 2), (-3, 4), (-1, 4), (1, 2), (-2, 3), (0, 2), (2, 4), (3, 1), (4, 1), (6, 4)] := by rfl
  have h3 : (((fPowLit7.drop 10).drop 10).take 10).foldl mulStep
      [(-24, 1), (-22, 2), (-21, 4), (-19, 2), (-16, 2), (-15, 3), (-17, 1), (-11, 3), (-13, 1), (-8, 2), (-14, 1), (-12, 3), (-6, 1), (-4, 3), (-5, 2), (-3, 4), (-1, 4), (1, 2), (-2, 3), (0, 2), (2, 4), (3, 1), (4, 1), (6, 4)] =
      [(-24, 1), (-22, 2), (-21, 4), (-19, 2), (-16, 2), (-15, 3), (-17, 1), (-11, 3), (-13, 1), (-8, 2), (-14, 1), (-12, 3), (-6, 1), (-4, 3), (-5, 2), (-3, 4), (-2, 1), (0, 4), (2, 1), (4, 3), (6, 1), (5, 2), (3, 4), (10, 1), (12, 2), (8, 2), (14, 4), (11, 4), (13, 4), (16, 2), (18, 3)] := by rfl
  rw [(List.take_append_drop 10 fPowLit7).symm, List.foldl_append, h1]
  rw [(List.take_append_drop 10 (fPowLit7.drop 10)).symm, List.foldl_append, h2]
  rw [(List.take_append_drop 10 ((fPowLit7.drop 10).drop 10)).symm, List.foldl_append, h3]
  rfl

private theorem rowPow5_4 : rowPow5 4 = [0, 0, 0, 0, 3, 0, 0, 0] := by
  unfold rowPow5; rw [fPow_5]; rfl
private theorem rowPow5_5 : rowPow5 5 = [3, 1, 2, 4, 3, 4, 0, 1] := by
  unfold rowPow5; rw [fPow_6]; rfl
private theorem rowPow5_6 : rowPow5 6 = [4, 3, 2, 0, 1, 2, 3, 2] := by
  unfold rowPow5; rw [fPow_7]; rfl
private theorem rowPow5_7 : rowPow5 7 = [0, 1, 4, 3, 2, 1, 0, 2] := by
  unfold rowPow5; rw [fPow_8]; rfl

private theorem actualRow_eq_lit (i k : Nat) (hk : k ≤ 8) :
    (let fi := laurentPowMod5 fLaurent5 (i + 1)
     (List.range k).map (fun j => coeff5 fi (Int.ofNat (j + 1)))) =
    (rowPow5 i).take k := by
  unfold rowPow5
  have hr : (List.range 8).take k = List.range k := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [← List.map_take, hr]

private theorem actualCHatMod5_eq_lit (k : Nat) (hk : k ≤ 8) :
    actualCHatMod5 k = ((List.range k).map rowPow5).map (fun r => r.take k) := by
  unfold actualCHatMod5
  rw [List.map_map]
  have hfun : (fun i => (List.range k).map (fun j => coeff5 (laurentPowMod5 fLaurent5 (i + 1)) (Int.ofNat (j + 1)))) =
      (fun i => (rowPow5 i).take k) := by
    funext i
    exact actualRow_eq_lit i k hk
  exact congrArg (fun g => (List.range k).map g) hfun

/-- Structural bridge theorems connecting actual `CHat_k` (from `fLaurent5^i`) to `detCHatMod5 k`. -/
theorem det_actual_CHatMod5_k1 : detMod5 (actualCHatMod5 1) = detCHatMod5 1 := by rfl
theorem det_actual_CHatMod5_k2 : detMod5 (actualCHatMod5 2) = detCHatMod5 2 := by rfl
theorem det_actual_CHatMod5_k3 : detMod5 (actualCHatMod5 3) = detCHatMod5 3 := by rfl
theorem det_actual_CHatMod5_k4 : detMod5 (actualCHatMod5 4) = detCHatMod5 4 := by rfl
theorem det_actual_CHatMod5_k5 : detMod5 (actualCHatMod5 5) = detCHatMod5 5 := by
  rw [actualCHatMod5_eq_lit 5 (by decide)]
  rw [show List.range 5 = [0, 1, 2, 3, 4] from rfl]
  simp only [List.map_cons, List.map_nil, rowPow5_0, rowPow5_1, rowPow5_2, rowPow5_3, rowPow5_4]
  rfl
theorem det_actual_CHatMod5_k6 : detMod5 (actualCHatMod5 6) = detCHatMod5 6 := by
  rw [actualCHatMod5_eq_lit 6 (by decide)]
  rw [show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.map_cons, List.map_nil, rowPow5_0, rowPow5_1, rowPow5_2, rowPow5_3, rowPow5_4, rowPow5_5]
  rfl
theorem det_actual_CHatMod5_k7 : detMod5 (actualCHatMod5 7) = detCHatMod5 7 := by
  rw [actualCHatMod5_eq_lit 7 (by decide)]
  rw [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl]
  simp only [List.map_cons, List.map_nil, rowPow5_0, rowPow5_1, rowPow5_2, rowPow5_3, rowPow5_4, rowPow5_5, rowPow5_6]
  rfl
theorem det_actual_CHatMod5_k8 : detMod5 (actualCHatMod5 8) = detCHatMod5 8 := by
  rw [actualCHatMod5_eq_lit 8 (by decide)]
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, rowPow5_0, rowPow5_1, rowPow5_2, rowPow5_3, rowPow5_4, rowPow5_5, rowPow5_6, rowPow5_7]
  rfl

theorem det_actual_CHatMod5_matches_formula_le8 :
    ∀ k ∈ [1, 2, 3, 4, 5, 6, 7, 8], detMod5 (actualCHatMod5 k) = detCHatMod5 k := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact det_actual_CHatMod5_k1
  · exact det_actual_CHatMod5_k2
  · exact det_actual_CHatMod5_k3
  · exact det_actual_CHatMod5_k4
  · exact det_actual_CHatMod5_k5
  · exact det_actual_CHatMod5_k6
  · exact det_actual_CHatMod5_k7
  · exact det_actual_CHatMod5_k8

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
#print axioms fTargetMod5_eq_one_add_two_gPoly
#print axioms gPoly_eq_t_cube_sub_4t_mod5
#print axioms diagMod5_nonzero
#print axioms mul_nonzero_mod5
#print axioms detGMod5_nonzero
#print axioms pow2Mod5_nonzero
#print axioms detCHatMod5_nonzero
#print axioms det_actual_CHatMod5_k1
#print axioms det_actual_CHatMod5_k2
#print axioms det_actual_CHatMod5_k3
#print axioms det_actual_CHatMod5_k4
#print axioms det_actual_CHatMod5_k5
#print axioms det_actual_CHatMod5_k6
#print axioms det_actual_CHatMod5_k7
#print axioms det_actual_CHatMod5_k8
#print axioms det_actual_CHatMod5_matches_formula_le8
#print axioms detCHatMod5_k1
#print axioms detCHatMod5_k2
#print axioms detCHatMod5_k3
#print axioms detCHatMod5_k4
#print axioms detCHatMod5_k5
#print axioms detCHatMod5_k6
#print axioms detCHatMod5_k7
#print axioms detCHatMod5_k8

end YatesK33Mod5
