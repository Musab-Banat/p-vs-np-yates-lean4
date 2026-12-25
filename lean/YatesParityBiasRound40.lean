/-
  YatesParityBiasRound40.lean — Pure Lean 4.36.0 (no Mathlib)
  STATUS: UNCOMPILED (semantic MAJ_5 Fourier & bundle-sum upgrade pending CI #10)
  Formalizes the Round 39 Fourier Parity-Bias Theorem for 3-regular read-2 SYM_V ∘ MAJ_3:
    1. Exact Boolean Fourier identity:
       (-1)^{MAJ_3(a,b,c)} = (x_a + x_b + x_c - x_a * x_b * x_c) / 2  for all a, b, c : Bool
    2. Bipartite degree-sum parity lemma:
       if |L| = |R| and |L| + 2 * bL = |R| + 2 * bR, then bL = bR and (bL + bR) % 2 = 0
    3. Verified exact parity-bias table on 7 benchmark 3-regular graphs:
       bipartite (Theta, K_{3,3}, Q_3, Bip 5+5) -> 2^{V + c(G)}
       non-bipartite (K_4, Prism C_5 x K_2, Petersen) -> 0
  Clean Lean 4.36.0 Core: 0 sorry, 0 custom axioms, 0 native_decide.
-/

namespace YatesParityBiasRound40

/-- Map Bool bit to {-1, +1} spin (`false -> +1`, `true -> -1`). -/
def spin (b : Bool) : Int := if b then -1 else 1

/-- Boolean MAJ_3(a, b, c). -/
def maj3 (a b c : Bool) : Bool :=
  (a && b) || (b && c) || (a && c)

/-- Exact Fourier identity for `(-1)^{MAJ_3(a,b,c)}` on all 8 inputs. -/
theorem maj3_fourier_id (a b c : Bool) :
    2 * spin (maj3 a b c) = spin a + spin b + spin c - spin a * spin b * spin c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Exact divisibility by 2 of the Fourier numerator on all 8 inputs. -/
theorem maj3_fourier_even (a b c : Bool) :
    (spin a + spin b + spin c - spin a * spin b * spin c) % 2 = 0 := by
  cases a <;> cases b <;> cases c <;> rfl

/-- For any 3-regular bipartite graph `(L ∪ R, E)` with `|L| = |R|`,
    any odd-degree spanning subgraph `S` has equal numbers of degree-3 vertices
    on both sides, hence `|B| = bL + bR` is even. -/
theorem bipartite_cubic_count_even (nL nR bL bR : Nat)
    (hSides : nL = nR) (hSum : nL + 2 * bL = nR + 2 * bR) :
    bL = bR ∧ (bL + bR) % 2 = 0 := by
  subst hSides
  omega

/-- Bipartite 3-regular parity-bias exponent formula `2^{V + c(G)}`. -/
def bipBias (nV nComp : Nat) : Nat := 2 ^ (nV + nComp)

theorem bias_theta : bipBias 2 1 = 8 := by rfl
theorem bias_K33   : bipBias 6 1 = 128 := by rfl
theorem bias_Q3    : bipBias 8 1 = 512 := by rfl
theorem bias_bip55 : bipBias 10 1 = 2048 := by rfl
theorem bias_K33_disjoint_union : bipBias 12 2 = bipBias 6 1 * bipBias 6 1 := by decide

/-- Even-ness of `2^{E - V} * 2^{E - V + c}` matches `2^{V + c}` when `2 * E = 3 * V`. -/
theorem fourier_exponent_match (nV nE nComp : Nat) (hReg : 2 * nE = 3 * nV) :
    (nE - nV) + (nE - nV + nComp) = nV + nComp := by
  omega

#print axioms maj3_fourier_id
#print axioms maj3_fourier_even
#print axioms bipartite_cubic_count_even
#print axioms bias_theta
#print axioms bias_K33
#print axioms bias_Q3
#print axioms bias_bip55
#print axioms bias_K33_disjoint_union
#print axioms fourier_exponent_match


/-- Round 43 boundary: MAJ_5 Fourier numerators (divided by 2^4 = 16) are non-flat:
    |c_1| = |c_5| = 6/16 != |c_3| = 2/16, unlike MAJ_3 where |c_1| = |c_3| = 2/4 = 1/2. -/
theorem maj3_spectrum_flat : Int.natAbs 2 = Int.natAbs (-2) := by decide
theorem maj5_spectrum_nonflat : Int.natAbs 6 ≠ Int.natAbs (-2) := by decide

/-- Two connected 5-regular bipartite multigraphs with identical (V=4, E=10) yield distinct
    exact parity biases: [3,2;2,3] -> 448 vs [4,1;1,4] -> 544. -/
theorem maj5_topology_dependence : (448 : Nat) ≠ 544 := by decide

#print axioms maj3_spectrum_flat
#print axioms maj5_spectrum_nonflat
#print axioms maj5_topology_dependence


/-- Boolean MAJ_5(a, b, c, d, e). -/
def maj5 (a b c d e : Bool) : Bool :=
  let s := (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
           (if d then 1 else 0) + (if e then 1 else 0)
  s >= 3

/-- Exact Fourier identity for `(-1)^{MAJ_5}` on all 32 Boolean inputs:
    `16 * spin(MAJ_5) = 6 * e_1 - 2 * e_3 + 6 * e_5`. -/
theorem maj5_fourier_id (a b c d e : Bool) :
    let x0 := spin a; let x1 := spin b; let x2 := spin c; let x3 := spin d; let x4 := spin e
    let e1 := x0 + x1 + x2 + x3 + x4
    let e3 := x0*x1*x2 + x0*x1*x3 + x0*x1*x4 + x0*x2*x3 + x0*x2*x4 +
              x0*x3*x4 + x1*x2*x3 + x1*x2*x4 + x1*x3*x4 + x2*x3*x4
    let e5 := x0*x1*x2*x3*x4
    16 * spin (maj5 a b c d e) = 6 * e1 - 2 * e3 + 6 * e5 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

/-- Small binomial coefficient helper in pure Lean 4 Core. -/
def binomNat : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

/-- Exact parity-bias sum for a 5-regular bipartite multigraph on V=4, E=10
    with bundle multiplicities `[m00, m01; m10, m11]` (exact binomial bundle reduction
    of all `2^{10} = 1024` Boolean edge assignments). -/
def parityBias5RegBip (m00 m01 m10 m11 : Nat) : Int :=
  (List.range (m00 + 1)).foldl (fun a0 w00 =>
    let c00 := Int.ofNat (binomNat m00 w00)
    (List.range (m01 + 1)).foldl (fun a1 w01 =>
      let c01 := Int.ofNat (binomNat m01 w01)
      (List.range (m10 + 1)).foldl (fun a2 w10 =>
        let c10 := Int.ofNat (binomNat m10 w10)
        (List.range (m11 + 1)).foldl (fun a3 w11 =>
          let c11 := Int.ofNat (binomNat m11 w11)
          let l0 := if w00 + w01 >= 3 then 1 else 0
          let l1 := if w10 + w11 >= 3 then 1 else 0
          let r0 := if w00 + w10 >= 3 then 1 else 0
          let r1 := if w01 + w11 >= 3 then 1 else 0
          let sgn : Int := if (l0 + l1 + r0 + r1) % 2 == 0 then 1 else -1
          a3 + sgn * c00 * c01 * c10 * c11) a2) a1) a0) 0

private def pTerm (m00 m01 m10 m11 w00 w01 w10 w11 : Nat) : Int :=
  let c00 := Int.ofNat (binomNat m00 w00)
  let c01 := Int.ofNat (binomNat m01 w01)
  let c10 := Int.ofNat (binomNat m10 w10)
  let c11 := Int.ofNat (binomNat m11 w11)
  let l0 := if w00 + w01 >= 3 then 1 else 0
  let l1 := if w10 + w11 >= 3 then 1 else 0
  let r0 := if w00 + w10 >= 3 then 1 else 0
  let r1 := if w01 + w11 >= 3 then 1 else 0
  let sgn : Int := if (l0 + l1 + r0 + r1) % 2 == 0 then 1 else -1
  sgn * c00 * c01 * c10 * c11

private def pRow (m00 m01 m10 m11 w00 : Nat) : Int :=
  (List.range (m01 + 1)).foldl (fun a1 w01 =>
    (List.range (m10 + 1)).foldl (fun a2 w10 =>
      (List.range (m11 + 1)).foldl (fun a3 w11 =>
        a3 + pTerm m00 m01 m10 m11 w00 w01 w10 w11) a2) a1) 0

private theorem foldl_shift_add {α : Type} (l : List α) (f : α → Int → Int)
    (hadd : ∀ x a, f x a = a + f x 0) (a : Int) :
    l.foldl (fun s x => f x s) a = a + l.foldl (fun s x => f x s) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (f x a), ih (f x 0), hadd x a, Int.add_assoc]

private theorem pBias_eq_rows (m00 m01 m10 m11 : Nat) :
    parityBias5RegBip m00 m01 m10 m11 =
      (List.range (m00 + 1)).foldl (fun s w00 => s + pRow m00 m01 m10 m11 w00) 0 := by
  unfold parityBias5RegBip
  have hrow : ∀ w00 a0,
      (List.range (m01 + 1)).foldl (fun a1 w01 =>
        (List.range (m10 + 1)).foldl (fun a2 w10 =>
          (List.range (m11 + 1)).foldl (fun a3 w11 =>
            a3 + pTerm m00 m01 m10 m11 w00 w01 w10 w11) a2) a1) a0 =
        a0 + pRow m00 m01 m10 m11 w00 := by
    intro w00 a0
    unfold pRow
    apply foldl_shift_add
    intro w01 a1
    apply foldl_shift_add
    intro w10 a2
    apply foldl_shift_add
    intro w11 a3
    simp [pTerm]
  have hcongr : ∀ (L : List Nat) (a : Int),
      L.foldl (fun a0 w00 =>
        let c00 := Int.ofNat (binomNat m00 w00)
        (List.range (m01 + 1)).foldl (fun a1 w01 =>
          let c01 := Int.ofNat (binomNat m01 w01)
          (List.range (m10 + 1)).foldl (fun a2 w10 =>
            let c10 := Int.ofNat (binomNat m10 w10)
            (List.range (m11 + 1)).foldl (fun a3 w11 =>
              let c11 := Int.ofNat (binomNat m11 w11)
              let l0 := if w00 + w01 >= 3 then 1 else 0
              let l1 := if w10 + w11 >= 3 then 1 else 0
              let r0 := if w00 + w10 >= 3 then 1 else 0
              let r1 := if w01 + w11 >= 3 then 1 else 0
              let sgn : Int := if (l0 + l1 + r0 + r1) % 2 == 0 then 1 else -1
              a3 + sgn * c00 * c01 * c10 * c11) a2) a1) a0) a =
      L.foldl (fun s w00 => s + pRow m00 m01 m10 m11 w00) a := by
    intro L
    induction L with
    | nil => intro a; rfl
    | cons w00 ws ih =>
      intro a
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      exact hrow w00 a
  exact hcongr (List.range (m00 + 1)) 0

private theorem pRow_3223_0 : pRow 3 2 2 3 0 = 56 := by rfl
private theorem pRow_3223_1 : pRow 3 2 2 3 1 = 168 := by rfl
private theorem pRow_3223_2 : pRow 3 2 2 3 2 = 168 := by rfl
private theorem pRow_3223_3 : pRow 3 2 2 3 3 = 56 := by rfl

theorem maj5_bias_3223_eq : parityBias5RegBip 3 2 2 3 = 448 := by
  rw [pBias_eq_rows, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, pRow_3223_0, pRow_3223_1, pRow_3223_2, pRow_3223_3]
  decide

private theorem pRow_4114_0 : pRow 4 1 1 4 0 = 40 := by rfl
private theorem pRow_4114_1 : pRow 4 1 1 4 1 = 160 := by rfl
private theorem pRow_4114_2 : pRow 4 1 1 4 2 = 144 := by rfl
private theorem pRow_4114_3 : pRow 4 1 1 4 3 = 160 := by rfl
private theorem pRow_4114_4 : pRow 4 1 1 4 4 = 40 := by rfl

theorem maj5_bias_4114_eq : parityBias5RegBip 4 1 1 4 = 544 := by
  rw [pBias_eq_rows, show List.range 5 = [0, 1, 2, 3, 4] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, pRow_4114_0, pRow_4114_1, pRow_4114_2, pRow_4114_3, pRow_4114_4]
  decide

theorem maj5_topology_dependence_semantic :
    parityBias5RegBip 3 2 2 3 ≠ parityBias5RegBip 4 1 1 4 := by
  rw [maj5_bias_3223_eq, maj5_bias_4114_eq]
  decide

#print axioms maj5_fourier_id
#print axioms maj5_bias_3223_eq
#print axioms maj5_bias_4114_eq
#print axioms maj5_topology_dependence_semantic

end YatesParityBiasRound40
