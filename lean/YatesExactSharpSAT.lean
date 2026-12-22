import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open scoped BigOperators

namespace YatesExactSharpSAT

/-!
# YatesExactSharpSAT (UNCOMPILED Blueprint — Mathlib v4.36.0 compatible)

STATUS: UNCOMPILED. No Lean 4 / Lake compiler is available in this sandbox.
Do NOT claim this file is verified until run locally with `lake env lean`
and checked with `#print axioms` (expecting 0 sorry, 0 custom dependencies).
-/

/-! ## 1. Lemma `state_bound` and `MAJ_3` Local + Rank-1 Cross-Term Identity -/

/-- Scalar core: for every `u ≥ 1`, `u + 2 ≤ 3 ^ u`. -/
lemma add_two_le_three_pow {u : ℕ} (hu : 1 ≤ u) : u + 2 ≤ 3 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc
      (k + 1) + 2 ≤ (k + 2) * 3 := by omega
      _ ≤ 3 ^ k * 3 := Nat.mul_le_mul_right 3 ih
      _ = 3 ^ (k + 1) := by rw [Nat.pow_succ]

/-- General product state-space bound:
    `(∏ i ∈ C, D i) ≤ 3 ^ (∑ i ∈ C, u i) ≤ 3 ^ (r * |U|)`. -/
theorem state_bound {ι α : Type*} (C : Finset ι) (U : Finset α)
    (D u : ι → ℕ) (r : ℕ)
    (hu : ∀ i ∈ C, 1 ≤ u i)
    (hD : ∀ i ∈ C, D i ≤ u i + 2)
    (hsum : ∑ i ∈ C, u i ≤ r * U.card) :
    (∏ i ∈ C, D i) ≤ 3 ^ (∑ i ∈ C, u i) ∧
    3 ^ (∑ i ∈ C, u i) ≤ 3 ^ (r * U.card) := by
  constructor
  · calc
      ∏ i ∈ C, D i ≤ ∏ i ∈ C, 3 ^ u i := by
        apply Finset.prod_le_prod
        · intro _ _
          exact Nat.zero_le _
        · intro i hi
          exact le_trans (hD i hi) (add_two_le_three_pow (hu i hi))
      _ = 3 ^ (∑ i ∈ C, u i) := by
        rw [Finset.prod_pow_eq_pow_sum]
  · exact Nat.pow_le_pow_right (by decide : 0 < 3) hsum

/-- Combined corollary: `(∏ i ∈ C, D i) ≤ 3 ^ (r * |U|)`. -/
theorem state_bound_le {ι α : Type*} (C : Finset ι) (U : Finset α)
    (D u : ι → ℕ) (r : ℕ)
    (hu : ∀ i ∈ C, 1 ≤ u i)
    (hD : ∀ i ∈ C, D i ≤ u i + 2)
    (hsum : ∑ i ∈ C, u i ≤ r * U.card) :
    (∏ i ∈ C, D i) ≤ 3 ^ (r * U.card) :=
  let ⟨h1, h2⟩ := state_bound C U D u r hu hD hsum
  le_trans h1 h2

/-- Refinement for `m ≤ 2`: if `D i ≤ 2` for all `i ∈ C` and `C.card ≤ r * U.card`,
    then `(∏ i ∈ C, D i) ≤ 2 ^ (r * |U|)`. -/
theorem state_bound_m_le_two {ι α : Type*} (C : Finset ι) (U : Finset α)
    (D : ι → ℕ) (r : ℕ)
    (hD : ∀ i ∈ C, D i ≤ 2)
    (hcard : C.card ≤ r * U.card) :
    (∏ i ∈ C, D i) ≤ 2 ^ (r * U.card) := by
  calc
    ∏ i ∈ C, D i ≤ ∏ _i ∈ C, 2 := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => hD i hi)
    _ = 2 ^ C.card := Finset.prod_const 2
    _ ≤ 2 ^ (r * U.card) := Nat.pow_le_pow_right (by decide : 0 < 2) hcard

/-- Logical equivalence for crossing `MAJ_3` with `(u, v) = (2, 1)`. -/
theorem maj3_local_plus_cross_iff (a : Fin 3) (c : Fin 2) :
    a.val + c.val ≥ 2 ↔ a.val = 2 ∨ (a.val = 1 ∧ c.val = 1) := by
  omega

/-- Local + rank-1 cross-term indicator decomposition over any semiring `R`. -/
theorem maj3_local_plus_cross_indicator {R : Type*} [Semiring R]
    (a : Fin 3) (c : Fin 2) :
    (if a.val + c.val ≥ 2 then (1 : R) else 0) =
      (if a.val = 2 then (1 : R) else 0) +
      (if a.val = 1 then (1 : R) else 0) * (if c.val = 1 then (1 : R) else 0) := by
  fin_cases a <;> fin_cases c <;> simp

/-! ## 2. Lemma `yates_prefix_suffix_correctness` & ND Factorization -/

section Yates

variable {R : Type*} [CommSemiring R]

/-- Direct weighted suffix evaluation along a 1D axis of size `d`. -/
def direct (d : ℕ) (y : R) (f : Fin d → R) (r : ℕ) : R :=
  ∑ t : Fin d, f t * (if r ≤ t.val then y else 1)

/-- Prefix-suffix split evaluation along a 1D axis of size `d`. -/
def pref_suff (d : ℕ) (y : R) (f : Fin d → R) (r : ℕ) : R :=
  (∑ t ∈ Finset.univ.filter (fun t : Fin d => t.val < r), f t) +
  y * (∑ t ∈ Finset.univ.filter (fun t : Fin d => r ≤ t.val), f t)

/-- 1D correctness: `direct = pref_suff` over any commutative semiring `R`. -/
theorem yates_prefix_suffix_correctness (d : ℕ) (y : R) (f : Fin d → R) (r : ℕ) :
    direct d y f r = pref_suff d y f r := by
  unfold direct pref_suff
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin d => t.val < r)]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hlt : t.val < r := (Finset.mem_filter.mp ht).2
    have hnr : ¬(r ≤ t.val) := by omega
    simp [hnr]
  · rw [Finset.mul_sum]
    have hfilt :
        Finset.univ.filter (fun t : Fin d => ¬(t.val < r)) =
        Finset.univ.filter (fun t : Fin d => r ≤ t.val) := by
      refine Finset.filter_congr fun t _ => ?_
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hle : r ≤ t.val := (Finset.mem_filter.mp ht).2
    simp [hle, mul_comm]

/-- Recursive coordinate type for dimension list `dims`. -/
def Coord : List ℕ → Type
  | []      => PUnit
  | d :: ds => Fin d × Coord ds

/-- Structural recursive `Fintype` instance for definitional compatibility with `sum_prod_type`. -/
instance instFintypeCoord : (dims : List ℕ) → Fintype (Coord dims)
  | []      => inferInstanceAs (Fintype PUnit)
  | d :: ds =>
    letI : Fintype (Coord ds) := instFintypeCoord ds
    inferInstanceAs (Fintype (Fin d × Coord ds))

/-- Per-axis weight vector matching `dims`. -/
def Weights (R : Type*) : List ℕ → Type _
  | []      => PUnit
  | _ :: ds => R × Weights R ds

/-- Query index vector matching `dims`. -/
def Query : List ℕ → Type
  | []      => PUnit
  | _ :: ds => ℕ × Query ds

/-- Separable (tensor-product) kernel across all dimensions. -/
def kernelND : (dims : List ℕ) → Weights R dims → Query dims → Coord dims → R
  | [],      _,       _,       _       => 1
  | _ :: ds, (y, ys), (r, rs), (t, ts) =>
      (if r ≤ t.val then y else 1) * kernelND ds ys rs ts

/-- Direct multi-dimensional transform. -/
def directND (dims : List ℕ) (ys : Weights R dims)
    (f : Coord dims → R) (rs : Query dims) : R :=
  ∑ ts : Coord dims, f ts * kernelND dims ys rs ts

/-- Iterative Yates transform applying `pref_suff` one axis at a time. -/
def yatesND : (dims : List ℕ) → Weights R dims →
    (Coord dims → R) → Query dims → R
  | [],      _,       f, _       => f PUnit.unit
  | d :: ds, (y, ys), f, (r, rs) =>
      pref_suff d y (fun t => yatesND ds ys (fun ts => f (t, ts)) rs) r

/-- Multi-dimensional correctness by structural induction on `dims`. -/
theorem yatesND_eq_directND (dims : List ℕ) (ys : Weights R dims)
    (f : Coord dims → R) (rs : Query dims) :
    yatesND dims ys f rs = directND dims ys f rs := by
  induction dims with
  | nil =>
    simp [yatesND, directND, kernelND, Coord]
  | cons d ds ih =>
    rcases ys with ⟨y, ys⟩
    rcases rs with ⟨r, rs⟩
    dsimp [yatesND]
    rw [← yates_prefix_suffix_correctness]
    dsimp [direct]
    simp_rw [ih]
    dsimp [directND]
    conv_rhs =>
      rw [show (∑ p : Fin d × Coord ds,
                  f p * kernelND (d :: ds) (y, ys) (r, rs) p)
            = ∑ t : Fin d, ∑ ts : Coord ds,
                  f (t, ts) * ((if r ≤ t.val then y else 1) *
                    kernelND ds ys rs ts) from
          Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ts _ => ?_
    rw [mul_assoc, mul_comm (kernelND ds ys rs ts)]

end Yates

/-! ## 3. Local Dependency Audit Commands (run via `lake env lean`) -/

#print axioms add_two_le_three_pow
#print axioms state_bound
#print axioms state_bound_le
#print axioms state_bound_m_le_two
#print axioms maj3_local_plus_cross_iff
#print axioms maj3_local_plus_cross_indicator
#print axioms yates_prefix_suffix_correctness
#print axioms yatesND_eq_directND

end YatesExactSharpSAT
