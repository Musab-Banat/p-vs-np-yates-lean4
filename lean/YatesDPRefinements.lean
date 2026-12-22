/-
  Module:  YatesDPRefinements
  File:    YatesDPRefinements.lean
  Target:  Lean 4.36.0 (pure core, zero Mathlib imports)
  STATUS:  UNCOMPILED (blueprint only — not yet type-checked by lean)

  Exact algebraic identities from Rounds 3–6 using only core tactics (omega, rfl, split, decide).
-/

namespace YatesDPRefinements

/-- Tight depth bound: min(u, v) + 1. -/
def d_tight (u v : Nat) : Nat := min u v + 1

theorem d_tight_symm (u v : Nat) : d_tight u v = d_tight v u := by
  unfold d_tight
  omega

theorem d_tight_zero_left (v : Nat) : d_tight 0 v = 1 := by
  unfold d_tight
  omega

theorem d_tight_zero_right (u : Nat) : d_tight u 0 = 1 := by
  unfold d_tight
  omega

/-- Note: min u v + 1 ≤ u is false when u ≤ v (e.g. u = 0); exact bound is ≤ u + 1. -/
theorem d_tight_le_left (u v : Nat) : d_tight u v ≤ u + 1 := by
  unfold d_tight
  omega

/-- Note: min u v + 1 ≤ v is false when v ≤ u (e.g. v = 0); exact bound is ≤ v + 1. -/
theorem d_tight_le_right (u v : Nat) : d_tight u v ≤ v + 1 := by
  unfold d_tight
  omega

/-- Weight factor when threshold τ = u + 1 = 2 folds into bucket 0 multiplied by y. -/
def fold_tau2 (y : Int) (raw_bucket : Nat) : Int :=
  if raw_bucket ≥ 2 then y else 1

/-- Folded bucket index in Fin 2 for MAJ_3 transition (u = 1, τ = 2). -/
def maj3_fold_bucket (a : Fin 3) (c : Fin 2) : Fin 2 :=
  ⟨(a.val + c.val) % 2, by omega⟩

/-- Folded transition identity for MAJ_3 (a : Fin 3, c : Fin 2) with threshold τ = 2. -/
theorem maj3_fold_identity (y : Int) (a : Fin 3) (c : Fin 2) :
    fold_tau2 y (a.val + c.val) = (if a.val + c.val ≥ 2 then y else 1) ∧
    (maj3_fold_bucket a c).val + 2 * (if a.val + c.val ≥ 2 then 1 else 0) = a.val + c.val := by
  unfold fold_tau2 maj3_fold_bucket
  constructor
  · rfl
  · dsimp
    split <;> omega

/-- Exact local + cross decomposition for MAJ_5(a, c) with (u, v) = (2, 3). -/
theorem maj5_split_2_3_local_cross (a : Fin 3) (c : Fin 4) :
    a.val + c.val ≥ 3 ↔
      (a.val = 2 ∧ c.val ≥ 1) ∨
      (a.val = 1 ∧ c.val ≥ 2) ∨
      (a.val = 0 ∧ c.val ≥ 3) := by
  omega

/-- Bit-count upper bound for read-2 MAJ_3 compression. -/
theorem read2_maj3_bits_le (n : Nat) : n / 2 ≤ n := by
  omega

#print axioms d_tight_symm
#print axioms d_tight_zero_left
#print axioms d_tight_zero_right
#print axioms d_tight_le_left
#print axioms d_tight_le_right
#print axioms maj3_fold_identity
#print axioms maj5_split_2_3_local_cross
#print axioms read2_maj3_bits_le

end YatesDPRefinements
