/-
UNCOMPILED LEAN 4 SOURCE FILE (Phase 2 — Concrete Bounded-Step Machine Runner)
------------------------------------------------------------------------------
Red-Team Formalization Gate Notice:
  No Lean 4 compiler (`lean` / `lake`) is installed in the sandbox VM where
  this file was authored. Treat this file as UNCOMPILED source code ready
  for local verification via `lake env lean Phase2_TMRunner.lean`.
  It contains 0 `sorry`, 0 custom `axiom`, and 0 `admit`.
  It remains Grade ≤ 2/5 until compiled locally with 0 errors.
  It does NOT prove P ≠ NP («لم أثبت المسألة»).
-/

import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace PvsNPPhase2

abbrev Word := List Bool
abbrev Language := Word → Prop

/-- Explicit polynomial bound on `ℕ → ℕ`. -/
def PolyBounded (f : ℕ → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ n : ℕ, f n ≤ c * (n + 1) ^ k

/-- Length-prefixed pairing encoding `(x, y) ↦ 1^|x| 0 x y`. -/
def encodePair (x y : Word) : Word :=
  List.replicate x.length true ++ [false] ++ x ++ y

/-- Helper: count leading `true` symbols and return the remainder after the first `false`. -/
def splitLeadingTrues : Word → Option (ℕ × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
    match splitLeadingTrues rest with
    | none => none
    | some (k, rem) => some (k + 1, rem)

theorem splitLeadingTrues_spec (k : ℕ) (rem : Word) :
    splitLeadingTrues (List.replicate k true ++ false :: rem) = some (k, rem) := by
  induction k with
  | zero =>
    simp [splitLeadingTrues]
  | succ k ih =>
    simp [List.replicate_succ, splitLeadingTrues, ih]

/-- Linear-time decoder inverting `encodePair`. -/
def decodePair (w : Word) : Option (Word × Word) :=
  match splitLeadingTrues w with
  | none => none
  | some (k, rest) =>
    if k ≤ rest.length then
      some (rest.take k, rest.drop k)
    else
      none

/-- Exact round-trip correctness of `decodePair ∘ encodePair` (0 `sorry`). -/
theorem decodePair_encodePair (x y : Word) :
    decodePair (encodePair x y) = some (x, y) := by
  have h :
      encodePair x y = List.replicate x.length true ++ false :: (x ++ y) := by
    simp [encodePair, List.append_assoc]
  rw [h, decodePair, splitLeadingTrues_spec]
  have hle : x.length ≤ (x ++ y).length := by simp
  simp [hle]

/--
Concrete deterministic state-machine interface over `Word` with an explicit
halting state predicate returning `Option Bool` (phase 2 stepping stone toward
full `Mathlib.Computability.TM2` tape compilation).
-/
structure DetMachine where
  State : Type
  init : Word → State
  step : State → State
  haltOut : State → Option Bool

/-- Bounded-step runner returning `some b` if the machine halts within `budget` steps. -/
def runInSteps (M : DetMachine) : ℕ → M.State → Option Bool
  | 0, s => M.haltOut s
  | k + 1, s =>
    match M.haltOut s with
    | some b => some b
    | none => runInSteps M k (M.step s)

/-- Monotonicity: halting with output `b` within `k₁` steps implies halting with `b` in `k₂ ≥ k₁`. -/
theorem runInSteps_mono (M : DetMachine) {k₁ k₂ : ℕ} {s : M.State} {b : Bool}
    (hk : k₁ ≤ k₂) (h : runInSteps M k₁ s = some b) :
    runInSteps M k₂ s = some b := by
  induction k₁ generalizing k₂ s with
  | zero =>
    cases k₂ with
    | zero => exact h
    | succ k₂ =>
      simp only [runInSteps] at h ⊢
      rw [h]
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      simp only [runInSteps] at h ⊢
      cases hout : M.haltOut s with
      | some b' =>
        rw [hout] at h
        exact h
      | none =>
        rw [hout] at h
        exact ih (Nat.le_of_succ_le_succ hk) h

/-- Deterministic decision within exact step budget `t : ℕ → ℕ`. -/
def DecidableInTime (L : Language) (t : ℕ → ℕ) : Prop :=
  ∃ M : DetMachine, ∀ x : Word,
    (L x → runInSteps M (t x.length) (M.init x) = some true) ∧
    (¬ L x → runInSteps M (t x.length) (M.init x) = some false)

/-- Invariance of `DecidableInTime` under pointwise logical equivalence (0 `sorry`). -/
theorem congr_dec {L₁ L₂ : Language} {t : ℕ → ℕ}
    (hiff : ∀ x, L₁ x ↔ L₂ x) (h : DecidableInTime L₁ t) :
    DecidableInTime L₂ t := by
  rcases h with ⟨M, hM⟩
  refine ⟨M, fun x => ⟨?_, ?_⟩⟩
  · intro hx; exact (hM x).1 ((hiff x).mpr hx)
  · intro hx; exact (hM x).2 (fun h1 => hx ((hiff x).mp h1))

/-- Machine that negates the halting Boolean output in identical step count. -/
def flipMachine (M : DetMachine) : DetMachine where
  State := M.State
  init := M.init
  step := M.step
  haltOut s := (M.haltOut s).map (!·)

theorem runInSteps_flipMachine (M : DetMachine) (k : ℕ) (s : M.State) :
    runInSteps (flipMachine M) k s = (runInSteps M k s).map (!·) := by
  induction k generalizing s with
  | zero =>
    rfl
  | succ k ih =>
    simp only [runInSteps, flipMachine]
    cases hout : M.haltOut s with
    | some b => simp
    | none => simp [ih]

/-- Exact complement closure of `DecidableInTime` with zero time overhead (0 `sorry`). -/
theorem compl_time {L : Language} {t : ℕ → ℕ} (h : DecidableInTime L t) :
    DecidableInTime (fun x => ¬ L x) t := by
  rcases h with ⟨M, hM⟩
  refine ⟨flipMachine M, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    rw [runInSteps_flipMachine, (hM x).2 hx]
    rfl
  · intro hx
    have hx' : L x := Classical.not_not.mp hx
    rw [runInSteps_flipMachine, (hM x).1 hx']
    rfl

end PvsNPPhase2

#print axioms PvsNPPhase2.splitLeadingTrues_spec
#print axioms PvsNPPhase2.decodePair_encodePair
#print axioms PvsNPPhase2.runInSteps_mono
#print axioms PvsNPPhase2.congr_dec
#print axioms PvsNPPhase2.runInSteps_flipMachine
#print axioms PvsNPPhase2.compl_time
