/-
UNCOMPILED LEAN 4 SOURCE FILE (Phase 1 — P vs NP Structural Complexity Skeleton)
---------------------------------------------------------------------------------
Red-Team Formalization Gate Notice:
  No Lean 4 compiler (`lean` / `lake`) is installed in the sandbox VM where
  this file was authored. Treat this file as UNCOMPILED source code ready
  for local verification via `lake env lean PvsNPPhase1.lean`.
  It contains 0 `sorry`, 0 custom `axiom`, and 0 `admit`.
  It remains Grade ≤ 2/5 until compiled locally with 0 errors.
  It does NOT prove P ≠ NP («لم أثبت المسألة»).
-/

import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace PvsNPPhase1

/-- Binary alphabet words and decision languages. -/
abbrev Word := List Bool
abbrev Language := Word → Prop

/-- Explicit polynomial bound on `ℕ → ℕ` (avoids sign and cast pitfalls). -/
def PolyBounded (f : ℕ → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ n : ℕ, f n ≤ c * (n + 1) ^ k

/-- Length-prefixed pairing encoding for verifier inputs `(x, y)`. -/
def encodePair (x y : Word) : Word :=
  List.replicate x.length true ++ [false] ++ x ++ y

theorem length_encodePair (x y : Word) :
    (encodePair x y).length = 2 * x.length + 1 + y.length := by
  simp [encodePair, List.length_append, List.length_replicate]
  omega

/-- Helper: stripping a matching prefix of `true`s followed by `false` recovers lengths. -/
private theorem replicate_true_append_false_inj {a b : ℕ} {r₁ r₂ : Word}
    (h : List.replicate a true ++ false :: r₁ = List.replicate b true ++ false :: r₂) :
    a = b ∧ r₁ = r₂ := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.2⟩
    | succ b =>
      simp [List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero =>
      simp [List.replicate_succ] at h
    | succ b =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      obtain ⟨hab, hr⟩ := ih h.2
      exact ⟨congrArg Nat.succ hab, hr⟩

/-- Uniqueness of decoding for `encodePair` (0 `sorry`). -/
theorem encodePair_inj {x₁ y₁ x₂ y₂ : Word}
    (h : encodePair x₁ y₁ = encodePair x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h' :
      List.replicate x₁.length true ++ false :: (x₁ ++ y₁) =
      List.replicate x₂.length true ++ false :: (x₂ ++ y₂) := by
    simpa [encodePair, List.append_assoc] using h
  obtain ⟨hlen, happ⟩ := replicate_true_append_false_inj h'
  exact List.append_inj happ hlen

/--
Abstract resource-bounded deterministic computation model (Phase 1 interface).
Phase 2 instantiates this interface with `Mathlib.Computability.TM2` and an
explicit bounded-step runner.
-/
structure TimeModel where
  ComputableInTime : (Word → Word) → (ℕ → ℕ) → Prop
  DecidableInTime  : Language → (ℕ → ℕ) → Prop
  congr_dec : ∀ {L₁ L₂ t}, (∀ x, L₁ x ↔ L₂ x) → DecidableInTime L₁ t → DecidableInTime L₂ t
  comp_time : ∀ {f g tf tg},
    ComputableInTime f tf → ComputableInTime g tg →
    ∃ t, (PolyBounded tf → PolyBounded tg → PolyBounded t) ∧
      ComputableInTime (g ∘ f) t
  pullback_time : ∀ {f L tf tL},
    ComputableInTime f tf → DecidableInTime L tL →
    ∃ t, (PolyBounded tf → PolyBounded tL → PolyBounded t) ∧
      DecidableInTime (fun x => L (f x)) t
  compl_time : ∀ {L t},
    DecidableInTime L t → DecidableInTime (fun x => ¬ L x) t
  ignore_witness : ∀ {L t},
    DecidableInTime L t →
    ∃ t', (PolyBounded t → PolyBounded t') ∧
      DecidableInTime (fun p => ∃ x y, p = encodePair x y ∧ L x) t'

def FP (M : TimeModel) (f : Word → Word) : Prop :=
  ∃ t, PolyBounded t ∧ M.ComputableInTime f t

def ClassP (M : TimeModel) (L : Language) : Prop :=
  ∃ t, PolyBounded t ∧ M.DecidableInTime L t

/-- Verifier definition of `NP` with explicit witness-length bound `y.length ≤ p x.length`. -/
def ClassNP (M : TimeModel) (L : Language) : Prop :=
  ∃ (p q : ℕ → ℕ) (V : Language),
    PolyBounded p ∧
    PolyBounded q ∧
    M.DecidableInTime V q ∧
    ∀ x, L x ↔ ∃ y : Word, y.length ≤ p x.length ∧ V (encodePair x y)

def ClassCoNP (M : TimeModel) (L : Language) : Prop :=
  ClassNP M (fun x => ¬ L x)

/-- Karp (many-one polynomial-time) reduction `A ≤_m^p B`. -/
def KarpRed (M : TimeModel) (A B : Language) : Prop :=
  ∃ f : Word → Word, FP M f ∧ ∀ x, A x ↔ B (f x)

/-- Transitivity of Karp reductions (0 `sorry`). -/
theorem KarpRed.trans {M : TimeModel} {A B C : Language}
    (hAB : KarpRed M A B) (hBC : KarpRed M B C) : KarpRed M A C := by
  rcases hAB with ⟨f, ⟨tf, htf, hf⟩, hredAB⟩
  rcases hBC with ⟨g, ⟨tg, htg, hg⟩, hredBC⟩
  rcases M.comp_time hf hg with ⟨t, ht_poly, hgf⟩
  exact ⟨g ∘ f, ⟨t, ht_poly htf htg, hgf⟩, fun x => (hredAB x).trans (hredBC (f x))⟩

/-- Closure of `P` under Karp reductions (0 `sorry`, uses `congr_dec`). -/
theorem ClassP.of_karpRed {M : TimeModel} {A B : Language}
    (hred : KarpRed M A B) (hB : ClassP M B) : ClassP M A := by
  rcases hred with ⟨f, ⟨tf, htf, hf⟩, hAB⟩
  rcases hB with ⟨tB, htB, hdecB⟩
  rcases M.pullback_time hf hdecB with ⟨t, ht_poly, hdec⟩
  exact ⟨t, ht_poly htf htB, M.congr_dec (fun x => (hAB x).symm) hdec⟩

/-- Closure of `P` under complementation (0 `sorry`). -/
theorem ClassP.compl {M : TimeModel} {L : Language} (hL : ClassP M L) :
    ClassP M (fun x => ¬ L x) := by
  rcases hL with ⟨t, ht, hdec⟩
  exact ⟨t, ht, M.compl_time hdec⟩

def NPHard (M : TimeModel) (B : Language) : Prop :=
  ∀ A, ClassNP M A → KarpRed M A B

def NPComplete (M : TimeModel) (B : Language) : Prop :=
  ClassNP M B ∧ NPHard M B

/-- Inclusion `P ⊆ NP` using an empty-witness verifier (`p n = 0`) (0 `sorry`). -/
theorem P_subset_NP (M : TimeModel) {L : Language} (hL : ClassP M L) :
    ClassNP M L := by
  rcases hL with ⟨t, ht, hdec⟩
  rcases M.ignore_witness hdec with ⟨t', ht'_poly, hV⟩
  refine ⟨fun _ => 0, t', (fun p => ∃ x y, p = encodePair x y ∧ L x), ?_, ht'_poly ht, hV, ?_⟩
  · exact ⟨0, 0, fun _ => by simp⟩
  · intro x
    constructor
    · intro hx
      exact ⟨[], by simp, x, [], rfl, hx⟩
    · rintro ⟨y, -, x', y', heq, hx'⟩
      have ⟨hxeq, _⟩ := encodePair_inj heq
      subst hxeq
      exact hx'

/-- Implication `P = NP ⇒ NP = coNP` (0 `sorry`). -/
theorem P_eq_NP_imp_NP_eq_coNP (M : TimeModel)
    (hPN : ∀ L, ClassP M L ↔ ClassNP M L) :
    ∀ L, ClassNP M L ↔ ClassCoNP M L := by
  intro L
  constructor
  · intro hNP
    have hP : ClassP M L := (hPN L).mpr hNP
    exact (hPN (fun x => ¬ L x)).mp (ClassP.compl hP)
  · intro hcoNP
    have hPcompl : ClassP M (fun x => ¬ L x) := (hPN (fun x => ¬ L x)).mpr hcoNP
    rcases ClassP.compl hPcompl with ⟨t, ht, hdec_nn⟩
    have hP : ClassP M L := ⟨t, ht, M.congr_dec (fun _ => Classical.not_not) hdec_nn⟩
    exact (hPN L).mp hP

/-- Core Cantor diagonalization lemma (0 `sorry`). -/
theorem no_fixed_diag {α : Type*} (eval : α → α → Bool) (D : α → Bool)
    (hdiag : ∀ x, D x = !(eval x x)) :
    ¬ ∃ e : α, ∀ x, eval e x = D x := by
  rintro ⟨e, he⟩
  have h1 : eval e e = D e := he e
  have h2 : D e = !(eval e e) := hdiag e
  rw [h2] at h1
  cases hval : eval e e <;> simp [hval] at h1

/--
Refined abstract Time Hierarchy skeleton with single-step monotone simulation
budget `simBudget : ℕ → ℕ` (eliminating the pointwise dominance caveat).
-/
structure TimeHierarchySkeleton where
  Code : Type
  eval : Code → Word → Bool
  steps : Code → Word → ℕ
  decode : Word → Code
  has_long_code : ∀ (c : Code) (N : ℕ), ∃ x : Word, N ≤ x.length ∧ decode x = c
  simBudget : ℕ → ℕ
  simBudget_mono : Monotone simBudget
  diag : (ℕ → ℕ) → Word → Bool
  diag_spec : ∀ (g : ℕ → ℕ) (x : Word),
    simBudget (steps (decode x) x) ≤ g x.length →
    diag g x = !(eval (decode x) x)

/-- Abstract strict Time Hierarchy separation theorem (0 `sorry`). -/
theorem time_hierarchy_abstract (H : TimeHierarchySkeleton)
    {f g : ℕ → ℕ}
    (hdom : ∃ N : ℕ, ∀ n ≥ N, H.simBudget (f n) ≤ g n) :
    ¬ ∃ c : H.Code, (∀ x, H.eval c x = H.diag g x) ∧ (∀ x, H.steps c x ≤ f x.length) := by
  rintro ⟨c, heval, hsteps⟩
  rcases hdom with ⟨N, hN⟩
  rcases H.has_long_code c N with ⟨x, hlen, hdec⟩
  have hbud : H.simBudget (H.steps (H.decode x) x) ≤ g x.length := by
    rw [hdec]
    exact (H.simBudget_mono (hsteps x)).trans (hN x.length hlen)
  have hflip := H.diag_spec g x hbud
  rw [hdec] at hflip
  have heq := heval x
  rw [hflip] at heq
  cases hval : H.eval c x <;> simp [hval] at heq

end PvsNPPhase1

#print axioms PvsNPPhase1.length_encodePair
#print axioms PvsNPPhase1.encodePair_inj
#print axioms PvsNPPhase1.KarpRed.trans
#print axioms PvsNPPhase1.ClassP.of_karpRed
#print axioms PvsNPPhase1.ClassP.compl
#print axioms PvsNPPhase1.P_subset_NP
#print axioms PvsNPPhase1.P_eq_NP_imp_NP_eq_coNP
#print axioms PvsNPPhase1.no_fixed_diag
#print axioms PvsNPPhase1.time_hierarchy_abstract
