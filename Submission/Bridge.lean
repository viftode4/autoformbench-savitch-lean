import Mathlib
import ChallengeDeps
import Submission.Abstract

/-!
# Bridge: deterministic machines from a transition function

A deterministic machine is given by finite `Q`, `Γ` and a function `δ`.  Its `ReadOnlyInputNTM`
has the singleton `{δ q a g}` as its step set, so `ReachesIn` is iteration of one function
`stepFn`.  This file proves that, and the one-step facts the machine layer needs
(head moves by at most one, only the cell under the head changes, the wall lemma).
-/

open Filter
open scoped Asymptotics

namespace Submission.Bridge

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared

universe u
variable {α : Type u} [Fintype α]

/-- A deterministic machine: finite control, finite work alphabet, one transition function. -/
structure Det (α : Type u) [Fintype α] where
  Q : Type
  Γ : Type
  [fQ : Fintype Q]
  [fΓ : Fintype Γ]
  [dQ : DecidableEq Q]
  [dΓ : DecidableEq Γ]
  blank : Γ
  start : Q
  acc : Q
  rej : Q
  acc_ne_rej : acc ≠ rej
  δ : Q → Option α → Γ → StepChoice Q Γ

def Det.toNTM (D : Det α) : ReadOnlyInputNTM α where
  State := D.Q
  WorkSym := D.Γ
  stateFintype := D.fQ
  workFintype := D.fΓ
  stateDecEq := D.dQ
  workDecEq := D.dΓ
  blank := D.blank
  start := D.start
  accept := D.acc
  reject := D.rej
  accept_ne_reject := D.acc_ne_rej
  step q a g := {D.δ q a g}
  step_total q a g _ _ := ⟨_, Finset.mem_singleton_self _⟩

theorem Det.isDeterministic (D : Det α) : IsDeterministic D.toNTM := by
  intro q a γ
  show ({D.δ q a γ} : Finset (StepChoice D.Q D.Γ)).card ≤ 1
  simp

open scoped Classical in
/-- One step of the machine; halting configurations are fixed points. -/
noncomputable def Det.stepFn (D : Det α) (w : Word α) (c : Config D.toNTM) : Config D.toNTM :=
  if IsHalting D.toNTM c.state then c
  else applyChoice D.toNTM w c (D.δ c.state (inputSymbol w c.inputHead) (c.workTape c.workHead))

theorem next_iff (D : Det α) (w : Word α) (c c' : Config D.toNTM) :
    Next D.toNTM w c c' ↔ c' = D.stepFn w c := by
  unfold Next Det.stepFn
  by_cases h : IsHalting D.toNTM c.state
  · rw [if_pos h]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨h', _⟩)
      · rfl
      · exact absurd h h'
    · rintro rfl
      exact Or.inl ⟨h, rfl⟩
  · rw [if_neg h]
    constructor
    · rintro (⟨h', _⟩ | ⟨_, ch, hch, rfl⟩)
      · exact absurd h' h
      · have e : ch = D.δ c.state (inputSymbol w c.inputHead) (c.workTape c.workHead) :=
          Finset.mem_singleton.1 hch
        rw [e]
    · rintro rfl
      exact Or.inr ⟨h, _, Finset.mem_singleton_self _, rfl⟩

theorem reachesIn_iff (D : Det α) (w : Word α) (k : ℕ) (c c' : Config D.toNTM) :
    ReachesIn D.toNTM w k c c' ↔ c' = (D.stepFn w)^[k] c := by
  induction k generalizing c with
  | zero =>
    constructor
    · intro h
      cases h
      rfl
    · rintro rfl
      exact ReachesIn.zero _
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    constructor
    · intro h
      cases h with
      | succ hn h' =>
        obtain rfl := (next_iff D w _ _).1 hn
        exact (ih _).1 h'
    · intro h
      exact ReachesIn.succ ((next_iff D w _ _).2 rfl) ((ih _).2 h)

theorem stepFn_halting (D : Det α) (w : Word α) {c : Config D.toNTM}
    (h : IsHalting D.toNTM c.state) : D.stepFn w c = c := by
  unfold Det.stepFn
  rw [if_pos h]

theorem iterate_halting (D : Det α) (w : Word α) {c : Config D.toNTM}
    (h : IsHalting D.toNTM c.state) (k : ℕ) : (D.stepFn w)^[k] c = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, stepFn_halting D w h, ih]

theorem stepFn_nonhalting (D : Det α) (w : Word α) {c : Config D.toNTM}
    (h : ¬ IsHalting D.toNTM c.state) :
    D.stepFn w c = applyChoice D.toNTM w c
      (D.δ c.state (inputSymbol w c.inputHead) (c.workTape c.workHead)) := by
  unfold Det.stepFn
  rw [if_neg h]

/-- Space accounting: decide in space `S` once every run prefix fits in `S`. -/
theorem decidesInSpace_of_iter (D : Det α) {A : Set (Word α)} {S : ℕ → ℕ}
    (h : ∀ w : Word α, ∃ T : ℕ,
      (∀ k, k ≤ T →
        ConfigUsesSpace D.toNTM ((D.stepFn w)^[k] (initialConfig D.toNTM)) (S w.length)) ∧
      IsHalting D.toNTM ((D.stepFn w)^[T] (initialConfig D.toNTM)).state ∧
      (w ∈ A ↔ ((D.stepFn w)^[T] (initialConfig D.toNTM)).state = D.acc)) :
    DecidesInSpace D.toNTM A S := by
  intro w
  obtain ⟨T, h1, h2, h3⟩ := h w
  refine ⟨T, ?_, ?_, ?_⟩
  · intro k hk c hc
    rw [(reachesIn_iff D w k _ _).1 hc]
    exact h1 k hk
  · intro c hc
    rw [(reachesIn_iff D w T _ _).1 hc]
    exact h2
  · rw [h3]
    constructor
    · intro hs
      exact ⟨_, (reachesIn_iff D w T _ _).2 rfl, hs⟩
    · rintro ⟨c, hc, hs⟩
      rw [(reachesIn_iff D w T _ _).1 hc] at hs
      exact hs

/-! ### One-step facts -/

theorem moveWorkHead_le (p : ℕ) (m : Move) : moveWorkHead p m ≤ p + 1 := by
  cases m <;> simp [moveWorkHead] <;> omega

/-- Only the cell under the head is written. -/
theorem stepFn_tape (D : Det α) (w : Word α) (c : Config D.toNTM) (i : ℕ)
    (hi : i ≠ c.workHead) : (D.stepFn w c).workTape i = c.workTape i := by
  by_cases h : IsHalting D.toNTM c.state
  · rw [stepFn_halting D w h]
  · rw [stepFn_nonhalting D w h]
    simp [applyChoice, hi]

theorem stepFn_workHead_le (D : Det α) (w : Word α) (c : Config D.toNTM) :
    (D.stepFn w c).workHead ≤ c.workHead + 1 := by
  by_cases h : IsHalting D.toNTM c.state
  · rw [stepFn_halting D w h]; omega
  · rw [stepFn_nonhalting D w h]
    exact moveWorkHead_le _ _

/-- Wall lemma: a step that never moves right from the last cell `s - 1` keeps space `s`. -/
theorem usesSpace_stepFn (D : Det α) (w : Word α) {c : Config D.toNTM} {s : ℕ}
    (hc : ConfigUsesSpace D.toNTM c s)
    (hwall : ¬ IsHalting D.toNTM c.state → c.workHead + 1 = s →
      (D.δ c.state (inputSymbol w c.inputHead) (c.workTape c.workHead)).workMove ≠ Move.right) :
    ConfigUsesSpace D.toNTM (D.stepFn w c) s := by
  by_cases h : IsHalting D.toNTM c.state
  · rw [stepFn_halting D w h]; exact hc
  · rw [stepFn_nonhalting D w h]
    obtain ⟨hh, hb⟩ := hc
    refine ⟨?_, ?_⟩
    · show moveWorkHead c.workHead _ < s
      generalize hm : (D.δ c.state (inputSymbol w c.inputHead) (c.workTape c.workHead)).workMove = mv
      have hw := hwall h
      rw [hm] at hw
      cases mv with
      | left => simp [moveWorkHead]; omega
      | stay => simpa [moveWorkHead] using hh
      | right =>
        simp only [moveWorkHead]
        by_contra hcon
        exact hw (by omega) rfl
    · intro i hi
      simp only [applyChoice]
      rw [if_neg (by omega)]
      exact hb i hi

end Submission.Bridge
