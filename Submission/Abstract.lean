import Mathlib
import ChallengeDeps

/-!
# Abstract layer for Savitch on the benchmark's machines

Window `G_m`: configurations with `workHead < m`, `inputHead < 2^m`, blank tape from `m` on.
A machine that tries `m = 1, 2, ...` and stops at the first window without an *escape* (a
window-reachable configuration with a successor outside the window) decides the language by
window-reachability of an accepting configuration.
-/

open Filter
open scoped Asymptotics

namespace Submission.Abs

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared

universe u
variable {α : Type u} [Fintype α]

/-! ### Facts about `ReachesIn` -/

theorem reachesIn_snoc (M : ReadOnlyInputNTM α) (w : Word α) {k : ℕ} {c₀ c₁ c₂ : Config M}
    (h : ReachesIn M w k c₀ c₁) (hn : Next M w c₁ c₂) : ReachesIn M w (k + 1) c₀ c₂ := by
  induction h with
  | zero c => exact ReachesIn.succ hn (ReachesIn.zero _)
  | succ h1 _ ih => exact ReachesIn.succ h1 (ih hn)

theorem reachesIn_add (M : ReadOnlyInputNTM α) (w : Word α) {a b : ℕ} {c₀ c₂ : Config M}
    (h : ReachesIn M w (a + b) c₀ c₂) :
    ∃ c₁, ReachesIn M w a c₀ c₁ ∧ ReachesIn M w b c₁ c₂ := by
  induction a generalizing c₀ with
  | zero => exact ⟨c₀, ReachesIn.zero _, by simpa using h⟩
  | succ a ih =>
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e] at h
    cases h with
    | succ hn h' =>
      obtain ⟨c₁, h1, h2⟩ := ih h'
      exact ⟨c₁, ReachesIn.succ hn h1, h2⟩

theorem reachesIn_append (M : ReadOnlyInputNTM α) (w : Word α) {a b : ℕ} {c₀ c₁ c₂ : Config M}
    (h1 : ReachesIn M w a c₀ c₁) (h2 : ReachesIn M w b c₁ c₂) :
    ReachesIn M w (a + b) c₀ c₂ := by
  induction h1 with
  | zero _ => simpa using h2
  | succ hn _ ih =>
    rw [Nat.add_right_comm]
    exact ReachesIn.succ hn (ih h2)

theorem halting_stable (M : ReadOnlyInputNTM α) (w : Word α) {c c' : Config M} {j : ℕ}
    (hh : IsHalting M c.state) (h : ReachesIn M w j c c') : c' = c := by
  induction h with
  | zero _ => rfl
  | succ hn _ ih =>
    rcases hn with ⟨_, rfl⟩ | ⟨hn', _⟩
    · exact ih hh
    · exact absurd hh hn'

theorem halting_self (M : ReadOnlyInputNTM α) (w : Word α) {c : Config M}
    (hh : IsHalting M c.state) (j : ℕ) : ReachesIn M w j c c := by
  induction j with
  | zero => exact ReachesIn.zero _
  | succ j ih => exact ReachesIn.succ (Or.inl ⟨hh, rfl⟩) ih

theorem reach_eq_of_ge (M : ReadOnlyInputNTM α) (w : Word α) {T k : ℕ} {c₀ d : Config M}
    (hT : ∀ c, ReachesIn M w T c₀ c → IsHalting M c.state)
    (hk : T ≤ k) (h : ReachesIn M w k c₀ d) : ReachesIn M w T c₀ d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨c₁, h1, h2⟩ := reachesIn_add M w h
  have e := halting_stable M w (hT c₁ h1) h2
  rw [e]
  exact h1

theorem moveInputHead_le (n p : ℕ) (m : Move) (hp : p ≤ n) : moveInputHead n p m ≤ n := by
  cases m with
  | left => exact (Nat.pred_le _).trans hp
  | stay => exact hp
  | right => exact Nat.min_le_right _ _

theorem inputHead_le (M : ReadOnlyInputNTM α) (w : Word α) {k : ℕ} {c₀ c : Config M}
    (h : ReachesIn M w k c₀ c) (h0 : c₀.inputHead ≤ w.length) : c.inputHead ≤ w.length := by
  induction h with
  | zero _ => exact h0
  | succ hn _ ih =>
    apply ih
    rcases hn with ⟨_, rfl⟩ | ⟨_, ch, _, rfl⟩
    · exact h0
    · exact moveInputHead_le _ _ _ h0

/-! ### Windows and escapes -/

def Reachable (M : ReadOnlyInputNTM α) (w : Word α) (c : Config M) : Prop :=
  ∃ k, ReachesIn M w k (initialConfig M) c

def InG (M : ReadOnlyInputNTM α) (m : ℕ) (c : Config M) : Prop :=
  c.workHead < m ∧ c.inputHead < 2 ^ m ∧ ∀ i, m ≤ i → c.workTape i = M.blank

inductive GReach (M : ReadOnlyInputNTM α) (w : Word α) (m : ℕ) : Config M → Prop
  | init : InG M m (initialConfig M) → GReach M w m (initialConfig M)
  | step {u v : Config M} : GReach M w m u → Next M w u v → InG M m v → GReach M w m v

def Esc (M : ReadOnlyInputNTM α) (w : Word α) (m : ℕ) : Prop :=
  ∃ u v, GReach M w m u ∧ Next M w u v ∧ ¬ InG M m v

theorem reachable_of_greach (M : ReadOnlyInputNTM α) (w : Word α) {m : ℕ} {c : Config M}
    (h : GReach M w m c) : Reachable M w c := by
  induction h with
  | init _ => exact ⟨0, ReachesIn.zero _⟩
  | step _ hn _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, reachesIn_snoc M w hk hn⟩

theorem greach_of_reachesIn (M : ReadOnlyInputNTM α) (w : Word α) {m : ℕ}
    (hne : ¬ Esc M w m) {k : ℕ} {c₀ c : Config M} (h : ReachesIn M w k c₀ c)
    (h0 : GReach M w m c₀) : GReach M w m c := by
  induction h with
  | zero _ => exact h0
  | succ hn _ ih =>
    apply ih
    rename_i c₀' c₁' _ _
    refine GReach.step h0 hn ?_
    by_contra hv
    exact hne ⟨c₀', c₁', h0, hn, hv⟩

theorem reachable_iff_greach (M : ReadOnlyInputNTM α) (w : Word α) {m : ℕ}
    (hi : InG M m (initialConfig M)) (hne : ¬ Esc M w m) (c : Config M) :
    Reachable M w c ↔ GReach M w m c :=
  ⟨fun ⟨_, hk⟩ => greach_of_reachesIn M w hne hk (GReach.init hi),
   reachable_of_greach M w⟩

theorem not_esc_of_inG (M : ReadOnlyInputNTM α) (w : Word α) {m : ℕ}
    (h : ∀ c, Reachable M w c → InG M m c) : ¬ Esc M w m := by
  rintro ⟨u, v, hu, hn, hv⟩
  obtain ⟨k, hk⟩ := reachable_of_greach M w hu
  exact hv (h v ⟨k + 1, reachesIn_snoc M w hk hn⟩)

/-! ### What `DecidesInSpace` gives -/

theorem space_of_decides (M : ReadOnlyInputNTM α) {A : Set (Word α)} {S : ℕ → ℕ}
    (hdec : DecidesInSpace M A S) (w : Word α) (c : Config M) (hc : Reachable M w c) :
    ConfigUsesSpace M c (S w.length) ∧ c.inputHead ≤ w.length := by
  obtain ⟨T, h1, h2, _⟩ := hdec w
  obtain ⟨k, hk⟩ := hc
  refine ⟨?_, inputHead_le M w hk (Nat.zero_le _)⟩
  by_cases hkT : k ≤ T
  · exact h1 k hkT c hk
  · exact h1 T le_rfl c (reach_eq_of_ge M w h2 (by omega) hk)

/-- Every window at least `max (S n) (log₂ n + 1)` wide contains all reachable configurations. -/
theorem inG_of_wide (M : ReadOnlyInputNTM α) {A : Set (Word α)} {S : ℕ → ℕ}
    (hdec : DecidesInSpace M A S) (w : Word α) {m : ℕ}
    (hm1 : S w.length ≤ m) (hm2 : Nat.log 2 w.length + 1 ≤ m) (c : Config M)
    (hc : Reachable M w c) : InG M m c := by
  obtain ⟨⟨hh, hb⟩, hi⟩ := space_of_decides M hdec w c hc
  refine ⟨lt_of_lt_of_le hh hm1, ?_, fun i hi' => hb i (hm1.trans hi')⟩
  have : w.length < 2 ^ (Nat.log 2 w.length + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  exact lt_of_le_of_lt hi (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hm2))

theorem inG_init (M : ReadOnlyInputNTM α) {m : ℕ} (hm : 1 ≤ m) : InG M m (initialConfig M) :=
  ⟨hm, by simp [initialConfig], fun i _ => rfl⟩

theorem accept_iff_greach (M : ReadOnlyInputNTM α) {A : Set (Word α)} {S : ℕ → ℕ}
    (hdec : DecidesInSpace M A S) (w : Word α) {m : ℕ} (hi : InG M m (initialConfig M))
    (hne : ¬ Esc M w m) :
    w ∈ A ↔ ∃ c, GReach M w m c ∧ c.state = M.accept := by
  obtain ⟨T, _, h2, h3⟩ := hdec w
  rw [h3]
  constructor
  · rintro ⟨c, hc, hca⟩
    exact ⟨c, (reachable_iff_greach M w hi hne c).1 ⟨T, hc⟩, hca⟩
  · rintro ⟨c, hc, hca⟩
    obtain ⟨k, hk⟩ := reachable_of_greach M w hc
    have hh : IsHalting M c.state := Or.inl hca
    by_cases hkT : k ≤ T
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkT
      exact ⟨c, reachesIn_append M w hk (halting_self M w hh j), hca⟩
    · exact ⟨c, reach_eq_of_ge M w h2 (by omega) hk, hca⟩

end Submission.Abs
