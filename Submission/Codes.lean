import Mathlib
import ChallengeDeps
import Submission.Abstract
import Submission.Savitch

/-!
# Configuration codes and the code graph

A code of width `m` is a function `Fin m → Sig M`; row `k` holds bit `k` of the input head
position, work cell `k`, the head mark, and (in row 0) the state.  `Edge` relates the codes of
two windowed configurations that are `Next`-related.  `GReach` becomes reflexive-transitive
closure of `Edge` from the code of the initial configuration, so Savitch's `RB` decides it at
depth `D = |Sig| * m`.
-/

open Filter
open scoped Asymptotics

namespace Submission.Codes

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Abs Submission.Sav

universe u
variable {α : Type u} [Fintype α]

instance instFintypeWork (M : ReadOnlyInputNTM α) : Fintype M.WorkSym := M.workFintype
instance instFintypeState (M : ReadOnlyInputNTM α) : Fintype M.State := M.stateFintype
instance instDecEqWork (M : ReadOnlyInputNTM α) : DecidableEq M.WorkSym := M.workDecEq
instance instDecEqState (M : ReadOnlyInputNTM α) : DecidableEq M.State := M.stateDecEq

/-- One row of a code: (input head bit, work symbol, head mark, state in row 0). -/
abbrev Sig (M : ReadOnlyInputNTM α) := Bool × M.WorkSym × Bool × Option M.State

abbrev Code (M : ReadOnlyInputNTM α) (m : ℕ) := Fin m → Sig M

def enc (M : ReadOnlyInputNTM α) (m : ℕ) (c : Config M) : Code M m := fun k =>
  (c.inputHead.testBit (k : ℕ), c.workTape (k : ℕ), decide (c.workHead = (k : ℕ)),
    if (k : ℕ) = 0 then some c.state else none)

theorem enc_inj (M : ReadOnlyInputNTM α) {m : ℕ} {c c' : Config M} (h : InG M m c)
    (h' : InG M m c') (e : enc M m c = enc M m c') : c = c' := by
  obtain ⟨hw, hp, hb⟩ := h
  obtain ⟨hw', hp', hb'⟩ := h'
  have ek : ∀ k : Fin m, enc M m c k = enc M m c' k := fun k => congrFun e k
  have e1 : ∀ k : Fin m, c.inputHead.testBit (k : ℕ) = c'.inputHead.testBit (k : ℕ) := fun k => by
    simpa [enc] using congrArg Prod.fst (ek k)
  have e2 : ∀ k : Fin m, c.workTape (k : ℕ) = c'.workTape (k : ℕ) := fun k => by
    simpa [enc] using congrArg (fun x => x.2.1) (ek k)
  have e3 : ∀ k : Fin m, (c.workHead = (k : ℕ)) = (c'.workHead = (k : ℕ)) := fun k => by
    have := congrArg (fun x => x.2.2.1) (ek k)
    simpa [enc] using this
  have e4 : c.state = c'.state := by
    have := congrArg (fun x => x.2.2.2) (ek ⟨0, by omega⟩)
    simpa [enc] using this
  have hp1 : c.inputHead = c'.inputHead := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < m
    · exact e1 ⟨i, hi⟩
    · push_neg at hi
      have h1 : c.inputHead < 2 ^ i := lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) hi)
      have h2 : c'.inputHead < 2 ^ i := lt_of_lt_of_le hp' (Nat.pow_le_pow_right (by norm_num) hi)
      rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]
  have hwh : c.workHead = c'.workHead := by
    have := e3 ⟨c.workHead, hw⟩
    exact (Eq.mp this rfl).symm
  have ht : c.workTape = c'.workTape := by
    funext i
    by_cases hi : i < m
    · exact e2 ⟨i, hi⟩
    · rw [hb i (by omega), hb' i (by omega)]
  rcases c with ⟨s, i, wh, wt⟩
  rcases c' with ⟨s', i', wh', wt'⟩
  dsimp only at e4 hp1 hwh ht
  subst e4 hp1 hwh ht
  rfl

/-- Edges of the code graph: both ends are codes of windowed configurations and the machine
steps from one to the other (with the input head inside the word, as in every reachable
configuration). -/
def Edge (M : ReadOnlyInputNTM α) (w : Word α) (m : ℕ) (u v : Code M m) : Prop :=
  ∃ c c', u = enc M m c ∧ v = enc M m c' ∧ c.inputHead ≤ w.length ∧ InG M m c ∧ InG M m c' ∧
    Next M w c c'

theorem greach_inG {M : ReadOnlyInputNTM α} {w : Word α} {m : ℕ} {c : Config M}
    (h : GReach M w m c) : InG M m c := by
  cases h with
  | init h => exact h
  | step _ _ h => exact h

theorem greach_imp_rtg (M : ReadOnlyInputNTM α) (w : Word α) (m : ℕ) {c : Config M}
    (h : GReach M w m c) :
    Relation.ReflTransGen (Edge M w m) (enc M m (initialConfig M)) (enc M m c) := by
  induction h with
  | init _ => exact Relation.ReflTransGen.refl
  | @step u v hu hn hv ih =>
    refine ih.tail ⟨u, v, rfl, rfl, ?_, greach_inG hu, hv, hn⟩
    obtain ⟨k, hk⟩ := reachable_of_greach M w hu
    exact inputHead_le M w hk (Nat.zero_le _)

theorem rtg_imp_greach (M : ReadOnlyInputNTM α) (w : Word α) {m : ℕ}
    (hi : InG M m (initialConfig M)) {x : Code M m}
    (h : Relation.ReflTransGen (Edge M w m) (enc M m (initialConfig M)) x) :
    ∃ c, x = enc M m c ∧ GReach M w m c := by
  induction h with
  | refl => exact ⟨_, rfl, GReach.init hi⟩
  | tail _ hxy ih =>
    obtain ⟨c, rfl, hc⟩ := ih
    obtain ⟨c1, c2, h1, h2, _, hc1, hc2, hn⟩ := hxy
    have := enc_inj M (greach_inG hc) hc1 h1
    subst this
    exact ⟨c2, h2, GReach.step hc hn hc2⟩

/-! ### Predicates read off a code -/

/-- Row 0 carries the accept state. -/
def AccCode (M : ReadOnlyInputNTM α) (m : ℕ) (x : Code M m) : Prop :=
  ∃ h : 0 < m, (x ⟨0, h⟩).2.2.2 = some M.accept

/-- The code of a window configuration with a successor outside the window. -/
def EscCode (M : ReadOnlyInputNTM α) (w : Word α) (m : ℕ) (x : Code M m) : Prop :=
  ∃ c, x = enc M m c ∧ InG M m c ∧ c.inputHead ≤ w.length ∧ ∃ v, Next M w c v ∧ ¬ InG M m v

theorem accCode_enc (M : ReadOnlyInputNTM α) {m : ℕ} {c : Config M} (h : InG M m c) :
    AccCode M m (enc M m c) ↔ c.state = M.accept := by
  have h0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) h.1
  simp [AccCode, enc, h0]

/-- The code graph decides acceptance inside the window. -/
theorem accept_iff_rtg (M : ReadOnlyInputNTM α) (w : Word α) {m : ℕ}
    (hi : InG M m (initialConfig M)) :
    (∃ c, GReach M w m c ∧ c.state = M.accept) ↔
      ∃ x, Relation.ReflTransGen (Edge M w m) (enc M m (initialConfig M)) x ∧ AccCode M m x := by
  constructor
  · rintro ⟨c, hc, hs⟩
    exact ⟨enc M m c, greach_imp_rtg M w m hc, (accCode_enc M (greach_inG hc)).2 hs⟩
  · rintro ⟨x, hx, ha⟩
    obtain ⟨c, rfl, hc⟩ := rtg_imp_greach M w hi hx
    exact ⟨c, hc, (accCode_enc M (greach_inG hc)).1 ha⟩

theorem esc_iff_rtg (M : ReadOnlyInputNTM α) (w : Word α) {m : ℕ}
    (hi : InG M m (initialConfig M)) :
    Esc M w m ↔
      ∃ x, Relation.ReflTransGen (Edge M w m) (enc M m (initialConfig M)) x ∧ EscCode M w m x := by
  constructor
  · rintro ⟨u, v, hu, hn, hv⟩
    refine ⟨enc M m u, greach_imp_rtg M w m hu, u, rfl, greach_inG hu, ?_, v, hn, hv⟩
    obtain ⟨k, hk⟩ := reachable_of_greach M w hu
    exact inputHead_le M w hk (Nat.zero_le _)
  · rintro ⟨x, hx, c1, rfl, hc1, _, v, hn, hv⟩
    obtain ⟨c, hce, hc⟩ := rtg_imp_greach M w hi hx
    have := enc_inj M (greach_inG hc) hc1 hce.symm
    subst this
    exact ⟨c, v, hc, hn, hv⟩

/-! ### Depth -/

/-- Recursion depth `D = |Sig| * m`: at least `log₂` of the number of codes. -/
noncomputable def depth (M : ReadOnlyInputNTM α) (m : ℕ) : ℕ := Fintype.card (Sig M) * m

theorem card_code_le (M : ReadOnlyInputNTM α) (m : ℕ) :
    Fintype.card (Code M m) ≤ 2 ^ depth M m := by
  have h1 : Fintype.card (Code M m) = Fintype.card (Sig M) ^ m := by
    simp [Code]
  have h2 : Fintype.card (Sig M) ≤ 2 ^ Fintype.card (Sig M) := (Nat.lt_two_pow_self).le
  rw [h1, depth, pow_mul]
  exact Nat.pow_le_pow_left h2 m

theorem accept_iff_RB (M : ReadOnlyInputNTM α) (w : Word α) {m : ℕ}
    (hi : InG M m (initialConfig M)) :
    (∃ c, GReach M w m c ∧ c.state = M.accept) ↔
      ∃ x, RB (Edge M w m) (depth M m) (enc M m (initialConfig M)) x ∧ AccCode M m x := by
  rw [accept_iff_rtg M w hi]
  exact exists_congr fun x => and_congr_left' (RB_iff_rtg _ (card_code_le M m) _ _).symm

theorem esc_iff_RB (M : ReadOnlyInputNTM α) (w : Word α) {m : ℕ}
    (hi : InG M m (initialConfig M)) :
    Esc M w m ↔
      ∃ x, RB (Edge M w m) (depth M m) (enc M m (initialConfig M)) x ∧ EscCode M w m x := by
  rw [esc_iff_rtg M w hi]
  exact exists_congr fun x => and_congr_left' (RB_iff_rtg _ (card_code_le M m) _ _).symm

end Submission.Codes
