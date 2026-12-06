import Mathlib
import ChallengeDeps
import Submission.EdgeMath2

/-!
# The scan graph equals the code graph on reachable codes

With the decisions `edgeFin`, `escFin` the program `specOf` explores the graph `Eb`; started at the
code of the initial configuration it only sees the codes of reachable configurations, where `Eb`
agrees with `Edge`.  Hence the program's accept and escape answers are those of `GReach`/`Esc`.
-/

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Codes Submission.Abs Submission.Prog

universe u
variable {α : Type u} [Fintype α] {M : ReadOnlyInputNTM α} {m : ℕ}

noncomputable section

open Classical

def edgeOps : Ops M := opsOf edgeFin escFin

theorem next_inputHead_le (w : Word α) {c c' : Config M} (h : Next M w c c')
    (hc : c.inputHead ≤ w.length) : c'.inputHead ≤ w.length := by
  rcases h with ⟨_, rfl⟩ | ⟨_, ch, _, rfl⟩
  · exact hc
  · exact moveInputHead_le _ _ _ hc

theorem Eb_enc (w : Word α) (hm : 2 ≤ m) {c : Config M} (hc : InG M m c)
    (hcn : c.inputHead ≤ w.length) (v : Code M m) :
    (edgeOps (M := M)).Eb w m (enc M m c) v = true ↔
      ∃ c', v = enc M m c' ∧ InG M m c' ∧ Next M w c c' := by
  show edgeFin (scanSeq (encA (inputSymbol w (numOf (enc M m c)))) (enc M m c) v m) = true ↔ _
  rw [numOf_enc hc]
  unfold edgeFin
  rw [decide_eq_true_eq]
  exact edge_iff w hm hc hcn v

theorem escF_enc (w : Word α) (hm : 2 ≤ m) {c : Config M} (hc : InG M m c)
    (hcn : c.inputHead ≤ w.length) :
    (edgeOps (M := M)).escF w m (enc M m c) = true ↔ ∃ v', Next M w c v' ∧ ¬ InG M m v' := by
  show escFin (scanSeq (encA (inputSymbol w (numOf (enc M m c)))) (enc M m c) (enc M m c) m) = true ↔ _
  rw [numOf_enc hc]
  unfold escFin
  rw [decide_eq_true_eq]
  exact esc_iff w hm hc hcn

theorem rtg_Eb_iff (w : Word α) (hm : 2 ≤ m) {c0 : Config M} (hc0 : InG M m c0)
    (hn0 : c0.inputHead ≤ w.length) (x : Code M m) :
    Relation.ReflTransGen (fun a b => (edgeOps (M := M)).Eb w m a b = true) (enc M m c0) x ↔
      Relation.ReflTransGen (Edge M w m) (enc M m c0) x := by
  constructor
  · intro h
    have key : (∃ c, x = enc M m c ∧ InG M m c ∧ c.inputHead ≤ w.length) ∧
        Relation.ReflTransGen (Edge M w m) (enc M m c0) x := by
      induction h with
      | refl => exact ⟨⟨c0, rfl, hc0, hn0⟩, Relation.ReflTransGen.refl⟩
      | tail _ hbc ih =>
        obtain ⟨⟨c, rfl, hc, hcn⟩, hr⟩ := ih
        obtain ⟨c', hv, hinG, hN⟩ := (Eb_enc w hm hc hcn _).1 hbc
        exact ⟨⟨c', hv, hinG, next_inputHead_le w hN hcn⟩,
          hr.tail ⟨c, c', rfl, hv, hcn, hc, hinG, hN⟩⟩
    exact key.2
  · intro h
    have key : (∃ c, x = enc M m c ∧ InG M m c ∧ c.inputHead ≤ w.length) ∧
        Relation.ReflTransGen (fun a b => (edgeOps (M := M)).Eb w m a b = true) (enc M m c0) x := by
      induction h with
      | refl => exact ⟨⟨c0, rfl, hc0, hn0⟩, Relation.ReflTransGen.refl⟩
      | tail _ hbc ih =>
        obtain ⟨⟨c, rfl, hc, hcn⟩, hr⟩ := ih
        obtain ⟨c1, c', e1, hv, h1, h2, hinG, hN⟩ := hbc
        have := enc_inj M hc h2 e1
        subst this
        exact ⟨⟨c', hv, hinG, next_inputHead_le w hN hcn⟩,
          hr.tail ((Eb_enc w hm hc hcn _).2 ⟨c', hv, hinG, hN⟩)⟩
    exact key.2

theorem card_code_le_D (M : ReadOnlyInputNTM α) (m : ℕ) :
    Fintype.card (Code M m) ≤ 2 ^ ((m + 1) * kS M - 2) := by
  refine (card_code_le M m).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have := kS_two M
  unfold depth
  show kS M * m ≤ (m + 1) * kS M - 2
  have h2 : 2 ≤ kS M := this
  nlinarith [Nat.sub_add_cancel (show 2 ≤ (m + 1) * kS M by nlinarith)]

theorem spec_acc (w : Word α) (hm : 2 ≤ m) (hi : InG M m (initialConfig M)) :
    (∃ x, (specOf (edgeOps (M := M)) w m (enc M m (initialConfig M))).rb
        (specOf (edgeOps (M := M)) w m (enc M m (initialConfig M))).D
        (enc M m (initialConfig M)) x ∧
      (specOf (edgeOps (M := M)) w m (enc M m (initialConfig M))).accF x = true) ↔
    ∃ c, GReach M w m c ∧ c.state = M.accept := by
  rw [accept_iff_rtg M w hi]
  refine exists_congr fun x => ?_
  have h0 : (initialConfig M).inputHead ≤ w.length := Nat.zero_le _
  show (Submission.Sav.RB (fun a b => (edgeOps (M := M)).Eb w m a b = true) ((m + 1) * kS M - 2) _ x ∧
      decide (AccCode M m x) = true) ↔ _
  rw [Submission.Sav.RB_iff_rtg _ (card_code_le_D M m), rtg_Eb_iff w hm hi h0, decide_eq_true_eq]

theorem spec_esc (w : Word α) (hm : 2 ≤ m) (hi : InG M m (initialConfig M)) :
    (∃ x, (specOf (edgeOps (M := M)) w m (enc M m (initialConfig M))).rb
        (specOf (edgeOps (M := M)) w m (enc M m (initialConfig M))).D
        (enc M m (initialConfig M)) x ∧
      (specOf (edgeOps (M := M)) w m (enc M m (initialConfig M))).escF x = true) ↔
    Esc M w m := by
  rw [esc_iff_rtg M w hi]
  have h0 : (initialConfig M).inputHead ≤ w.length := Nat.zero_le _
  refine exists_congr fun x => ?_
  show (Submission.Sav.RB (fun a b => (edgeOps (M := M)).Eb w m a b = true) ((m + 1) * kS M - 2) _ x ∧
      (edgeOps (M := M)).escF w m x = true) ↔ _
  rw [Submission.Sav.RB_iff_rtg _ (card_code_le_D M m), rtg_Eb_iff w hm hi h0]
  constructor
  · rintro ⟨hr, hesc⟩
    refine ⟨hr, ?_⟩
    obtain ⟨c, rfl, hc⟩ := rtg_imp_greach M w hi hr
    have hcn : c.inputHead ≤ w.length := by
      obtain ⟨k, hk⟩ := reachable_of_greach M w hc
      exact inputHead_le M w hk (Nat.zero_le _)
    exact ⟨c, rfl, greach_inG hc, hcn, (escF_enc w hm (greach_inG hc) hcn).1 hesc⟩
  · rintro ⟨hr, c1, rfl, hc1, hcn, hesc⟩
    exact ⟨hr, (escF_enc w hm hc1 hcn).2 hesc⟩

end

end Submission.Tape
