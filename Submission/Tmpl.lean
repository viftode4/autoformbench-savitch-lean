import Mathlib
import ChallengeDeps
import Submission.Root

/-!
# The template block

The template of width `m` is the block of the frame `⟨init, init, init, false⟩` at the last level
`(m+1) * kS - 1`; its cells are constant, so the template of width `m + 1` is the one of width `m`
with one more constant cell.
-/

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Codes Submission.Dsl Submission.Prog Submission.Abs

universe u
variable {α : Type u} [Fintype α] {M : ReadOnlyInputNTM α} {m : ℕ}

noncomputable section

def tcellK (M : ReadOnlyInputNTM α) : Cell M :=
  { used := true, first := false, root := false, u := blankSig M, v := blankSig M, z := blankSig M,
    side := false, rho := false, w := sigLast M, pm := false }

def tcell0 (M : ReadOnlyInputNTM α) : Cell M :=
  { used := true, first := true, root := false, u := (false, M.blank, true, some M.start),
    v := (false, M.blank, true, some M.start), z := (false, M.blank, true, some M.start),
    side := false, rho := false, w := sigLast M, pm := false }

def tg (M : ReadOnlyInputNTM α) (k : ℕ) : Cell M := if k = 0 then tcell0 M else tcellK M

def tmplOf (M : ReadOnlyInputNTM α) (m : ℕ) : List (Cell M) := List.ofFn fun i : Fin m => tg M i

def tmplFrame (M : ReadOnlyInputNTM α) (m : ℕ) : Frame (Code M m) :=
  ⟨enc M m (initialConfig M), enc M m (initialConfig M), enc M m (initialConfig M), false⟩

theorem tmplOf_eq (hm : 0 < m) :
    blockOf (tmplFrame M m) false ((m + 1) * kS M - 1) = tmplOf M m := by
  have hpos : 0 < (m + 1) * kS M := Nat.mul_pos (by omega) (kS_pos M)
  obtain ⟨hlm, hld⟩ := level_wrap (M := M) (m := m) (l := (m + 1) * kS M - 1) (by omega)
  unfold blockOf tmplOf
  congr 1
  funext i
  have hq : ((m + 1) * kS M - 1) / (m + 1) = kS M - 1 := Nat.eq_sub_of_add_eq hld
  have hw : digit M (((m + 1) * kS M - 1) / (m + 1)) = sigLast M := by
    unfold sigLast; rw [hq]
  have hi2 := i.2
  by_cases hi : i.val = 0
  · simp [cellOf, tg, tcell0, tmplFrame, enc, initialConfig, hi, hlm, hw]
    omega
  · simp [cellOf, tg, tcellK, tmplFrame, enc, initialConfig, hi, hlm, hw, blankSig]
    omega

theorem tmplOf_succ (hm : 0 < m) : tmplOf M (m + 1) = tmplOf M m ++ [tcellK M] := by
  unfold tmplOf
  rw [List.ofFn_succ']
  simp [tg, List.concat_eq_append]
  refine ⟨rfl, fun h => by omega⟩

theorem tmplOf_length (m : ℕ) : (tmplOf M m).length = m := by simp [tmplOf]

theorem tmplOf_ok (hm : 0 < m) : TmplOk (tmplOf M m) m := by
  obtain ⟨b0, bs, hB, h0, hbs, -⟩ := blockOf_isBlock hm (tmplFrame M m) false ((m + 1) * kS M - 1)
  rw [tmplOf_eq hm] at hB
  exact ⟨tmplOf_length m, b0, bs, hB, h0, hbs⟩

def growCmd : Cmd α (Reg M) (Cell M) :=
  .seq (regAct fun r => {r with cc := tcellK M})
    (.seq zigSW (sweepL idPass (fun g => g.first)))

theorem exec_grow (w : Word α) (s : ℕ) (hm : 0 < m) (r : Reg M) (p : ℕ) (hs : m + 1 < s) :
    Exec w s (growCmd (α := α) (M := M)) ⟨r, p, 0, tapeOf {} (tmplOf M m)⟩
      ⟨{r with cc := tcellK M}, p, 0, tapeOf {} (tmplOf M (m + 1))⟩ := by
  obtain ⟨b0, bs, hB, h0, hbs, hU⟩ := blockOf_isBlock hm (tmplFrame M m) false ((m + 1) * kS M - 1)
  rw [tmplOf_eq hm] at hB
  have hlen : bs.length + 1 = m := by
    have := tmplOf_length (M := M) m
    rw [hB] at this; simpa using this
  have e1 := exec_regAct w s (fun r : Reg M => {r with cc := tcellK M})
    ⟨r, p, 0, tapeOf {} (tmplOf M m)⟩ (by show 0 < s; omega)
  have e2 := exec_zigSW w s [] (b0 :: bs) {r with cc := tcellK M} p
    (fun g hg => (hU g hg).1) (by simp; omega)
  have e3 := exec_sweepL w s (idPass : Reg M → Cell M → Reg M × Cell M) (fun g => g.first) {}
    (bs ++ [tcellK M]).reverse [] [] b0 {r with cc := tcellK M} p
    (by
      intro g hg
      rw [List.mem_reverse, List.mem_append] at hg
      rcases hg with hg | hg
      · exact hbs g hg
      · simp at hg; subst hg; rfl)
    h0 (by simp; omega)
  rw [accL_id] at e3
  simp only [List.reverse_reverse, List.append_nil, List.nil_append, List.length_reverse,
    List.length_append, List.length_singleton, List.length_nil, zero_add] at e2 e3
  rw [hB] at e1
  rw [tmplOf_succ hm, hB]
  have e2' := Exec.head_end (h' := bs.length + 1) (by simp [hlen]) e2
  simp only [List.cons_append, List.length_cons, List.nil_append] at e1 e2' e3 ⊢
  exact Exec.seq e1 (Exec.seq e2' e3)

end

end Submission.Tape
