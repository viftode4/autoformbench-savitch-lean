import Mathlib
import ChallengeDeps
import Submission.Dsl

/-!
# Sweeps

`sweepR τ stop` processes cells left to right with a finite carry (`τ : R → Γ → R × Γ`) until a
cell satisfying the cell-only predicate `stop` is under the head.  `sweepL` does the same to the
left.  The tape is a list of cells followed by blanks (`tapeOf`); `exec_sweepR` / `exec_sweepL` give
the effect of a sweep on such a list.
-/

namespace Submission.Dsl

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared

universe u
variable {α : Type u} [Fintype α] {R Γ : Type}

/-- The tape holding the cells of `l` and blanks after them. -/
def tapeOf (blank : Γ) (l : List Γ) : ℕ → Γ := fun i => l.getD i blank

theorem tapeOf_set (blank : Γ) (pre tl : List Γ) (g g' : Γ) :
    (fun i => if i = pre.length then g' else tapeOf blank (pre ++ g :: tl) i) =
      tapeOf blank (pre ++ g' :: tl) := by
  funext i
  simp only [tapeOf]
  by_cases h : i = pre.length
  · subst h
    simp [List.getD_append_right]
  · rw [if_neg h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hlt]
    · rw [List.getD_append_right _ _ _ _ hgt.le, List.getD_append_right _ _ _ _ hgt.le]
      obtain ⟨j, hj⟩ : ∃ j, i - pre.length = j + 1 := ⟨i - pre.length - 1, by omega⟩
      rw [hj]
      simp

theorem tapeOf_head (blank : Γ) (pre rest : List Γ) :
    tapeOf blank (pre ++ rest) pre.length = rest.getD 0 blank := by
  show (pre ++ rest).getD pre.length blank = rest.getD 0 blank
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

/-- Carry fold over a list of cells. -/
def accL (τ : R → Γ → R × Γ) : R → List Γ → R × List Γ
  | r, [] => (r, [])
  | r, g :: gs =>
    ((accL τ (τ r g).1 gs).1, (τ r g).2 :: (accL τ (τ r g).1 gs).2)

theorem accL_length (τ : R → Γ → R × Γ) : ∀ (r : R) (L : List Γ), (accL τ r L).2.length = L.length
  | r, [] => rfl
  | r, g :: gs => by simp [accL, accL_length τ _ gs]

def idPass : R → Γ → R × Γ := fun r g => (r, g)

theorem accL_id : ∀ (r : R) (L : List Γ), accL idPass r L = (r, L)
  | r, [] => rfl
  | r, g :: gs => by simp [accL, idPass, accL_id r gs]

/-- Rightward sweep. -/
def sweepR (τ : R → Γ → R × Γ) (stop : Γ → Bool) : Cmd α R Γ :=
  .loop (fun _ _ g => !stop g)
    (.act (fun r _ g => ((τ r g).1, (τ r g).2, Move.stay, Move.right)))

theorem exec_sweepR (w : Word α) (s : ℕ) (τ : R → Γ → R × Γ) (stop : Γ → Bool) (blank : Γ) :
    ∀ (L pre rest : List Γ) (r : R) (p : ℕ),
      (∀ g ∈ L, stop g = false) → stop (rest.getD 0 blank) = true →
      pre.length + L.length < s →
      Exec w s (sweepR τ stop)
        ⟨r, p, pre.length, tapeOf blank (pre ++ L ++ rest)⟩
        ⟨(accL τ r L).1, p, pre.length + L.length,
          tapeOf blank (pre ++ (accL τ r L).2 ++ rest)⟩ := by
  intro L
  induction L with
  | nil =>
    intro pre rest r p _ hst _
    simp only [accL, List.length_nil, add_zero, List.append_nil]
    apply Exec.loop_f
    simp only [List.append_nil, tapeOf_head, hst]
    rfl
  | cons g L ih =>
    intro pre rest r p hL hst hs
    simp only [List.length_cons] at hs
    have hg : stop g = false := hL g (by simp)
    have hL' : ∀ g' ∈ L, stop g' = false := fun g' h => hL g' (by simp [h])
    have e1 : pre ++ (g :: L) ++ rest = pre ++ g :: (L ++ rest) := by simp
    have htest : (!stop (tapeOf blank (pre ++ (g :: L) ++ rest) pre.length)) = true := by
      rw [e1]
      simp [tapeOf, List.getD_append_right, hg]
    have hact : (actStep w (fun r _ g => ((τ r g).1, (τ r g).2, Move.stay, Move.right))
        (⟨r, p, pre.length, tapeOf blank (pre ++ (g :: L) ++ rest)⟩ : Cfg R Γ)) =
        ⟨(τ r g).1, p, (pre ++ [(τ r g).2]).length,
          tapeOf blank ((pre ++ [(τ r g).2]) ++ L ++ rest)⟩ := by
      have hgget : tapeOf blank (pre ++ (g :: L) ++ rest) pre.length = g := by
        rw [e1]; simp [tapeOf, List.getD_append_right]
      simp only [actStep, hgget, moveInputHead, moveWorkHead, List.length_append,
        List.length_singleton]
      congr 1
      rw [e1, tapeOf_set blank pre (L ++ rest) g (τ r g).2]
      simp
    have hrec := ih (pre ++ [(τ r g).2]) rest (τ r g).1 p hL' hst
      (by simp only [List.length_append, List.length_singleton]; omega)
    have hlt : (actStep w (fun r _ g => ((τ r g).1, (τ r g).2, Move.stay, Move.right))
        (⟨r, p, pre.length, tapeOf blank (pre ++ (g :: L) ++ rest)⟩ : Cfg R Γ)).h < s := by
      rw [hact]
      simp only [List.length_append, List.length_singleton]
      omega
    refine Exec.loop_t htest (Exec.act _ _ hlt) ?_
    rw [hact]
    have e2 : pre ++ (accL τ r (g :: L)).2 ++ rest =
        (pre ++ [(τ r g).2]) ++ (accL τ (τ r g).1 L).2 ++ rest := by
      simp [accL]
    have e3 : pre.length + (g :: L).length = (pre ++ [(τ r g).2]).length + L.length := by
      simp; omega
    rw [e2, e3]
    exact hrec

/-- Leftward sweep. -/
def sweepL (τ : R → Γ → R × Γ) (stop : Γ → Bool) : Cmd α R Γ :=
  .loop (fun _ _ g => !stop g)
    (.act (fun r _ g => ((τ r g).1, (τ r g).2, Move.stay, Move.left)))

/-- The cells visited, in visiting order, are `L`; they sit in reverse order between `g0` (the
stop cell) and `rest`. -/
theorem exec_sweepL (w : Word α) (s : ℕ) (τ : R → Γ → R × Γ) (stop : Γ → Bool) (blank : Γ) :
    ∀ (L pre rest : List Γ) (g0 : Γ) (r : R) (p : ℕ),
      (∀ g ∈ L, stop g = false) → stop g0 = true → pre.length + L.length < s →
      Exec w s (sweepL τ stop)
        ⟨r, p, pre.length + L.length, tapeOf blank (pre ++ g0 :: (L.reverse ++ rest))⟩
        ⟨(accL τ r L).1, p, pre.length,
          tapeOf blank (pre ++ g0 :: ((accL τ r L).2.reverse ++ rest))⟩ := by
  intro L
  induction L with
  | nil =>
    intro pre rest g0 r p _ hst _
    simp only [accL, List.length_nil, add_zero, List.reverse_nil, List.nil_append]
    apply Exec.loop_f
    have : tapeOf blank (pre ++ g0 :: rest) pre.length = g0 := by
      simp [tapeOf, List.getD_append_right]
    simp [this, hst]
  | cons g L ih =>
    intro pre rest g0 r p hL hst hs
    simp only [List.length_cons] at hs
    have hg : stop g = false := hL g (by simp)
    have hL' : ∀ g' ∈ L, stop g' = false := fun g' h => hL g' (by simp [h])
    have e1 : pre ++ g0 :: ((g :: L).reverse ++ rest) =
        (pre ++ g0 :: L.reverse) ++ g :: rest := by simp
    have hlen : (pre ++ g0 :: L.reverse).length = pre.length + (L.length + 1) := by
      simp <;> omega
    have hgget : tapeOf blank (pre ++ g0 :: ((g :: L).reverse ++ rest))
        (pre.length + (L.length + 1)) = g := by
      rw [e1, ← hlen]
      simp [tapeOf, List.getD_append_right]
    have htest : (!stop (tapeOf blank (pre ++ g0 :: ((g :: L).reverse ++ rest))
        (pre.length + (L.length + 1)))) = true := by
      rw [hgget]; simp [hg]
    have hact : (actStep w (fun r _ g => ((τ r g).1, (τ r g).2, Move.stay, Move.left))
        (⟨r, p, pre.length + (L.length + 1),
          tapeOf blank (pre ++ g0 :: ((g :: L).reverse ++ rest))⟩ : Cfg R Γ)) =
        ⟨(τ r g).1, p, pre.length + L.length,
          tapeOf blank (pre ++ g0 :: (L.reverse ++ (τ r g).2 :: rest))⟩ := by
      simp only [actStep, hgget, moveInputHead, moveWorkHead]
      congr 1
      have := tapeOf_set blank (pre ++ g0 :: L.reverse) rest g (τ r g).2
      rw [hlen] at this
      simpa using this
    have hrec := ih pre ((τ r g).2 :: rest) g0 (τ r g).1 p hL' hst (by omega)
    have hlt : (actStep w (fun r _ g => ((τ r g).1, (τ r g).2, Move.stay, Move.left))
        (⟨r, p, pre.length + (L.length + 1),
          tapeOf blank (pre ++ g0 :: ((g :: L).reverse ++ rest))⟩ : Cfg R Γ)).h < s := by
      rw [hact]; show pre.length + L.length < s; omega
    have hs' : pre.length + (g :: L).length = pre.length + (L.length + 1) := by simp
    rw [hs']
    refine Exec.loop_t htest (Exec.act _ _ hlt) ?_
    rw [hact]
    have e2 : pre ++ g0 :: ((accL τ r (g :: L)).2.reverse ++ rest) =
        pre ++ g0 :: ((accL τ (τ r g).1 L).2.reverse ++ (τ r g).2 :: rest) := by
      simp [accL]
    rw [e2]
    have e3 : (accL τ r (g :: L)).1 = (accL τ (τ r g).1 L).1 := by simp [accL]
    rw [e3]
    exact hrec

end Submission.Dsl
