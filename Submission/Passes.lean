import Mathlib
import ChallengeDeps
import Submission.Sweep

/-!
# Passes over the top block

The tape is a list of blocks of cells; a block starts at a cell with `first = true` and all its
cells have `used = true`; blank cells have `used = false`.  `passR τ` (resp. `passL τ`) starts with
the head on the first cell of the last block, applies the transducer `τ` to every cell of that
block from left to right (resp. right to left) and returns the head to the first cell.
-/

namespace Submission.Dsl

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared

universe u
variable {α : Type u} [Fintype α] {R Γ : Type}

/-- One act at the head cell. -/
theorem exec_actAt (w : Word α) (s : ℕ) (f : R → Option α → Γ → R × Γ × Move × Move) (blank : Γ)
    (pre tl : List Γ) (g : Γ) (r : R) (p : ℕ)
    (hs : moveWorkHead pre.length (f r (inputSymbol w p) g).2.2.2 < s) :
    Exec w s (.act f) ⟨r, p, pre.length, tapeOf blank (pre ++ g :: tl)⟩
      ⟨(f r (inputSymbol w p) g).1, moveInputHead w.length p (f r (inputSymbol w p) g).2.2.1,
        moveWorkHead pre.length (f r (inputSymbol w p) g).2.2.2,
        tapeOf blank (pre ++ (f r (inputSymbol w p) g).2.1 :: tl)⟩ := by
  have hg : tapeOf blank (pre ++ g :: tl) pre.length = g := by
    simp [tapeOf, List.getD_append_right]
  have hact : actStep w f (⟨r, p, pre.length, tapeOf blank (pre ++ g :: tl)⟩ : Cfg R Γ) =
      ⟨(f r (inputSymbol w p) g).1, moveInputHead w.length p (f r (inputSymbol w p) g).2.2.1,
        moveWorkHead pre.length (f r (inputSymbol w p) g).2.2.2,
        tapeOf blank (pre ++ (f r (inputSymbol w p) g).2.1 :: tl)⟩ := by
    simp only [actStep, hg]
    congr 1
    exact tapeOf_set blank pre tl g _
  rw [← hact]
  exact Exec.act _ _ (by rw [hact]; exact hs)

/-- Step left, nothing else changes. -/
def stepL : Cmd α R Γ := .act (fun r _ g => (r, g, Move.stay, Move.left))

theorem exec_stepL (w : Word α) (s : ℕ) (c : Cfg R Γ) (hs : c.h < s) :
    Exec w s (stepL (α := α)) c ⟨c.r, c.p, c.h.pred, c.tape⟩ := by
  have hx := Exec.act (w := w) (s := s) (fun r _ g => (r, g, Move.stay, Move.left)) c
    (by simp only [actStep, moveWorkHead]; exact lt_of_le_of_lt (Nat.pred_le _) hs)
  have e : actStep w (fun r _ g => (r, g, Move.stay, Move.left)) c =
      ⟨c.r, c.p, c.h.pred, c.tape⟩ := by
    obtain ⟨r, p, hh, t⟩ := c
    simp only [actStep, moveInputHead, moveWorkHead]
    congr 1
    funext i
    by_cases hi : i = hh <;> simp [hi]
  rw [e] at hx
  exact hx

theorem accL_pred (P : Γ → Prop) (τ : R → Γ → R × Γ) (hτ : ∀ r g, P g → P (τ r g).2) :
    ∀ (L : List Γ) (r : R), (∀ g ∈ L, P g) → ∀ g ∈ (accL τ r L).2, P g
  | [], r, _, g, hg => by simp [accL] at hg
  | g0 :: L, r, h, g, hg => by
    simp only [accL, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hτ _ _ (h g0 (by simp))
    · exact accL_pred P τ hτ L _ (fun g' hg' => h g' (by simp [hg'])) g hg

theorem accL_append (τ : R → Γ → R × Γ) :
    ∀ (L1 L2 : List Γ) (r : R),
      accL τ r (L1 ++ L2) =
        ((accL τ (accL τ r L1).1 L2).1, (accL τ r L1).2 ++ (accL τ (accL τ r L1).1 L2).2)
  | [], L2, r => by simp [accL]
  | g :: L1, L2, r => by
    simp only [List.cons_append, accL]
    rw [accL_append τ L1 L2 (τ r g).1]

variable (used first : Γ → Bool)

/-- Left-to-right pass over the last block, ending on its first cell. -/
def passR (τ : R → Γ → R × Γ) : Cmd α R Γ :=
  .seq (sweepR τ (fun g => !used g)) (.seq stepL (sweepL idPass first))

/-- Result list of a first-cell-preserving, used-preserving transducer on a block. -/
theorem block_shape (τ : R → Γ → R × Γ)
    (hf : ∀ r g, first (τ r g).2 = first g) (b0 : Γ) (bs : List Γ) (r : R)
    (h0 : first b0 = true) (hbs : ∀ g ∈ bs, first g = false) :
    ∃ b0' bs', (accL τ r (b0 :: bs)).2 = b0' :: bs' ∧ first b0' = true ∧
      (∀ g ∈ bs', first g = false) ∧ bs'.length = bs.length := by
  refine ⟨(τ r b0).2, (accL τ (τ r b0).1 bs).2, by simp [accL], by rw [hf]; exact h0, ?_,
    accL_length _ _ _⟩
  exact accL_pred (fun g => first g = false) τ (fun r g h => by simpa [hf] using h) bs _ hbs

theorem exec_passR (w : Word α) (s : ℕ) (τ : R → Γ → R × Γ) (blank : Γ)
    (hb : used blank = false)
    (hf : ∀ r g, first (τ r g).2 = first g)
    (b0 : Γ) (bs pre : List Γ) (r : R) (p : ℕ)
    (hU : ∀ g ∈ b0 :: bs, used g = true) (h0 : first b0 = true)
    (hbs : ∀ g ∈ bs, first g = false) (hs : pre.length + (b0 :: bs).length < s) :
    Exec w s (passR used first τ) ⟨r, p, pre.length, tapeOf blank (pre ++ (b0 :: bs))⟩
      ⟨(accL τ r (b0 :: bs)).1, p, pre.length, tapeOf blank (pre ++ (accL τ r (b0 :: bs)).2)⟩ := by
  obtain ⟨b0', bs', hB', hf0, hfs, hlen⟩ := block_shape first τ hf b0 bs r h0 hbs
  have e1 := exec_sweepR w s τ (fun g => !used g) blank (b0 :: bs) pre [] r p
    (fun g hg => by simp [hU g hg]) (by simp [hb]) hs
  simp only [List.append_nil] at e1
  have e2 := exec_stepL w s
    (⟨(accL τ r (b0 :: bs)).1, p, pre.length + (b0 :: bs).length,
      tapeOf blank (pre ++ (accL τ r (b0 :: bs)).2)⟩ : Cfg R Γ) hs
  have hh : (pre.length + (b0 :: bs).length).pred = pre.length + (bs'.reverse).length := by
    simp [hlen]
  have e3 := exec_sweepL w s idPass first blank bs'.reverse pre [] b0'
    (accL τ r (b0 :: bs)).1 p
    (fun g hg => hfs g (List.mem_reverse.1 hg)) hf0 (by simp only [List.length_reverse, hlen]; simp at hs; omega)
  rw [accL_id] at e3
  simp only [List.reverse_reverse, List.append_nil] at e3
  rw [hB']
  rw [hB'] at e1 e2
  simp only [hh] at e2
  refine Exec.seq e1 (Exec.seq e2 ?_)
  simpa [hh] using e3

/-- Right-to-left pass over the last block (the first cell is processed last), ending on its
first cell. -/
def passL (τ : R → Γ → R × Γ) : Cmd α R Γ :=
  .seq (sweepR idPass (fun g => !used g))
    (.seq stepL (.seq (sweepL τ first)
      (.act (fun r _ g => ((τ r g).1, (τ r g).2, Move.stay, Move.stay)))))

/-- Result of `passL` on a block `b0 :: bs`: `bs` reversed is visited first, `b0` last. -/
def accRev (τ : R → Γ → R × Γ) (r : R) (b0 : Γ) (bs : List Γ) : R × List Γ :=
  ((τ (accL τ r bs.reverse).1 b0).1,
    (τ (accL τ r bs.reverse).1 b0).2 :: (accL τ r bs.reverse).2.reverse)

theorem exec_passL (w : Word α) (s : ℕ) (τ : R → Γ → R × Γ) (blank : Γ)
    (hb : used blank = false)
    (b0 : Γ) (bs pre : List Γ) (r : R) (p : ℕ)
    (hU : ∀ g ∈ b0 :: bs, used g = true) (h0 : first b0 = true)
    (hbs : ∀ g ∈ bs, first g = false) (hs : pre.length + (b0 :: bs).length < s) :
    Exec w s (passL used first τ) ⟨r, p, pre.length, tapeOf blank (pre ++ (b0 :: bs))⟩
      ⟨(accRev τ r b0 bs).1, p, pre.length, tapeOf blank (pre ++ (accRev τ r b0 bs).2)⟩ := by
  have e1 := exec_sweepR w s idPass (fun g => !used g) blank (b0 :: bs) pre [] r p
    (fun g hg => by simp [hU g hg]) (by simp [hb]) hs
  rw [accL_id] at e1
  simp only [List.append_nil] at e1
  have e2 := exec_stepL w s
    (⟨r, p, pre.length + (b0 :: bs).length, tapeOf blank (pre ++ (b0 :: bs))⟩ : Cfg R Γ) hs
  have hh : (pre.length + (b0 :: bs).length).pred = pre.length + (bs.reverse).length := by
    simp
  have e3 := exec_sweepL w s τ first blank bs.reverse pre [] b0 r p
    (fun g hg => hbs g (List.mem_reverse.1 hg)) h0 (by simp only [List.length_reverse]; simp at hs; omega)
  simp only [List.reverse_reverse, List.append_nil] at e3
  have e4 := exec_actAt w s (fun r _ g => ((τ r g).1, (τ r g).2, Move.stay, Move.stay)) blank
    pre ((accL τ r bs.reverse).2.reverse) b0 (accL τ r bs.reverse).1 p
    (by simp only [moveWorkHead]; omega)
  have e2' : Exec w s (stepL (α := α))
      (⟨r, p, pre.length + (b0 :: bs).length, tapeOf blank (pre ++ b0 :: bs)⟩ : Cfg R Γ)
      ⟨r, p, pre.length + bs.reverse.length, tapeOf blank (pre ++ b0 :: bs)⟩ := by
    rw [← hh]; exact e2
  have e4' : Exec w s (Cmd.act (fun r _ g => ((τ r g).1, (τ r g).2, Move.stay, Move.stay)))
      (⟨(accL τ r bs.reverse).1, p, pre.length,
        tapeOf blank (pre ++ b0 :: (accL τ r bs.reverse).2.reverse)⟩ : Cfg R Γ)
      ⟨(accRev τ r b0 bs).1, p, pre.length, tapeOf blank (pre ++ (accRev τ r b0 bs).2)⟩ := by
    simpa [accRev, moveInputHead, moveWorkHead] using e4
  exact Exec.seq e1 (Exec.seq e2' (Exec.seq e3 e4'))

end Submission.Dsl
