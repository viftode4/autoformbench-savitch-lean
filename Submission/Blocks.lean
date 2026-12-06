import Mathlib
import ChallengeDeps
import Submission.Frames

/-!
# Frame blocks on the tape

A frame `⟨u, v, z, side⟩` at stack level `l` is a block of `m` cells, one per row of the code.
The level is stored as a token: `rho` one-hot at row `l % (m+1)` (none if that is `m`) and the digit
`w = digit (l / (m+1))` on every cell.  The child block is produced from its parent by the transducer
`T0` (used by the zig-zag copy).
-/

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Codes Submission.Dsl Submission.Prog

universe u
variable {α : Type u} [Fintype α] {M : ReadOnlyInputNTM α} {m : ℕ}

/-- Cell `i` of the block of frame `f` at level `l`. -/
noncomputable def cellOf (f : Frame (Code M m)) (root : Bool) (l : ℕ) (i : Fin m) : Cell M :=
  { used := true, first := decide (i.val = 0), root := root, u := f.u i, v := f.v i, z := f.z i,
    side := f.side, rho := decide (l % (m + 1) = i.val), w := digit M (l / (m + 1)), pm := false }

noncomputable def blockOf (f : Frame (Code M m)) (root : Bool) (l : ℕ) : List (Cell M) :=
  List.ofFn (cellOf f root l)

/-- The child frame: type `A` (`b = false`) is `⟨u, z, z0, false⟩`, type `B` is `⟨z, v, z0, true⟩`. -/
def chF (b : Bool) (f : Frame (Code M m)) (z0 : Code M m) : Frame (Code M m) :=
  ⟨if b then f.z else f.u, if b then f.v else f.z, z0, b⟩

/-- Transducer producing the child cell; the register pair is (type bit, parent-none flag). -/
noncomputable def T0 (M : ReadOnlyInputNTM α) (b : Bool × Bool) (c : Bool) (g : Cell M) :
    Bool × Cell M :=
  (g.rho, { used := true, first := g.first, root := false,
            u := if b.1 then g.z else g.u, v := if b.1 then g.v else g.z, z := sig0 M,
            side := b.1, rho := if g.first then b.2 else c,
            w := if b.2 then (incS g.w).1 else g.w, pm := false })

theorem T0_ok (b : Bool × Bool) (c : Bool) (g : Cell M) :
    (T0 M b c g).2.used = true ∧ (T0 M b c g).2.pm = false ∧ (T0 M b c g).2.first = g.first := by
  simp [T0]

theorem succ_mod (l : ℕ) {m : ℕ} :
    (l + 1) % (m + 1) = if l % (m + 1) = m then 0 else l % (m + 1) + 1 := by
  have hr := Nat.mod_lt l (show 0 < m + 1 by omega)
  have hl : l = l % (m + 1) + (m + 1) * (l / (m + 1)) := (Nat.mod_add_div l (m + 1)).symm
  by_cases h : l % (m + 1) = m
  · rw [if_pos h]
    have : l + 1 = (m + 1) * (l / (m + 1) + 1) := by rw [Nat.mul_add]; omega
    rw [this]; simp
  · rw [if_neg h]
    have : l + 1 = (l % (m + 1) + 1) + (m + 1) * (l / (m + 1)) := by omega
    rw [this, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

theorem succ_div (l : ℕ) {m : ℕ} :
    (l + 1) / (m + 1) = l / (m + 1) + if l % (m + 1) = m then 1 else 0 := by
  have hr := Nat.mod_lt l (show 0 < m + 1 by omega)
  have hl : l = l % (m + 1) + (m + 1) * (l / (m + 1)) := (Nat.mod_add_div l (m + 1)).symm
  by_cases h : l % (m + 1) = m
  · rw [if_pos h]
    have : l + 1 = (m + 1) * (l / (m + 1) + 1) := by rw [Nat.mul_add]; omega
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  · rw [if_neg h]
    have : l + 1 = (l % (m + 1) + 1) + (m + 1) * (l / (m + 1)) := by omega
    rw [this, Nat.add_mul_div_left _ _ (by omega)]
    rw [Nat.div_eq_of_lt (by omega)]
    simp

theorem accL_T0 (b1 : Bool) (f : Frame (Code M m)) (z0 : Code M m) (hz0 : z0 = fun _ => sig0 M)
    (root : Bool) (l : ℕ) (hl : l + 1 < (m + 1) * kS M) :
    (accL (T0 M (b1, decide (l % (m + 1) = m))) false (blockOf f root l)).2 =
      blockOf (chF b1 f z0) false (l + 1) := by
  have key := accL_ofFn (T0 M (b1, decide (l % (m + 1) = m))) m (cellOf f root l)
    (cellOf (chF b1 f z0) false (l + 1)) (fun i => decide (1 ≤ i ∧ l % (m + 1) = i - 1)) ?_
  · have := congrArg Prod.snd key
    simpa [blockOf] using this
  · intro i
    subst hz0
    have hsm := succ_mod (m := m) l
    have hsd := succ_div (m := m) l
    have hr := Nat.mod_lt l (show 0 < m + 1 by omega)
    have hw : (incS (digit M (l / (m + 1)))).1 = digit M ((l + 1) / (m + 1)) ∨ l % (m + 1) ≠ m := by
      by_cases h : l % (m + 1) = m
      · left
        have h1 : (l + 1) / (m + 1) = l / (m + 1) + 1 := by rw [hsd, if_pos h]
        have h2 : l / (m + 1) + 1 < kS M := by
          have : (l + 1) / (m + 1) < kS M := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
          omega
        rw [h1, digit_succ h2]
      · right; exact h
    simp only [T0, cellOf, chF]
    refine Prod.ext ?_ ?_
    · simp
    · simp only []
      have hu : (if b1 = true then f.z else f.u) i = if b1 = true then f.z i else f.u i := by
        cases b1 <;> simp
      have hv : (if b1 = true then f.v else f.z) i = if b1 = true then f.v i else f.z i := by
        cases b1 <;> simp
      have hrho : (if decide (i.val = 0) = true then decide (l % (m + 1) = m)
          else decide (1 ≤ i.val ∧ l % (m + 1) = i.val - 1)) = decide ((l + 1) % (m + 1) = i.val) := by
        have hi2 := i.2
        rw [hsm]
        by_cases hi : i.val = 0 <;> by_cases h : l % (m + 1) = m <;> simp [hi, h]
        all_goals (try omega)
        all_goals (rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
      have hww : (if decide (l % (m + 1) = m) = true then (incS (digit M (l / (m + 1)))).1
          else digit M (l / (m + 1))) = digit M ((l + 1) / (m + 1)) := by
        by_cases h : l % (m + 1) = m
        · rcases hw with hw | hw
          · simp [h, hw]
          · exact absurd h hw
        · simp [h, hsd]
      rw [hu, hv, hrho, hww]

end Submission.Tape
