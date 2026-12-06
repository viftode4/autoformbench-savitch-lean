import Mathlib
import ChallengeDeps
import Submission.Red

/-!
# The root frame and the template

The template block sits at the start of the tape.  Pushing a child from it wraps the level token to
level `0`, producing the root frame `⟨init, init, z0, false⟩`.
-/

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Codes Submission.Dsl Submission.Prog Submission.Abs

universe u
variable {α : Type u} [Fintype α] {M : ReadOnlyInputNTM α} {m : ℕ}

theorem level_wrap {l : ℕ} (hl : l + 1 = (m + 1) * kS M) :
    l % (m + 1) = m ∧ l / (m + 1) + 1 = kS M := by
  have hsm := succ_mod (m := m) l
  have hsd := succ_div (m := m) l
  have h0 : (l + 1) % (m + 1) = 0 := by rw [hl]; exact Nat.mul_mod_right _ _
  have h1 : (l + 1) / (m + 1) = kS M := by rw [hl]; exact Nat.mul_div_cancel_left _ (by omega)
  have hr := Nat.mod_lt l (show 0 < m + 1 by omega)
  by_cases h : l % (m + 1) = m
  · rw [if_pos h] at hsd
    exact ⟨h, by omega⟩
  · rw [if_neg h] at hsm
    omega

theorem accL_T0_wrap (b1 : Bool) (f : Frame (Code M m)) (z0 : Code M m)
    (hz0 : z0 = fun _ => sig0 M) (root : Bool) (l : ℕ) (hl : l + 1 = (m + 1) * kS M) :
    (accL (T0 M (b1, decide (l % (m + 1) = m))) false (blockOf f root l)).2 =
      blockOf (chF b1 f z0) false 0 := by
  obtain ⟨hlm, hld⟩ := level_wrap (M := M) hl
  have key := accL_ofFn (T0 M (b1, decide (l % (m + 1) = m))) m (cellOf f root l)
    (cellOf (chF b1 f z0) false 0) (fun _ => false) ?_
  · have := congrArg Prod.snd key
    simpa [blockOf] using this
  · intro i
    subst hz0
    have hi2 := i.2
    have hw : (incS (digit M (l / (m + 1)))).1 = sig0 M := by
      rw [digit_succ_last (by omega)]
    simp only [T0, cellOf, chF, hlm, decide_true, hw]
    refine Prod.ext ?_ ?_
    · simp only [decide_eq_false_iff_not]
      omega
    · have hu : (if b1 = true then f.z else f.u) i = if b1 = true then f.z i else f.u i := by
        cases b1 <;> simp
      have hv : (if b1 = true then f.v else f.z) i = if b1 = true then f.v i else f.z i := by
        cases b1 <;> simp
      rw [hu, hv]
      simp only [Nat.zero_mod, sig0, Nat.zero_div, if_true]
      by_cases hi : i.val = 0 <;> simp [hi, eq_comm]

theorem exec_push_wrap (w : Word α) (s : ℕ) (hm : 0 < m) (f : Frame (Code M m)) (root : Bool)
    (l : ℕ) (hl : l + 1 = (m + 1) * kS M) (z0 : Code M m) (hz0 : z0 = fun _ => sig0 M) (b : Bool)
    (pre : List (Cell M)) (r : Reg M) (p : ℕ) (hs : pre.length + 2 * m < s) :
    ∃ r' : Reg M, r'.pc = r.pc ∧ r'.fa = r.fa ∧ r'.fe = r.fe ∧
      Exec w s (pushCmd (α := α) b) ⟨r, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩
        ⟨r', p, (pre ++ blockOf f root l).length,
          tapeOf {} (pre ++ blockOf f root l ++ blockOf (chF b f z0) false 0)⟩ := by
  have e1 := exec_noneP w s hm f root l pre r p (by omega)
  set r1 : Reg M := {r with b2 := decide (l % (m + 1) < m)} with hr1
  set r2 : Reg M := {r1 with b1 := b, b2 := !r1.b2} with hr2
  have e2 : Exec w s (regAct (α := α) fun r => {r with b1 := b, b2 := !r.b2})
      ⟨r1, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩
      ⟨r2, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩ :=
    exec_regAct w s _ ⟨r1, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩
      (by show pre.length < s; omega)
  obtain ⟨b0, bs, hB, h0, hbs, hU⟩ := blockOf_isBlock hm f root l
  have hlen : (b0 :: bs).length = m := by rw [← hB]; exact blockOf_length f root l
  obtain ⟨cc', e3⟩ := exec_zig w s (T0 M) (fun pt c g => T0_ok pt c g) b0 bs pre r2 p
    (fun g hg => (hU g hg).1) h0 hbs (fun g hg => (hU g hg).2) (by rw [hlen]; exact hs)
  have hmod := Nat.mod_lt l (show 0 < m + 1 by omega)
  have hb2 : r2.b2 = decide (l % (m + 1) = m) := by
    by_cases h : l % (m + 1) < m
    · simp [hr2, hr1, h]; omega
    · simp [hr2, hr1, h]; omega
  have hb1 : r2.b1 = b := rfl
  rw [← hB, hb1, hb2, accL_T0_wrap b f z0 hz0 root l hl] at e3
  refine ⟨_, ?_, ?_, ?_, Exec.seq e1 (Exec.seq e2 e3)⟩ <;> rfl

end Submission.Tape
