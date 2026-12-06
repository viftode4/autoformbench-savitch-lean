import Mathlib
import ChallengeDeps
import Submission.Cell
import Submission.Bits

/-!
# The transition scan

One left-to-right pass over the rows of two codes `u`, `v` accumulates the registers `ScanSt`.
`scanSeq a u v i` is the register file after `i` rows; `scan_inv` states what it holds.
-/

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Codes

universe u
variable {α : Type u} [Fintype α] {M : ReadOnlyInputNTM α} {m : ℕ}

/-- The row `i` of a code, blank beyond the width. -/
def sAt (x : Code M m) (i : ℕ) : Sig M := if h : i < m then x ⟨i, h⟩ else blankSig M

theorem sAt_lt (x : Code M m) (i : Fin m) : sAt x i = x i := by simp [sAt]

noncomputable def scanStep (c : ScanSt M) (first : Bool) (su sv : Sig M) : ScanSt M :=
  ⟨c.a, if first then su.2.2.2 else c.rq, if su.2.2.1 then su.2.1 else c.rg,
   fun ch => c.ok ch && (decide (sv.2.2.2 = if first then some ch.nextState else none) &&
      decide (sv.2.1 = if su.2.2.1 then ch.write else su.2.1)),
   ⟨c.f1.mE && decide (sv = su), c.f1.mS && decide (sv.1 = su.1),
    c.f1.mI && decide (sv.1 = xor su.1 c.f1.cI), c.f1.mD && decide (sv.1 = xor su.1 c.f1.cD),
    c.f1.cI && su.1, c.f1.cD && !su.1⟩,
   ⟨c.f2.kS && decide (sv.2.2.1 = su.2.2.1), c.f2.kR && decide (sv.2.2.1 = (!first && c.f2.pu)),
    c.f2.kL && (first || decide (c.f2.pv = (su.2.2.1 || (c.f2.s0 && c.f2.u0)))),
    su.2.2.1, sv.2.2.1, if first then su.2.2.1 else c.f2.u0, first⟩⟩

def scanInit (a : Option (Fin (Fintype.card α))) : ScanSt M := { a := a }

noncomputable def scanSeq (a : Option (Fin (Fintype.card α))) (u v : Code M m) : ℕ → ScanSt M
  | 0 => scanInit a
  | i + 1 => scanStep (scanSeq a u v i) (decide (i = 0)) (sAt u i) (sAt v i)

theorem forall_lt_succ' (P : ℕ → Prop) (i : ℕ) : (∀ j < i + 1, P j) ↔ (∀ j < i, P j) ∧ P i := by
  constructor
  · intro h; exact ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact h1 j h
    · exact h2

theorem scan_inv (a : Option (Fin (Fintype.card α))) (u v : Code M m) (i : ℕ) :
    let C := scanSeq a u v i
    C.a = a ∧
    C.rq = (if 0 < i then (sAt u 0).2.2.2 else none) ∧
    (∀ j < i, (sAt u j).2.2.1 = true → (∀ j' < i, (sAt u j').2.2.1 = true → j' = j) →
        C.rg = (sAt u j).2.1) ∧
    (∀ ch, C.ok ch = true ↔ ∀ j < i,
        (sAt v j).2.2.2 = (if j = 0 then some ch.nextState else none) ∧
        (sAt v j).2.1 = (if (sAt u j).2.2.1 then ch.write else (sAt u j).2.1)) ∧
    (C.f1.mE = true ↔ ∀ j < i, sAt v j = sAt u j) ∧
    (C.f1.mS = true ↔ ∀ j < i, (sAt v j).1 = (sAt u j).1) ∧
    (C.f1.mI = true ↔ ∀ j < i, (sAt v j).1 =
        xor (sAt u j).1 (decide (∀ j' < j, (sAt u j').1 = true))) ∧
    (C.f1.mD = true ↔ ∀ j < i, (sAt v j).1 =
        xor (sAt u j).1 (decide (∀ j' < j, (sAt u j').1 = false))) ∧
    (C.f1.cI = true ↔ ∀ j < i, (sAt u j).1 = true) ∧
    (C.f1.cD = true ↔ ∀ j < i, (sAt u j).1 = false) ∧
    (C.f2.kS = true ↔ ∀ j < i, (sAt v j).2.2.1 = (sAt u j).2.2.1) ∧
    (C.f2.kR = true ↔ ∀ j < i, (sAt v j).2.2.1 = (decide (j ≠ 0) && (sAt u (j - 1)).2.2.1)) ∧
    (C.f2.kL = true ↔ ∀ j < i, 0 < j →
        (sAt v (j - 1)).2.2.1 = ((sAt u j).2.2.1 || (decide (j = 1) && (sAt u 0).2.2.1))) ∧
    C.f2.pu = (decide (0 < i) && (sAt u (i - 1)).2.2.1) ∧
    C.f2.pv = (decide (0 < i) && (sAt v (i - 1)).2.2.1) ∧
    C.f2.u0 = (decide (0 < i) && (sAt u 0).2.2.1) ∧
    C.f2.s0 = decide (i = 1) := by
  induction i with
  | zero =>
    simp [scanSeq, scanInit]
  | succ i ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := ih
    simp only [scanSeq, scanStep]
    have hcI : (scanSeq a u v i).f1.cI = decide (∀ j' < i, (sAt u j').1 = true) := by
      rw [Bool.eq_iff_iff]; simp [h9]
    have hcD : (scanSeq a u v i).f1.cD = decide (∀ j' < i, (sAt u j').1 = false) := by
      rw [Bool.eq_iff_iff]; simp [h10]
    refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp
      · simp [Nat.pos_iff_ne_zero.1 hi, h2, hi]
    · intro j hj hmj hu
      by_cases hmi : (sAt u i).2.2.1 = true
      · have := hu i (by omega) hmi
        subst this
        simp [hmi]
      · have hji : j < i := by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
          · exact h
          · exact absurd hmj hmi
        simp only [hmi, if_false]
        exact h3 j hji hmj (fun j' hj' hm' => hu j' (by omega) hm')
    · intro ch
      rw [forall_lt_succ']
      simp only [Bool.and_eq_true, decide_eq_true_eq, h4 ch]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, forall_lt_succ', h5]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, forall_lt_succ', h6]
    · rw [hcI]
      simp only [Bool.and_eq_true, decide_eq_true_eq, forall_lt_succ', h7]
    · rw [hcD]
      simp only [Bool.and_eq_true, decide_eq_true_eq, forall_lt_succ', h8]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, forall_lt_succ', h9]
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, forall_lt_succ', h10]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, forall_lt_succ', h11]
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [forall_lt_succ', h12]
      · simp only [Bool.and_eq_true, decide_eq_true_eq, forall_lt_succ', h12]
        simp [Nat.pos_iff_ne_zero.1 hi, hi, h14]
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [forall_lt_succ', h13]
      · have hi' := Nat.pos_iff_ne_zero.1 hi
        simp only [hi', decide_false, Bool.false_or, Bool.not_false, Bool.or_false, Bool.and_eq_true,
          decide_eq_true_eq, forall_lt_succ', h13, h15, h16, h17, hi, decide_true, Bool.true_and,
          Nat.add_sub_cancel]
        simp [hi']
    · simp
    · simp
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp
      · simp [Nat.pos_iff_ne_zero.1 hi, hi, h16]
    · simp

end Submission.Tape
