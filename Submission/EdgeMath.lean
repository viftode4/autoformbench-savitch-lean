import Mathlib
import ChallengeDeps
import Submission.EdgeOps

/-!
# What the scan flags say about `u` and `v`

For a code `u` whose rows hold the bits of a number `p` and the head mark of a position `h`,
`in_part` and `wk_part` express the input-move and work-move flags of the scan as statements about
the codes of the moved head positions.
-/

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Codes

universe u
variable {α : Type u} [Fintype α] {M : ReadOnlyInputNTM α} {m : ℕ}

theorem allTrue_iff {p : ℕ} (hp : p < 2 ^ m) : (∀ j < m, p.testBit j = true) ↔ p + 1 = 2 ^ m := by
  constructor
  · intro h
    have : p = 2 ^ m - 1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hi : i < m
      · simp [hi, h i hi]
      · simp only [hi, decide_false]
        exact Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))
    have := Nat.one_le_two_pow (n := m)
    omega
  · intro h j hj
    have : p = 2 ^ m - 1 := by omega
    rw [this, Nat.testBit_two_pow_sub_one]
    simp [hj]

theorem allFalse_iff {p : ℕ} (hp : p < 2 ^ m) : (∀ j < m, p.testBit j = false) ↔ p = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < m
    · exact h i hi
    · exact Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))
  · rintro rfl j _
    exact Nat.zero_testBit j

noncomputable section

def inOK (C : ScanSt M) (mv : Move) : Prop :=
  match mv with
  | Move.stay => C.f1.mS = true
  | Move.right => (C.a = none ∧ C.f1.mS = true) ∨ (C.a ≠ none ∧ C.f1.mI = true ∧ C.f1.cI = false)
  | Move.left => (C.f1.mD = true ∧ C.f1.cD = false) ∨ (C.f1.cD = true ∧ C.f1.mS = true)

def wkOK (C : ScanSt M) (mv : Move) : Prop :=
  match mv with
  | Move.stay => C.f2.kS = true
  | Move.right => C.f2.kR = true ∧ C.f2.pu = false
  | Move.left => C.f2.kL = true ∧ C.f2.pv = false

theorem in_part (n : ℕ) (a' : Option (Fin (Fintype.card α))) (u v : Code M m) (p : ℕ)
    (hp : p < 2 ^ m) (hpn : p ≤ n) (hna : a' = none ↔ p = n)
    (hu : ∀ j < m, (sAt u j).1 = p.testBit j) (mv : Move) :
    inOK (scanSeq a' u v m) mv ↔
      (moveInputHead n p mv < 2 ^ m ∧ ∀ j < m, (sAt v j).1 = (moveInputHead n p mv).testBit j) := by
  obtain ⟨hA, -, -, -, -, hS, hI, hD, hcI, hcD, -⟩ := scan_inv a' u v m
  have hS' : (scanSeq a' u v m).f1.mS = true ↔ ∀ j < m, (sAt v j).1 = p.testBit j := by
    rw [hS]
    exact forall_congr' fun j => forall_congr' fun hj => by rw [hu j hj]
  have hxI : ∀ j < m, xor (sAt u j).1 (decide (∀ j' < j, (sAt u j').1 = true)) =
      (p + 1).testBit j := by
    intro j hj
    rw [testBit_succ_inc, hu j hj]
    congr 1
    exact decide_eq_decide.2 (forall_congr' fun j' => forall_congr' fun hj' => by
      rw [hu j' (lt_trans hj' hj)])
  have hI' : (scanSeq a' u v m).f1.mI = true ↔ ∀ j < m, (sAt v j).1 = (p + 1).testBit j := by
    rw [hI]
    exact forall_congr' fun j => forall_congr' fun hj => by rw [hxI j hj]
  have hcI' : (scanSeq a' u v m).f1.cI = true ↔ p + 1 = 2 ^ m := by
    rw [hcI, ← allTrue_iff hp]
    exact forall_congr' fun j => forall_congr' fun hj => by rw [hu j hj]
  have hcD' : (scanSeq a' u v m).f1.cD = true ↔ p = 0 := by
    rw [hcD, ← allFalse_iff hp]
    exact forall_congr' fun j => forall_congr' fun hj => by rw [hu j hj]
  cases mv with
  | stay =>
    simp only [inOK, moveInputHead]
    rw [hS']
    exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩
  | right =>
    simp only [inOK, moveInputHead]
    by_cases hpn' : p = n
    · have ha : (scanSeq a' u v m).a = none := by rw [hA]; exact hna.2 hpn'
      have hmin : Nat.min (p + 1) n = p := by subst hpn'; simp
      rw [hmin, ha]
      simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
      rw [hS']
      exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩
    · have ha : (scanSeq a' u v m).a ≠ none := by
        rw [hA]; exact fun h => hpn' (hna.1 h)
      have hmin : Nat.min (p + 1) n = p + 1 := by
        have : p < n := lt_of_le_of_ne hpn hpn'
        simp only [Nat.min_def]; split_ifs <;> omega
      rw [hmin]
      simp only [ha, ne_eq, not_false_eq_true, false_and, false_or, true_and]
      rw [hI']
      have hc : (scanSeq a' u v m).f1.cI = false ↔ p + 1 < 2 ^ m := by
        rw [← Bool.not_eq_true, hcI']
        omega
      rw [hc]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  | left =>
    simp only [inOK, moveInputHead]
    by_cases hp0 : p = 0
    · have hcd : (scanSeq a' u v m).f1.cD = true := hcD'.2 hp0
      subst hp0
      simp only [hcd, Bool.true_eq_false, and_false, false_or, true_and, Nat.pred_zero]
      rw [hS']
      exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩
    · have hcd : (scanSeq a' u v m).f1.cD = false := by
        rw [← Bool.not_eq_true, hcD']; exact hp0
      have hD' : (scanSeq a' u v m).f1.mD = true ↔
          ∀ j < m, (sAt v j).1 = (p - 1).testBit j := by
        rw [hD]
        refine forall_congr' fun j => forall_congr' fun hj => ?_
        rw [testBit_pred_dec j p (Nat.pos_of_ne_zero hp0), hu j hj]
        have : decide (∀ j' < j, (sAt u j').1 = false) = decide (∀ j' < j, p.testBit j' = false) :=
          decide_eq_decide.2 (forall_congr' fun j' => forall_congr' fun hj' => by
            rw [hu j' (lt_trans hj' hj)])
        rw [this]
      simp only [hcd, Bool.false_eq_true, false_and, or_false, and_true, Nat.pred_eq_sub_one]
      rw [hD']
      exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

theorem idR (h j : ℕ) : (decide (j ≠ 0) && decide (h = j - 1)) = decide (h + 1 = j) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem idL (h j : ℕ) (hj : 0 < j) :
    (decide (h = j) || (decide (j = 1) && decide (h = 0))) = decide (h.pred = j - 1) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.pred_eq_sub_one]
  omega

theorem wk_part (hm : 2 ≤ m) (a' : Option (Fin (Fintype.card α))) (u v : Code M m) (h : ℕ)
    (hh : h < m) (hu : ∀ j < m, (sAt u j).2.2.1 = decide (h = j)) (mv : Move) :
    wkOK (scanSeq a' u v m) mv ↔
      (moveWorkHead h mv < m ∧ ∀ j < m, (sAt v j).2.2.1 = decide (moveWorkHead h mv = j)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hkS, hkR, hkL, hpu, hpv, -⟩ := scan_inv a' u v m
  have hm0 : 0 < m := by omega
  cases mv with
  | stay =>
    simp only [wkOK]
    rw [show moveWorkHead h Move.stay = h from rfl]
    rw [hkS]
    constructor
    · intro H
      exact ⟨hh, fun j hj => by rw [H j hj, hu j hj]⟩
    · intro H j hj
      rw [H.2 j hj, hu j hj]
  | right =>
    simp only [wkOK]
    rw [show moveWorkHead h Move.right = h + 1 from rfl]
    have hpu' : (scanSeq a' u v m).f2.pu = false ↔ h + 1 < m := by
      rw [hpu, hu (m - 1) (by omega)]
      simp only [hm0, decide_true, Bool.true_and, Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
      omega
    rw [hkR, hpu']
    constructor
    · rintro ⟨H, hl⟩
      refine ⟨hl, fun j hj => ?_⟩
      rw [H j hj]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [hu (j - 1) (by omega)]
        exact idR h j
    · rintro ⟨hl, H⟩
      refine ⟨fun j hj => ?_, hl⟩
      rw [H j hj]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [hu (j - 1) (by omega)]
        exact (idR h j).symm
  | left =>
    simp only [wkOK]
    rw [show moveWorkHead h Move.left = h.pred from rfl]
    have hpv' : (scanSeq a' u v m).f2.pv = false ↔ (sAt v (m - 1)).2.2.1 = false := by
      rw [hpv]
      simp [hm0]
    rw [hkL, hpv']
    have hlt : h.pred < m := lt_of_le_of_lt (Nat.pred_le _) hh
    constructor
    · rintro ⟨H, hl⟩
      refine ⟨hlt, fun j hj => ?_⟩
      by_cases hjm : j + 1 < m
      · have := H (j + 1) hjm (Nat.succ_pos j)
        simp only [Nat.add_sub_cancel] at this
        rw [this, hu (j + 1) hjm, hu 0 hm0]
        have hid := idL h (j + 1) (Nat.succ_pos j)
        simp only [Nat.add_sub_cancel] at hid
        exact hid
      · have hjm' : j = m - 1 := by omega
        subst hjm'
        rw [hl]
        symm
        rw [decide_eq_false]
        simp only [Nat.pred_eq_sub_one]
        omega
    · rintro ⟨_, H⟩
      refine ⟨fun j hj hj0 => ?_, ?_⟩
      · rw [H (j - 1) (by omega), hu j hj, hu 0 hm0]
        exact (idL h j hj0).symm
      · rw [H (m - 1) (by omega)]
        apply decide_eq_false
        simp only [Nat.pred_eq_sub_one]
        omega

end

end Submission.Tape
