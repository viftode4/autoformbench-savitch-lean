import Mathlib

/-!
# Bit arithmetic for the input head position

`testBit (p+1)` and `testBit (p-1)` as an xor with a carry/borrow, and the number with a given
list of bits.
-/

namespace Submission.Tape

theorem testBit_succ_inc : ∀ (k p : ℕ),
    (p + 1).testBit k = xor (p.testBit k) (decide (∀ j < k, p.testBit j = true))
  | 0, p => by
    rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [Nat.testBit_zero, Nat.add_mod, h]
  | k + 1, p => by
    rw [Nat.testBit_succ, Nat.testBit_succ]
    have hall : (∀ j < k + 1, p.testBit j = true) ↔ (p.testBit 0 = true ∧ ∀ j < k, (p / 2).testBit j = true) := by
      rw [Nat.forall_lt_succ_left]
      simp only [Nat.testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · have h1 : (p + 1) / 2 = p / 2 := by omega
      have h0 : p.testBit 0 = false := by simp [Nat.testBit_zero, h]
      rw [h1]
      have : ¬ (∀ j < k + 1, p.testBit j = true) := fun H => by simpa [h0] using H 0 (by omega)
      rw [decide_eq_false this]; simp
    · have h1 : (p + 1) / 2 = p / 2 + 1 := by omega
      have h0 : p.testBit 0 = true := by simp [Nat.testBit_zero, h]
      rw [h1, testBit_succ_inc k (p / 2)]
      congr 1
      apply decide_eq_decide.2
      rw [hall]; simp [h0]

theorem testBit_pred_dec : ∀ (k p : ℕ), 0 < p →
    (p - 1).testBit k = xor (p.testBit k) (decide (∀ j < k, p.testBit j = false))
  | 0, p, hp => by
    rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [Nat.testBit_zero, h] <;> omega
  | k + 1, p, hp => by
    rw [Nat.testBit_succ, Nat.testBit_succ]
    have hall : (∀ j < k + 1, p.testBit j = false) ↔ (p.testBit 0 = false ∧ ∀ j < k, (p / 2).testBit j = false) := by
      rw [Nat.forall_lt_succ_left]
      simp only [Nat.testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · have h1 : (p - 1) / 2 = p / 2 - 1 := by omega
      have h0 : p.testBit 0 = false := by simp [Nat.testBit_zero, h]
      rw [h1, testBit_pred_dec k (p / 2) (by omega)]
      congr 1
      apply decide_eq_decide.2
      rw [hall]; simp [h0]
    · have h1 : (p - 1) / 2 = p / 2 := by omega
      have h0 : p.testBit 0 = true := by simp [Nat.testBit_zero, h]
      rw [h1]
      have : ¬ (∀ j < k + 1, p.testBit j = false) := fun H => by simpa [h0] using H 0 (by omega)
      rw [decide_eq_false this]; simp

/-- The number whose little-endian bits are the list. -/
def numL : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * numL l

theorem numL_testBit : ∀ (l : List Bool) (k : ℕ), (numL l).testBit k = l.getD k false
  | [], k => by simp [numL]
  | b :: l, 0 => by
    cases b <;> simp [numL, Nat.testBit_zero] <;> omega
  | b :: l, k + 1 => by
    have : (numL (b :: l)) / 2 = numL l := by cases b <;> simp [numL] <;> omega
    rw [Nat.testBit_succ]
    simp only [numL, List.getD_cons_succ]
    rw [show ((if b = true then 1 else 0) + 2 * numL l) / 2 = numL l by cases b <;> simp <;> omega]
    exact numL_testBit l k

theorem numL_lt : ∀ l : List Bool, numL l < 2 ^ l.length
  | [] => by simp [numL]
  | b :: l => by
    have := numL_lt l
    simp only [numL, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

end Submission.Tape
