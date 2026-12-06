import Mathlib
import ChallengeDeps
import Submission.Zig

/-!
# Frames on the tape

The encoding of the pure program's stack as blocks of cells, the digit odometer used to enumerate
codes, and the stream lemma that computes a pass over `List.ofFn`.
-/

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Codes Submission.Dsl

universe u
variable {α : Type u} [Fintype α] {M : ReadOnlyInputNTM α}

/-! ### Stream lemma -/

theorem accL_ofFn {R Γ : Type} (τ : R → Γ → R × Γ) :
    ∀ (m : ℕ) (g g' : Fin m → Γ) (cs : ℕ → R),
      (∀ i : Fin m, τ (cs i) (g i) = (cs (i + 1), g' i)) →
      accL τ (cs 0) (List.ofFn g) = (cs m, List.ofFn g')
  | 0, g, g', cs, h => by simp [accL]
  | m + 1, g, g', cs, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    have h0 := h 0
    simp only [Fin.val_zero] at h0
    have ih := accL_ofFn τ m (fun i => g i.succ) (fun i => g' i.succ) (fun i => cs (i + 1))
      (fun i => by simpa using h i.succ)
    have ih' : accL τ (cs 1) (List.ofFn fun i : Fin m => g i.succ) =
        (cs (m + 1), List.ofFn fun i : Fin m => g' i.succ) := ih
    simp only [zero_add] at h0
    simp only [accL, h0]
    rw [ih']

/-- Right-to-left version: cell `i` is visited with carry `cs (i+1)` and produces carry `cs i`. -/
theorem accL_ofFn_rev {R Γ : Type} (τ : R → Γ → R × Γ) :
    ∀ (m : ℕ) (g g' : Fin m → Γ) (cs : ℕ → R),
      (∀ i : Fin m, τ (cs (i + 1)) (g i) = (cs i, g' i)) →
      accL τ (cs m) (List.ofFn g).reverse = (cs 0, (List.ofFn g').reverse)
  | 0, g, g', cs, h => by simp [accL]
  | m + 1, g, g', cs, h => by
    rw [List.ofFn_succ', List.ofFn_succ']
    simp only [List.concat_eq_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, accL]
    have hl := h (Fin.last m)
    simp only [Fin.val_last] at hl
    have ih := accL_ofFn_rev τ m (fun i => g i.castSucc) (fun i => g' i.castSucc) cs
      (fun i => by simpa using h i.castSucc)
    rw [hl]
    have ih' : accL τ (cs m) (List.ofFn fun i : Fin m => g i.castSucc).reverse =
        (cs 0, (List.ofFn fun i : Fin m => g' i.castSucc).reverse) := ih
    rw [ih']

/-! ### Digits and the odometer -/

instance instFintypeSig (M : ReadOnlyInputNTM α) : Fintype (Sig M) := inferInstance

noncomputable def kS (M : ReadOnlyInputNTM α) : ℕ := Fintype.card (Sig M)

theorem kS_pos (M : ReadOnlyInputNTM α) : 0 < kS M :=
  Fintype.card_pos_iff.2 ⟨blankSig M⟩

theorem kS_two (M : ReadOnlyInputNTM α) : 2 ≤ kS M := by
  have : Fintype.card Bool ≤ Fintype.card (Sig M) :=
    Fintype.card_le_of_injective (fun b => ((b, M.blank, false, none) : Sig M))
      (fun a b h => by simpa using congrArg Prod.fst h)
  simpa [kS] using this

noncomputable def enumSig (M : ReadOnlyInputNTM α) : Sig M ≃ Fin (kS M) := Fintype.equivFin (Sig M)

/-- The digit with value `d` (the last digit if `d` is out of range). -/
noncomputable def digit (M : ReadOnlyInputNTM α) (d : ℕ) : Sig M :=
  if h : d < kS M then (enumSig M).symm ⟨d, h⟩ else (enumSig M).symm ⟨kS M - 1, by have := kS_pos M; omega⟩

noncomputable def sig0 (M : ReadOnlyInputNTM α) : Sig M := digit M 0
noncomputable def sigLast (M : ReadOnlyInputNTM α) : Sig M := digit M (kS M - 1)

theorem enum_digit {d : ℕ} (h : d < kS M) : ((enumSig M) (digit M d)).val = d := by
  simp [digit, h]

theorem digit_enum (s : Sig M) : digit M ((enumSig M s).val) = s := by
  simp [digit, (enumSig M s).isLt]

/-- Increment a digit, reporting a carry. -/
noncomputable def incS (s : Sig M) : Sig M × Bool :=
  if (enumSig M s).val + 1 < kS M then (digit M ((enumSig M s).val + 1), false) else (sig0 M, true)

/-- One step of the odometer: carry in, digit in, carry out. -/
noncomputable def odoStep (c : Bool) (s : Sig M) : Bool × Sig M :=
  if c then ((incS s).2, (incS s).1) else (false, s)

theorem digit_succ {d : ℕ} (h : d + 1 < kS M) :
    incS (digit M d) = (digit M (d + 1), false) := by
  have hd : d < kS M := by omega
  simp [incS, enum_digit hd, h]

theorem digit_succ_last {d : ℕ} (h : d + 1 = kS M) : incS (digit M d) = (sig0 M, true) := by
  have hd : d < kS M := by omega
  simp [incS, enum_digit hd, h]

/-! ### Enumeration of codes -/

variable {m : ℕ}

/-- The enumeration of codes: row 0 is the least significant digit. -/
noncomputable def eC (M : ReadOnlyInputNTM α) (m : ℕ) : Code M m ≃ Fin (kS M ^ m) :=
  (Equiv.piCongrRight fun _ => enumSig M).trans finFunctionFinEquiv

theorem eC_val (z : Code M m) :
    ((eC M m z : Fin (kS M ^ m)) : ℕ) = ∑ i : Fin m, (enumSig M (z i)).val * kS M ^ (i : ℕ) := by
  simp [eC]

noncomputable def zN (z : Code M m) (i : ℕ) : Sig M := if h : i < m then z ⟨i, h⟩ else blankSig M

noncomputable def odoCs (z : Code M m) : ℕ → Bool
  | 0 => true
  | i + 1 => (odoStep (odoCs z i) (zN z i)).1

noncomputable def newN (z : Code M m) (i : ℕ) : Sig M := (odoStep (odoCs z i) (zN z i)).2

noncomputable def odoNew (z : Code M m) : Code M m := fun i => newN z i

theorem odo_sum (z : Code M m) (j : ℕ) :
    ∑ i ∈ Finset.range j, (enumSig M (newN z i)).val * kS M ^ i +
        (if odoCs z j then kS M ^ j else 0) =
      ∑ i ∈ Finset.range j, (enumSig M (zN z i)).val * kS M ^ i + 1 := by
  induction j with
  | zero => simp [odoCs]
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hK := kS_pos M
    have hv := (enumSig M (zN z j)).isLt
    have e0 : ((enumSig M (sig0 M)) : ℕ) = 0 := enum_digit hK
    cases hc : odoCs z j with
    | false =>
      rw [hc] at ih
      have : odoCs z (j + 1) = false := by simp [odoCs, hc, odoStep]
      have hn : newN z j = zN z j := by simp [newN, hc, odoStep]
      rw [this, hn]
      simp at ih ⊢
      omega
    | true =>
      rw [hc] at ih
      by_cases hlt : (enumSig M (zN z j)).val + 1 < kS M
      · have hs : incS (zN z j) = (digit M ((enumSig M (zN z j)).val + 1), false) := by
          simp [incS, hlt]
        have h1 : odoCs z (j + 1) = false := by simp [odoCs, hc, odoStep, hs]
        have h2 : (enumSig M (newN z j)).val = (enumSig M (zN z j)).val + 1 := by
          simp [newN, hc, odoStep, hs, enum_digit hlt]
        rw [h1, h2]
        simp at ih ⊢
        nlinarith [ih]
      · have hlast : (enumSig M (zN z j)).val + 1 = kS M := by omega
        have hs : incS (zN z j) = (sig0 M, true) := by simp [incS, hlt]
        have h1 : odoCs z (j + 1) = true := by simp [odoCs, hc, odoStep, hs]
        have h2 : (enumSig M (newN z j)).val = 0 := by
          simp [newN, hc, odoStep, hs, e0]
        rw [h1, h2]
        simp at ih ⊢
        have hp : kS M ^ (j + 1) = kS M ^ j * kS M := pow_succ _ _
        have : (enumSig M (zN z j)).val * kS M ^ j + kS M ^ j = kS M ^ (j + 1) := by
          rw [hp]
          have := congrArg (fun t => kS M ^ j * t) hlast
          nlinarith [this]
        nlinarith [ih, this]

theorem sum_fin_eq (f : ℕ → ℕ) : ∑ i : Fin m, f i = ∑ i ∈ Finset.range m, f i := by
  rw [Finset.sum_range]

theorem eC_val' (z : Code M m) :
    ((eC M m z : Fin (kS M ^ m)) : ℕ) = ∑ i ∈ Finset.range m, (enumSig M (zN z i)).val * kS M ^ i := by
  rw [eC_val, Finset.sum_range (fun i => (enumSig M (zN z i)).val * kS M ^ i)]
  apply Finset.sum_congr rfl
  intro i hi
  simp [zN, i.2]

theorem newN_lt (z : Code M m) (i : Fin m) : zN (odoNew z) i = newN z i := by
  simp [zN, odoNew, i.2]

theorem eC_odo (z : Code M m) :
    ((eC M m (odoNew z) : Fin (kS M ^ m)) : ℕ) + (if odoCs z m then kS M ^ m else 0) =
      (eC M m z : ℕ) + 1 := by
  rw [eC_val', eC_val', ← odo_sum z m]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.1 hi
  simp [zN, odoNew, this]

theorem odo_nxt_some (z : Code M m) (h : odoCs z m = false) :
    ((eC M m (odoNew z) : Fin (kS M ^ m)) : ℕ) = (eC M m z : ℕ) + 1 := by
  have := eC_odo z
  rw [h] at this
  simpa using this

theorem odo_nxt_none (z : Code M m) (h : odoCs z m = true) :
    (eC M m z : ℕ) + 1 = kS M ^ m := by
  have := eC_odo z
  rw [h] at this
  have h1 := (eC M m (odoNew z)).isLt
  have h2 := (eC M m z).isLt
  simp at this
  omega

theorem odo_overflow_iff (z : Code M m) :
    odoCs z m = true ↔ (eC M m z : ℕ) + 1 = kS M ^ m := by
  constructor
  · exact odo_nxt_none z
  · intro h
    by_contra hc
    have := odo_nxt_some z (by simpa using hc)
    have := (eC M m (odoNew z)).isLt
    omega

end Submission.Tape
