import Mathlib
import ChallengeDeps
import Submission.EdgeMath
import Submission.EdgeOps

/-!
# The final decisions of the scan

`edgeP` (the scan of `enc c` against `v` accepts) holds exactly when `v` is the code of a window
successor of `c`; `escP` holds exactly when `c` has a successor outside the window.
-/

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Codes Submission.Abs

universe u
variable {α : Type u} [Fintype α] {M : ReadOnlyInputNTM α} {m : ℕ}

noncomputable section

open Classical

def edgeP (C : ScanSt M) : Prop :=
  match C.rq with
  | none => False
  | some q => (IsHalting M q ∧ C.f1.mE = true) ∨
      (¬ IsHalting M q ∧ ∃ ch ∈ M.step q (decA C.a) C.rg,
        C.ok ch = true ∧ inOK C ch.inputMove ∧ wkOK C ch.workMove)

def edgeFin (C : ScanSt M) : Bool := decide (edgeP C)

def escP (C : ScanSt M) : Prop :=
  match C.rq with
  | none => False
  | some q => ¬ IsHalting M q ∧ ∃ ch ∈ M.step q (decA C.a) C.rg,
      (ch.inputMove = Move.right ∧ C.a ≠ none ∧ C.f1.cI = true) ∨
        (ch.workMove = Move.right ∧ C.f2.pu = true)

def escFin (C : ScanSt M) : Bool := decide (escP C)

theorem sAt_enc (c : Config M) (j : ℕ) (hj : j < m) :
    sAt (enc M m c) j = (c.inputHead.testBit j, c.workTape j, decide (c.workHead = j),
      if j = 0 then some c.state else none) := by
  simp [sAt, hj, enc]

theorem sig_eq_iff (s : Sig M) (a : Bool) (b : M.WorkSym) (c : Bool) (d : Option M.State) :
    s = (a, b, c, d) ↔ s.1 = a ∧ s.2.1 = b ∧ s.2.2.1 = c ∧ s.2.2.2 = d := by
  obtain ⟨s1, s2, s3, s4⟩ := s
  simp

theorem code_eq_iff (v : Code M m) (c' : Config M) :
    v = enc M m c' ↔ ∀ j < m, sAt v j = (c'.inputHead.testBit j, c'.workTape j,
      decide (c'.workHead = j), if j = 0 then some c'.state else none) := by
  constructor
  · rintro rfl j hj
    exact sAt_enc c' j hj
  · intro H
    funext ⟨j, hj⟩
    have h1 := H j hj
    rw [sAt_lt v ⟨j, hj⟩] at h1
    rw [h1]
    exact (sAt_enc c' j hj).symm.trans (sAt_lt _ ⟨j, hj⟩) |>.symm ▸ rfl


abbrev scanOf (w : Word α) (m : ℕ) (c : Config M) (v : Code M m) : ScanSt M :=
  scanSeq (encA (inputSymbol w c.inputHead)) (enc M m c) v m

theorem numOf_enc {c : Config M} (hc : InG M m c) : numOf (enc M m c) = c.inputHead := by
  apply Nat.eq_of_testBit_eq
  intro k
  unfold numOf
  rw [numL_testBit]
  by_cases hk : k < m
  · simp [enc, List.getD_eq_getElem?_getD, hk]
  · have h1 : c.inputHead.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hc.2.1 (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hk)))
    rw [h1]
    simp [List.getD_eq_getElem?_getD, hk]

theorem scan_facts (w : Word α) (hm : 2 ≤ m) {c : Config M} (hc : InG M m c) (v : Code M m) :
    (scanOf w m c v).rq = some c.state ∧ (scanOf w m c v).rg = c.workTape c.workHead ∧
      (scanOf w m c v).a = encA (inputSymbol w c.inputHead) := by
  obtain ⟨hA, hq, hg, -⟩ := scan_inv (encA (inputSymbol w c.inputHead)) (enc M m c) v m
  refine ⟨?_, ?_, hA⟩
  · rw [hq, if_pos (by omega), sAt_enc c 0 (by omega)]
    simp
  · have h1 := hg c.workHead hc.1 (by rw [sAt_enc c _ hc.1]; simp) (by
      intro j' hj' hmk
      rw [sAt_enc c _ hj'] at hmk
      simpa [eq_comm] using hmk)
    rw [sAt_enc c _ hc.1] at h1
    exact h1


theorem hna_of (w : Word α) (p : ℕ) (hp : p ≤ w.length) :
    encA (inputSymbol w p) = none ↔ p = w.length := by
  unfold encA inputSymbol
  rw [Option.map_eq_none_iff, List.getElem?_eq_none_iff]
  omega

theorem choice_iff (w : Word α) (hm : 2 ≤ m) {c : Config M} (hc : InG M m c)
    (hcn : c.inputHead ≤ w.length) (v : Code M m) (ch : StepChoice M.State M.WorkSym) :
    ((scanOf w m c v).ok ch = true ∧ inOK (scanOf w m c v) ch.inputMove ∧
        wkOK (scanOf w m c v) ch.workMove) ↔
      (v = enc M m (applyChoice M w c ch) ∧ InG M m (applyChoice M w c ch)) := by
  obtain ⟨-, -, -, hok, -⟩ := scan_inv (encA (inputSymbol w c.inputHead)) (enc M m c) v m
  have hu : ∀ j < m, (sAt (enc M m c) j).1 = c.inputHead.testBit j := by
    intro j hj; rw [sAt_enc c j hj]
  have hwu : ∀ j < m, (sAt (enc M m c) j).2.2.1 = decide (c.workHead = j) := by
    intro j hj; rw [sAt_enc c j hj]
  have hin := in_part w.length (encA (inputSymbol w c.inputHead)) (enc M m c) v c.inputHead
    hc.2.1 hcn (hna_of w _ hcn) hu ch.inputMove
  have hwk := wk_part hm (encA (inputSymbol w c.inputHead)) (enc M m c) v c.workHead hc.1 hwu
    ch.workMove
  have hinv : ((scanOf w m c v).ok ch = true ∧ inOK (scanOf w m c v) ch.inputMove ∧
      wkOK (scanOf w m c v) ch.workMove) ↔ ((∀ j < m, (sAt v j).2.2.2 = (if j = 0 then some ch.nextState else none) ∧
        (sAt v j).2.1 = (if (sAt (enc M m c) j).2.2.1 then ch.write else (sAt (enc M m c) j).2.1)) ∧
        (moveInputHead w.length c.inputHead ch.inputMove < 2 ^ m ∧
          ∀ j < m, (sAt v j).1 = (moveInputHead w.length c.inputHead ch.inputMove).testBit j) ∧
        (moveWorkHead c.workHead ch.workMove < m ∧
          ∀ j < m, (sAt v j).2.2.1 = decide (moveWorkHead c.workHead ch.workMove = j))) := by
    unfold scanOf
    rw [hok ch, hin, hwk]
  rw [hinv]
  constructor
  · rintro ⟨hok', ⟨hi1, hi2⟩, ⟨hw1, hw2⟩⟩
    have hinG : InG M m (applyChoice M w c ch) := by
      refine ⟨hw1, hi1, fun i hi => ?_⟩
      have hne : i ≠ c.workHead := by have := hc.1; omega
      simp only [applyChoice, hne, if_false]
      exact hc.2.2 i hi
    refine ⟨(code_eq_iff v _).2 fun j hj => ?_, hinG⟩
    obtain ⟨o1, o2⟩ := hok' j hj
    rw [sig_eq_iff]
    refine ⟨hi2 j hj, ?_, hw2 j hj, o1⟩
    rw [o2, hwu j hj, sAt_enc c j hj]
    simp only [applyChoice]
    by_cases h : c.workHead = j
    · simp [h]
    · have h' : ¬ j = c.workHead := fun e => h e.symm
      simp [h, h']
  · rintro ⟨hv, hinG⟩
    have hv' := (code_eq_iff v _).1 hv
    refine ⟨fun j hj => ?_, ⟨hinG.2.1, fun j hj => ?_⟩, ⟨hinG.1, fun j hj => ?_⟩⟩
    · obtain ⟨e1, e2, e3, e4⟩ := (sig_eq_iff _ _ _ _ _).1 (hv' j hj)
      refine ⟨e4, ?_⟩
      rw [e2, hwu j hj, sAt_enc c j hj]
      simp only [applyChoice]
      by_cases h : c.workHead = j
      · simp [h]
      · have h' : ¬ j = c.workHead := fun e => h e.symm
        simp [h, h']
    · exact ((sig_eq_iff _ _ _ _ _).1 (hv' j hj)).1
    · exact ((sig_eq_iff _ _ _ _ _).1 (hv' j hj)).2.2.1


theorem edge_iff (w : Word α) (hm : 2 ≤ m) {c : Config M} (hc : InG M m c)
    (hcn : c.inputHead ≤ w.length) (v : Code M m) :
    edgeP (scanOf w m c v) ↔ ∃ c', v = enc M m c' ∧ InG M m c' ∧ Next M w c c' := by
  obtain ⟨hrq, hrg, ha⟩ := scan_facts w hm hc v
  obtain ⟨-, -, -, -, hE, -⟩ := scan_inv (encA (inputSymbol w c.inputHead)) (enc M m c) v m
  unfold edgeP
  rw [hrq]
  simp only [hrg, ha, decA_encA]
  by_cases hh : IsHalting M c.state
  · simp only [hh, true_and, not_true_eq_false, false_and, or_false]
    have hE' : (scanOf w m c v).f1.mE = true ↔ v = enc M m c := by
      unfold scanOf
      rw [hE, code_eq_iff]
      exact forall_congr' fun j => forall_congr' fun hj => by rw [sAt_enc c j hj]
    rw [hE']
    constructor
    · rintro rfl
      exact ⟨c, rfl, hc, Or.inl ⟨hh, rfl⟩⟩
    · rintro ⟨c', hv, -, hN⟩
      rcases hN with ⟨-, rfl⟩ | ⟨hn, -⟩
      · exact hv
      · exact absurd hh hn
  · simp only [hh, not_false_eq_true, true_and, false_and, false_or]
    constructor
    · rintro ⟨ch, hmem, hok⟩
      obtain ⟨hv, hinG⟩ := (choice_iff w hm hc hcn v ch).1 hok
      exact ⟨_, hv, hinG, Or.inr ⟨hh, ch, hmem, rfl⟩⟩
    · rintro ⟨c', hv, hinG, hN⟩
      rcases hN with ⟨hh', -⟩ | ⟨-, ch, hmem, rfl⟩
      · exact absurd hh' hh
      · exact ⟨ch, hmem, (choice_iff w hm hc hcn v ch).2 ⟨hv, hinG⟩⟩

theorem esc_choice (w : Word α) (hm : 2 ≤ m) {c : Config M} (hc : InG M m c)
    (hcn : c.inputHead ≤ w.length) (ch : StepChoice M.State M.WorkSym) :
    (ch.inputMove = Move.right ∧ encA (inputSymbol w c.inputHead) ≠ none ∧
        (scanOf w m c (enc M m c)).f1.cI = true) ∨
      (ch.workMove = Move.right ∧ (scanOf w m c (enc M m c)).f2.pu = true) ↔
    ¬ InG M m (applyChoice M w c ch) := by
  obtain ⟨-, -, -, -, -, -, -, -, hcI, -, -, -, -, hpu, -⟩ :=
    scan_inv (encA (inputSymbol w c.inputHead)) (enc M m c) (enc M m c) m
  have hcI' : (scanOf w m c (enc M m c)).f1.cI = true ↔ c.inputHead + 1 = 2 ^ m := by
    unfold scanOf
    rw [hcI, ← allTrue_iff hc.2.1]
    exact forall_congr' fun j => forall_congr' fun hj => by rw [sAt_enc c j hj]
  have hpu' : (scanOf w m c (enc M m c)).f2.pu = true ↔ c.workHead + 1 = m := by
    unfold scanOf
    rw [hpu, sAt_enc c (m - 1) (by omega)]
    simp only [decide_eq_true_eq, Bool.and_eq_true, show 0 < m by omega, true_and]
    omega
  have hna := hna_of w _ hcn
  have htape : ∀ i, m ≤ i → (applyChoice M w c ch).workTape i = M.blank := by
    intro i hi
    have hne : i ≠ c.workHead := by have := hc.1; omega
    simp only [applyChoice, hne, if_false]
    exact hc.2.2 i hi
  have hInG : InG M m (applyChoice M w c ch) ↔ (moveWorkHead c.workHead ch.workMove < m ∧
      moveInputHead w.length c.inputHead ch.inputMove < 2 ^ m) := by
    constructor
    · intro h; exact ⟨h.1, h.2.1⟩
    · intro h; exact ⟨h.1, h.2, htape⟩
  rw [hInG, hcI', hpu']
  have h1 := hc.1
  have h2 := hc.2.1
  cases hi : ch.inputMove <;> cases hw : ch.workMove <;>
    simp only [moveInputHead, moveWorkHead, Nat.pred_eq_sub_one, ne_eq, reduceCtorEq, false_and,
      and_false, or_false, false_or, true_and, and_true, not_and, not_lt, hna] <;>
    first | omega | (simp only [Nat.min_def, min_def]; split_ifs <;> omega) | (simp only [false_iff, Classical.not_imp, not_le]; omega)


theorem esc_iff (w : Word α) (hm : 2 ≤ m) {c : Config M} (hc : InG M m c)
    (hcn : c.inputHead ≤ w.length) :
    escP (scanOf w m c (enc M m c)) ↔ ∃ v', Next M w c v' ∧ ¬ InG M m v' := by
  obtain ⟨hrq, hrg, ha⟩ := scan_facts w hm hc (enc M m c)
  unfold escP
  rw [hrq]
  simp only [hrg, ha, decA_encA]
  by_cases hh : IsHalting M c.state
  · simp only [hh, not_true_eq_false, false_and]
    constructor
    · intro h; exact h.elim
    · rintro ⟨v', hN, hv'⟩
      rcases hN with ⟨-, rfl⟩ | ⟨hn, -⟩
      · exact absurd hc hv'
      · exact absurd hh hn
  · simp only [hh, not_false_eq_true, true_and]
    constructor
    · rintro ⟨ch, hmem, hch⟩
      exact ⟨_, Or.inr ⟨hh, ch, hmem, rfl⟩, (esc_choice w hm hc hcn ch).1 hch⟩
    · rintro ⟨v', hN, hv'⟩
      rcases hN with ⟨hh', -⟩ | ⟨-, ch, hmem, rfl⟩
      · exact absurd hh' hh
      · exact ⟨ch, hmem, (esc_choice w hm hc hcn ch).2 hv'⟩

end

end Submission.Tape
