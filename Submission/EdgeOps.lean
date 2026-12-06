import Mathlib
import ChallengeDeps
import Submission.Sim
import Submission.EdgeScan

/-!
# The edge and escape tests on the top block

Both tests are one program `edgeCmdG`: copy the head-position bits of `u` into the counter field
`pm`, walk the input head to that position by counting the field down, read the input symbol into
the scan registers, walk back, and run the scan pass over the rows of `u`, `v`.
-/

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Codes Submission.Dsl Submission.Prog

universe u
variable {α : Type u} [Fintype α] {M : ReadOnlyInputNTM α} {m : ℕ}

noncomputable section

/-- Cell `i` of a block whose counter field is `pm`. -/
def cellP (f : Frame (Code M m)) (root : Bool) (l : ℕ) (pm : Fin m → Bool) (i : Fin m) : Cell M :=
  { cellOf f root l i with pm := pm i }

def blockP (f : Frame (Code M m)) (root : Bool) (l : ℕ) (pm : Fin m → Bool) : List (Cell M) :=
  List.ofFn (cellP f root l pm)

theorem blockP_false (f : Frame (Code M m)) (root : Bool) (l : ℕ) :
    blockP f root l (fun _ => false) = blockOf f root l := by
  unfold blockP blockOf
  congr 1

theorem cellP_first (f : Frame (Code M m)) (root : Bool) (l : ℕ) (pm : Fin m → Bool) (i : Fin m) :
    (cellP f root l pm i).first = decide (i.val = 0) := by simp [cellP, cellOf]

theorem cellP_used (f : Frame (Code M m)) (root : Bool) (l : ℕ) (pm : Fin m → Bool) (i : Fin m) :
    (cellP f root l pm i).used = true := by simp [cellP, cellOf]

theorem ofFn_isBlock (hm : 0 < m) (cf : Fin m → Cell M) (hF : ∀ i, (cf i).first = decide (i.val = 0))
    (hU : ∀ i, (cf i).used = true) :
    ∃ b0 bs, List.ofFn cf = b0 :: bs ∧ b0.first = true ∧ (∀ g ∈ bs, g.first = false) ∧
      ∀ g ∈ b0 :: bs, g.used = true := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine ⟨cf 0, List.ofFn fun i : Fin m' => cf i.succ, List.ofFn_succ, by simp [hF], ?_, ?_⟩
  · intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
    simp [hF]
  · intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hU 0
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
      exact hU _

/-- A pass over the top block given by a per-cell equation with carries `cs`. -/
theorem exec_passR_cells (w : Word α) (s : ℕ) (τ : Reg M → Cell M → Reg M × Cell M)
    (hf : ∀ r g, (τ r g).2.first = g.first) (hm : 0 < m) (cf cf' : Fin m → Cell M)
    (hU : ∀ i, (cf i).used = true) (hF : ∀ i, (cf i).first = decide (i.val = 0))
    (cs : ℕ → Reg M) (r0 r1 : Reg M) (hc0 : cs 0 = r0) (hc1 : cs m = r1)
    (hτ : ∀ i : Fin m, τ (cs i) (cf i) = (cs (i + 1), cf' i))
    (pre : List (Cell M)) (p : ℕ) (hs : pre.length + m < s) :
    Exec w s (passR (fun g : Cell M => g.used) (fun g => g.first) τ)
      ⟨r0, p, pre.length, tapeOf {} (pre ++ List.ofFn cf)⟩
      ⟨r1, p, pre.length, tapeOf {} (pre ++ List.ofFn cf')⟩ := by
  subst hc0 hc1
  obtain ⟨b0, bs, hB, h0, hbs, hU'⟩ := ofFn_isBlock hm cf hF hU
  have hlen : (b0 :: bs).length = m := by rw [← hB]; simp
  have key : accL τ (cs 0) (List.ofFn cf) = (cs m, List.ofFn cf') := accL_ofFn τ m _ _ cs hτ
  have e := exec_passR (fun g : Cell M => g.used) (fun g => g.first) w s τ {} rfl hf b0 bs pre
    (cs 0) p hU' h0 hbs (by rw [hlen]; exact hs)
  rw [← hB, key] at e
  exact e

/-- An act that rewrites the registers (possibly from the input symbol) and moves the input head. -/
def actK (F : Reg M → Option α → Reg M) (mv : Move) : Cmd α (Reg M) (Cell M) :=
  .act (fun r a g => (F r a, g, mv, Move.stay))

theorem exec_actK (w : Word α) (s : ℕ) (F : Reg M → Option α → Reg M) (mv : Move)
    (c : Cfg (Reg M) (Cell M)) (hs : c.h < s) :
    Exec w s (actK F mv) c ⟨F c.r (inputSymbol w c.p), moveInputHead w.length c.p mv, c.h, c.tape⟩ := by
  have hx := Exec.act (w := w) (s := s) (fun r a g => (F r a, g, mv, Move.stay)) c
    (by simpa [actStep, moveWorkHead] using hs)
  have e : actStep w (fun r a g => (F r a, g, mv, Move.stay)) c =
      ⟨F c.r (inputSymbol w c.p), moveInputHead w.length c.p mv, c.h, c.tape⟩ := by
    obtain ⟨r, p, hh, t⟩ := c
    simp only [actStep, moveWorkHead]
    congr 1
    funext i
    by_cases hi : i = hh <;> simp [hi]
  rw [e] at hx
  exact hx

/-! ### Copy the selected row's input bits into the counter -/

def cpTau (sel : Cell M → Sig M) (r : Reg M) (g : Cell M) : Reg M × Cell M :=
  (r, { g with pm := (sel g).1 })

def cpCmd (sel : Cell M → Sig M) : Cmd α (Reg M) (Cell M) :=
  passR (fun g : Cell M => g.used) (fun g => g.first) (cpTau sel)

theorem exec_cp (w : Word α) (s : ℕ) (hm : 0 < m) (sel : Cell M → Sig M) (f : Frame (Code M m))
    (root : Bool) (l : ℕ) (U : Code M m) (hsel : ∀ i pm, sel (cellP f root l pm i) = U i)
    (pm0 : Fin m → Bool) (pre : List (Cell M)) (r : Reg M) (p : ℕ) (hs : pre.length + m < s) :
    Exec w s (cpCmd (α := α) sel) ⟨r, p, pre.length, tapeOf {} (pre ++ blockP f root l pm0)⟩
      ⟨r, p, pre.length, tapeOf {} (pre ++ blockP f root l (fun i => (U i).1))⟩ := by
  refine exec_passR_cells w s (cpTau sel) (fun r g => rfl) hm _ _ (cellP_used f root l pm0)
    (cellP_first f root l pm0) (fun _ => r) r r rfl rfl ?_ pre p hs
  intro i
  simp only [cpTau, hsel]
  rfl

/-! ### Is the counter nonzero? -/

def nzTau (r : Reg M) (g : Cell M) : Reg M × Cell M := ({ r with b2 := r.b2 || g.pm }, g)

def nzCmd : Cmd α (Reg M) (Cell M) :=
  .seq (regAct fun r => { r with b2 := false })
    (passR (fun g : Cell M => g.used) (fun g => g.first) nzTau)

theorem exists_lt_succ (pm : Fin m → Bool) (i : Fin m) :
    (∃ j : Fin m, j.val < i.val + 1 ∧ pm j = true) ↔
      (∃ j : Fin m, j.val < i.val ∧ pm j = true) ∨ pm i = true := by
  constructor
  · rintro ⟨j, hj, hp⟩
    by_cases h : j.val < i.val
    · exact Or.inl ⟨j, h, hp⟩
    · have : j = i := Fin.ext (by omega)
      subst this
      exact Or.inr hp
  · rintro (⟨j, hj, hp⟩ | hp)
    · exact ⟨j, by omega, hp⟩
    · exact ⟨i, by omega, hp⟩

theorem exec_nz (w : Word α) (s : ℕ) (hm : 0 < m) (f : Frame (Code M m)) (root : Bool) (l : ℕ)
    (pm : Fin m → Bool) (pre : List (Cell M)) (r : Reg M) (p : ℕ) (hs : pre.length + m < s) :
    Exec w s (nzCmd (α := α)) ⟨r, p, pre.length, tapeOf {} (pre ++ blockP f root l pm)⟩
      ⟨{ r with b2 := decide (∃ j, pm j = true) }, p, pre.length,
        tapeOf {} (pre ++ blockP f root l pm)⟩ := by
  have e1 := exec_regAct (α := α) w s (fun r => { r with b2 := false })
    ⟨r, p, pre.length, tapeOf {} (pre ++ blockP f root l pm)⟩ (by show pre.length < s; omega)
  have e2 := exec_passR_cells w s nzTau (fun r g => rfl) hm (cellP f root l pm) (cellP f root l pm)
    (cellP_used f root l pm)
    (cellP_first f root l pm)
    (fun i => { r with b2 := decide (∃ j : Fin m, j.val < i ∧ pm j = true) }) { r with b2 := false }
    { r with b2 := decide (∃ j, pm j = true) } (by simp) ?_ ?_ pre p hs
  · exact Exec.seq e1 e2
  · have : (∃ j : Fin m, j.val < m ∧ pm j = true) ↔ ∃ j, pm j = true :=
      ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, j.2, h⟩⟩
    simp only [this]
  · intro i
    simp only [nzTau, cellP]
    refine Prod.ext ?_ rfl
    show ({ r with b2 := _ } : Reg M) = { r with b2 := _ }
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact (exists_lt_succ pm i).symm

/-! ### The counter -/

def ctr (m k : ℕ) : Fin m → Bool := fun i => k.testBit i

theorem ctr_zero (m : ℕ) : ctr m 0 = fun _ => false := by
  funext i; simp [ctr]

theorem exists_testBit_iff {k : ℕ} (hk : k < 2 ^ m) : (∃ j : Fin m, k.testBit j = true) ↔ k ≠ 0 := by
  constructor
  · rintro ⟨j, hj⟩ h
    subst h
    simp at hj
  · intro hne
    by_contra hcon
    apply hne
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases him : i < m
    · by_contra hh
      exact hcon ⟨⟨i, him⟩, by simpa using hh⟩
    · push_neg at him
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) him))

/-! ### Decrement -/

def decTau (r : Reg M) (g : Cell M) : Reg M × Cell M :=
  ({ r with c0 := r.c0 && !g.pm }, { g with pm := xor g.pm r.c0 })

def decCmd : Cmd α (Reg M) (Cell M) :=
  .seq (regAct fun r => { r with c0 := true })
    (passR (fun g : Cell M => g.used) (fun g => g.first) decTau)

theorem exec_dec (w : Word α) (s : ℕ) (hm : 0 < m) (f : Frame (Code M m)) (root : Bool) (l : ℕ)
    (k : ℕ) (hk : 0 < k) (pre : List (Cell M)) (r : Reg M) (p : ℕ) (hs : pre.length + m < s) :
    ∃ r1 : Reg M, r1.pc = r.pc ∧ r1.fa = r.fa ∧ r1.fe = r.fe ∧ r1.sc = r.sc ∧ r1.b2 = r.b2 ∧
      Exec w s (decCmd (α := α)) ⟨r, p, pre.length, tapeOf {} (pre ++ blockP f root l (ctr m k))⟩
        ⟨r1, p, pre.length, tapeOf {} (pre ++ blockP f root l (ctr m (k - 1)))⟩ := by
  have e1 := exec_regAct (α := α) w s (fun r => { r with c0 := true })
    ⟨r, p, pre.length, tapeOf {} (pre ++ blockP f root l (ctr m k))⟩ (by show pre.length < s; omega)
  have e2 := exec_passR_cells w s decTau (fun r g => rfl) hm (cellP f root l (ctr m k))
    (cellP f root l (ctr m (k - 1))) (cellP_used f root l _) (cellP_first f root l _)
    (fun i => { r with c0 := decide (∀ j : ℕ, j < i → k.testBit j = false) }) { r with c0 := true }
    { r with c0 := decide (∀ j : Fin m, k.testBit j = false) } (by simp) ?_ ?_ pre p hs
  · exact ⟨{ r with c0 := decide (∀ j : Fin m, k.testBit j = false) }, rfl, rfl, rfl, rfl, rfl,
      Exec.seq e1 e2⟩
  · have : decide (∀ j : ℕ, j < m → k.testBit j = false) = decide (∀ j : Fin m, k.testBit j = false) :=
      decide_eq_decide.2 ⟨fun h j => h j j.2, fun h j hj => h ⟨j, hj⟩⟩
    exact congrArg (fun b => ({ r with c0 := b } : Reg M)) this
  · intro i
    have hb := testBit_pred_dec i k hk
    simp only [decTau, cellP, ctr]
    refine Prod.ext ?_ ?_
    · show ({ r with c0 := _ } : Reg M) = { r with c0 := _ }
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, forall_lt_succ']
    · simp only [hb]

/-! ### Moving the input head -/

def mvAct (mv : Move) : Cmd α (Reg M) (Cell M) := actK (fun r _ => r) mv

theorem exec_mv (w : Word α) (s : ℕ) (mv : Move) (c : Cfg (Reg M) (Cell M)) (hs : c.h < s) :
    Exec w s (mvAct (α := α) mv) c ⟨c.r, moveInputHead w.length c.p mv, c.h, c.tape⟩ :=
  exec_actK w s (fun r _ => r) mv c hs

def stepLoop (mv : Move) : Cmd α (Reg M) (Cell M) := .seq decCmd (.seq (mvAct mv) nzCmd)

theorem exec_loop_seek (w : Word α) (s : ℕ) (hm : 0 < m) (mv : Move) (f : Frame (Code M m))
    (root : Bool) (l : ℕ) (pre : List (Cell M)) (hs : pre.length + m < s) :
    ∀ (k : ℕ), k < 2 ^ m → ∀ (r : Reg M) (p : ℕ), r.b2 = decide (k ≠ 0) →
      ∃ r' : Reg M, r'.pc = r.pc ∧ r'.fa = r.fa ∧ r'.fe = r.fe ∧ r'.sc = r.sc ∧
        Exec w s (Cmd.loop (fun r _ _ => r.b2) (stepLoop (α := α) mv))
          ⟨r, p, pre.length, tapeOf {} (pre ++ blockP f root l (ctr m k))⟩
          ⟨r', (fun q => moveInputHead w.length q mv)^[k] p, pre.length,
            tapeOf {} (pre ++ blockP f root l (ctr m 0))⟩ := by
  intro k
  induction k with
  | zero =>
    intro _ r p hb
    refine ⟨r, rfl, rfl, rfl, rfl, ?_⟩
    have : r.b2 = false := by simpa using hb
    exact Exec.loop_f this
  | succ k ih =>
    intro hk r p hb
    have hb' : r.b2 = true := by simpa using hb
    have hk' : k < 2 ^ m := by omega
    obtain ⟨r1, h1pc, h1fa, h1fe, h1sc, _, e1⟩ := exec_dec w s hm f root l (k + 1) (Nat.succ_pos k)
      pre r p hs
    simp only [Nat.add_sub_cancel] at e1
    have e2 := exec_mv w s mv
      ⟨r1, p, pre.length, tapeOf {} (pre ++ blockP f root l (ctr m k))⟩ (by show pre.length < s; omega)
    have e3 := exec_nz w s hm f root l (ctr m k) pre r1 (moveInputHead w.length p mv) hs
    have hb2 : ({ r1 with b2 := decide (∃ j, ctr m k j = true) } : Reg M).b2 = decide (k ≠ 0) := by
      show decide (∃ j : Fin m, k.testBit j = true) = _
      exact decide_eq_decide.2 (exists_testBit_iff hk')
    obtain ⟨r', hpc, hfa, hfe, hsc, eL⟩ := ih hk' _ (moveInputHead w.length p mv) hb2
    refine ⟨r', hpc.trans h1pc, hfa.trans h1fa, hfe.trans h1fe, hsc.trans h1sc, ?_⟩
    rw [Function.iterate_succ_apply]
    exact Exec.loop_t hb' (Exec.seq e1 (Exec.seq e2 e3)) eL

def seekLoop (mv : Move) : Cmd α (Reg M) (Cell M) :=
  .seq nzCmd (.loop (fun r _ _ => r.b2) (stepLoop mv))

theorem exec_seekLoop (w : Word α) (s : ℕ) (hm : 0 < m) (mv : Move) (f : Frame (Code M m))
    (root : Bool) (l : ℕ) (k : ℕ) (hk : k < 2 ^ m) (pre : List (Cell M)) (r : Reg M) (p : ℕ)
    (hs : pre.length + m < s) :
    ∃ r' : Reg M, r'.pc = r.pc ∧ r'.fa = r.fa ∧ r'.fe = r.fe ∧ r'.sc = r.sc ∧
      Exec w s (seekLoop (α := α) mv)
        ⟨r, p, pre.length, tapeOf {} (pre ++ blockP f root l (ctr m k))⟩
        ⟨r', (fun q => moveInputHead w.length q mv)^[k] p, pre.length,
          tapeOf {} (pre ++ blockP f root l (ctr m 0))⟩ := by
  have e1 := exec_nz w s hm f root l (ctr m k) pre r p hs
  have hb : ({ r with b2 := decide (∃ j, ctr m k j = true) } : Reg M).b2 = decide (k ≠ 0) := by
    show decide (∃ j : Fin m, k.testBit j = true) = _
    exact decide_eq_decide.2 (exists_testBit_iff hk)
  obtain ⟨r', hpc, hfa, hfe, hsc, eL⟩ := exec_loop_seek w s hm mv f root l pre hs k hk _ p hb
  exact ⟨r', hpc, hfa, hfe, hsc, Exec.seq e1 eL⟩

/-! ### Reading the input symbol -/

def encA (a : Option α) : Option (Fin (Fintype.card α)) := a.map (Fintype.equivFin α)

def decA (a : Option (Fin (Fintype.card α))) : Option α := a.map (Fintype.equivFin α).symm

theorem decA_encA (a : Option α) : decA (encA a) = a := by
  cases a <;> simp [decA, encA]

def seekRead : Cmd α (Reg M) (Cell M) :=
  actK (fun r a => { r with sc := scanInit (encA a) }) Move.stay

theorem exec_read (w : Word α) (s : ℕ) (c : Cfg (Reg M) (Cell M)) (hs : c.h < s) :
    Exec w s (seekRead (α := α) (M := M)) c
      ⟨{ c.r with sc := scanInit (encA (inputSymbol w c.p)) }, c.p, c.h, c.tape⟩ :=
  exec_actK w s _ Move.stay c hs

/-! ### The scan pass -/

def scanTau (su sv : Cell M → Sig M) (r : Reg M) (g : Cell M) : Reg M × Cell M :=
  ({ r with sc := scanStep r.sc g.first (su g) (sv g) }, g)

def scanCmd (su sv : Cell M → Sig M) : Cmd α (Reg M) (Cell M) :=
  passR (fun g : Cell M => g.used) (fun g => g.first) (scanTau su sv)

theorem exec_scan (w : Word α) (s : ℕ) (hm : 0 < m) (su sv : Cell M → Sig M) (f : Frame (Code M m))
    (root : Bool) (l : ℕ) (U V : Code M m) (hsu : ∀ i pm, su (cellP f root l pm i) = U i)
    (hsv : ∀ i pm, sv (cellP f root l pm i) = V i) (pm : Fin m → Bool)
    (a : Option (Fin (Fintype.card α))) (pre : List (Cell M)) (r : Reg M) (hr : r.sc = scanInit a)
    (p : ℕ) (hs : pre.length + m < s) :
    Exec w s (scanCmd (α := α) su sv) ⟨r, p, pre.length, tapeOf {} (pre ++ blockP f root l pm)⟩
      ⟨{ r with sc := scanSeq a U V m }, p, pre.length, tapeOf {} (pre ++ blockP f root l pm)⟩ := by
  refine exec_passR_cells w s (scanTau su sv) (fun r g => rfl) hm _ _ (cellP_used f root l pm)
    (cellP_first f root l pm) (fun i => { r with sc := scanSeq a U V i }) r
    { r with sc := scanSeq a U V m } ?_ rfl ?_ pre p hs
  · show ({ r with sc := scanInit a } : Reg M) = r
    rw [← hr]
  · intro i
    simp only [scanTau, hsu, hsv, cellP_first]
    refine Prod.ext ?_ rfl
    show ({ r with sc := _ } : Reg M) = { r with sc := _ }
    congr 1
    simp only [scanSeq, sAt_lt]

/-! ### The whole test -/

def edgeCmdG (su sv : Cell M → Sig M) (fin : ScanSt M → Bool) : Cmd α (Reg M) (Cell M) :=
  .seq (cpCmd su) (.seq (seekLoop Move.right) (.seq seekRead (.seq (cpCmd su)
    (.seq (seekLoop Move.left) (.seq (scanCmd su sv) (regAct fun r => { r with b1 := fin r.sc }))))))

def numOf (U : Code M m) : ℕ := numL (List.ofFn fun k : Fin m => (U k).1)

theorem numOf_lt (U : Code M m) : numOf U < 2 ^ m := by
  simpa [numOf] using numL_lt (List.ofFn fun k : Fin m => (U k).1)

theorem ctr_numOf (U : Code M m) : ctr m (numOf U) = fun i => (U i).1 := by
  funext i
  simp [ctr, numOf, numL_testBit]

theorem iter_right (n k : ℕ) : (fun q => moveInputHead n q Move.right)^[k] 0 = min k n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [moveInputHead, Nat.min_def, min_def]
    split_ifs <;> omega

theorem iter_left (n : ℕ) : ∀ (k q : ℕ), q ≤ k → (fun q => moveInputHead n q Move.left)^[k] q = 0
  | 0, q, h => by simpa using h
  | k + 1, q, h => by
    rw [Function.iterate_succ_apply]
    apply iter_left n k
    simp only [moveInputHead, Nat.pred_eq_sub_one]
    omega

theorem inputSymbol_min (w : Word α) (k : ℕ) : inputSymbol w (min k w.length) = inputSymbol w k := by
  unfold inputSymbol
  by_cases h : k < w.length
  · rw [min_eq_left h.le]
  · rw [min_eq_right (not_lt.1 h)]
    rw [List.getElem?_eq_none (le_refl _), List.getElem?_eq_none (not_lt.1 h)]

theorem exec_edgeCmdG (w : Word α) (s : ℕ) (hm : 0 < m) (su sv : Cell M → Sig M)
    (fin : ScanSt M → Bool) (f : Frame (Code M m)) (root : Bool) (l : ℕ) (U V : Code M m)
    (hsu : ∀ i pm, su (cellP f root l pm i) = U i) (hsv : ∀ i pm, sv (cellP f root l pm i) = V i)
    (pre : List (Cell M)) (r : Reg M) (hs : pre.length + m < s) :
    ∃ r' : Reg M, r'.pc = r.pc ∧ r'.fa = r.fa ∧ r'.fe = r.fe ∧
      r'.b1 = fin (scanSeq (encA (inputSymbol w (numOf U))) U V m) ∧
      Exec w s (edgeCmdG (α := α) su sv fin) ⟨r, 0, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩
        ⟨r', 0, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩ := by
  have hk := numOf_lt U
  have hz : blockP f root l (ctr m 0) = blockOf f root l := by rw [ctr_zero, blockP_false]
  rw [← hz]
  set k := numOf U with hkdef
  have hc : ctr m k = fun i => (U i).1 := ctr_numOf U
  have e1 := exec_cp w s hm su f root l U hsu (ctr m 0) pre r 0 hs
  rw [← hc] at e1
  obtain ⟨r2, h2pc, h2fa, h2fe, h2sc, e2⟩ := exec_seekLoop w s hm Move.right f root l k hk pre r 0 hs
  rw [iter_right] at e2
  have e3 := exec_read w s ⟨r2, min k w.length, pre.length, tapeOf {} (pre ++ blockP f root l (ctr m 0))⟩
    (by show pre.length < s; omega)
  simp only [inputSymbol_min] at e3
  have e4 := exec_cp w s hm su f root l U hsu (ctr m 0) pre
    { r2 with sc := scanInit (encA (inputSymbol w k)) } (min k w.length) hs
  rw [← hc] at e4
  obtain ⟨r5, h5pc, h5fa, h5fe, h5sc, e5⟩ := exec_seekLoop w s hm Move.left f root l k hk pre
    { r2 with sc := scanInit (encA (inputSymbol w k)) } (min k w.length) hs
  rw [iter_left w.length k _ (min_le_left _ _)] at e5
  have e6 := exec_scan w s hm su sv f root l U V hsu hsv (ctr m 0) (encA (inputSymbol w k)) pre r5
    h5sc 0 hs
  have e7 := exec_regAct (α := α) w s (fun r => { r with b1 := fin r.sc })
    ⟨{ r5 with sc := scanSeq (encA (inputSymbol w k)) U V m }, 0, pre.length,
      tapeOf {} (pre ++ blockP f root l (ctr m 0))⟩ (by show pre.length < s; omega)
  exact ⟨{ { r5 with sc := scanSeq (encA (inputSymbol w k)) U V m } with
      b1 := fin (scanSeq (encA (inputSymbol w k)) U V m) }, h5pc.trans h2pc, h5fa.trans h2fa, h5fe.trans h2fe, rfl,
    Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 (Exec.seq e5 (Exec.seq e6 e7)))))⟩

/-- The operations record built from the two final decision functions. -/
def opsOf (ef xf : ScanSt M → Bool) : Ops M where
  edgeC := edgeCmdG (fun g => g.u) (fun g => g.v) ef
  escC := edgeCmdG (fun g => g.z) (fun g => g.z) xf
  Eb := fun w m u v => ef (scanSeq (encA (inputSymbol w (numOf u))) u v m)
  escF := fun w m z => xf (scanSeq (encA (inputSymbol w (numOf z))) z z m)
  edge_spec := fun w s m hm f root l pre r hs => by
    obtain ⟨r', h1, h2, h3, h4, e⟩ := exec_edgeCmdG w s hm (fun g => g.u) (fun g => g.v) ef f root l
      f.u f.v (fun i pm => rfl) (fun i pm => rfl) pre r (by omega)
    exact ⟨r', h1, h2, h3, h4, e⟩
  esc_spec := fun w s m hm f root l pre r hs => by
    obtain ⟨r', h1, h2, h3, h4, e⟩ := exec_edgeCmdG w s hm (fun g => g.z) (fun g => g.z) xf f root l
      f.z f.z (fun i pm => rfl) (fun i pm => rfl) pre r (by omega)
    exact ⟨r', h1, h2, h3, h4, e⟩

end

end Submission.Tape
