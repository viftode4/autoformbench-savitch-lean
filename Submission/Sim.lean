import Mathlib
import ChallengeDeps
import Submission.Ops

/-!
# The tape machine simulates the pure Savitch program

`stackCells` lays the frames of a state out as blocks (bottom frame first) after the template block
`pre`; `Sim` says a configuration represents a state.  The macro-instruction `bodyCmd` performs one
step of `Spec.step`.  The in-place edge and escape tests are abstracted by `Ops`.
-/

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Codes Submission.Dsl Submission.Prog

universe u
variable {α : Type u} [Fintype α] {M : ReadOnlyInputNTM α} {m : ℕ}

theorem digit_inj {a b : ℕ} (ha : a < kS M) (hb : b < kS M) : digit M a = digit M b ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun x => ((enumSig M) x).val) h
    simpa [enum_digit ha, enum_digit hb] using this
  · rintro rfl; rfl

theorem eC_symm_zero (h : 0 < kS M ^ m) : (eC M m).symm ⟨0, h⟩ = fun _ => sig0 M := by
  apply (eC M m).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  have h0 : ((enumSig M) (sig0 M)).val = 0 := enum_digit (kS_pos M)
  rw [eC_val]
  simp [h0]

/-- Abstract in-place tests on the top block: edge and escape. -/
structure Ops (M : ReadOnlyInputNTM α) where
  edgeC : Cmd α (Reg M) (Cell M)
  escC : Cmd α (Reg M) (Cell M)
  Eb : Word α → (m : ℕ) → Code M m → Code M m → Bool
  escF : Word α → (m : ℕ) → Code M m → Bool
  edge_spec : ∀ (w : Word α) (s m : ℕ) (_ : 0 < m) (f : Frame (Code M m)) (root : Bool) (l : ℕ)
    (pre : List (Cell M)) (r : Reg M), pre.length + m < s →
      ∃ r' : Reg M, r'.pc = r.pc ∧ r'.fa = r.fa ∧ r'.fe = r.fe ∧ r'.b1 = Eb w m f.u f.v ∧
        Exec w s edgeC ⟨r, 0, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩
          ⟨r', 0, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩
  esc_spec : ∀ (w : Word α) (s m : ℕ) (_ : 0 < m) (f : Frame (Code M m)) (root : Bool) (l : ℕ)
    (pre : List (Cell M)) (r : Reg M), pre.length + m < s →
      ∃ r' : Reg M, r'.pc = r.pc ∧ r'.fa = r.fa ∧ r'.fe = r.fe ∧ r'.b1 = escF w m f.z ∧
        Exec w s escC ⟨r, 0, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩
          ⟨r', 0, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩

open Classical in
/-- The pure program for width `m`. -/
noncomputable def specOf (ops : Ops M) (w : Word α) (m : ℕ) (init : Code M m) : Spec (Code M m) where
  N := kS M ^ m
  hN := pow_pos (kS_pos M) m
  e := eC M m
  D := (m + 1) * kS M - 2
  init := init
  Eb := ops.Eb w m
  accF := fun x => decide (AccCode M m x)
  escF := ops.escF w m

theorem specOf_z0 (ops : Ops M) (w : Word α) (init : Code M m) :
    (specOf ops w m init).z0 = fun _ => sig0 M := eC_symm_zero _

theorem specOf_nxt (ops : Ops M) (w : Word α) (init : Code M m) (z : Code M m) :
    (specOf ops w m init).nxt z = if odoCs z m then none else some (odoNew z) := by
  unfold Spec.nxt
  by_cases hc : odoCs z m = true
  · have := (odo_overflow_iff z).1 hc
    have hn : ¬ (((specOf ops w m init).e z).val + 1 < (specOf ops w m init).N) := by
      show ¬ (((eC M m) z).val + 1 < kS M ^ m)
      omega
    rw [dif_neg hn]
    simp [hc]
  · have hc' : odoCs z m = false := by simpa using hc
    have h1 := odo_nxt_some z hc'
    have h2 := (eC M m (odoNew z)).isLt
    have hlt : (((specOf ops w m init).e z).val + 1 < (specOf ops w m init).N) := by
      show (((eC M m) z).val + 1 < kS M ^ m)
      omega
    rw [dif_pos hlt]
    simp only [hc', Bool.false_eq_true, ↓reduceIte]
    congr 1
    show (eC M m).symm ⟨((eC M m) z).val + 1, _⟩ = odoNew z
    apply (eC M m).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext h1.symm

theorem advance_fa {V : Type} (S : Spec V) (p : Frame V) (rest : List (Frame V)) (fa fe : Bool) :
    (S.advance p rest fa fe).fa = fa := by
  unfold Spec.advance
  rcases S.nxt p.z with _ | z' <;> simp
  split_ifs <;> rfl

theorem advance_fe {V : Type} (S : Spec V) (p : Frame V) (rest : List (Frame V)) (fa fe : Bool) :
    (S.advance p rest fa fe).fe = fe := by
  unfold Spec.advance
  rcases S.nxt p.z with _ | z' <;> simp
  split_ifs <;> rfl

/-! ### Layout of the stack on the tape -/

noncomputable def stackCells : List (Frame (Code M m)) → List (Cell M)
  | [] => []
  | f :: rest => stackCells rest ++ blockOf f false rest.length

/-- Everything below the top block (the head sits on the first cell of the top block). -/
noncomputable def topPre (tmpl : List (Cell M)) : List (Frame (Code M m)) → List (Cell M)
  | [] => []
  | _ :: rest => tmpl ++ stackCells rest

/-- The top block of the whole tape (the template if the stack is empty). -/
noncomputable def lastBlk (tmpl : List (Cell M)) : List (Frame (Code M m)) → List (Cell M)
  | [] => tmpl
  | f :: rest => blockOf f false rest.length

theorem pre_split (tmpl : List (Cell M)) (fs : List (Frame (Code M m))) :
    tmpl ++ stackCells fs = topPre tmpl fs ++ lastBlk tmpl fs := by
  cases fs <;> simp [topPre, lastBlk, stackCells, List.append_assoc]

theorem stackCells_length (fs : List (Frame (Code M m))) :
    (stackCells fs).length = fs.length * m := by
  induction fs with
  | nil => simp [stackCells]
  | cons f rest ih => simp [stackCells, ih, blockOf_length, Nat.succ_mul]

def TmplOk (tmpl : List (Cell M)) (m : ℕ) : Prop :=
  tmpl.length = m ∧ ∃ g0 bs', tmpl = g0 :: bs' ∧ g0.first = true ∧ (∀ g ∈ bs', g.first = false)

theorem lastBlk_isBlock {tmpl : List (Cell M)} (hm : 0 < m) (hT : TmplOk tmpl m)
    (fs : List (Frame (Code M m))) :
    ∃ g0 bs', lastBlk tmpl fs = g0 :: bs' ∧ g0.first = true ∧ (∀ g ∈ bs', g.first = false) := by
  cases fs with
  | nil => obtain ⟨_, g0, bs', h, h1, h2⟩ := hT; exact ⟨g0, bs', h, h1, h2⟩
  | cons f rest =>
    obtain ⟨b0, bs, hB, h0, hbs, _⟩ := blockOf_isBlock hm f false rest.length
    exact ⟨b0, bs, hB, h0, hbs⟩

theorem blockOf_cons (hm : 0 < m) (f : Frame (Code M m)) (root : Bool) (l : ℕ) :
    ∃ bs, blockOf f root l = cellOf f root l ⟨0, hm⟩ :: bs := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  unfold blockOf
  exact ⟨_, List.ofFn_succ⟩

theorem tape_top (hm : 0 < m) (f : Frame (Code M m)) (root : Bool) (l : ℕ) (pre : List (Cell M)) :
    tapeOf {} (pre ++ blockOf f root l) pre.length = cellOf f root l ⟨0, hm⟩ := by
  obtain ⟨bs, hb⟩ := blockOf_cons hm f root l
  rw [hb]
  simp [tapeOf, List.getD_append_right]

/-- The simulation relation between a pure state and a machine configuration. -/
structure Sim (tmpl : List (Cell M)) (st : St (Code M m)) (c : Cfg (Reg M) (Cell M)) : Prop where
  pc : c.r.pc = st.pc
  fa : c.r.fa = st.fa
  fe : c.r.fe = st.fe
  inp : c.p = 0
  head : c.h = (topPre tmpl st.fs).length
  tape : c.tape = tapeOf {} (tmpl ++ stackCells st.fs)

theorem exec_popTop (w : Word α) (s : ℕ) (hm : 0 < m) {tmpl : List (Cell M)} (hT : TmplOk tmpl m)
    (f : Frame (Code M m)) (rest : List (Frame (Code M m))) (r : Reg M) (p : ℕ)
    (hs : (tmpl ++ stackCells (f :: rest)).length < s) :
    Exec w s (popCmd (α := α))
      ⟨r, p, (topPre tmpl (f :: rest)).length, tapeOf {} (tmpl ++ stackCells (f :: rest))⟩
      ⟨r, p, (topPre tmpl rest).length, tapeOf {} (tmpl ++ stackCells rest)⟩ := by
  obtain ⟨g0, bs', hlb, h0, hbs'⟩ := lastBlk_isBlock hm hT rest
  obtain ⟨b0, bs, hB, hb0, hbs, hU⟩ := blockOf_isBlock hm f false rest.length
  have hsp := pre_split tmpl rest
  rw [hlb] at hsp
  have e1 : topPre tmpl (f :: rest) = tmpl ++ stackCells rest := rfl
  have e2 : tmpl ++ stackCells (f :: rest) = (tmpl ++ stackCells rest) ++ blockOf f false rest.length := by
    simp [stackCells, List.append_assoc]
  have hs' := hs
  rw [e2, hsp] at hs'
  simp only [List.length_append, blockOf_length] at hs'
  have e := exec_pop w s (topPre tmpl rest) g0 bs' h0 hbs' (blockOf f false rest.length)
    (fun g hg => by
      rw [hB] at hg
      exact (hU g hg).1) r p (by
        simp only [List.length_append, blockOf_length, List.length_cons]
        omega)
  rw [e1, e2, hsp]
  exact e

/-! ### Level tests -/

theorem digit_eq_iff {a b : ℕ} (ha : a < kS M) (hb : b < kS M) : digit M a = digit M b ↔ a = b :=
  digit_inj ha hb

theorem leaf_bool (hm : 0 < m) {l : ℕ} (hl : l < (m + 1) * kS M) :
    ((!decide (l % (m + 1) < m)) && decide (digit M (l / (m + 1)) = sigLast M)) =
      decide (l + 1 = (m + 1) * kS M) := by
  have hK := kS_pos M
  obtain ⟨q, hq⟩ : ∃ q, kS M = q + 1 := ⟨kS M - 1, by omega⟩
  have hdiv : l / (m + 1) < kS M := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
  have hsl : sigLast M = digit M q := by simp [sigLast, hq]
  have hmod := Nat.mod_lt l (show 0 < m + 1 by omega)
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, hsl,
    digit_eq_iff hdiv (show q < kS M by omega), not_lt]
  constructor
  · rintro ⟨hb, ha⟩
    have h1 := Nat.div_add_mod l (m + 1)
    have hb' : l % (m + 1) = m := by omega
    rw [ha, hb'] at h1
    rw [hq]; nlinarith
  · intro h
    have hl' : l = (m + 1) * q + m := by rw [hq] at h; nlinarith
    have := (Nat.div_mod_unique (show 0 < m + 1 by omega) (a := l) (d := q) (c := m)).2
      ⟨by rw [hl']; ring, by omega⟩
    exact ⟨by omega, this.1⟩

theorem root_bool (hm : 0 < m) {l : ℕ} (hl : l < (m + 1) * kS M) :
    (decide (l % (m + 1) = 0) && decide (digit M (l / (m + 1)) = sig0 M)) = decide (l = 0) := by
  have hK := kS_pos M
  have hdiv : l / (m + 1) < kS M := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, sig0, digit_eq_iff hdiv hK]
  constructor
  · rintro ⟨h1, h2⟩
    have h := Nat.div_add_mod l (m + 1)
    rw [h1, h2] at h; omega
  · rintro rfl; simp

/-! ### The macro-instruction -/

def isCallT (r : Reg M) (_ : Option α) (_ : Cell M) : Bool := decide (r.pc = Submission.Prog.PC.call)
def retSideT (r : Reg M) (_ : Option α) (_ : Cell M) : Bool :=
  match r.pc with | .ret _ true => true | _ => false
def retValT (r : Reg M) : Bool := match r.pc with | .ret true _ => true | _ => false
def retValT' (r : Reg M) (_ : Option α) (_ : Cell M) : Bool := retValT r
def c0T (r : Reg M) (_ : Option α) (_ : Cell M) : Bool := r.c0
noncomputable def leafT (r : Reg M) (_ : Option α) (g : Cell M) : Bool := !r.b2 && decide (g.w = sigLast M)
noncomputable def rootT (r : Reg M) (_ : Option α) (g : Cell M) : Bool := g.rho && decide (g.w = sig0 M)

/-- An act that reads the first cell of the top block into the registers. -/
def readAct (F : Reg M → Cell M → Reg M) : Cmd α (Reg M) (Cell M) :=
  .act fun r _ g => (F r g, g, Move.stay, Move.stay)

theorem exec_readTop (w : Word α) (s : ℕ) (hm : 0 < m) (F : Reg M → Cell M → Reg M)
    (f : Frame (Code M m)) (root : Bool) (l : ℕ) (pre : List (Cell M)) (r : Reg M) (p : ℕ)
    (hs : pre.length < s) :
    Exec w s (readAct (α := α) F) ⟨r, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩
      ⟨F r (cellOf f root l ⟨0, hm⟩), p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩ := by
  obtain ⟨bs, hb⟩ := blockOf_cons hm f root l
  rw [hb]
  have := exec_actAt w s (fun r _ g => (F r g, g, Move.stay, Move.stay)) ({} : Cell M) pre bs
    (cellOf f root l ⟨0, hm⟩) r p (by simp only [moveWorkHead]; exact hs)
  simpa [moveInputHead, moveWorkHead, readAct] using this

noncomputable def accTest (M : ReadOnlyInputNTM α) (s : Sig M) : Bool :=
  decide (s.2.2.2 = some M.accept)

variable (edgeC escC : Cmd α (Reg M) (Cell M))

noncomputable def baseCmd : Cmd α (Reg M) (Cell M) :=
  .seq edgeC (.seq eqCmd (.seq (readAct fun r g => {r with pc := .ret (r.c0 || r.b1) g.side}) popCmd))

noncomputable def callCmd : Cmd α (Reg M) (Cell M) :=
  .seq nonePCmd (.branch leafT (baseCmd edgeC) (.seq z0Cmd (pushCmd false)))

noncomputable def advCmd : Cmd α (Reg M) (Cell M) :=
  .seq odoCmd (.branch c0T
    (.branch rootT (.seq (regAct fun r => {r with pc := .done}) popCmd)
      (.seq (readAct fun r g => {r with pc := .ret false g.side}) popCmd))
    (.seq (regAct fun r => {r with pc := .call}) (pushCmd false)))

noncomputable def retRCmd : Cmd α (Reg M) (Cell M) :=
  .branch retValT'
    (.seq (readAct fun r g => {r with pc := .ret true g.side}) popCmd)
    (advCmd)

noncomputable def accUpd (r : Reg M) (g : Cell M) : Reg M :=
  {r with fa := r.fa || (retValT r && accTest M g.z), fe := r.fe || (retValT r && r.b1)}

noncomputable def retLCmd : Cmd α (Reg M) (Cell M) :=
  .branch rootT
    (.seq escC (.seq (readAct accUpd) advCmd))
    (.branch retValT' (.seq (regAct fun r => {r with pc := .call}) (pushCmd true)) advCmd)

noncomputable def bodyCmd : Cmd α (Reg M) (Cell M) :=
  .branch isCallT (callCmd edgeC) (.branch retSideT retRCmd (retLCmd escC))

/-- The configuration representing the stack `fs`. -/
noncomputable def cfgOf (tmpl : List (Cell M)) (fs : List (Frame (Code M m))) (r : Reg M) :
    Cfg (Reg M) (Cell M) :=
  ⟨r, 0, (topPre tmpl fs).length, tapeOf {} (tmpl ++ stackCells fs)⟩

theorem cfgOf_cons (tmpl : List (Cell M)) (f : Frame (Code M m)) (rest : List (Frame (Code M m)))
    (r : Reg M) :
    cfgOf tmpl (f :: rest) r = ⟨r, 0, (tmpl ++ stackCells rest).length,
      tapeOf {} ((tmpl ++ stackCells rest) ++ blockOf f false rest.length)⟩ := by
  simp [cfgOf, topPre, stackCells, List.append_assoc]

theorem cfgOf_nil (tmpl : List (Cell M)) (r : Reg M) :
    cfgOf tmpl ([] : List (Frame (Code M m))) r = ⟨r, 0, 0, tapeOf {} tmpl⟩ := by
  simp [cfgOf, topPre, stackCells]

theorem exec_popC (w : Word α) (s : ℕ) (hm : 0 < m) {tmpl : List (Cell M)} (hT : TmplOk tmpl m)
    (f : Frame (Code M m)) (rest : List (Frame (Code M m))) (r : Reg M)
    (hs : (tmpl ++ stackCells (f :: rest)).length < s) :
    Exec w s (popCmd (α := α)) (cfgOf tmpl (f :: rest) r) (cfgOf tmpl rest r) :=
  exec_popTop w s hm hT f rest r 0 hs

theorem len_cons (tmpl : List (Cell M)) (f : Frame (Code M m)) (rest : List (Frame (Code M m))) :
    (tmpl ++ stackCells (f :: rest)).length = (tmpl ++ stackCells rest).length + m := by
  simp [stackCells, blockOf_length, List.length_append]; omega

theorem exec_base (ops : Ops M) (w : Word α) (s : ℕ) (hm : 0 < m) {tmpl : List (Cell M)}
    (hT : TmplOk tmpl m) (f : Frame (Code M m)) (rest : List (Frame (Code M m))) (r : Reg M)
    (hs : (tmpl ++ stackCells (f :: rest)).length + 2 * m < s) :
    ∃ r' : Reg M, r'.pc = .ret (decide (f.u = f.v) || ops.Eb w m f.u f.v) f.side ∧
      r'.fa = r.fa ∧ r'.fe = r.fe ∧
      Exec w s (baseCmd ops.edgeC) (cfgOf tmpl (f :: rest) r) (cfgOf tmpl rest r') := by
  have hlen := len_cons tmpl f rest
  rw [cfgOf_cons]
  obtain ⟨r1, hpc1, hfa1, hfe1, hb1, e1⟩ :=
    ops.edge_spec w s m hm f false rest.length (tmpl ++ stackCells rest) r (by omega)
  have e2 := exec_eq w s hm f false rest.length (tmpl ++ stackCells rest) r1 0 (by omega)
  have e3 := exec_readTop w s hm (fun r g => {r with pc := .ret (r.c0 || r.b1) g.side}) f false
    rest.length (tmpl ++ stackCells rest) {r1 with c0 := decide (f.u = f.v)} 0 (by omega)
  have e4 := exec_popC w s hm hT f rest
    {({r1 with c0 := decide (f.u = f.v)} : Reg M) with pc := .ret (decide (f.u = f.v) || ops.Eb w m f.u f.v) f.side} (by omega)
  rw [cfgOf_cons] at e4
  refine ⟨_, ?_, ?_, ?_, Exec.seq e1 (Exec.seq e2 (Exec.seq ?_ e4))⟩
  · rfl
  · simp [hfa1]
  · simp [hfe1]
  · simpa [cellOf, hb1] using e3

theorem exec_enter (w : Word α) (s : ℕ) (hm : 0 < m) {tmpl : List (Cell M)}
    (f : Frame (Code M m)) (rest : List (Frame (Code M m))) (r : Reg M)
    (hl : rest.length + 1 < (m + 1) * kS M)
    (hs : (tmpl ++ stackCells (f :: rest)).length + 2 * m < s) :
    ∃ r' : Reg M, r'.pc = r.pc ∧ r'.fa = r.fa ∧ r'.fe = r.fe ∧
      Exec w s (Cmd.seq z0Cmd (pushCmd false))  (cfgOf tmpl (f :: rest) r)
        (cfgOf tmpl (⟨f.u, fun _ => sig0 M, fun _ => sig0 M, false⟩ ::
          {f with z := fun _ => sig0 M} :: rest) r') := by
  have hlen := len_cons tmpl f rest
  rw [cfgOf_cons]
  have e1 := exec_z0 w s hm f false rest.length (tmpl ++ stackCells rest) r 0 (by omega)
  obtain ⟨r', hpc, hfa, hfe, e2⟩ := exec_push w s hm {f with z := fun _ => sig0 M} false
    rest.length hl (fun _ => sig0 M) rfl false (tmpl ++ stackCells rest) r 0 (by omega)
  have hc : cfgOf tmpl (⟨f.u, fun _ => sig0 M, fun _ => sig0 M, false⟩ ::
      {f with z := fun _ => sig0 M} :: rest) r' =
      ⟨r', 0, ((tmpl ++ stackCells rest) ++ blockOf {f with z := fun _ => sig0 M} false rest.length).length,
        tapeOf {} ((tmpl ++ stackCells rest) ++ blockOf {f with z := fun _ => sig0 M} false rest.length ++
          blockOf (chF false {f with z := fun _ => sig0 M} (fun _ => sig0 M)) false (rest.length + 1))⟩ := by
    simp [cfgOf, topPre, stackCells, List.append_assoc, chF]
  refine ⟨r', hpc, hfa, hfe, Exec.seq e1 ?_⟩
  rw [hc]
  exact e2

theorem test_top (w : Word α) (hm : 0 < m) (t : Reg M → Option α → Cell M → Bool) (b : Bool)
    (r : Reg M) (f : Frame (Code M m)) (root : Bool) (l : ℕ) (pre : List (Cell M))
    (h : t r (inputSymbol w 0) (cellOf f root l ⟨0, hm⟩) = b) :
    t (⟨r, 0, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩ : Cfg (Reg M) (Cell M)).r
      (inputSymbol w (⟨r, 0, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩ : Cfg (Reg M) (Cell M)).p)
      ((⟨r, 0, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩ : Cfg (Reg M) (Cell M)).tape
        (⟨r, 0, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩ : Cfg (Reg M) (Cell M)).h) = b := by
  simpa [tape_top hm] using h

theorem exec_adv (ops : Ops M) (w : Word α) (s : ℕ) (hm : 0 < m) {tmpl : List (Cell M)}
    (hT : TmplOk tmpl m) (init : Code M m)
    (p : Frame (Code M m)) (rest : List (Frame (Code M m))) (r : Reg M)
    (hl : rest.length + 1 < (m + 1) * kS M)
    (hs : (tmpl ++ stackCells (p :: rest)).length + 2 * m < s) :
    ∃ r' : Reg M, r'.pc = ((specOf ops w m init).advance p rest r.fa r.fe).pc ∧
      r'.fa = r.fa ∧ r'.fe = r.fe ∧
      Exec w s (advCmd (α := α)) (cfgOf tmpl (p :: rest) r)
        (cfgOf tmpl ((specOf ops w m init).advance p rest r.fa r.fe).fs r') := by
  have hlen := len_cons tmpl p rest
  rw [cfgOf_cons]
  have e1 := exec_odo w s hm p false rest.length (tmpl ++ stackCells rest) r 0 (by omega)
  set p' : Frame (Code M m) := {p with z := odoNew p.z} with hp'
  set r1 : Reg M := {r with c0 := odoCs p.z m} with hr1
  have hlen' := len_cons tmpl p' rest
  have hroot := root_bool (M := M) hm (l := rest.length) (by omega)
  have hrt : rootT (α := α) r1 (inputSymbol w 0) (cellOf p' false rest.length ⟨0, hm⟩) =
      decide (rest.length = 0) := by
    rw [← hroot]; simp [rootT, cellOf]
  cases hc : odoCs p.z m with
  | true =>
    have hc0 : c0T (α := α) r1 (inputSymbol w 0) (cellOf p' false rest.length ⟨0, hm⟩) = true := by
      simp [c0T, hr1, hc]
    by_cases h0 : rest.length = 0
    · have hrest : rest = [] := List.length_eq_zero_iff.1 h0
      subst hrest
      have hadv : (specOf ops w m init).advance p [] r.fa r.fe = ⟨[], .done, r.fa, r.fe⟩ := by
        simp [Spec.advance, specOf_nxt, hc]
      rw [hadv]
      have e2 := exec_regAct w s (fun r => {r with pc := Submission.Prog.PC.done})
        (⟨r1, 0, (tmpl ++ stackCells ([] : List (Frame (Code M m)))).length, tapeOf {} (tmpl ++ stackCells ([] : List (Frame (Code M m))) ++ blockOf p' false ([] : List (Frame (Code M m))).length)⟩ : Cfg (Reg M) (Cell M))
        (by show (tmpl ++ stackCells ([] : List (Frame (Code M m)))).length < s; omega)
      have e3 := exec_popC w s hm hT p' [] {r1 with pc := Submission.Prog.PC.done} (by omega)
      rw [cfgOf_cons] at e3
      refine ⟨{r1 with pc := Submission.Prog.PC.done}, rfl, rfl, rfl, ?_⟩
      refine Exec.seq e1 (Exec.branch_t (test_top w hm c0T true r1 p' false _ _ hc0)
        (Exec.branch_t (test_top w hm rootT true r1 p' false _ _ (by rw [hrt]; simp)) (Exec.seq e2 e3)))
    · have hadv : (specOf ops w m init).advance p rest r.fa r.fe = ⟨rest, .ret false p.side, r.fa, r.fe⟩ := by
        simp [Spec.advance, specOf_nxt, hc, h0]
      rw [hadv]
      have e2 := exec_readTop w s hm (fun r g => {r with pc := Submission.Prog.PC.ret false g.side}) p' false rest.length
        (tmpl ++ stackCells rest) r1 0 (by omega)
      have e3 := exec_popC w s hm hT p' rest {r1 with pc := Submission.Prog.PC.ret false p.side} (by omega)
      rw [cfgOf_cons] at e3
      refine ⟨{r1 with pc := Submission.Prog.PC.ret false p.side}, rfl, rfl, rfl, ?_⟩
      refine Exec.seq e1 (Exec.branch_t (test_top w hm c0T true r1 p' false _ _ hc0)
        (Exec.branch_f (test_top w hm rootT false r1 p' false _ _ (by rw [hrt]; simp [h0]))
          (Exec.seq (by simpa [cellOf, hp'] using e2) e3)))
  | false =>
    have hc0 : c0T (α := α) r1 (inputSymbol w 0) (cellOf p' false rest.length ⟨0, hm⟩) = false := by
      simp [c0T, hr1, hc]
    have e2 := exec_regAct w s (fun r => {r with pc := Submission.Prog.PC.call})
      (⟨r1, 0, (tmpl ++ stackCells rest).length, tapeOf {} (tmpl ++ stackCells rest ++ blockOf p' false rest.length)⟩ : Cfg (Reg M) (Cell M))
      (by show (tmpl ++ stackCells rest).length < s; omega)
    obtain ⟨r', hpc, hfa, hfe, e3⟩ := exec_push w s hm p' false rest.length hl (fun _ => sig0 M) rfl false
      (tmpl ++ stackCells rest) {r1 with pc := Submission.Prog.PC.call} 0 (by omega)
    have hz0 := specOf_z0 ops w init
    have hadv : (specOf ops w m init).advance p rest r.fa r.fe =
        ⟨⟨p.u, odoNew p.z, fun _ => sig0 M, false⟩ :: p' :: rest, .call, r.fa, r.fe⟩ := by
      simp [Spec.advance, specOf_nxt, hc, hz0, hp']
    rw [hadv]
    have hcf : cfgOf tmpl (⟨p.u, odoNew p.z, fun _ => sig0 M, false⟩ :: p' :: rest) r' =
        ⟨r', 0, ((tmpl ++ stackCells rest) ++ blockOf p' false rest.length).length,
          tapeOf {} ((tmpl ++ stackCells rest) ++ blockOf p' false rest.length ++
            blockOf (chF false p' (fun _ => sig0 M)) false (rest.length + 1))⟩ := by
      simp [cfgOf, topPre, stackCells, List.append_assoc, chF, hp']
    refine ⟨r', ?_, ?_, ?_, ?_⟩
    · simpa using hpc
    · simpa [hr1] using hfa
    · simpa [hr1] using hfe
    · rw [hcf]
      exact Exec.seq e1 (Exec.branch_f (test_top w hm c0T false r1 p' false _ _ hc0) (Exec.seq e2 e3))

theorem two_le_prod (m : ℕ) : 2 ≤ (m + 1) * kS M := by
  have := kS_two M; nlinarith

theorem exec_call_leaf (ops : Ops M) (w : Word α) (s : ℕ) (hm : 0 < m) {tmpl : List (Cell M)}
    (hT : TmplOk tmpl m) (f : Frame (Code M m)) (rest : List (Frame (Code M m))) (r : Reg M)
    (hl : rest.length + 1 = (m + 1) * kS M)
    (hs : (tmpl ++ stackCells (f :: rest)).length + 2 * m < s) :
    ∃ r' : Reg M, r'.fa = r.fa ∧ r'.fe = r.fe ∧
      r'.pc = .ret (decide (f.u = f.v) || ops.Eb w m f.u f.v) f.side ∧
      Exec w s (callCmd (α := α) ops.edgeC) (cfgOf tmpl (f :: rest) r) (cfgOf tmpl rest r') := by
  have hlen := len_cons tmpl f rest
  have e0 := exec_noneP w s hm f false rest.length (tmpl ++ stackCells rest) r 0 (by omega)
  set r1 : Reg M := {r with b2 := decide (rest.length % (m + 1) < m)} with hr1
  obtain ⟨r', hpc, hfa, hfe, e1⟩ := exec_base ops w s hm hT f rest r1 hs
  have ht : leafT (α := α) r1 (inputSymbol w 0) (cellOf f false rest.length ⟨0, hm⟩) = true := by
    have := leaf_bool (M := M) hm (l := rest.length) (by omega)
    simp only [leafT, hr1, cellOf]
    rw [this]; simp [hl]
  refine ⟨r', by simpa [hr1] using hfa, by simpa [hr1] using hfe, hpc, ?_⟩
  rw [cfgOf_cons] at e1 ⊢
  exact Exec.seq e0 (Exec.branch_t (test_top w hm leafT true r1 f false _ _ ht) e1)

theorem exec_call_enter (w : Word α) (s : ℕ) (hm : 0 < m) {tmpl : List (Cell M)}
    (f : Frame (Code M m)) (rest : List (Frame (Code M m))) (r : Reg M)
    (hl : rest.length + 2 ≤ (m + 1) * kS M) (ops : Ops M)
    (hs : (tmpl ++ stackCells (f :: rest)).length + 2 * m < s) :
    ∃ r' : Reg M, r'.pc = r.pc ∧ r'.fa = r.fa ∧ r'.fe = r.fe ∧
      Exec w s (callCmd (α := α) ops.edgeC) (cfgOf tmpl (f :: rest) r)
        (cfgOf tmpl (⟨f.u, fun _ => sig0 M, fun _ => sig0 M, false⟩ ::
          {f with z := fun _ => sig0 M} :: rest) r') := by
  have hlen := len_cons tmpl f rest
  have e0 := exec_noneP w s hm f false rest.length (tmpl ++ stackCells rest) r 0 (by omega)
  set r1 : Reg M := {r with b2 := decide (rest.length % (m + 1) < m)} with hr1
  obtain ⟨r', hpc, hfa, hfe, e1⟩ := exec_enter w s hm (tmpl := tmpl) f rest r1 (by omega) hs
  have ht : leafT (α := α) r1 (inputSymbol w 0) (cellOf f false rest.length ⟨0, hm⟩) = false := by
    have := leaf_bool (M := M) hm (l := rest.length) (by omega)
    simp only [leafT, hr1, cellOf]
    rw [this]; simp; omega
  refine ⟨r', by simpa [hr1] using hpc, by simpa [hr1] using hfa, by simpa [hr1] using hfe, ?_⟩
  rw [cfgOf_cons] at e1 ⊢
  exact Exec.seq e0 (Exec.branch_f (test_top w hm leafT false r1 f false _ _ ht) e1)

theorem rootT_cell (w : Word α) (hm : 0 < m) (r : Reg M) (f : Frame (Code M m)) (root : Bool) {l : ℕ}
    (hl : l < (m + 1) * kS M) :
    rootT (α := α) r (inputSymbol w 0) (cellOf f root l ⟨0, hm⟩) = decide (l = 0) := by
  rw [← root_bool (M := M) hm hl]; simp [rootT, cellOf]

open Classical in
theorem accTest_cell (hm : 0 < m) (x : Code M m) :
    accTest M (x ⟨0, hm⟩) = decide (AccCode M m x) := by
  rw [Bool.eq_iff_iff]
  simp [accTest, AccCode, hm]

theorem exec_retR (ops : Ops M) (w : Word α) (s : ℕ) (hm : 0 < m) {tmpl : List (Cell M)}
    (hT : TmplOk tmpl m) (init : Code M m) (p : Frame (Code M m)) (rest : List (Frame (Code M m)))
    (r : Reg M) (b : Bool) (hpc : r.pc = .ret b true) (hl : rest.length + 1 < (m + 1) * kS M)
    (hs : (tmpl ++ stackCells (p :: rest)).length + 2 * m < s) :
    ∃ r' : Reg M, r'.pc = ((specOf ops w m init).step ⟨p :: rest, .ret b true, r.fa, r.fe⟩).pc ∧
      r'.fa = r.fa ∧ r'.fe = r.fe ∧
      Exec w s (retRCmd (α := α)) (cfgOf tmpl (p :: rest) r)
        (cfgOf tmpl ((specOf ops w m init).step ⟨p :: rest, .ret b true, r.fa, r.fe⟩).fs r') := by
  cases b with
  | true =>
    rw [Spec.step_retR_true]
    have hlen := len_cons tmpl p rest
    have e1 := exec_readTop w s hm (fun r g => {r with pc := Submission.Prog.PC.ret true g.side}) p false
      rest.length (tmpl ++ stackCells rest) r 0 (by omega)
    have e2 := exec_popC w s hm hT p rest {r with pc := Submission.Prog.PC.ret true p.side} (by omega)
    rw [cfgOf_cons] at e2 ⊢
    refine ⟨{r with pc := Submission.Prog.PC.ret true p.side}, rfl, rfl, rfl, ?_⟩
    have ht : retValT' (α := α) r (inputSymbol w 0) (cellOf p false rest.length ⟨0, hm⟩) = true := by
      simp [retValT', retValT, hpc]
    exact Exec.branch_t (test_top w hm retValT' true r p false _ _ ht)
      (Exec.seq e1 e2)
  | false =>
    rw [Spec.step_retR_false]
    obtain ⟨r', h1, h2, h3, e⟩ := exec_adv ops w s hm hT init p rest r hl hs
    refine ⟨r', h1, h2, h3, ?_⟩
    have ht : retValT' (α := α) r (inputSymbol w 0) (cellOf p false rest.length ⟨0, hm⟩) = false := by
      simp [retValT', retValT, hpc]
    rw [cfgOf_cons] at e ⊢
    exact Exec.branch_f (test_top w hm retValT' false r p false _ _ ht) e

theorem exec_retL (ops : Ops M) (w : Word α) (s : ℕ) (hm : 0 < m) {tmpl : List (Cell M)}
    (hT : TmplOk tmpl m) (init : Code M m) (p : Frame (Code M m)) (rest : List (Frame (Code M m)))
    (r : Reg M) (b : Bool) (hpc : r.pc = .ret b false) (hl : rest.length + 1 < (m + 1) * kS M)
    (hs : (tmpl ++ stackCells (p :: rest)).length + 2 * m < s) :
    ∃ r' : Reg M, r'.pc = ((specOf ops w m init).step ⟨p :: rest, .ret b false, r.fa, r.fe⟩).pc ∧
      r'.fa = ((specOf ops w m init).step ⟨p :: rest, .ret b false, r.fa, r.fe⟩).fa ∧
      r'.fe = ((specOf ops w m init).step ⟨p :: rest, .ret b false, r.fa, r.fe⟩).fe ∧
      Exec w s (retLCmd (α := α) ops.escC) (cfgOf tmpl (p :: rest) r)
        (cfgOf tmpl ((specOf ops w m init).step ⟨p :: rest, .ret b false, r.fa, r.fe⟩).fs r') := by
  have hlen := len_cons tmpl p rest
  have hrt := rootT_cell (α := α) w hm r p false (l := rest.length) (by omega)
  by_cases h0 : rest.length = 0
  · have hrest : rest = [] := List.length_eq_zero_iff.1 h0
    subst hrest
    rw [Spec.step_retL_root]
    obtain ⟨r1, hpc1, hfa1, hfe1, hb1, e1⟩ := ops.esc_spec w s m hm p false
      ([] : List (Frame (Code M m))).length (tmpl ++ stackCells ([] : List (Frame (Code M m)))) r (by omega)
    have e2 := exec_readTop w s hm accUpd p false ([] : List (Frame (Code M m))).length
      (tmpl ++ stackCells ([] : List (Frame (Code M m)))) r1 0 (by omega)
    set r2 : Reg M := accUpd r1 (cellOf p false ([] : List (Frame (Code M m))).length ⟨0, hm⟩) with hr2
    obtain ⟨r', h1, h2, h3, e3⟩ := exec_adv ops w s hm hT init p [] r2 hl hs
    have hret : retValT r1 = b := by
      unfold retValT; rw [hpc1, hpc]; cases b <;> rfl
    have hfa2 : r2.fa = (r.fa || (b && (specOf ops w m init).accF p.z)) := by
      simp [hr2, accUpd, hfa1, hret, accTest_cell hm, cellOf, specOf]
    have hfe2 : r2.fe = (r.fe || (b && (specOf ops w m init).escF p.z)) := by
      simp [hr2, accUpd, hfe1, hret, hb1, specOf]
    rw [← hfa2, ← hfe2]
    refine ⟨r', h1, h2.trans (advance_fa _ _ _ _ _).symm, h3.trans (advance_fe _ _ _ _ _).symm, ?_⟩
    have ht : rootT (α := α) r (inputSymbol w 0) (cellOf p false ([] : List (Frame (Code M m))).length ⟨0, hm⟩) = true := by
      rw [hrt]; simp
    rw [cfgOf_cons] at e3 ⊢
    exact Exec.branch_t (test_top w hm rootT true r p false _ _ ht) (Exec.seq e1 (Exec.seq e2 e3))
  · have hrt' : rootT (α := α) r (inputSymbol w 0) (cellOf p false rest.length ⟨0, hm⟩) = false := by
      rw [hrt]; simp [h0]
    cases b with
    | true =>
      rw [Spec.step_retL_push _ _ _ _ _ h0]
      have e1 := exec_regAct w s (fun r => {r with pc := Submission.Prog.PC.call})
        (⟨r, 0, (tmpl ++ stackCells rest).length, tapeOf {} (tmpl ++ stackCells rest ++ blockOf p false rest.length)⟩ : Cfg (Reg M) (Cell M))
        (by show (tmpl ++ stackCells rest).length < s; omega)
      obtain ⟨r', hpc', hfa', hfe', e2⟩ := exec_push w s hm p false rest.length hl (fun _ => sig0 M) rfl true
        (tmpl ++ stackCells rest) {r with pc := Submission.Prog.PC.call} 0 (by omega)
      have hz0 := specOf_z0 ops w init
      have hcf : cfgOf tmpl (⟨p.z, p.v, fun _ => sig0 M, true⟩ :: p :: rest) r' =
          ⟨r', 0, ((tmpl ++ stackCells rest) ++ blockOf p false rest.length).length,
            tapeOf {} ((tmpl ++ stackCells rest) ++ blockOf p false rest.length ++
              blockOf (chF true p (fun _ => sig0 M)) false (rest.length + 1))⟩ := by
        simp [cfgOf, topPre, stackCells, List.append_assoc, chF]
      refine ⟨r', by simpa using hpc', by simpa using hfa', by simpa using hfe', ?_⟩
      rw [hz0, cfgOf_cons, hcf]
      have ht : retValT' (α := α) r (inputSymbol w 0) (cellOf p false rest.length ⟨0, hm⟩) = true := by
        simp [retValT', retValT, hpc]
      exact Exec.branch_f (test_top w hm rootT false r p false _ _ hrt')
        (Exec.branch_t (test_top w hm retValT' true r p false _ _ ht) (Exec.seq e1 e2))
    | false =>
      rw [Spec.step_retL_adv _ _ _ _ _ h0]
      obtain ⟨r', h1, h2, h3, e⟩ := exec_adv ops w s hm hT init p rest r hl hs
      refine ⟨r', h1, h2.trans (advance_fa _ _ _ _ _).symm, h3.trans (advance_fe _ _ _ _ _).symm, ?_⟩
      have ht : retValT' (α := α) r (inputSymbol w 0) (cellOf p false rest.length ⟨0, hm⟩) = false := by
        simp [retValT', retValT, hpc]
      rw [cfgOf_cons] at e ⊢
      exact Exec.branch_f (test_top w hm rootT false r p false _ _ hrt')
        (Exec.branch_f (test_top w hm retValT' false r p false _ _ ht) e)

/-! ### One step of the program, then the whole run -/

/-- The registers agree with the program state. -/
def SimR (st : St (Code M m)) (r : Reg M) : Prop :=
  r.pc = st.pc ∧ r.fa = st.fa ∧ r.fe = st.fe

def notDoneT (r : Reg M) (_ : Option α) (_ : Cell M) : Bool :=
  decide (r.pc ≠ Submission.Prog.PC.done)

theorem space_ok {tmpl : List (Cell M)} (hT : TmplOk tmpl m) (fs : List (Frame (Code M m)))
    (hfs : fs.length ≤ (m + 1) * kS M) {s : ℕ} (hs : ((m + 1) * kS M + 3) * m < s) :
    (tmpl ++ stackCells fs).length + 2 * m < s := by
  rw [List.length_append, hT.1, stackCells_length]
  have : fs.length * m ≤ (m + 1) * kS M * m := Nat.mul_le_mul_right m hfs
  nlinarith [this, hs]

theorem step_stuck {V : Type} (S : Spec V) (st : St V) (h : st.fs = [] ∨ st.pc = .done) :
    S.step st = st := by
  obtain ⟨fs, pc, fa, fe⟩ := st
  rcases h with h | h
  · change fs = [] at h
    subst h
    cases pc <;> simp [Spec.step]
  · change pc = .done at h
    subst h
    simp [Spec.step]

theorem exec_body (ops : Ops M) (w : Word α) (s : ℕ) (hm : 0 < m) {tmpl : List (Cell M)}
    (hT : TmplOk tmpl m) (init : Code M m) (st : St (Code M m)) (r : Reg M)
    (hr : SimR st r) (hinv : (specOf ops w m init).Inv st) (hfs : st.fs ≠ [])
    (hdone : st.pc ≠ .done) (hs : ((m + 1) * kS M + 3) * m < s) :
    ∃ r' : Reg M, SimR ((specOf ops w m init).step st) r' ∧
      Exec w s (bodyCmd (α := α) ops.edgeC ops.escC) (cfgOf tmpl st.fs r)
        (cfgOf tmpl ((specOf ops w m init).step st).fs r') := by
  obtain ⟨fs, pc, fa, fe⟩ := st
  obtain ⟨hpc, hfa, hfe⟩ := hr
  change r.pc = pc at hpc
  change r.fa = fa at hfa
  change r.fe = fe at hfe
  change fs ≠ [] at hfs
  change pc ≠ .done at hdone
  subst hfa hfe
  have h2 := two_le_prod (M := M) m
  have hD : (specOf ops w m init).D = (m + 1) * kS M - 2 := rfl
  obtain ⟨hi1, hi2⟩ := hinv
  change fs.length ≤ (specOf ops w m init).D + 2 at hi1
  change pc ≠ .call → fs.length ≤ (specOf ops w m init).D + 1 at hi2
  rw [hD] at hi1 hi2
  rcases fs with _ | ⟨p, rest⟩
  · exact absurd rfl hfs
  simp only [List.length_cons] at hi1 hi2
  have hsp := space_ok hT (p :: rest) (by simp only [List.length_cons]; omega) hs
  cases pc with
  | done => exact absurd rfl hdone
  | call =>
    have ht : isCallT (α := α) r (inputSymbol w 0) (cellOf p false rest.length ⟨0, hm⟩) = true := by
      simp [isCallT, hpc]
    by_cases hl : rest.length + 1 = (m + 1) * kS M
    · obtain ⟨r', hfa', hfe', hpc', e⟩ := exec_call_leaf ops w s hm hT p rest r hl hsp
      have hb : rest.length = (specOf ops w m init).D + 1 := by rw [hD]; omega
      rw [Spec.step_base _ _ _ _ _ hb]
      refine ⟨r', ⟨hpc'.trans (by dsimp only; congr), hfa', hfe'⟩, ?_⟩
      rw [cfgOf_cons] at e ⊢
      exact Exec.branch_t (test_top w hm isCallT true r p false _ _ ht) e
    · obtain ⟨r', hpc', hfa', hfe', e⟩ := exec_call_enter w s hm p rest r (by omega) ops hsp
      have hb : rest.length ≠ (specOf ops w m init).D + 1 := by rw [hD]; omega
      rw [Spec.step_enter _ _ _ _ _ hb, specOf_z0]
      refine ⟨r', ⟨hpc'.trans hpc, hfa', hfe'⟩, ?_⟩
      rw [cfgOf_cons] at e ⊢
      exact Exec.branch_t (test_top w hm isCallT true r p false _ _ ht) e
  | ret b sd =>
    have hl : rest.length + 1 < (m + 1) * kS M := by
      have := hi2 (by intro h; cases h)
      omega
    have ht : isCallT (α := α) r (inputSymbol w 0) (cellOf p false rest.length ⟨0, hm⟩) = false := by
      simp [isCallT, hpc]
    cases sd with
    | false =>
      obtain ⟨r', h1, h2', h3, e⟩ := exec_retL ops w s hm hT init p rest r b hpc hl hsp
      refine ⟨r', ⟨h1, h2', h3⟩, ?_⟩
      have hs' : retSideT (α := α) r (inputSymbol w 0) (cellOf p false rest.length ⟨0, hm⟩) = false := by
        simp [retSideT, hpc]
      rw [cfgOf_cons] at e ⊢
      exact Exec.branch_f (test_top w hm isCallT false r p false _ _ ht)
        (Exec.branch_f (test_top w hm retSideT false r p false _ _ hs') e)
    | true =>
      obtain ⟨r', h1, h2', h3, e⟩ := exec_retR ops w s hm hT init p rest r b hpc hl hsp
      have hfa2 : ((specOf ops w m init).step ⟨p :: rest, .ret b true, r.fa, r.fe⟩).fa = r.fa := by
        cases b
        · rw [Spec.step_retR_false, advance_fa]
        · rw [Spec.step_retR_true]
      have hfe2 : ((specOf ops w m init).step ⟨p :: rest, .ret b true, r.fa, r.fe⟩).fe = r.fe := by
        cases b
        · rw [Spec.step_retR_false, advance_fe]
        · rw [Spec.step_retR_true]
      refine ⟨r', ⟨h1, h2'.trans hfa2.symm, h3.trans hfe2.symm⟩, ?_⟩
      have hs' : retSideT (α := α) r (inputSymbol w 0) (cellOf p false rest.length ⟨0, hm⟩) = true := by
        simp [retSideT, hpc]
      rw [cfgOf_cons] at e ⊢
      exact Exec.branch_f (test_top w hm isCallT false r p false _ _ ht)
        (Exec.branch_t (test_top w hm retSideT true r p false _ _ hs') e)

theorem exec_loop (ops : Ops M) (w : Word α) (s : ℕ) (hm : 0 < m) {tmpl : List (Cell M)}
    (hT : TmplOk tmpl m) (init : Code M m) (hs : ((m + 1) * kS M + 3) * m < s) :
    ∀ (n : ℕ) (st : St (Code M m)) (r : Reg M) (fa fe : Bool), SimR st r →
      (specOf ops w m init).Inv st →
      (specOf ops w m init).step^[n] st = ⟨[], .done, fa, fe⟩ →
      ∃ r' : Reg M, r'.pc = .done ∧ r'.fa = fa ∧ r'.fe = fe ∧
        Exec w s (Cmd.loop notDoneT (bodyCmd (α := α) ops.edgeC ops.escC)) (cfgOf tmpl st.fs r)
          (cfgOf tmpl ([] : List (Frame (Code M m))) r') := by
  intro n
  induction n with
  | zero =>
    intro st r fa fe hr _ hrun
    simp only [Function.iterate_zero, id] at hrun
    subst hrun
    obtain ⟨h1, h2, h3⟩ := hr
    refine ⟨r, h1, h2, h3, ?_⟩
    apply Exec.loop_f
    show decide (r.pc ≠ Submission.Prog.PC.done) = false
    simp [h1]
  | succ n ih =>
    intro st r fa fe hr hinv hrun
    rw [Function.iterate_succ_apply] at hrun
    by_cases hgo : st.fs = [] ∨ st.pc = .done
    · rw [step_stuck _ st hgo] at hrun
      exact ih st r fa fe hr hinv hrun
    · push_neg at hgo
      obtain ⟨hfs, hd⟩ := hgo
      obtain ⟨r1, hr1, e1⟩ := exec_body ops w s hm hT init st r hr hinv hfs hd hs
      obtain ⟨r', h1, h2, h3, e2⟩ := ih _ r1 fa fe hr1 ((specOf ops w m init).step_inv st hinv) hrun
      have hnd : notDoneT (α := α) r (inputSymbol w 0) ({} : Cell M) = true := by
        show decide (r.pc ≠ Submission.Prog.PC.done) = true
        rw [decide_eq_true_eq, hr.1]; exact hd
      exact ⟨r', h1, h2, h3, Exec.loop_t hnd e1 e2⟩

end Submission.Tape
