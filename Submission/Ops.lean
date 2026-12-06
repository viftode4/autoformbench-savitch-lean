import Mathlib
import ChallengeDeps
import Submission.Blocks

/-!
# Operations on the top block

Each operation is a `Cmd` with an `Exec` lemma stated on `blockOf`: passes over the top block that
change one field (the level test, the equality test, `z := z0`, the odometer step).
-/

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Codes Submission.Dsl Submission.Prog

universe u
variable {α : Type u} [Fintype α] {M : ReadOnlyInputNTM α} {m : ℕ}

theorem blockOf_length (f : Frame (Code M m)) (root : Bool) (l : ℕ) :
    (blockOf f root l).length = m := by simp [blockOf]

theorem blockOf_isBlock (hm : 0 < m) (f : Frame (Code M m)) (root : Bool) (l : ℕ) :
    ∃ b0 bs, blockOf f root l = b0 :: bs ∧ b0.first = true ∧ (∀ g ∈ bs, g.first = false) ∧
      ∀ g ∈ b0 :: bs, g.used = true ∧ g.pm = false := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine ⟨cellOf f root l 0, List.ofFn fun i : Fin m' => cellOf f root l i.succ, ?_, ?_, ?_, ?_⟩
  · simp only [blockOf]; exact List.ofFn_succ
  · simp [cellOf]
  · intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
    simp [cellOf]
  · intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp [cellOf]
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
      simp [cellOf]

/-- A pass over the top block given by a per-cell equation with carries `cs`. -/
theorem exec_passR_ofFn (w : Word α) (s : ℕ) (τ : Reg M → Cell M → Reg M × Cell M)
    (hf : ∀ r g, (τ r g).2.first = g.first) (hm : 0 < m) (f f' : Frame (Code M m))
    (root root' : Bool) (l l' : ℕ) (cs : ℕ → Reg M) (r0 r1 : Reg M) (hc0 : cs 0 = r0)
    (hc1 : cs m = r1)
    (hτ : ∀ i : Fin m, τ (cs i) (cellOf f root l i) = (cs (i + 1), cellOf f' root' l' i))
    (pre : List (Cell M)) (p : ℕ) (hs : pre.length + m < s) :
    Exec w s (passR (fun g : Cell M => g.used) (fun g => g.first) τ)
      ⟨r0, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩
      ⟨r1, p, pre.length, tapeOf {} (pre ++ blockOf f' root' l')⟩ := by
  subst hc0 hc1
  obtain ⟨b0, bs, hB, h0, hbs, hU⟩ := blockOf_isBlock hm f root l
  have hlen : (b0 :: bs).length = m := by rw [← hB]; exact blockOf_length f root l
  have key : accL τ (cs 0) (blockOf f root l) = (cs m, blockOf f' root' l') :=
    accL_ofFn τ m _ _ cs hτ
  have e := exec_passR (fun g : Cell M => g.used) (fun g => g.first) w s τ {} rfl hf b0 bs pre
    (cs 0) p (fun g hg => (hU g hg).1) h0 hbs (by rw [hlen]; exact hs)
  rw [← hB, key] at e
  exact e

/-- An act that only changes the registers. -/
def regAct (F : Reg M → Reg M) : Cmd α (Reg M) (Cell M) :=
  .act (fun r _ g => (F r, g, Move.stay, Move.stay))

theorem exec_regAct (w : Word α) (s : ℕ) (F : Reg M → Reg M) (c : Cfg (Reg M) (Cell M))
    (hs : c.h < s) : Exec w s (regAct (α := α) F) c ⟨F c.r, c.p, c.h, c.tape⟩ := by
  have hx := Exec.act (w := w) (s := s) (fun r _ g => (F r, g, Move.stay, Move.stay)) c
    (by simpa [actStep, moveWorkHead] using hs)
  have e : actStep w (fun r _ g => (F r, g, Move.stay, Move.stay)) c =
      ⟨F c.r, c.p, c.h, c.tape⟩ := by
    obtain ⟨r, p, hh, t⟩ := c
    simp only [actStep, moveInputHead, moveWorkHead]
    congr 1
    funext i
    by_cases hi : i = hh <;> simp [hi]
  rw [e] at hx
  exact hx

/-! ### Level test: is there no `rho` in the block? -/

def nonePTau (r : Reg M) (g : Cell M) : Reg M × Cell M := ({r with b2 := r.b2 || g.rho}, g)

def nonePCmd : Cmd α (Reg M) (Cell M) :=
  .seq (regAct fun r => {r with b2 := false})
    (passR (fun g : Cell M => g.used) (fun g => g.first) nonePTau)

theorem exec_noneP (w : Word α) (s : ℕ) (hm : 0 < m) (f : Frame (Code M m)) (root : Bool) (l : ℕ)
    (pre : List (Cell M)) (r : Reg M) (p : ℕ) (hs : pre.length + m < s) :
    Exec w s (nonePCmd (α := α)) ⟨r, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩
      ⟨{r with b2 := decide (l % (m + 1) < m)}, p, pre.length,
        tapeOf {} (pre ++ blockOf f root l)⟩ := by
  have e1 := exec_regAct (α := α) w s (fun r => {r with b2 := false})
    ⟨r, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩ (by show pre.length < s; omega)
  have e2 := exec_passR_ofFn w s nonePTau (fun r g => rfl) hm f f root root l l
    (fun i => {r with b2 := decide (l % (m + 1) < i)}) {r with b2 := false}
    {r with b2 := decide (l % (m + 1) < m)} (by simp) rfl ?_ pre p hs
  · exact Exec.seq e1 e2
  · intro i
    simp only [nonePTau]
    refine Prod.ext ?_ rfl
    simp only [cellOf, Nat.lt_succ_iff_lt_or_eq]
    simp [Bool.decide_or]

/-! ### Equality of the `u` and `v` fields -/

def eqTau (r : Reg M) (g : Cell M) : Reg M × Cell M :=
  ({r with c0 := r.c0 && decide (g.u = g.v)}, g)

def eqCmd : Cmd α (Reg M) (Cell M) :=
  .seq (regAct fun r => {r with c0 := true})
    (passR (fun g : Cell M => g.used) (fun g => g.first) eqTau)

theorem exec_eq (w : Word α) (s : ℕ) (hm : 0 < m) (f : Frame (Code M m)) (root : Bool) (l : ℕ)
    (pre : List (Cell M)) (r : Reg M) (p : ℕ) (hs : pre.length + m < s) :
    Exec w s (eqCmd (α := α)) ⟨r, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩
      ⟨{r with c0 := decide (f.u = f.v)}, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩ := by
  have e1 := exec_regAct (α := α) w s (fun r => {r with c0 := true})
    ⟨r, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩ (by show pre.length < s; omega)
  have e2 := exec_passR_ofFn w s eqTau (fun r g => rfl) hm f f root root l l
    (fun i => {r with c0 := decide (∀ j : Fin m, j.val < i → f.u j = f.v j)}) {r with c0 := true}
    {r with c0 := decide (f.u = f.v)} (by simp) ?_ ?_ pre p hs
  · exact Exec.seq e1 e2
  · congr 1
    apply decide_eq_decide.2
    exact ⟨fun h => funext fun j => h j j.2, fun h j _ => congrFun h j⟩
  · intro i
    simp only [eqTau]
    refine Prod.ext ?_ rfl
    simp only [cellOf]
    have hiff : (∀ j : Fin m, j.val < i.val + 1 → f.u j = f.v j) ↔
        (∀ j : Fin m, j.val < i.val → f.u j = f.v j) ∧ f.u i = f.v i := by
      constructor
      · intro h; exact ⟨fun j hj => h j (by omega), h i (by omega)⟩
      · rintro ⟨h1, h2⟩ j hj
        by_cases hji : j.val < i.val
        · exact h1 j hji
        · have : j = i := Fin.ext (by omega)
          subst this; exact h2
    congr 1
    rw [← Bool.decide_and]
    exact decide_eq_decide.2 hiff.symm

/-! ### `z := z0` -/

noncomputable def z0Tau (r : Reg M) (g : Cell M) : Reg M × Cell M := (r, {g with z := sig0 M})

noncomputable def z0Cmd : Cmd α (Reg M) (Cell M) := passR (fun g : Cell M => g.used) (fun g => g.first) z0Tau

theorem exec_z0 (w : Word α) (s : ℕ) (hm : 0 < m) (f : Frame (Code M m)) (root : Bool) (l : ℕ)
    (pre : List (Cell M)) (r : Reg M) (p : ℕ) (hs : pre.length + m < s) :
    Exec w s (z0Cmd (α := α)) ⟨r, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩
      ⟨r, p, pre.length, tapeOf {} (pre ++ blockOf {f with z := fun _ => sig0 M} root l)⟩ :=
  exec_passR_ofFn w s z0Tau (fun r g => rfl) hm f {f with z := fun _ => sig0 M} root root l l
    (fun _ => r) r r rfl rfl (fun i => by simp [z0Tau, cellOf]) pre p hs

/-! ### Odometer step on `z` -/

noncomputable def odoTau (r : Reg M) (g : Cell M) : Reg M × Cell M :=
  ({r with c0 := (odoStep r.c0 g.z).1}, {g with z := (odoStep r.c0 g.z).2})

noncomputable def odoCmd : Cmd α (Reg M) (Cell M) :=
  .seq (regAct fun r => {r with c0 := true})
    (passR (fun g : Cell M => g.used) (fun g => g.first) odoTau)

theorem exec_odo (w : Word α) (s : ℕ) (hm : 0 < m) (f : Frame (Code M m)) (root : Bool) (l : ℕ)
    (pre : List (Cell M)) (r : Reg M) (p : ℕ) (hs : pre.length + m < s) :
    Exec w s (odoCmd (α := α)) ⟨r, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩
      ⟨{r with c0 := odoCs f.z m}, p, pre.length,
        tapeOf {} (pre ++ blockOf {f with z := odoNew f.z} root l)⟩ := by
  have e1 := exec_regAct (α := α) w s (fun r => {r with c0 := true})
    ⟨r, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩ (by show pre.length < s; omega)
  have e2 := exec_passR_ofFn w s odoTau (fun r g => rfl) hm f {f with z := odoNew f.z} root root l l
    (fun i => {r with c0 := odoCs f.z i}) {r with c0 := true} {r with c0 := odoCs f.z m}
    (by simp [odoCs]) rfl ?_ pre p hs
  · exact Exec.seq e1 e2
  · intro i
    simp only [odoTau, cellOf]
    refine Prod.ext ?_ ?_
    · simp [odoCs, zN, i.2]
    · simp [odoNew, newN, zN, i.2]

/-! ### Pop -/

theorem accL_const_map {R Γ : Type} (F : Γ → Γ) :
    ∀ (r : R) (L : List Γ), accL (fun r g => (r, F g)) r L = (r, L.map F)
  | r, [] => rfl
  | r, g :: gs => by simp [accL, accL_const_map F r gs]

theorem tapeOf_append_replicate {Γ : Type} (blank : Γ) (L : List Γ) (k : ℕ) :
    tapeOf blank (L ++ List.replicate k blank) = tapeOf blank L := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, tapeOf_snoc_blank, ih]

def blankTau (r : Reg M) (_ : Cell M) : Reg M × Cell M := (r, {})

def popCmd : Cmd α (Reg M) (Cell M) :=
  .seq (sweepR blankTau (fun g : Cell M => !g.used)) (sweepL idPass (fun g : Cell M => g.first))

/-- Pop the top block `B`; the head ends on the first cell of the last block of `pre`. -/
theorem exec_pop (w : Word α) (s : ℕ) (pre0 : List (Cell M)) (g0 : Cell M) (bs' : List (Cell M))
    (h0 : g0.first = true) (hbs' : ∀ g ∈ bs', g.first = false) (B : List (Cell M))
    (hB : ∀ g ∈ B, g.used = true) (r : Reg M) (p : ℕ)
    (hs : (pre0 ++ g0 :: bs').length + B.length < s) :
    Exec w s (popCmd (α := α))
      ⟨r, p, (pre0 ++ g0 :: bs').length, tapeOf {} (pre0 ++ g0 :: bs' ++ B)⟩
      ⟨r, p, pre0.length, tapeOf {} (pre0 ++ g0 :: bs')⟩ := by
  have e1 := exec_sweepR w s blankTau (fun g : Cell M => !g.used) {} B (pre0 ++ g0 :: bs') [] r p
    (fun g hg => by simp [hB g hg]) (by simp) hs
  have hacc : accL blankTau r B = (r, B.map fun _ => ({} : Cell M)) :=
    accL_const_map (fun _ => ({} : Cell M)) r B
  rw [hacc] at e1
  have hmap : (B.map fun _ => ({} : Cell M)) = List.replicate B.length ({} : Cell M) := by simp
  rw [hmap] at e1
  simp only [List.append_nil] at e1
  set Z : Cell M := {} with hZ
  have e2 := exec_sweepL w s idPass (fun g : Cell M => g.first) Z
    (Z :: (List.replicate B.length Z ++ bs'.reverse)) pre0 [] g0 r p
    (by
      intro g hg
      simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.mem_reverse] at hg
      rcases hg with rfl | ⟨_, rfl⟩ | hg
      · rfl
      · rfl
      · exact hbs' g hg)
    h0 (by simp at hs ⊢; omega)
  rw [accL_id] at e2
  have ht : tapeOf Z (pre0 ++ g0 :: (((Z :: (List.replicate B.length Z ++ bs'.reverse)).reverse) ++ [])) =
      tapeOf Z (pre0 ++ g0 :: bs') := by
    simp only [List.reverse_cons, List.reverse_append, List.reverse_replicate, List.reverse_reverse,
      List.append_nil]
    rw [← tapeOf_append_replicate Z (pre0 ++ g0 :: bs') (B.length + 1)]
    simp [List.replicate_succ', List.append_assoc]
  have ht1 : tapeOf Z (pre0 ++ g0 :: bs' ++ List.replicate B.length Z) =
      tapeOf Z (pre0 ++ g0 :: (((Z :: (List.replicate B.length Z ++ bs'.reverse)).reverse) ++ [])) := by
    rw [ht]; exact tapeOf_append_replicate Z _ _
  have hh : (pre0 ++ g0 :: bs').length + B.length =
      pre0.length + (Z :: (List.replicate B.length Z ++ bs'.reverse)).length := by
    simp; omega
  rw [ht1, hh] at e1
  rw [ht] at e2
  rw [ht] at e1
  exact Exec.seq e1 e2

/-! ### Push -/

noncomputable def pushCmd (b : Bool) : Cmd α (Reg M) (Cell M) :=
  .seq nonePCmd (.seq (regAct fun r => {r with b1 := b, b2 := !r.b2}) (zig (T0 M)))

theorem exec_push (w : Word α) (s : ℕ) (hm : 0 < m) (f : Frame (Code M m)) (root : Bool) (l : ℕ)
    (hl : l + 1 < (m + 1) * kS M) (z0 : Code M m) (hz0 : z0 = fun _ => sig0 M) (b : Bool)
    (pre : List (Cell M)) (r : Reg M) (p : ℕ) (hs : pre.length + 2 * m < s) :
    ∃ r' : Reg M, r'.pc = r.pc ∧ r'.fa = r.fa ∧ r'.fe = r.fe ∧
      Exec w s (pushCmd (α := α) b) ⟨r, p, pre.length, tapeOf {} (pre ++ blockOf f root l)⟩
        ⟨r', p, (pre ++ blockOf f root l).length,
          tapeOf {} (pre ++ blockOf f root l ++ blockOf (chF b f z0) false (l + 1))⟩ := by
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
  rw [← hB, hb1, hb2, accL_T0 b f z0 hz0 root l hl] at e3
  refine ⟨_, ?_, ?_, ?_, Exec.seq e1 (Exec.seq e2 e3)⟩ <;> rfl

end Submission.Tape
