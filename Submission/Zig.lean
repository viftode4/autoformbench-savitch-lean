import Mathlib
import ChallengeDeps
import Submission.Cell

/-!
# Push-copy (the zig-zag primitive)

`zig T0` starts with the head on the first cell of the top block `P` (all cells with `pm = false`)
and appends a block `Q` of the same length, built cell by cell by a carry transformer
`T0 pt c g = (c', child)` (`pt = r.b1`, carry in `r.c0`).  It ends on the first cell of `Q`.
-/

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Dsl

universe u
variable {α : Type u} [Fintype α] {M : ReadOnlyInputNTM α}

theorem tapeOf_at {Γ : Type} (blank : Γ) (l1 l2 : List Γ) (x : Γ) :
    tapeOf blank (l1 ++ x :: l2) l1.length = x := by
  simp [tapeOf]

theorem tapeOf_end {Γ : Type} (blank : Γ) (l : List Γ) : tapeOf blank l l.length = blank := by
  simp [tapeOf]

theorem tapeOf_snoc_blank {Γ : Type} (blank : Γ) (l : List Γ) :
    tapeOf blank (l ++ [blank]) = tapeOf blank l := by
  funext i
  simp only [tapeOf]
  by_cases h : i < l.length
  · rw [List.getD_append _ _ _ _ h]
  · push_neg at h
    rw [List.getD_append_right _ _ _ _ h, List.getD_eq_default _ _ h]
    cases i - l.length <;> simp

theorem Cell.ext_pm (g : Cell M) (h : g.pm = false) : ({g with pm := false} : Cell M) = g := by
  cases g; simp_all

def zigMore (g : Cell M) : Bool := g.used && !g.first

def zigInit (r : Reg M) (_ : Option α) (g : Cell M) : Reg M × Cell M × Move × Move :=
  ({r with lastB := false, c0 := false}, {g with pm := true}, Move.stay, Move.stay)

def clrPm (g : Cell M) : Cell M := {g with pm := false}

def zigActA (T0 : Bool × Bool → Bool → Cell M → Bool × Cell M) (r : Reg M) (_ : Option α)
    (g : Cell M) : Reg M × Cell M × Move × Move :=
  ({r with c0 := (T0 (r.b1, r.b2) r.c0 (clrPm g)).1, cc := (T0 (r.b1, r.b2) r.c0 (clrPm g)).2},
    clrPm g, Move.stay, Move.right)

def zigMark (r : Reg M) (_ : Option α) (g : Cell M) : Reg M × Cell M × Move × Move :=
  ({r with lastB := false}, {g with pm := true}, Move.stay, Move.stay)

def zigLast (r : Reg M) (_ : Option α) (g : Cell M) : Reg M × Cell M × Move × Move :=
  ({r with lastB := true}, g, Move.stay, Move.stay)

def zigWrite (r : Reg M) (_ : Option α) (_ : Cell M) : Reg M × Cell M × Move × Move :=
  (r, r.cc, Move.stay, Move.stay)

def zigBr : Cmd α (Reg M) (Cell M) :=
  .branch (fun _ _ g => zigMore g) (.act zigMark) (.act zigLast)

def zigSW : Cmd α (Reg M) (Cell M) :=
  .seq (sweepR idPass (fun g => !g.used)) (.act zigWrite)

def zigTail : Cmd α (Reg M) (Cell M) :=
  .branch (fun r _ _ => r.lastB) .skip (sweepL idPass (fun g => g.pm))

def zigBody (T0 : Bool × Bool → Bool → Cell M → Bool × Cell M) : Cmd α (Reg M) (Cell M) :=
  .seq (.act (zigActA T0)) (.seq zigBr (.seq zigSW zigTail))

def zigLoop (T0 : Bool × Bool → Bool → Cell M → Bool × Cell M) : Cmd α (Reg M) (Cell M) :=
  .loop (fun r _ _ => !r.lastB) (zigBody T0)

def zig (T0 : Bool × Bool → Bool → Cell M → Bool × Cell M) : Cmd α (Reg M) (Cell M) :=
  .seq (.act zigInit) (.seq (zigLoop T0) (sweepL idPass (fun g => g.first)))

theorem tapeOf_next {Γ : Type} (blank : Γ) (pre : List Γ) (a : Γ) (tl : List Γ) :
    tapeOf blank (pre ++ a :: tl) (pre.length + 1) = tl.getD 0 blank := by
  simpa using tapeOf_head blank (pre ++ [a]) tl

theorem actStep_zigLast (w : Word α) (c : Cfg (Reg M) (Cell M)) :
    actStep w zigLast c = ⟨{c.r with lastB := true}, c.p, c.h, c.tape⟩ := by
  obtain ⟨r, p, h, t⟩ := c
  simp only [actStep, zigLast, moveInputHead, moveWorkHead]
  congr 1
  funext i
  by_cases hi : i = h <;> simp [hi]

theorem exec_zigLast (w : Word α) (s : ℕ) (c : Cfg (Reg M) (Cell M)) (hs : c.h < s) :
    Exec w s (Cmd.act (zigLast (α := α) (M := M))) c ⟨{c.r with lastB := true}, c.p, c.h, c.tape⟩ := by
  have := Exec.act (w := w) (s := s) (zigLast (α := α) (M := M)) c
    (by rw [actStep_zigLast]; exact hs)
  rw [actStep_zigLast] at this
  exact this

theorem exec_zigSW (w : Word α) (s : ℕ) (pre L : List (Cell M)) (r : Reg M) (p : ℕ)
    (hU : ∀ g ∈ L, g.used = true) (hs : pre.length + L.length < s) :
    Exec w s (zigSW (α := α) (M := M)) ⟨r, p, pre.length, tapeOf {} (pre ++ L)⟩
      ⟨r, p, pre.length + L.length, tapeOf {} (pre ++ (L ++ [r.cc]))⟩ := by
  have e1 := exec_sweepR w s idPass (fun g : Cell M => !g.used) {} L pre [] r p
    (fun g hg => by simp [hU g hg]) (by simp) hs
  rw [accL_id] at e1
  simp only [List.append_nil] at e1
  have e2 := exec_actAt w s zigWrite ({} : Cell M) (pre ++ L) [] ({} : Cell M) r p
    (by simp only [zigWrite, moveWorkHead]; simp; omega)
  rw [tapeOf_snoc_blank] at e2
  simp only [zigWrite, moveInputHead, moveWorkHead, List.length_append] at e2
  have e3 := Exec.seq e1 e2
  simp only [List.append_assoc] at e3
  exact e3

theorem Cell.clr_set (a : Cell M) (h : a.pm = false) :
    clrPm ({a with pm := true} : Cell M) = a := by
  cases a; simp_all [clrPm]

theorem Exec.head_start {R Γ : Type} {w : Word α} {s : ℕ} {cmd : Cmd α R Γ} {r : R} {p h h' : ℕ}
    {t : ℕ → Γ} {c2 : Cfg R Γ} (hh : h = h') (e : Exec w s cmd ⟨r, p, h, t⟩ c2) :
    Exec w s cmd ⟨r, p, h', t⟩ c2 := by subst hh; exact e

theorem Exec.head_end {R Γ : Type} {w : Word α} {s : ℕ} {cmd : Cmd α R Γ} {r : R} {p h h' : ℕ}
    {t : ℕ → Γ} {c1 : Cfg R Γ} (hh : h = h') (e : Exec w s cmd c1 ⟨r, p, h, t⟩) :
    Exec w s cmd c1 ⟨r, p, h', t⟩ := by subst hh; exact e

theorem exec_zigLoop (w : Word α) (s : ℕ) (T0 : Bool × Bool → Bool → Cell M → Bool × Cell M)
    (hT : ∀ pt c g, (T0 pt c g).2.used = true ∧ (T0 pt c g).2.pm = false ∧
      (T0 pt c g).2.first = g.first) :
    ∀ (P2 pre : List (Cell M)) (a : Cell M) (Q1 : List (Cell M)) (r : Reg M) (p : ℕ),
      a.pm = false → a.used = true →
      (∀ g ∈ P2, g.used = true ∧ g.first = false ∧ g.pm = false) →
      (∀ g ∈ Q1, g.used = true ∧ g.pm = false) →
      (∀ g ∈ Q1.head?, zigMore g = false) → (Q1 = [] → a.first = true) →
      r.lastB = false →
      pre.length + (1 + P2.length) + Q1.length + (1 + P2.length) < s →
      ∃ cc', Exec w s (zigLoop (α := α) T0)
        ⟨r, p, pre.length, tapeOf {} (pre ++ {a with pm := true} :: (P2 ++ Q1))⟩
        ⟨{r with lastB := true, c0 := (accL (T0 (r.b1, r.b2)) r.c0 (a :: P2)).1, cc := cc'}, p,
          pre.length + 1 + P2.length + Q1.length + P2.length,
          tapeOf {} (pre ++ a :: (P2 ++ (Q1 ++ (accL (T0 (r.b1, r.b2)) r.c0 (a :: P2)).2)))⟩ := by
  intro P2
  induction P2 with
  | nil =>
    intro pre a Q1 r p ha hau _ hQ hQh hQe hl hs
    simp only [List.nil_append, List.length_nil, add_zero] at hs ⊢
    have hA := Cell.clr_set a ha
    have e1 := exec_actAt w s (zigActA T0) ({} : Cell M) pre Q1 {a with pm := true} r p
      (by simp only [zigActA, moveWorkHead]; omega)
    simp only [zigActA, hA, moveInputHead, moveWorkHead] at e1
    obtain ⟨r1, hr1⟩ : ∃ r1 : Reg M,
        r1 = {r with c0 := (T0 (r.b1, r.b2) r.c0 a).1, cc := (T0 (r.b1, r.b2) r.c0 a).2} := ⟨_, rfl⟩
    rw [← hr1] at e1
    have hz : zigMore (Q1.getD 0 ({} : Cell M)) = false := by
      cases Q1 with
      | nil => simp [zigMore]
      | cons q Q => simpa using hQh q (by simp)
    have eb : Exec w s (zigBr (α := α) (M := M))
        ⟨r1, p, pre.length + 1, tapeOf {} (pre ++ a :: Q1)⟩
        ⟨{r1 with lastB := true}, p, pre.length + 1, tapeOf {} (pre ++ a :: Q1)⟩ := by
      refine Exec.branch_f ?_ (exec_zigLast w s
        (⟨r1, p, pre.length + 1, tapeOf {} (pre ++ a :: Q1)⟩ : Cfg (Reg M) (Cell M)) (by
          show pre.length + 1 < s; omega))
      show zigMore (tapeOf {} (pre ++ a :: Q1) (pre.length + 1)) = false
      rw [tapeOf_next]; exact hz
    have esw := exec_zigSW w s (pre ++ [a]) Q1 {r1 with lastB := true} p
      (fun g hg => (hQ g hg).1) (by simp; omega)
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at esw
    have et : Exec w s (zigTail (α := α) (M := M))
        ⟨{r1 with lastB := true}, p, pre.length + 1 + Q1.length, tapeOf {} (pre ++ a :: (Q1 ++ [r1.cc]))⟩
        ⟨{r1 with lastB := true}, p, pre.length + 1 + Q1.length, tapeOf {} (pre ++ a :: (Q1 ++ [r1.cc]))⟩ :=
      Exec.branch_t rfl (Exec.skip _)
    refine ⟨r1.cc, ?_⟩
    have hb : Exec w s (zigBody (α := α) T0) _ _ := Exec.seq e1 (Exec.seq eb (Exec.seq esw et))
    have hlp : Exec w s (zigLoop (α := α) T0) _ _ :=
      Exec.loop_t (by simp [hl]) hb (Exec.loop_f (by simp))
    subst hr1
    simpa [accL] using hlp
  | cons a' P2' ih =>
    intro pre a Q1 r p ha hau hP hQ hQh hQe hl hs
    obtain ⟨ha'u, ha'f, ha'pm⟩ := hP a' (by simp)
    have hP' : ∀ g ∈ P2', g.used = true ∧ g.first = false ∧ g.pm = false :=
      fun g hg => hP g (by simp [hg])
    simp only [List.cons_append, List.length_cons] at hs ⊢
    have hA := Cell.clr_set a ha
    have e1 := exec_actAt w s (zigActA T0) ({} : Cell M) pre (a' :: (P2' ++ Q1))
      {a with pm := true} r p (by simp only [zigActA, moveWorkHead]; omega)
    simp only [zigActA, hA, moveInputHead, moveWorkHead] at e1
    obtain ⟨r1, hr1⟩ : ∃ r1 : Reg M,
        r1 = {r with c0 := (T0 (r.b1, r.b2) r.c0 a).1, cc := (T0 (r.b1, r.b2) r.c0 a).2} := ⟨_, rfl⟩
    rw [← hr1] at e1
    have hcc : r1.cc = (T0 (r.b1, r.b2) r.c0 a).2 := by rw [hr1]
    have hc0 : r1.c0 = (T0 (r.b1, r.b2) r.c0 a).1 := by rw [hr1]
    have e2 := exec_actAt w s zigMark ({} : Cell M) (pre ++ [a]) (P2' ++ Q1) a' r1 p
      (by simp only [zigMark, moveWorkHead]; simp; omega)
    simp only [zigMark, moveInputHead, moveWorkHead, List.length_append, List.length_singleton,
      List.append_assoc, List.singleton_append] at e2
    have eb : Exec w s (zigBr (α := α) (M := M))
        ⟨r1, p, pre.length + 1, tapeOf {} (pre ++ a :: a' :: (P2' ++ Q1))⟩
        ⟨{r1 with lastB := false}, p, pre.length + 1,
          tapeOf {} (pre ++ a :: {a' with pm := true} :: (P2' ++ Q1))⟩ := by
      refine Exec.branch_t ?_ e2
      show zigMore (tapeOf {} (pre ++ a :: a' :: (P2' ++ Q1)) (pre.length + 1)) = true
      rw [tapeOf_next]
      simp [zigMore, ha'u, ha'f]
    have esw := exec_zigSW w s (pre ++ [a]) ({a' with pm := true} :: (P2' ++ Q1))
      {r1 with lastB := false} p
      (by
        intro g hg
        simp only [List.mem_cons, List.mem_append] at hg
        rcases hg with rfl | hg | hg
        · exact ha'u
        · exact (hP' g hg).1
        · exact (hQ g hg).1)
      (by simp; omega)
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append, List.cons_append, List.length_cons, List.nil_append, List.length_nil, zero_add] at esw
    have hccpm : r1.cc.pm = false := by rw [hcc]; exact (hT _ _ _).2.1
    have hccu : r1.cc.used = true := by rw [hcc]; exact (hT _ _ _).1
    have et0 := exec_sweepL w s (idPass : Reg M → Cell M → Reg M × Cell M) (fun g => g.pm) {}
      (P2' ++ (Q1 ++ [r1.cc])).reverse (pre ++ [a]) [] ({a' with pm := true})
      {r1 with lastB := false} p
      (by
        intro g hg
        rw [List.mem_reverse] at hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | hg | rfl
        · exact (hP' g hg).2.2
        · exact (hQ g hg).2
        · exact hccpm)
      rfl (by simp; omega)
    rw [accL_id] at et0
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_append,
      List.length_singleton, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at et0
    have et1 := Exec.head_start (h' := pre.length + 1 + (P2'.length + Q1.length + 1))
      (by omega) et0
    have et : Exec w s (zigTail (α := α) (M := M)) _ _ := Exec.branch_f rfl et1
    have hb : Exec w s (zigBody (α := α) T0) _ _ := Exec.seq e1 (Exec.seq eb (Exec.seq esw et))
    have hQ' : ∀ g ∈ Q1 ++ [r1.cc], g.used = true ∧ g.pm = false := by
      intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact hQ g hg
      · exact ⟨hccu, hccpm⟩
    have hQh' : ∀ g ∈ (Q1 ++ [r1.cc]).head?, zigMore g = false := by
      cases Q1 with
      | nil =>
        intro g hg
        simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hg
        subst hg
        have h1 : (T0 (r.b1, r.b2) r.c0 a).2.first = a.first := (hT _ _ _).2.2
        have h2 := hQe rfl
        simp [zigMore, hcc, h1, h2]
      | cons q Q => simpa using hQh q (by simp)
    obtain ⟨cc', ihx⟩ := ih (pre ++ [a]) a' (Q1 ++ [r1.cc]) {r1 with lastB := false} p ha'pm ha'u
      hP' hQ' hQh' (by simp) rfl (by simp only [List.length_append, List.length_singleton]; omega)
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at ihx
    refine ⟨cc', ?_⟩
    have hlp : Exec w s (zigLoop (α := α) T0) _ _ := Exec.loop_t (by simp [hl]) hb ihx
    subst hr1
    simp only [accL]
    exact Exec.head_end (by omega) hlp

/-- Push-copy: from the first cell of the top block `b0 :: bs` (all `pm = false`), build the child
block with the carry transformer `T0 r.b1` and end on its first cell. -/
theorem exec_zig (w : Word α) (s : ℕ) (T0 : Bool × Bool → Bool → Cell M → Bool × Cell M)
    (hT : ∀ pt c g, (T0 pt c g).2.used = true ∧ (T0 pt c g).2.pm = false ∧
      (T0 pt c g).2.first = g.first)
    (b0 : Cell M) (bs pre : List (Cell M)) (r : Reg M) (p : ℕ)
    (hU : ∀ g ∈ b0 :: bs, g.used = true) (h0 : b0.first = true)
    (hbs : ∀ g ∈ bs, g.first = false) (hpm : ∀ g ∈ b0 :: bs, g.pm = false)
    (hs : pre.length + 2 * (b0 :: bs).length < s) :
    ∃ cc', Exec w s (zig (α := α) T0) ⟨r, p, pre.length, tapeOf {} (pre ++ (b0 :: bs))⟩
      ⟨{r with lastB := true, c0 := (accL (T0 (r.b1, r.b2)) false (b0 :: bs)).1, cc := cc'}, p,
        (pre ++ (b0 :: bs)).length,
        tapeOf {} (pre ++ (b0 :: bs) ++ (accL (T0 (r.b1, r.b2)) false (b0 :: bs)).2)⟩ := by
  have hb0 := hpm b0 (by simp)
  have e1 := exec_actAt w s zigInit ({} : Cell M) pre bs b0 r p
    (by simp only [zigInit, moveWorkHead]; simp at hs; omega)
  simp only [zigInit, moveInputHead, moveWorkHead] at e1
  obtain ⟨cc', e2⟩ := exec_zigLoop w s T0 hT bs pre b0 [] {r with lastB := false, c0 := false} p
    hb0 (hU b0 (by simp)) (fun g hg => ⟨hU g (by simp [hg]), hbs g hg, hpm g (by simp [hg])⟩)
    (by simp) (by simp) (fun _ => h0) rfl (by simp at hs ⊢; omega)
  obtain ⟨c0', bs', hB', hf0, hfs, hlen⟩ := block_shape (fun g : Cell M => g.first)
    (T0 (r.b1, r.b2)) (fun c g => (hT _ _ _).2.2) b0 bs false h0 hbs
  have e3 := exec_sweepL w s (idPass : Reg M → Cell M → Reg M × Cell M) (fun g => g.first) {}
    bs'.reverse (pre ++ (b0 :: bs)) [] c0'
    {r with lastB := true, c0 := (accL (T0 (r.b1, r.b2)) false (b0 :: bs)).1, cc := cc'} p
    (fun g hg => hfs g (List.mem_reverse.1 hg)) hf0 (by simp [hlen] at hs ⊢; omega)
  rw [accL_id] at e3
  refine ⟨cc', ?_⟩
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at e3
  have e2' := Exec.head_end (h' := (pre ++ (b0 :: bs)).length + bs'.length)
    (by simp [hlen]; omega) e2
  simp only [List.append_nil, List.nil_append] at e2'
  rw [← hB'] at e3
  simp only [List.append_assoc, List.cons_append] at e2' e3 ⊢
  exact Exec.seq e1 (Exec.seq e2' e3)

end Submission.Tape
