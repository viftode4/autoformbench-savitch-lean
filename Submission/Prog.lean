import Mathlib
import Submission.Savitch

/-!
# The pure Savitch program

A small-step stack machine over frames `⟨u, v, z, side⟩` that decides `RB E D init x` for every
`x` of a finite enumerated type `V` and collects two flags (`accF`, `escF`) over the `x` with
`RB E D init x`.  The tape machine (later files) refines `step` one macro-instruction at a time.

Stack head = top frame; the last frame is the root (level 0) that enumerates `x`.  A frame at
level `i` (`rest.length = i`) with `1 ≤ i ≤ D+1` asks `RB (D+1-i) u v`.
-/

namespace Submission.Prog

open Classical

/-- Data of the program on the vertex type `V`. -/
structure Spec (V : Type) where
  N : ℕ
  hN : 0 < N
  e : V ≃ Fin N
  D : ℕ
  init : V
  Eb : V → V → Bool
  accF : V → Bool
  escF : V → Bool

structure Frame (V : Type) where
  u : V
  v : V
  z : V
  side : Bool

inductive PC
  | call
  | ret (r s : Bool)
  | done
deriving DecidableEq, Fintype

structure St (V : Type) where
  fs : List (Frame V)
  pc : PC
  fa : Bool
  fe : Bool

namespace Spec

variable {V : Type} (S : Spec V)

def z0 : V := S.e.symm ⟨0, S.hN⟩

noncomputable def nxt (z : V) : Option V :=
  if h : (S.e z).val + 1 < S.N then some (S.e.symm ⟨(S.e z).val + 1, h⟩) else none

/-- Savitch's relation for the edge relation `Eb`. -/
def rb (k : ℕ) (u v : V) : Prop :=
  Submission.Sav.RB (fun a b => S.Eb a b = true) k u v

/-- Move to the next `z` of the enumeration and call `(u, z)`, or finish the frame. -/
noncomputable def advance (p : Frame V) (rest : List (Frame V)) (fa fe : Bool) : St V :=
  match S.nxt p.z with
  | some z' => ⟨⟨p.u, z', S.z0, false⟩ :: { p with z := z' } :: rest, .call, fa, fe⟩
  | none =>
    if rest.length = 0 then ⟨[], .done, fa, fe⟩ else ⟨rest, .ret false p.side, fa, fe⟩

noncomputable def step (st : St V) : St V :=
  match st.pc, st.fs with
  | .done, _ => st
  | .call, [] => st
  | .ret _ _, [] => st
  | .call, f :: rest =>
      if rest.length = S.D + 1 then
        ⟨rest, .ret (decide (f.u = f.v) || S.Eb f.u f.v) f.side, st.fa, st.fe⟩
      else
        ⟨⟨f.u, S.z0, S.z0, false⟩ :: { f with z := S.z0 } :: rest, .call, st.fa, st.fe⟩
  | .ret r false, p :: rest =>
      if rest.length = 0 then
        S.advance p rest (st.fa || (r && S.accF p.z)) (st.fe || (r && S.escF p.z))
      else if r then
        ⟨⟨p.z, p.v, S.z0, true⟩ :: p :: rest, .call, st.fa, st.fe⟩
      else S.advance p rest st.fa st.fe
  | .ret r true, p :: rest =>
      if r then ⟨rest, .ret true p.side, st.fa, st.fe⟩ else S.advance p rest st.fa st.fe

def Reaches (st st' : St V) : Prop := ∃ n, S.step^[n] st = st'

theorem Reaches.refl {S : Spec V} (st : St V) : S.Reaches st st := ⟨0, rfl⟩

theorem Reaches.single {S : Spec V} {st st' : St V} (h : S.step st = st') : S.Reaches st st' := ⟨1, by simpa using h⟩

theorem Reaches.trans {S : Spec V} {a b c : St V} (h1 : S.Reaches a b) (h2 : S.Reaches b c) :
    S.Reaches a c := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨m + n, by rw [Function.iterate_add_apply, hn, hm]⟩

theorem step_base (f : Frame V) (rest : List (Frame V)) (fa fe : Bool)
    (h : rest.length = S.D + 1) :
    S.step ⟨f :: rest, .call, fa, fe⟩ =
      ⟨rest, .ret (decide (f.u = f.v) || S.Eb f.u f.v) f.side, fa, fe⟩ := by
  simp [step, h]

theorem step_enter (f : Frame V) (rest : List (Frame V)) (fa fe : Bool)
    (h : rest.length ≠ S.D + 1) :
    S.step ⟨f :: rest, .call, fa, fe⟩ =
      ⟨⟨f.u, S.z0, S.z0, false⟩ :: { f with z := S.z0 } :: rest, .call, fa, fe⟩ := by
  simp [step, h]

theorem step_retL_push (p : Frame V) (rest : List (Frame V)) (fa fe : Bool)
    (h0 : rest.length ≠ 0) :
    S.step ⟨p :: rest, .ret true false, fa, fe⟩ =
      ⟨⟨p.z, p.v, S.z0, true⟩ :: p :: rest, .call, fa, fe⟩ := by
  simp [step, h0]

theorem step_retL_adv (p : Frame V) (rest : List (Frame V)) (fa fe : Bool)
    (h0 : rest.length ≠ 0) :
    S.step ⟨p :: rest, .ret false false, fa, fe⟩ = S.advance p rest fa fe := by
  simp [step, h0]

theorem step_retR_true (p : Frame V) (rest : List (Frame V)) (fa fe : Bool) :
    S.step ⟨p :: rest, .ret true true, fa, fe⟩ = ⟨rest, .ret true p.side, fa, fe⟩ := by
  simp [step]

theorem step_retR_false (p : Frame V) (rest : List (Frame V)) (fa fe : Bool) :
    S.step ⟨p :: rest, .ret false true, fa, fe⟩ = S.advance p rest fa fe := by
  simp [step]

theorem step_retL_root (r : Bool) (p : Frame V) (fa fe : Bool) :
    S.step ⟨[p], .ret r false, fa, fe⟩ =
      S.advance p [] (fa || (r && S.accF p.z)) (fe || (r && S.escF p.z)) := by
  simp [step]

theorem nxt_none {z : V} (h : S.nxt z = none) : (S.e z).val + 1 = S.N := by
  unfold nxt at h
  by_cases hh : (S.e z).val + 1 < S.N
  · simp [hh] at h
  · have := (S.e z).isLt
    omega

theorem nxt_some {z z' : V} (h : S.nxt z = some z') : (S.e z').val = (S.e z).val + 1 := by
  unfold nxt at h
  by_cases hh : (S.e z).val + 1 < S.N
  · simp only [hh, dif_pos] at h
    have := Option.some.inj h
    subst this
    simp
  · simp [hh] at h

/-- Every `z' ≥ z` in the enumeration is `z` itself or at least `z`'s successor. -/
theorem ge_succ {z z' z'' : V} (h : S.nxt z = some z'') (hge : (S.e z).val ≤ (S.e z').val) :
    z' = z ∨ (S.e z'').val ≤ (S.e z').val := by
  have := S.nxt_some h
  by_cases hh : (S.e z).val = (S.e z').val
  · left
    exact S.e.injective (Fin.ext hh.symm)
  · right
    omega

theorem rb_succ (k : ℕ) (u v : V) :
    S.rb (k + 1) u v ↔ ∃ z, S.rb k u z ∧ S.rb k z v := Iff.rfl

/-! ### One call returns the Savitch bit -/

theorem loop (k : ℕ)
    (ih : ∀ (f : Frame V) (rest : List (Frame V)) (fa fe : Bool),
      rest.length + k = S.D + 1 → 1 ≤ rest.length →
      ∃ r : Bool, S.Reaches ⟨f :: rest, .call, fa, fe⟩ ⟨rest, .ret r f.side, fa, fe⟩ ∧
        (r = true ↔ S.rb k f.u f.v))
    (u v : V) (side : Bool) (rest : List (Frame V)) (fa fe : Bool)
    (hl : rest.length + 1 + k = S.D + 1) (hr : 1 ≤ rest.length) :
    ∀ (j : ℕ) (z : V) (r1 : Bool), (S.e z).val + 1 + j = S.N → (r1 = true ↔ S.rb k u z) →
      ∃ r : Bool, S.Reaches ⟨⟨u, v, z, side⟩ :: rest, .ret r1 false, fa, fe⟩
          ⟨rest, .ret r side, fa, fe⟩ ∧
        (r = true ↔ ∃ z', (S.e z).val ≤ (S.e z').val ∧ S.rb k u z' ∧ S.rb k z' v) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
    intro z r1 hz hr1
    have adv : ¬ (S.rb k u z ∧ S.rb k z v) →
        ∃ r : Bool, S.Reaches (S.advance ⟨u, v, z, side⟩ rest fa fe) ⟨rest, .ret r side, fa, fe⟩ ∧
          (r = true ↔ ∃ z', (S.e z).val ≤ (S.e z').val ∧ S.rb k u z' ∧ S.rb k z' v) := by
      intro hfail
      rcases hn : S.nxt z with _ | z'
      · refine ⟨false, ?_, ?_⟩
        · simp only [advance, hn]
          rw [if_neg (by omega)]
          exact Reaches.refl _
        · simp only [Bool.false_eq_true, false_iff]
          rintro ⟨z', hz', h1', h2'⟩
          have h3 := S.nxt_none hn
          have h4 := (S.e z').isLt
          have : z' = z := S.e.injective (Fin.ext (by omega))
          subst this
          exact hfail ⟨h1', h2'⟩
      · have he := S.nxt_some hn
        have h4 := (S.e z').isLt
        have hstep : S.advance ⟨u, v, z, side⟩ rest fa fe =
            ⟨⟨u, z', S.z0, false⟩ :: ⟨u, v, z', side⟩ :: rest, .call, fa, fe⟩ := by
          simp [advance, hn]
        rw [hstep]
        obtain ⟨r1', hreach, hr1'⟩ := ih ⟨u, z', S.z0, false⟩ (⟨u, v, z', side⟩ :: rest) fa fe
          (by simp; omega) (by simp)
        obtain ⟨r, hreach2, hr⟩ := ihj (j - 1) (by omega) z' r1' (by omega) hr1'
        refine ⟨r, hreach.trans hreach2, ?_⟩
        rw [hr]
        constructor
        · rintro ⟨z'', hz'', h1'', h2''⟩
          exact ⟨z'', by omega, h1'', h2''⟩
        · rintro ⟨z'', hz'', h1'', h2''⟩
          rcases S.ge_succ hn hz'' with rfl | hge
          · exact absurd ⟨h1'', h2''⟩ hfail
          · exact ⟨z'', hge, h1'', h2''⟩
    by_cases h1 : S.rb k u z
    · have hr1t : r1 = true := hr1.2 h1
      subst hr1t
      have hpush := Reaches.single (S.step_retL_push ⟨u, v, z, side⟩ rest fa fe (by omega))
      obtain ⟨r2, hreach2, hr2⟩ := ih ⟨z, v, S.z0, true⟩ (⟨u, v, z, side⟩ :: rest) fa fe
        (by simp; omega) (by simp)
      by_cases h2 : S.rb k z v
      · have : r2 = true := hr2.2 h2
        subst this
        refine ⟨true, (hpush.trans hreach2).trans
          (Reaches.single (S.step_retR_true ⟨u, v, z, side⟩ rest fa fe)), ?_⟩
        exact ⟨fun _ => ⟨z, le_refl _, h1, h2⟩, fun _ => rfl⟩
      · have : r2 = false := by
          cases r2
          · rfl
          · exact absurd (hr2.1 rfl) h2
        subst this
        obtain ⟨r, hr, hiff⟩ := adv (fun h => h2 h.2)
        exact ⟨r, (hpush.trans hreach2).trans
          ((Reaches.single (S.step_retR_false ⟨u, v, z, side⟩ rest fa fe)).trans hr), hiff⟩
    · have hr1f : r1 = false := by
        cases r1
        · rfl
        · exact absurd (hr1.1 rfl) h1
      subst hr1f
      obtain ⟨r, hr, hiff⟩ := adv (fun h => h1 h.1)
      exact ⟨r, (Reaches.single (S.step_retL_adv ⟨u, v, z, side⟩ rest fa fe (by omega))).trans hr,
        hiff⟩

theorem call_run : ∀ (k : ℕ) (f : Frame V) (rest : List (Frame V)) (fa fe : Bool),
    rest.length + k = S.D + 1 → 1 ≤ rest.length →
    ∃ r : Bool, S.Reaches ⟨f :: rest, .call, fa, fe⟩ ⟨rest, .ret r f.side, fa, fe⟩ ∧
      (r = true ↔ S.rb k f.u f.v) := by
  intro k
  induction k with
  | zero =>
    intro f rest fa fe hk _
    refine ⟨_, Reaches.single (S.step_base f rest fa fe (by omega)), ?_⟩
    simp [rb, Submission.Sav.RB]
  | succ k ih =>
    intro f rest fa fe hk h1
    have hne : rest.length ≠ S.D + 1 := by omega
    have henter := Reaches.single (S.step_enter f rest fa fe hne)
    obtain ⟨r1, hreach, hr1⟩ := ih ⟨f.u, S.z0, S.z0, false⟩ ({ f with z := S.z0 } :: rest) fa fe
      (by simp; omega) (by simp)
    have hz0 : (S.e S.z0).val = 0 := by simp [z0]
    have hN := S.hN
    obtain ⟨r, hr, hiff⟩ := S.loop k ih f.u f.v f.side rest fa fe (by omega) h1 (S.N - 1) S.z0 r1
      (by omega) hr1
    refine ⟨r, (henter.trans hreach).trans hr, ?_⟩
    rw [hiff, rb_succ]
    constructor
    · rintro ⟨z', _, h⟩
      exact ⟨z', h⟩
    · rintro ⟨z', h⟩
      exact ⟨z', by omega, h⟩

/-! ### The root enumerates all `x` -/

theorem root_loop :
    ∀ (j : ℕ) (z : V) (r1 : Bool) (fa fe : Bool) (v0 : V) (s0 : Bool),
      (S.e z).val + 1 + j = S.N → (r1 = true ↔ S.rb S.D S.init z) →
      ∃ fa' fe' : Bool, S.Reaches ⟨[⟨S.init, v0, z, s0⟩], .ret r1 false, fa, fe⟩ ⟨[], .done, fa', fe'⟩ ∧
        (fa' = true ↔ fa = true ∨
          ∃ z', (S.e z).val ≤ (S.e z').val ∧ S.rb S.D S.init z' ∧ S.accF z' = true) ∧
        (fe' = true ↔ fe = true ∨
          ∃ z', (S.e z).val ≤ (S.e z').val ∧ S.rb S.D S.init z' ∧ S.escF z' = true) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
    intro z r1 fa fe v0 s0 hz hr1
    have hs := Reaches.single (S.step_retL_root r1 ⟨S.init, v0, z, s0⟩ fa fe)
    rcases hn : S.nxt z with _ | z'
    · refine ⟨fa || (r1 && S.accF z), fe || (r1 && S.escF z), ?_, ?_, ?_⟩
      · refine hs.trans ?_
        simp only [advance, hn]
        simp only [List.length_nil, if_true]
        exact Reaches.refl _
      · have h3 := S.nxt_none hn
        simp only [Bool.or_eq_true, Bool.and_eq_true, hr1]
        constructor
        · rintro (h | ⟨h, h'⟩)
          · exact Or.inl h
          · exact Or.inr ⟨z, le_refl _, h, h'⟩
        · rintro (h | ⟨z', hz', h, h'⟩)
          · exact Or.inl h
          · have h4 := (S.e z').isLt
            have : z' = z := S.e.injective (Fin.ext (by omega))
            subst this
            exact Or.inr ⟨h, h'⟩
      · have h3 := S.nxt_none hn
        simp only [Bool.or_eq_true, Bool.and_eq_true, hr1]
        constructor
        · rintro (h | ⟨h, h'⟩)
          · exact Or.inl h
          · exact Or.inr ⟨z, le_refl _, h, h'⟩
        · rintro (h | ⟨z', hz', h, h'⟩)
          · exact Or.inl h
          · have h4 := (S.e z').isLt
            have : z' = z := S.e.injective (Fin.ext (by omega))
            subst this
            exact Or.inr ⟨h, h'⟩
    · have he := S.nxt_some hn
      have h4 := (S.e z').isLt
      have hstep : S.advance ⟨S.init, v0, z, s0⟩ [] (fa || (r1 && S.accF z)) (fe || (r1 && S.escF z)) =
          ⟨⟨S.init, z', S.z0, false⟩ :: ⟨S.init, v0, z', s0⟩ :: [], .call,
            fa || (r1 && S.accF z), fe || (r1 && S.escF z)⟩ := by
        simp [advance, hn]
      obtain ⟨r1', hreach, hr1'⟩ := S.call_run S.D ⟨S.init, z', S.z0, false⟩ [⟨S.init, v0, z', s0⟩]
        (fa || (r1 && S.accF z)) (fe || (r1 && S.escF z)) (by simp; omega) (by simp)
      obtain ⟨fa', fe', hr, hfa, hfe⟩ := ihj (j - 1) (by omega) z' r1'
        (fa || (r1 && S.accF z)) (fe || (r1 && S.escF z)) v0 s0 (by omega) hr1'
      refine ⟨fa', fe', hs.trans ?_, ?_, ?_⟩
      · simp only [hstep]
        exact hreach.trans hr
      · rw [hfa]
        simp only [Bool.or_eq_true, Bool.and_eq_true, hr1]
        constructor
        · rintro ((h | ⟨h, h'⟩) | ⟨z'', hz'', h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨z, le_refl _, h, h'⟩
          · exact Or.inr ⟨z'', by omega, h1, h2⟩
        · rintro (h | ⟨z'', hz'', h1, h2⟩)
          · exact Or.inl (Or.inl h)
          · rcases S.ge_succ hn hz'' with rfl | hge
            · exact Or.inl (Or.inr ⟨h1, h2⟩)
            · exact Or.inr ⟨z'', hge, h1, h2⟩
      · rw [hfe]
        simp only [Bool.or_eq_true, Bool.and_eq_true, hr1]
        constructor
        · rintro ((h | ⟨h, h'⟩) | ⟨z'', hz'', h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨z, le_refl _, h, h'⟩
          · exact Or.inr ⟨z'', by omega, h1, h2⟩
        · rintro (h | ⟨z'', hz'', h1, h2⟩)
          · exact Or.inl (Or.inl h)
          · rcases S.ge_succ hn hz'' with rfl | hge
            · exact Or.inl (Or.inr ⟨h1, h2⟩)
            · exact Or.inr ⟨z'', hge, h1, h2⟩

/-! ### Stack height stays within `D + 2` -/

/-- Height invariant: at most `D + 2` frames, and at most `D + 1` outside a call. -/
def Inv (st : St V) : Prop :=
  st.fs.length ≤ S.D + 2 ∧ (st.pc ≠ .call → st.fs.length ≤ S.D + 1)

theorem advance_inv (p : Frame V) (rest : List (Frame V)) (fa fe : Bool)
    (h : rest.length + 1 ≤ S.D + 1) : S.Inv (S.advance p rest fa fe) := by
  unfold advance
  rcases hn : S.nxt p.z with _ | z'
  · simp only []
    split_ifs with h0
    · simp [Inv]
    · simp [Inv] at *; omega
  · simp [Inv] at *; omega

theorem step_inv (st : St V) (h : S.Inv st) : S.Inv (S.step st) := by
  obtain ⟨fs, pc, fa, fe⟩ := st
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  cases pc with
  | done => simpa [step, Inv] using And.intro h1 h2
  | call =>
    cases fs with
    | nil => simpa [step, Inv] using And.intro h1 h2
    | cons f rest =>
      simp only [step]
      split_ifs with hb
      · simp [Inv]; omega
      · simp [Inv] at h1 ⊢; omega
  | ret r s =>
    cases fs with
    | nil => simpa [step, Inv] using And.intro h1 h2
    | cons p rest =>
      have h3 : rest.length + 1 ≤ S.D + 1 := by simpa using h2 (by simp)
      cases s with
      | false =>
        simp only [step]
        split_ifs with h0 hr
        · exact S.advance_inv _ _ _ _ h3
        · simp [Inv]; omega
        · exact S.advance_inv _ _ _ _ h3
      | true =>
        simp only [step]
        split_ifs with hr
        · simp [Inv]; omega
        · exact S.advance_inv _ _ _ _ h3

theorem iter_inv (st : St V) (h : S.Inv st) (n : ℕ) : S.Inv (S.step^[n] st) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact S.step_inv _ ih

theorem init_inv : S.Inv ⟨[⟨S.init, S.init, S.z0, false⟩], .call, false, false⟩ := by
  simp [Inv]

/-- The whole program from the start state. -/
theorem run :
    ∃ fa fe : Bool, S.Reaches ⟨[⟨S.init, S.init, S.z0, false⟩], .call, false, false⟩
        ⟨[], .done, fa, fe⟩ ∧
      (fa = true ↔ ∃ x, S.rb S.D S.init x ∧ S.accF x = true) ∧
      (fe = true ↔ ∃ x, S.rb S.D S.init x ∧ S.escF x = true) := by
  have hN := S.hN
  have hz0 : (S.e S.z0).val = 0 := by simp [z0]
  have henter := Reaches.single (S.step_enter ⟨S.init, S.init, S.z0, false⟩ [] false false
    (by simp))
  obtain ⟨r1, hreach, hr1⟩ := S.call_run S.D ⟨S.init, S.z0, S.z0, false⟩
    [{ (⟨S.init, S.init, S.z0, false⟩ : Frame V) with z := S.z0 }] false false (by simp; omega) (by simp)
  obtain ⟨fa, fe, hr, hfa, hfe⟩ := S.root_loop (S.N - 1) S.z0 r1 false false S.init false
    (by omega) hr1
  refine ⟨fa, fe, (henter.trans hreach).trans hr, ?_, ?_⟩
  · rw [hfa]
    constructor
    · rintro (h | ⟨z', _, h⟩)
      · exact absurd h (by simp)
      · exact ⟨z', h⟩
    · rintro ⟨z', h⟩
      exact Or.inr ⟨z', by omega, h⟩
  · rw [hfe]
    constructor
    · rintro (h | ⟨z', _, h⟩)
      · exact absurd h (by simp)
      · exact ⟨z', h⟩
    · rintro ⟨z', h⟩
      exact Or.inr ⟨z', by omega, h⟩

end Spec

end Submission.Prog
