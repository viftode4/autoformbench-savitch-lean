import Mathlib
import ChallengeDeps
import Submission.Bridge

/-!
# Structured Turing-machine programs

A program `Cmd α R Γ` is built from single machine steps (`act`), sequencing, branching on the
current register / input symbol / cell, and loops.  `R` is the finite register file, `Γ` the work
alphabet.  `Exec w s` is its big-step semantics for input `w`; every move of the work head has to
land below the space bound `s`.  `machine` compiles a program to a `Det` machine and `exec_sim`
shows that a derivation of `Exec` is followed step by step by the machine, staying inside space `s`.
-/

open Filter
open scoped Asymptotics

namespace Submission.Dsl

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Bridge

universe u
variable {α : Type u} [Fintype α] {R Γ : Type}

/-- Register file, input head, work head and work tape. -/
structure Cfg (R Γ : Type) where
  r : R
  p : ℕ
  h : ℕ
  tape : ℕ → Γ

inductive Cmd (α : Type u) (R Γ : Type) : Type u
  | skip : Cmd α R Γ
  | act (f : R → Option α → Γ → R × Γ × Move × Move) : Cmd α R Γ
  | seq (a b : Cmd α R Γ) : Cmd α R Γ
  | branch (t : R → Option α → Γ → Bool) (a b : Cmd α R Γ) : Cmd α R Γ
  | loop (t : R → Option α → Γ → Bool) (a : Cmd α R Γ) : Cmd α R Γ

namespace Cmd

def size : Cmd α R Γ → ℕ
  | skip => 0
  | act _ => 1
  | seq a b => a.size + b.size
  | branch _ a b => a.size + b.size + 2
  | loop _ a => a.size + 2

end Cmd

inductive Instr (α : Type u) (R Γ : Type) : Type u
  | act (f : R → Option α → Γ → R × Γ × Move × Move) : Instr α R Γ
  | br (t : R → Option α → Γ → Bool) (l1 l2 : ℕ) : Instr α R Γ

/-- Unconditional jump (a branch whose test is constantly true). -/
def Instr.jmp (l : ℕ) : Instr α R Γ := Instr.br (fun _ _ _ => true) l l

/-- The instruction at label `pc` of the code of `c` placed at label `n`. -/
def instrAt : Cmd α R Γ → ℕ → ℕ → Option (Instr α R Γ)
  | .skip, _, _ => none
  | .act f, n, pc => if pc = n then some (.act f) else none
  | .seq a b, n, pc => if pc < n + a.size then instrAt a n pc else instrAt b (n + a.size) pc
  | .branch t a b, n, pc =>
      if pc = n then some (.br t (n + 1) (n + a.size + 2))
      else if pc < n + 1 + a.size then instrAt a (n + 1) pc
      else if pc = n + 1 + a.size then some (.jmp (n + a.size + b.size + 2))
      else instrAt b (n + a.size + 2) pc
  | .loop t a, n, pc =>
      if pc = n then some (.br t (n + 1) (n + a.size + 2))
      else if pc < n + 1 + a.size then instrAt a (n + 1) pc
      else if pc = n + 1 + a.size then some (.jmp n)
      else none

/-- One machine step as a function on `Cfg`. -/
def actStep (w : Word α) (f : R → Option α → Γ → R × Γ × Move × Move) (c : Cfg R Γ) : Cfg R Γ :=
  { r := (f c.r (inputSymbol w c.p) (c.tape c.h)).1
    p := moveInputHead w.length c.p (f c.r (inputSymbol w c.p) (c.tape c.h)).2.2.1
    h := moveWorkHead c.h (f c.r (inputSymbol w c.p) (c.tape c.h)).2.2.2
    tape := fun i => if i = c.h then (f c.r (inputSymbol w c.p) (c.tape c.h)).2.1 else c.tape i }

/-- Big-step semantics.  Every `act` has to leave the work head below `s`. -/
inductive Exec (w : Word α) (s : ℕ) : Cmd α R Γ → Cfg R Γ → Cfg R Γ → Prop
  | skip (c : Cfg R Γ) : Exec w s .skip c c
  | act (f : R → Option α → Γ → R × Γ × Move × Move) (c : Cfg R Γ)
      (h : (actStep w f c).h < s) : Exec w s (.act f) c (actStep w f c)
  | seq {a b : Cmd α R Γ} {c c' c'' : Cfg R Γ} :
      Exec w s a c c' → Exec w s b c' c'' → Exec w s (.seq a b) c c''
  | branch_t {t a b} {c c' : Cfg R Γ} :
      t c.r (inputSymbol w c.p) (c.tape c.h) = true → Exec w s a c c' →
        Exec w s (.branch t a b) c c'
  | branch_f {t a b} {c c' : Cfg R Γ} :
      t c.r (inputSymbol w c.p) (c.tape c.h) = false → Exec w s b c c' →
        Exec w s (.branch t a b) c c'
  | loop_f {t a} {c : Cfg R Γ} :
      t c.r (inputSymbol w c.p) (c.tape c.h) = false → Exec w s (.loop t a) c c
  | loop_t {t a} {c c' c'' : Cfg R Γ} :
      t c.r (inputSymbol w c.p) (c.tape c.h) = true → Exec w s a c c' →
        Exec w s (.loop t a) c' c'' → Exec w s (.loop t a) c c''

/-- The head is inside the space bound and the tape is blank beyond it. -/
def Good (blank : Γ) (s : ℕ) (c : Cfg R Γ) : Prop :=
  c.h < s ∧ ∀ i, s ≤ i → c.tape i = blank

theorem good_act (blank : Γ) {s : ℕ} (w : Word α) (f : R → Option α → Γ → R × Γ × Move × Move)
    {c : Cfg R Γ} (hg : Good blank s c) (h : (actStep w f c).h < s) :
    Good blank s (actStep w f c) := by
  refine ⟨h, fun i hi => ?_⟩
  simp only [actStep]
  rw [if_neg (by have := hg.1; omega)]
  exact hg.2 i hi

theorem Exec.good (blank : Γ) {w : Word α} {s : ℕ} {sub : Cmd α R Γ} {c c' : Cfg R Γ}
    (hx : Exec w s sub c c') (hg : Good blank s c) : Good blank s c' := by
  induction hx with
  | skip _ => exact hg
  | act f c h => exact good_act blank w f hg h
  | seq _ _ ih1 ih2 => exact ih2 (ih1 hg)
  | branch_t _ _ ih => exact ih hg
  | branch_f _ _ ih => exact ih hg
  | loop_f _ => exact hg
  | loop_t _ _ _ ih1 ih2 => exact ih2 (ih1 hg)

/-! ### Runs of a function with an invariant -/

/-- `F` iterated `t` times leads from `x` to `z`, with `P` holding at every intermediate point. -/
def Run {X : Type*} (F : X → X) (P : X → Prop) (x z : X) : Prop :=
  ∃ t, (∀ k, k ≤ t → P (F^[k] x)) ∧ F^[t] x = z

theorem Run.refl {X : Type*} {F : X → X} {P : X → Prop} {x : X} (h : P x) : Run F P x x := by
  refine ⟨0, fun k hk => ?_, rfl⟩
  obtain rfl : k = 0 := by omega
  exact h

theorem Run.one {X : Type*} {F : X → X} {P : X → Prop} {x y : X} (e : F x = y) (hx : P x)
    (hy : P y) : Run F P x y := by
  refine ⟨1, fun k hk => ?_, by simpa using e⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · exact hx
  · simpa [e] using hy

theorem Run.trans {X : Type*} {F : X → X} {P : X → Prop} {x y z : X} (h1 : Run F P x y)
    (h2 : Run F P y z) : Run F P x z := by
  obtain ⟨t1, p1, e1⟩ := h1
  obtain ⟨t2, p2, e2⟩ := h2
  refine ⟨t2 + t1, fun k hk => ?_, by rw [Function.iterate_add_apply, e1, e2]⟩
  by_cases hk1 : k ≤ t1
  · exact p1 k hk1
  · have : k = (k - t1) + t1 := by omega
    rw [this, Function.iterate_add_apply, e1]
    exact p2 _ (by omega)

/-! ### Compilation -/

variable [Fintype R] [DecidableEq R] [Fintype Γ] [DecidableEq Γ]

def mk (L n : ℕ) : Fin (L + 1) := ⟨min n L, by omega⟩

theorem mk_val {L n : ℕ} (h : n ≤ L) : ((mk L n : Fin (L + 1)) : ℕ) = n := by
  simp [mk, h]

/-- The compiled machine: states are (label, registers), plus the two halting states. -/
def machine (c : Cmd α R Γ) (r0 : R) (blank : Γ) (fin : R → Bool) : Det α where
  Q := (Fin (c.size + 1) × R) ⊕ Bool
  Γ := Γ
  fQ := inferInstance
  fΓ := inferInstance
  dQ := inferInstance
  dΓ := inferInstance
  blank := blank
  start := Sum.inl (mk c.size 0, r0)
  acc := Sum.inr true
  rej := Sum.inr false
  acc_ne_rej := by simp
  δ := fun q a g =>
    match q with
    | Sum.inr _ => ⟨Sum.inr true, g, Move.stay, Move.stay⟩
    | Sum.inl (pc, r) =>
      match instrAt c 0 (pc : ℕ) with
      | some (Instr.act f) =>
        ⟨Sum.inl (mk c.size (pc + 1), (f r a g).1), (f r a g).2.1, (f r a g).2.2.1,
          (f r a g).2.2.2⟩
      | some (Instr.br t l1 l2) =>
        ⟨Sum.inl (mk c.size (if t r a g then l1 else l2), r), g, Move.stay, Move.stay⟩
      | none => ⟨Sum.inr (fin r), g, Move.stay, Move.stay⟩

variable (c : Cmd α R Γ) (r0 : R) (blank : Γ) (fin : R → Bool)

/-- The configuration of the compiled machine at label `pc` with data `x`. -/
def cfgOf (pc : ℕ) (x : Cfg R Γ) : Config (machine c r0 blank fin).toNTM :=
  { state := Sum.inl (mk c.size pc, x.r), inputHead := x.p, workHead := x.h, workTape := x.tape }

theorem stepFn_act (w : Word α) {pc : ℕ} {f} (hi : instrAt c 0 pc = some (Instr.act f))
    (hpc : pc ≤ c.size) (hn : pc + 1 ≤ c.size) (x : Cfg R Γ) :
    (machine c r0 blank fin).stepFn w (cfgOf c r0 blank fin pc x) =
      cfgOf c r0 blank fin (pc + 1) (actStep w f x) := by
  have hnh : ¬ IsHalting (machine c r0 blank fin).toNTM (cfgOf c r0 blank fin pc x).state := by
    simp [IsHalting, cfgOf, machine, Det.toNTM]
  rw [stepFn_nonhalting _ _ hnh]
  simp only [cfgOf, applyChoice, machine, Det.toNTM, mk_val hpc, hi, actStep]

theorem stepFn_br (w : Word α) {pc : ℕ} {t l1 l2} (hi : instrAt c 0 pc = some (Instr.br t l1 l2))
    (hpc : pc ≤ c.size) (x : Cfg R Γ) :
    (machine c r0 blank fin).stepFn w (cfgOf c r0 blank fin pc x) =
      cfgOf c r0 blank fin (if t x.r (inputSymbol w x.p) (x.tape x.h) then l1 else l2) x := by
  have hnh : ¬ IsHalting (machine c r0 blank fin).toNTM (cfgOf c r0 blank fin pc x).state := by
    simp [IsHalting, cfgOf, machine, Det.toNTM]
  rw [stepFn_nonhalting _ _ hnh]
  simp only [cfgOf, applyChoice, machine, Det.toNTM, mk_val hpc, hi, moveInputHead, moveWorkHead]
  congr 1
  funext i
  split_ifs with h
  · rw [h]
  · rfl

theorem stepFn_end (w : Word α) {pc : ℕ} (hi : instrAt c 0 pc = none) (hpc : pc ≤ c.size)
    (x : Cfg R Γ) :
    (machine c r0 blank fin).stepFn w (cfgOf c r0 blank fin pc x) =
      { state := Sum.inr (fin x.r), inputHead := x.p, workHead := x.h, workTape := x.tape } := by
  have hnh : ¬ IsHalting (machine c r0 blank fin).toNTM (cfgOf c r0 blank fin pc x).state := by
    simp [IsHalting, cfgOf, machine, Det.toNTM]
  rw [stepFn_nonhalting _ _ hnh]
  simp only [cfgOf, applyChoice, machine, Det.toNTM, mk_val hpc, hi, moveInputHead, moveWorkHead]
  congr 1
  funext i
  split_ifs with h
  · rw [h]
  · rfl

/-! ### Placement of a sub-program inside the whole program -/

def Placed (sub : Cmd α R Γ) (n : ℕ) : Prop :=
  ∀ pc, n ≤ pc → pc < n + sub.size → instrAt c 0 pc = instrAt sub n pc

theorem placed_seq_left {a b : Cmd α R Γ} {n : ℕ} (h : Placed c (.seq a b) n) : Placed c a n := by
  intro pc h1 h2
  rw [h pc h1 (by simp only [Cmd.size]; omega)]
  simp [instrAt, h2]

theorem placed_seq_right {a b : Cmd α R Γ} {n : ℕ} (h : Placed c (.seq a b) n) :
    Placed c b (n + a.size) := by
  intro pc h1 h2
  rw [h pc (by omega) (by simp only [Cmd.size]; omega)]
  simp [instrAt, show ¬ pc < n + a.size by omega]

theorem placed_branch_a {t} {a b : Cmd α R Γ} {n : ℕ} (h : Placed c (.branch t a b) n) :
    Placed c a (n + 1) := by
  intro pc h1 h2
  rw [h pc (by omega) (by simp only [Cmd.size]; omega)]
  simp [instrAt, show pc ≠ n by omega, show pc < n + 1 + a.size by omega]

theorem placed_branch_b {t} {a b : Cmd α R Γ} {n : ℕ} (h : Placed c (.branch t a b) n) :
    Placed c b (n + a.size + 2) := by
  intro pc h1 h2
  rw [h pc (by omega) (by simp only [Cmd.size]; omega)]
  simp [instrAt, show pc ≠ n by omega, show ¬ pc < n + 1 + a.size by omega,
    show pc ≠ n + 1 + a.size by omega]

theorem placed_loop_a {t} {a : Cmd α R Γ} {n : ℕ} (h : Placed c (.loop t a) n) :
    Placed c a (n + 1) := by
  intro pc h1 h2
  rw [h pc (by omega) (by simp only [Cmd.size]; omega)]
  simp [instrAt, show pc ≠ n by omega, show pc < n + 1 + a.size by omega]

theorem instr_branch_start {t} {a b : Cmd α R Γ} {n : ℕ} (h : Placed c (.branch t a b) n) :
    instrAt c 0 n = some (Instr.br t (n + 1) (n + a.size + 2)) := by
  rw [h n le_rfl (by simp only [Cmd.size]; omega)]
  simp [instrAt]

theorem instr_branch_jmp {t} {a b : Cmd α R Γ} {n : ℕ} (h : Placed c (.branch t a b) n) :
    instrAt c 0 (n + 1 + a.size) = some (Instr.jmp (n + a.size + b.size + 2)) := by
  rw [h _ (by omega) (by simp only [Cmd.size]; omega)]
  simp [instrAt, show n + 1 + a.size ≠ n by omega]

theorem instr_loop_start {t} {a : Cmd α R Γ} {n : ℕ} (h : Placed c (.loop t a) n) :
    instrAt c 0 n = some (Instr.br t (n + 1) (n + a.size + 2)) := by
  rw [h n le_rfl (by simp only [Cmd.size]; omega)]
  simp [instrAt]

theorem instr_loop_jmp {t} {a : Cmd α R Γ} {n : ℕ} (h : Placed c (.loop t a) n) :
    instrAt c 0 (n + 1 + a.size) = some (Instr.jmp n) := by
  rw [h _ (by omega) (by simp only [Cmd.size]; omega)]
  simp [instrAt, show n + 1 + a.size ≠ n by omega]

/-! ### The machine follows a derivation -/

/-- Space predicate on configurations of the compiled machine. -/
abbrev Sp (s : ℕ) : Config (machine c r0 blank fin).toNTM → Prop :=
  fun conf => ConfigUsesSpace (machine c r0 blank fin).toNTM conf s

theorem exec_sim (w : Word α) (s : ℕ) {sub : Cmd α R Γ} {x y : Cfg R Γ}
    (hx : Exec w s sub x y) :
    ∀ n, Placed c sub n → n + sub.size ≤ c.size → Good blank s x →
      Run ((machine c r0 blank fin).stepFn w) (Sp c r0 blank fin s)
        (cfgOf c r0 blank fin n x) (cfgOf c r0 blank fin (n + sub.size) y) := by
  induction hx with
  | skip x =>
    intro n hP hL hg
    simp only [Cmd.size, add_zero]
    exact Run.refl hg
  | act f x h =>
    intro n hP hL hg
    simp only [Cmd.size] at hL ⊢
    have hi : instrAt c 0 n = some (Instr.act f) := by
      rw [hP n le_rfl (by simp only [Cmd.size]; omega)]
      simp [instrAt]
    have e := stepFn_act c r0 blank fin w hi (by omega) (by omega) x
    exact Run.one e hg (good_act blank w f hg h)
  | @seq a b x y z hx1 hx2 ih1 ih2 =>
    intro n hP hL hg
    simp only [Cmd.size] at hL ⊢
    have r1 := ih1 n (placed_seq_left c hP) (by omega) hg
    have r2 := ih2 (n + a.size) (placed_seq_right c hP) (by omega) (hx1.good blank hg)
    rw [show n + (a.size + b.size) = n + a.size + b.size by omega]
    exact r1.trans r2
  | @branch_t t a b x y ht hx1 ih =>
    intro n hP hL hg
    simp only [Cmd.size] at hL ⊢
    have e1 := stepFn_br c r0 blank fin w (instr_branch_start c hP) (by omega) x
    rw [ht, if_pos rfl] at e1
    have r1 := ih (n + 1) (placed_branch_a c hP) (by omega) hg
    have hgy := hx1.good blank hg
    have e2 := stepFn_br c r0 blank fin w (instr_branch_jmp c hP) (by omega) y
    simp only [Instr.jmp, if_pos rfl] at e2
    rw [show n + (a.size + b.size + 2) = n + a.size + b.size + 2 by omega]
    exact ((Run.one e1 hg hg).trans (r1.trans (Run.one e2 hgy hgy)))
  | @branch_f t a b x y ht hx1 ih =>
    intro n hP hL hg
    simp only [Cmd.size] at hL ⊢
    have e1 := stepFn_br c r0 blank fin w (instr_branch_start c hP) (by omega) x
    rw [ht] at e1
    simp only [Bool.false_eq_true, if_false] at e1
    have r1 := ih (n + a.size + 2) (placed_branch_b c hP) (by omega) hg
    rw [show n + (a.size + b.size + 2) = n + a.size + 2 + b.size by omega]
    exact (Run.one e1 hg hg).trans r1
  | @loop_f t a x ht =>
    intro n hP hL hg
    simp only [Cmd.size] at hL ⊢
    have e1 := stepFn_br c r0 blank fin w (instr_loop_start c hP) (by omega) x
    rw [ht] at e1
    simp only [Bool.false_eq_true, if_false] at e1
    exact Run.one e1 hg hg
  | @loop_t t a x y z ht hx1 hx2 ih1 ih2 =>
    intro n hP hL hg
    have hL' := hL
    simp only [Cmd.size] at hL ⊢
    have e1 := stepFn_br c r0 blank fin w (instr_loop_start c hP) (by omega) x
    rw [ht, if_pos rfl] at e1
    have r1 := ih1 (n + 1) (placed_loop_a c hP) (by omega) hg
    have hgy := hx1.good blank hg
    have e2 := stepFn_br c r0 blank fin w (instr_loop_jmp c hP) (by omega) y
    simp only [Instr.jmp, if_pos rfl] at e2
    have r2 := ih2 n hP hL' hgy
    simp only [Cmd.size] at r2
    exact (Run.one e1 hg hg).trans (r1.trans ((Run.one e2 hgy hgy).trans r2))

/-! ### Deciding a language -/

theorem instrAt_ge (sub : Cmd α R Γ) : ∀ (n pc : ℕ), n + sub.size ≤ pc → instrAt sub n pc = none := by
  induction sub with
  | skip => intro n pc h; rfl
  | act f =>
    intro n pc h
    simp only [Cmd.size] at h
    simp [instrAt, show pc ≠ n by omega]
  | seq a b iha ihb =>
    intro n pc h
    simp only [Cmd.size] at h
    simp only [instrAt, if_neg (show ¬ pc < n + a.size by omega)]
    exact ihb _ _ (by omega)
  | branch t a b iha ihb =>
    intro n pc h
    simp only [Cmd.size] at h
    simp only [instrAt, if_neg (show pc ≠ n by omega),
      if_neg (show ¬ pc < n + 1 + a.size by omega), if_neg (show pc ≠ n + 1 + a.size by omega)]
    exact ihb _ _ (by omega)
  | loop t a iha =>
    intro n pc h
    simp only [Cmd.size] at h
    simp [instrAt, show pc ≠ n by omega, show ¬ pc < n + 1 + a.size by omega,
      show pc ≠ n + 1 + a.size by omega]

theorem uses_mono {M : ReadOnlyInputNTM α} {conf : Config M} {s s' : ℕ}
    (h : ConfigUsesSpace M conf s) (hs : s ≤ s') : ConfigUsesSpace M conf s' :=
  ⟨lt_of_lt_of_le h.1 hs, fun i hi => h.2 i (le_trans hs hi)⟩

/-- A program that, on every input `w`, has a derivation within space `s ≤ S |w|` whose final
register decides membership in `A`, yields a deterministic machine deciding `A` in space `S`. -/
theorem decides_of_exec (A : Set (Word α)) (S : ℕ → ℕ)
    (h : ∀ w : Word α, ∃ s, 0 < s ∧ s ≤ S w.length ∧ ∃ y : Cfg R Γ,
      Exec w s c ⟨r0, 0, 0, fun _ => blank⟩ y ∧ (w ∈ A ↔ fin y.r = true)) :
    DecidesInSpace (machine c r0 blank fin).toNTM A S := by
  apply decidesInSpace_of_iter
  intro w
  obtain ⟨s, hs0, hsS, y, hx, hA⟩ := h w
  have hg0 : Good blank s ⟨r0, 0, 0, fun _ => blank⟩ := ⟨hs0, fun i _ => rfl⟩
  obtain ⟨t, hP, he⟩ := exec_sim c r0 blank fin w s hx 0 (fun _ _ _ => rfl) (by simp) hg0
  rw [zero_add] at he
  have hgy := hx.good blank hg0
  have hinit : initialConfig (machine c r0 blank fin).toNTM =
      cfgOf c r0 blank fin 0 ⟨r0, 0, 0, fun _ => blank⟩ := rfl
  have hend := stepFn_end c r0 blank fin w (instrAt_ge c 0 c.size (by simp)) le_rfl y
  have hlast : ((machine c r0 blank fin).stepFn w)^[t + 1] (initialConfig (machine c r0 blank fin).toNTM) =
      { state := Sum.inr (fin y.r), inputHead := y.p, workHead := y.h, workTape := y.tape } := by
    rw [Function.iterate_succ_apply', hinit, he, hend]
  refine ⟨t + 1, fun k hk => ?_, ?_, ?_⟩
  · by_cases hkt : k ≤ t
    · rw [hinit]
      exact uses_mono (hP k hkt) hsS
    · obtain rfl : k = t + 1 := by omega
      rw [hlast]
      exact uses_mono hgy hsS
  · rw [hlast]
    cases hb : fin y.r
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [hlast, hA]
    simp [machine, Det.toNTM]

end Submission.Dsl
