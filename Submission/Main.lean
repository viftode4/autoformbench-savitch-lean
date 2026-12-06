import Mathlib
import ChallengeDeps
import Submission.Red
import Submission.Tmpl

/-!
# The outer loop over window widths

For `m = 2, 3, …` the machine builds the template of width `m`, pushes the root frame, runs the
simulation of Savitch's program on the code graph of width `m`, and reads off `fa` (an accepting
configuration is reachable inside the window) and `fe` (some reachable configuration leaves the
window).  It continues with the next width exactly when `fe ∧ ¬ fa`.
-/

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Codes Submission.Dsl Submission.Prog Submission.Abs

universe u
variable {α : Type u} [Fintype α] {M : ReadOnlyInputNTM α} {m : ℕ}

noncomputable section

/-! ### Creating the root frame -/

theorem exec_root (w : Word α) (s : ℕ) (hm : 0 < m) (r : Reg M) (hs : 2 * m < s) :
    ∃ r' : Reg M, r'.pc = r.pc ∧ r'.fa = r.fa ∧ r'.fe = r.fe ∧
      Exec w s (pushCmd (α := α) false) ⟨r, 0, 0, tapeOf {} (tmplOf M m)⟩
        (cfgOf (tmplOf M m)
          [⟨enc M m (initialConfig M), enc M m (initialConfig M), fun _ => sig0 M, false⟩] r') := by
  have hl : ((m + 1) * kS M - 1) + 1 = (m + 1) * kS M := by
    have := two_le_prod (M := M) m
    omega
  obtain ⟨r', h1, h2, h3, e⟩ := exec_push_wrap w s hm (tmplFrame M m) false ((m + 1) * kS M - 1) hl
    (fun _ => sig0 M) rfl false [] r 0 (by simpa using hs)
  refine ⟨r', h1, h2, h3, ?_⟩
  simp only [List.nil_append, List.length_nil] at e
  rw [tmplOf_eq hm] at e
  rw [cfgOf_cons]
  simp only [stackCells, List.append_nil, List.length_nil]
  exact e

/-! ### One width -/

def resetR (r : Reg M) : Reg M := {r with pc := Submission.Prog.PC.call, fa := false, fe := false}

def widthPart : Cmd α (Reg M) (Cell M) :=
  .seq (regAct resetR) (.seq (pushCmd false)
    (.loop notDoneT (bodyCmd (α := α) (edgeOps (M := M)).edgeC (edgeOps (M := M)).escC)))

theorem exec_width (w : Word α) (s : ℕ) (hm : 2 ≤ m) (hs : ((m + 1) * kS M + 3) * m < s)
    (r : Reg M) :
    ∃ r' : Reg M, (r'.fa = true ↔ ∃ c, GReach M w m c ∧ c.state = M.accept) ∧
      (r'.fe = true ↔ Esc M w m) ∧
      Exec w s (widthPart (α := α) (M := M)) ⟨r, 0, 0, tapeOf {} (tmplOf M m)⟩
        ⟨r', 0, 0, tapeOf {} (tmplOf M m)⟩ := by
  have hm0 : 0 < m := by omega
  have h3m : 3 * m ≤ ((m + 1) * kS M + 3) * m := Nat.mul_le_mul_right m (by omega)
  have hi := inG_init M (m := m) (by omega)
  have hz : (specOf (edgeOps (M := M)) w m (enc M m (initialConfig M))).z0 = fun _ => sig0 M :=
    specOf_z0 _ _ _
  obtain ⟨fa, fe, ⟨n, hn⟩, hfa, hfe⟩ := (specOf (edgeOps (M := M)) w m (enc M m (initialConfig M))).run
  have hinv := (specOf (edgeOps (M := M)) w m (enc M m (initialConfig M))).init_inv
  rw [hz] at hn hinv
  have e1 := exec_regAct (α := α) w s resetR ⟨r, 0, 0, tapeOf {} (tmplOf M m)⟩
    (by show 0 < s; omega)
  obtain ⟨r2, h2pc, h2fa, h2fe, e2⟩ := exec_root w s hm0 (resetR r) (by omega)
  have hT : TmplOk (tmplOf M m) m := tmplOf_ok hm0
  obtain ⟨r', h1, h2, h3, e3⟩ := exec_loop (edgeOps (M := M)) w s hm0 hT
    (enc M m (initialConfig M)) hs n _ r2 fa fe
    ⟨by rw [h2pc]; rfl, by rw [h2fa]; rfl, by rw [h2fe]; rfl⟩ hinv hn
  rw [cfgOf_nil] at e3
  refine ⟨r', ?_, ?_, Exec.seq e1 (Exec.seq e2 e3)⟩
  · rw [h2, ← spec_acc w hm hi]; exact hfa
  · rw [h3, ← spec_esc w hm hi]; exact hfe

/-! ### Correctness of the stopping rule -/

theorem mem_of_greach_accept {A : Set (Word α)} {S : ℕ → ℕ} (hdec : DecidesInSpace M A S)
    (w : Word α) {m : ℕ} {c : Config M} (hc : GReach M w m c) (hca : c.state = M.accept) :
    w ∈ A := by
  obtain ⟨T, _, h2, h3⟩ := hdec w
  rw [h3]
  obtain ⟨k, hk⟩ := reachable_of_greach M w hc
  have hh : IsHalting M c.state := Or.inl hca
  by_cases hkT : k ≤ T
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkT
    exact ⟨c, reachesIn_append M w hk (halting_self M w hh j), hca⟩
  · exact ⟨c, reach_eq_of_ge M w h2 (by omega) hk, hca⟩

theorem stop_ok {A : Set (Word α)} {S : ℕ → ℕ} (hdec : DecidesInSpace M A S) (w : Word α)
    (hm : 2 ≤ m) (r' : Reg M)
    (hfa : r'.fa = true ↔ ∃ c, GReach M w m c ∧ c.state = M.accept)
    (hfe : r'.fe = true ↔ Esc M w m) (hstop : (r'.fe && !r'.fa) = false) :
    w ∈ A ↔ r'.fa = true := by
  by_cases ha : r'.fa = true
  · obtain ⟨c, hc, hca⟩ := hfa.1 ha
    exact ⟨fun _ => ha, fun _ => mem_of_greach_accept hdec w hc hca⟩
  · have ha' : r'.fa = false := by simpa using ha
    have he : r'.fe = false := by simpa [ha'] using hstop
    have hne : ¬ Esc M w m := fun h => by have := hfe.2 h; simp [he] at this
    rw [accept_iff_greach M hdec w (inG_init M (m := m) (by omega)) hne]
    constructor
    · rintro hx; exact absurd (hfa.2 hx) ha
    · intro h; exact absurd h ha

/-! ### The width loop -/

def contT (r : Reg M) (_ : Option α) (_ : Cell M) : Bool := r.fe && !r.fa

def growIf : Cmd α (Reg M) (Cell M) := .branch contT growCmd .skip

def widthBody : Cmd α (Reg M) (Cell M) := .seq widthPart growIf

def mainLoop : Cmd α (Reg M) (Cell M) := .loop contT widthBody

theorem width_step {A : Set (Word α)} {S : ℕ → ℕ} (hdec : DecidesInSpace M A S) (w : Word α)
    (μ s : ℕ) (hμ1 : S w.length ≤ μ) (hμ2 : Nat.log 2 w.length + 1 ≤ μ)
    (hs : ((μ + 1) * kS M + 3) * μ < s) (hm : 2 ≤ m) (hmμ : m ≤ μ) (r : Reg M) :
    ∃ r' : Reg M,
      Exec w s (widthPart (α := α) (M := M)) ⟨r, 0, 0, tapeOf {} (tmplOf M m)⟩
        ⟨r', 0, 0, tapeOf {} (tmplOf M m)⟩ ∧
      (((r'.fe && !r'.fa) = false ∧ (w ∈ A ↔ r'.fa = true)) ∨ ((r'.fe && !r'.fa) = true ∧ m < μ)) := by
  have hs' : ((m + 1) * kS M + 3) * m < s :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (by omega)) 3) hmμ) hs
  obtain ⟨r', hfa, hfe, e⟩ := exec_width w s hm hs' r
  refine ⟨r', e, ?_⟩
  by_cases hc : (r'.fe && !r'.fa) = true
  · right
    refine ⟨hc, ?_⟩
    by_contra hlt
    have hμm : μ ≤ m := by omega
    have hne : ¬ Esc M w m := not_esc_of_inG M w (fun c hc' =>
      inG_of_wide M hdec w (hμ1.trans hμm) (hμ2.trans hμm) c hc')
    have hfe' : r'.fe = true := by simpa using (Bool.and_eq_true_iff.1 hc).1
    exact hne (hfe.1 hfe')
  · left
    have hc' : (r'.fe && !r'.fa) = false := by simpa using hc
    exact ⟨hc', stop_ok hdec w hm r' hfa hfe hc'⟩

theorem exec_main {A : Set (Word α)} {S : ℕ → ℕ} (hdec : DecidesInSpace M A S) (w : Word α)
    (μ s : ℕ) (hμ1 : S w.length ≤ μ) (hμ2 : Nat.log 2 w.length + 1 ≤ μ) (hμ3 : 2 ≤ μ)
    (hs : ((μ + 1) * kS M + 3) * μ < s) :
    ∀ (k m : ℕ), m + k = μ → 2 ≤ m → ∀ r : Reg M, (r.fe && !r.fa) = true →
      ∃ y : Cfg (Reg M) (Cell M),
        Exec w s (mainLoop (α := α) (M := M)) ⟨r, 0, 0, tapeOf {} (tmplOf M m)⟩ y ∧
          (w ∈ A ↔ y.r.fa = true) := by
  intro k
  induction k with
  | zero =>
    intro m hmk hm r hr
    obtain ⟨r', e, h | h⟩ := width_step hdec w μ s hμ1 hμ2 hs hm (by omega) r
    · exact ⟨⟨r', 0, 0, tapeOf {} (tmplOf M m)⟩,
        Exec.loop_t (t := contT) hr
          (Exec.seq e (Exec.branch_f (t := contT) h.1 (Exec.skip _)))
          (Exec.loop_f h.1), h.2⟩
    · omega
  | succ k ih =>
    intro m hmk hm r hr
    obtain ⟨r', e, h | h⟩ := width_step hdec w μ s hμ1 hμ2 hs hm (by omega) r
    · exact ⟨⟨r', 0, 0, tapeOf {} (tmplOf M m)⟩,
        Exec.loop_t (t := contT) hr
          (Exec.seq e (Exec.branch_f (t := contT) h.1 (Exec.skip _)))
          (Exec.loop_f h.1), h.2⟩
    · have h3μ : 3 * μ ≤ ((μ + 1) * kS M + 3) * μ := Nat.mul_le_mul_right μ (by omega)
      have eg := exec_grow (α := α) (M := M) w s (by omega : 0 < m) r' 0 (by omega)
      obtain ⟨y, ey, hy⟩ := ih (m + 1) (by omega) (by omega) {r' with cc := tcellK M} h.1
      exact ⟨y, Exec.loop_t (t := contT) hr
        (Exec.seq e (Exec.branch_t (t := contT) h.1 eg)) ey, hy⟩

/-! ### The whole program -/

def initCmd : Cmd α (Reg M) (Cell M) :=
  .seq (.act fun r _ _ => (r, tcell0 M, Move.stay, Move.stay)) growCmd

theorem exec_init (w : Word α) (s : ℕ) (hs : 2 < s) (r : Reg M) :
    Exec w s (initCmd (α := α) (M := M)) ⟨r, 0, 0, fun _ => {}⟩
      ⟨{r with cc := tcellK M}, 0, 0, tapeOf {} (tmplOf M 2)⟩ := by
  have hx := Exec.act (w := w) (s := s) (fun r _ _ => (r, tcell0 M, Move.stay, Move.stay))
    (⟨r, 0, 0, fun _ => ({} : Cell M)⟩ : Cfg (Reg M) (Cell M))
    (by simpa [actStep, moveWorkHead] using (by omega : 0 < s))
  have e : actStep w (fun r _ _ => (r, tcell0 M, Move.stay, Move.stay))
      (⟨r, 0, 0, fun _ => ({} : Cell M)⟩ : Cfg (Reg M) (Cell M)) =
      ⟨r, 0, 0, tapeOf {} (tmplOf M 1)⟩ := by
    simp only [actStep, moveInputHead, moveWorkHead]
    congr 1
    funext i
    rcases i with _ | i <;> simp [tapeOf, tmplOf, tg]
  rw [e] at hx
  exact Exec.seq hx (exec_grow w s (by omega) r 0 (by omega))

def r0 : Reg M := {fe := true}

def mainCmd : Cmd α (Reg M) (Cell M) := .seq initCmd mainLoop

theorem exec_all {A : Set (Word α)} {S : ℕ → ℕ} (hdec : DecidesInSpace M A S) (w : Word α)
    (μ s : ℕ) (hμ1 : S w.length ≤ μ) (hμ2 : Nat.log 2 w.length + 1 ≤ μ) (hμ3 : 2 ≤ μ)
    (hs : ((μ + 1) * kS M + 3) * μ < s) :
    ∃ y : Cfg (Reg M) (Cell M),
      Exec w s (mainCmd (α := α) (M := M)) ⟨r0, 0, 0, fun _ => {}⟩ y ∧ (w ∈ A ↔ y.r.fa = true) := by
  have h3μ : 3 * μ ≤ ((μ + 1) * kS M + 3) * μ := Nat.mul_le_mul_right μ (by omega)
  obtain ⟨y, ey, hy⟩ := exec_main hdec w μ s hμ1 hμ2 hμ3 hs (μ - 2) 2 (by omega) le_rfl
    {(r0 (M := M)) with cc := tcellK M} (by simp [r0])
  exact ⟨y, Exec.seq (exec_init w s (by omega) r0) ey, hy⟩

end

end Submission.Tape
