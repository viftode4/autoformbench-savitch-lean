import Mathlib
import ChallengeDeps

/-!
# `L ⊆ P` for the benchmark's read-only-input machines

A deterministic machine that halts on `w` cannot visit the same non-halting configuration twice.
All configurations it visits before halting fit in space `s`, and there are at most
`|State| * (n + 1) * s * |WorkSym| ^ s` of those, so it halts within that many steps.
With `s = O(log n)` this bound is polynomial in `n`.
-/

open Filter
open scoped Asymptotics

namespace Submission.LP

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared

universe u
variable {α : Type u} [Fintype α]

/-! ### Runs of a machine -/

theorem next_det {M : ReadOnlyInputNTM α} (hdet : IsDeterministic M) {w : Word α}
    {c c₁ c₂ : Config M} (h₁ : Next M w c c₁) (h₂ : Next M w c c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨hh, rfl⟩ | ⟨hn, ch₁, hm₁, rfl⟩
  · rcases h₂ with ⟨_, rfl⟩ | ⟨hn, _⟩
    · rfl
    · exact absurd hh hn
  · rcases h₂ with ⟨hh, _⟩ | ⟨_, ch₂, hm₂, rfl⟩
    · exact absurd hh hn
    · rw [Finset.card_le_one.mp (hdet _ _ _) ch₁ hm₁ ch₂ hm₂]

theorem next_total (M : ReadOnlyInputNTM α) (w : Word α) (c : Config M) :
    ∃ c', Next M w c c' := by
  by_cases hh : IsHalting M c.state
  · exact ⟨c, Or.inl ⟨hh, rfl⟩⟩
  · have hq : c.state ≠ M.accept := fun h => hh (Or.inl h)
    have hr : c.state ≠ M.reject := fun h => hh (Or.inr h)
    obtain ⟨ch, hch⟩ :=
      M.step_total c.state (inputSymbol w c.inputHead) (c.workTape c.workHead) hq hr
    exact ⟨_, Or.inr ⟨hh, ch, hch, rfl⟩⟩

theorem reach_det {M : ReadOnlyInputNTM α} (hdet : IsDeterministic M) {w : Word α} :
    ∀ {k : ℕ} {c c₁ c₂ : Config M},
      ReachesIn M w k c c₁ → ReachesIn M w k c c₂ → c₁ = c₂ := by
  intro k
  induction k with
  | zero =>
    intro c c₁ c₂ h₁ h₂
    cases h₁
    cases h₂
    rfl
  | succ k ih =>
    intro c c₁ c₂ h₁ h₂
    cases h₁ with
    | succ hn₁ hr₁ =>
      cases h₂ with
      | succ hn₂ hr₂ =>
        have := next_det hdet hn₁ hn₂
        subst this
        exact ih hr₁ hr₂

theorem reach_total (M : ReadOnlyInputNTM α) (w : Word α) :
    ∀ (k : ℕ) (c : Config M), ∃ c', ReachesIn M w k c c' := by
  intro k
  induction k with
  | zero => exact fun c => ⟨c, ReachesIn.zero c⟩
  | succ k ih =>
    intro c
    obtain ⟨c₁, h₁⟩ := next_total M w c
    obtain ⟨c₂, h₂⟩ := ih c₁
    exact ⟨c₂, ReachesIn.succ h₁ h₂⟩

theorem reach_trans {M : ReadOnlyInputNTM α} {w : Word α} :
    ∀ {k j : ℕ} {a b c : Config M},
      ReachesIn M w k a b → ReachesIn M w j b c → ReachesIn M w (k + j) a c := by
  intro k
  induction k with
  | zero =>
    intro j a b c h₁ h₂
    cases h₁
    simpa using h₂
  | succ k ih =>
    intro j a b c h₁ h₂
    cases h₁ with
    | succ hn hr =>
      have h := ReachesIn.succ hn (ih hr h₂)
      have e : k + 1 + j = k + j + 1 := by omega
      rw [e]
      exact h

theorem reach_split {M : ReadOnlyInputNTM α} {w : Word α} :
    ∀ {k j : ℕ} {a c : Config M},
      ReachesIn M w (k + j) a c → ∃ b, ReachesIn M w k a b ∧ ReachesIn M w j b c := by
  intro k
  induction k with
  | zero =>
    intro j a c h
    exact ⟨a, ReachesIn.zero a, by simpa using h⟩
  | succ k ih =>
    intro j a c h
    have e : k + 1 + j = k + j + 1 := by omega
    rw [e] at h
    cases h with
    | succ hn hr =>
      obtain ⟨b, hb₁, hb₂⟩ := ih hr
      exact ⟨b, ReachesIn.succ hn hb₁, hb₂⟩

theorem reach_halting {M : ReadOnlyInputNTM α} {w : Word α} :
    ∀ {k : ℕ} {a b : Config M}, IsHalting M a.state → ReachesIn M w k a b → b = a := by
  intro k
  induction k with
  | zero =>
    intro a b _ h
    cases h
    rfl
  | succ k ih =>
    intro a b hh h
    cases h with
    | succ hn hr =>
      rcases hn with ⟨_, rfl⟩ | ⟨hn, _⟩
      · exact ih hh hr
      · exact absurd hh hn

theorem next_inputHead {M : ReadOnlyInputNTM α} {w : Word α} {c c' : Config M}
    (h : Next M w c c') (hc : c.inputHead ≤ w.length) : c'.inputHead ≤ w.length := by
  rcases h with ⟨_, rfl⟩ | ⟨_, ch, _, rfl⟩
  · exact hc
  · show moveInputHead w.length c.inputHead ch.inputMove ≤ w.length
    cases ch.inputMove
    · exact le_trans (Nat.pred_le _) hc
    · exact hc
    · exact Nat.min_le_right _ _

theorem reach_inputHead {M : ReadOnlyInputNTM α} {w : Word α} :
    ∀ {k : ℕ} {a b : Config M},
      ReachesIn M w k a b → a.inputHead ≤ w.length → b.inputHead ≤ w.length := by
  intro k
  induction k with
  | zero =>
    intro a b h ha
    cases h
    exact ha
  | succ k ih =>
    intro a b h ha
    cases h with
    | succ hn hr => exact ih hr (next_inputHead hn ha)

/-! ### Counting configurations that fit in space `s` -/

/-- The finite part of a configuration that matters when it fits in space `s`. -/
def enc (M : ReadOnlyInputNTM α) (s : ℕ) (c : Config M) :
    M.State × ℕ × ℕ × (Fin s → M.WorkSym) :=
  (c.state, c.inputHead, c.workHead, fun i => c.workTape i)

theorem enc_inj {M : ReadOnlyInputNTM α} {s : ℕ} {c c' : Config M}
    (hc : ConfigUsesSpace M c s) (hc' : ConfigUsesSpace M c' s)
    (h : enc M s c = enc M s c') : c = c' := by
  obtain ⟨q, p, hd, t⟩ := c
  obtain ⟨q', p', hd', t'⟩ := c'
  simp only [enc, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, ht⟩ := h
  have htt : t = t' := by
    funext i
    by_cases hi : i < s
    · exact congrFun ht ⟨i, hi⟩
    · have h1 : t i = M.blank := hc.2 i (not_lt.mp hi)
      have h2 : t' i = M.blank := hc'.2 i (not_lt.mp hi)
      rw [h1, h2]
  rw [htt]

/-- Number of codes of configurations with input head `≤ n` that fit in space `s`. -/
noncomputable def codeBound (M : ReadOnlyInputNTM α) (n s : ℕ) : ℕ :=
  @Fintype.card M.State M.stateFintype *
    ((n + 1) * (s * (@Fintype.card M.WorkSym M.workFintype) ^ s))

/-- A deterministic machine that halts on `w` inside space `s` halts within `codeBound` steps,
and the configuration it has then is the one it has at any later halting time. -/
theorem halts_by_bound {M : ReadOnlyInputNTM α} (hdet : IsDeterministic M) (w : Word α)
    (s T : ℕ)
    (hspace : ∀ k, k ≤ T → ∀ c : Config M,
      ReachesIn M w k (initialConfig M) c → ConfigUsesSpace M c s)
    (hhalt : ∀ c : Config M, ReachesIn M w T (initialConfig M) c → IsHalting M c.state) :
    ∀ c : Config M, ReachesIn M w (codeBound M w.length s) (initialConfig M) c →
      IsHalting M c.state ∧ ReachesIn M w T (initialConfig M) c := by
  classical
  obtain ⟨cfg, hcfg⟩ : ∃ cfg : ℕ → Config M,
      ∀ k, ReachesIn M w k (initialConfig M) (cfg k) :=
    ⟨fun k => Classical.choose (reach_total M w k (initialConfig M)),
      fun k => Classical.choose_spec (reach_total M w k (initialConfig M))⟩
  have hadd : ∀ k j, ReachesIn M w j (cfg k) (cfg (k + j)) := by
    intro k j
    obtain ⟨b, hb₁, hb₂⟩ := reach_split (hcfg (k + j))
    obtain rfl : b = cfg k := reach_det hdet hb₁ (hcfg k)
    exact hb₂
  have hmono : ∀ a b, a ≤ b → IsHalting M (cfg a).state → cfg b = cfg a := by
    intro a b hab hh
    have h := hadd a (b - a)
    rw [Nat.add_sub_cancel' hab] at h
    exact reach_halting hh h
  have hT : IsHalting M (cfg T).state := hhalt _ (hcfg T)
  set N := codeBound M w.length s with hN
  have hmain : IsHalting M (cfg N).state := by
    by_contra hNh
    have hlt : N < T := by
      by_contra h
      push_neg at h
      rw [hmono T N h hT] at hNh
      exact hNh hT
    have hnh : ∀ k, k ≤ N → ¬ IsHalting M (cfg k).state := by
      intro k hk hh
      rw [hmono k N hk hh] at hNh
      exact hNh hh
    -- two equal configurations among the first `N + 1`
    have key : ∀ i j, i < j → j ≤ N → cfg i = cfg j → False := by
      intro i j hij hjN hEq
      have hper : ∀ m, cfg (i + m) = cfg (j + m) := by
        intro m
        have h1 := hadd i m
        have h2 := hadd j m
        rw [← hEq] at h2
        exact reach_det hdet h1 h2
      have hred : ∀ t, i ≤ t → ∃ t', t' < j ∧ cfg t = cfg t' := by
        intro t
        induction t using Nat.strong_induction_on with
        | _ t ih =>
          intro hit
          by_cases htj : t < j
          · exact ⟨t, htj, rfl⟩
          · push_neg at htj
            obtain ⟨t', ht', he⟩ := ih (i + (t - j)) (by omega) (by omega)
            have hp := hper (t - j)
            have e : j + (t - j) = t := by omega
            rw [e] at hp
            exact ⟨t', ht', hp.symm.trans he⟩
      obtain ⟨t', ht', he⟩ := hred T (by omega)
      rw [he] at hT
      exact hnh t' (by omega) hT
    letI := M.stateFintype
    letI := M.workFintype
    let tgt : Finset (M.State × ℕ × ℕ × (Fin s → M.WorkSym)) :=
      Finset.univ ×ˢ (Finset.range (w.length + 1) ×ˢ (Finset.range s ×ˢ Finset.univ))
    have hcard : tgt.card = N := by
      simp only [tgt, hN, codeBound, Finset.card_product, Finset.card_univ, Finset.card_range,
        Fintype.card_fun, Fintype.card_fin]
    have hmaps : ∀ k ∈ Finset.range (N + 1), enc M s (cfg k) ∈ tgt := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsp := hspace k (by omega) (cfg k) (hcfg k)
      have hin : (cfg k).inputHead ≤ w.length := reach_inputHead (hcfg k) (Nat.zero_le _)
      simp only [tgt, enc, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and,
        and_true]
      exact ⟨Nat.lt_succ_of_le hin, hsp.1⟩
    obtain ⟨i, hi, j, hj, hij, hEq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.range (N + 1)) (t := tgt) (f := fun k => enc M s (cfg k))
        (by rw [hcard, Finset.card_range]; omega) hmaps
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcc : cfg i = cfg j :=
      enc_inj (hspace i (by omega) _ (hcfg i)) (hspace j (by omega) _ (hcfg j)) hEq
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h hjN hcc
    · exact key j i h hiN hcc.symm
  intro c hc
  obtain rfl : c = cfg N := reach_det hdet hc (hcfg N)
  refine ⟨hmain, ?_⟩
  rcases le_total N T with h | h
  · have e := hmono N T h hmain
    rw [← e]
    exact hcfg T
  · have e := hmono T N h hT
    rw [e]
    exact hcfg T

/-! ### The step bound is polynomial -/

theorem poly_bound (M : ReadOnlyInputNTM α) (S : ℕ → ℕ) (hS : IsBigONat S logBound) :
    PolynomiallyBounded (fun n => codeBound M n (S n)) := by
  obtain ⟨C, hC⟩ := Asymptotics.IsBigO.bound hS
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, C ≤ (c₀ : ℝ) := ⟨⌈C⌉₊, Nat.le_ceil C⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = @Fintype.card M.State M.stateFintype := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = @Fintype.card M.WorkSym M.workFintype := ⟨_, rfl⟩
  have hGpos : 1 ≤ G := by
    rw [hG]
    exact @Fintype.card_pos _ M.workFintype ⟨M.blank⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = G ^ c₀ := ⟨_, rfl⟩
  refine ⟨g + 2, ?_⟩
  show (fun n : ℕ => ((codeBound M n (S n) : ℕ) : ℝ)) =O[atTop]
    (fun n : ℕ => ((n ^ (g + 2) : ℕ) : ℝ))
  refine Asymptotics.IsBigO.of_bound ((Q * c₀ * 2 ^ (g + 2) : ℕ) : ℝ) ?_
  filter_upwards [hC, eventually_ge_atTop 2] with n hn hn2
  simp only [Real.norm_natCast] at hn
  have h1 : S n ≤ c₀ * logBound n := by
    have h2 : (S n : ℝ) ≤ (c₀ : ℝ) * (logBound n : ℝ) :=
      hn.trans (mul_le_mul_of_nonneg_right hc₀ (Nat.cast_nonneg _))
    exact_mod_cast h2
  have h2l : 2 ^ logBound n ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hg2 : g ≤ 2 ^ g := (Nat.lt_two_pow_self (n := g)).le
  have h3 : G ^ S n ≤ (n + 2) ^ g := by
    calc G ^ S n ≤ G ^ (c₀ * logBound n) := Nat.pow_le_pow_right hGpos h1
      _ = g ^ logBound n := by rw [hg, pow_mul]
      _ ≤ (2 ^ g) ^ logBound n := Nat.pow_le_pow_left hg2 _
      _ = (2 ^ logBound n) ^ g := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (n + 2) ^ g := Nat.pow_le_pow_left h2l _
  have h4 : logBound n ≤ n + 2 := Nat.log_le_self 2 (n + 2)
  have a1 : n + 1 ≤ n + 2 := by omega
  have a2 : S n ≤ c₀ * (n + 2) := h1.trans (Nat.mul_le_mul_left _ h4)
  have hn2' : n + 2 ≤ 2 * n := by omega
  have h5 : codeBound M n (S n) ≤ Q * c₀ * 2 ^ (g + 2) * n ^ (g + 2) := by
    calc codeBound M n (S n) = Q * ((n + 1) * (S n * G ^ S n)) := by rw [hQ, hG]; rfl
      _ ≤ Q * ((n + 2) * (c₀ * (n + 2) * (n + 2) ^ g)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul a1 (Nat.mul_le_mul a2 h3))
      _ = Q * c₀ * (n + 2) ^ (g + 2) := by ring
      _ ≤ Q * c₀ * (2 * n) ^ (g + 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn2' _)
      _ = Q * c₀ * 2 ^ (g + 2) * n ^ (g + 2) := by rw [mul_pow]; ring
  simp only [Real.norm_natCast]
  exact_mod_cast h5

/-! ### `L ⊆ P` -/

theorem L_subset_P : L (α := α) ⊆ P (α := α) := by
  intro A hA
  obtain ⟨M, S, hdet, hS, hdec⟩ := hA
  refine ⟨M, fun n => codeBound M n (S n), hdet, poly_bound M S hS, ?_⟩
  intro w
  obtain ⟨T, hspace, hhalt, hacc⟩ := hdec w
  have key := halts_by_bound hdet w (S w.length) T hspace hhalt
  refine ⟨fun c hc => (key c hc).1, ?_⟩
  rw [hacc]
  constructor
  · rintro ⟨c, hc, hca⟩
    obtain ⟨c', hc'⟩ :=
      reach_total M w (codeBound M w.length (S w.length)) (initialConfig M)
    obtain rfl : c' = c := reach_det hdet (key c' hc').2 hc
    exact ⟨_, hc', hca⟩
  · rintro ⟨c, hc, hca⟩
    exact ⟨c, (key c hc).2, hca⟩

end Submission.LP
