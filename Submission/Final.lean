import Mathlib
import ChallengeDeps
import Submission.Main

/-!
# `NL ⊆ SPACE(log²)`

Given `M` deciding `A` in space `S ∈ O(log)`, the machine `mainCmd` compiled by `machine` decides
`A` deterministically in space `spaceB M S n = ((μ+1) kS + 3) μ + 1` with
`μ = max (max 2 (S n)) (log₂ n + 1) ∈ O(log)`, which is `O(log²)`.
-/

open Filter
open scoped Asymptotics

namespace Submission.Tape

open Autoform_Introduction_to_the_Theory_of_Computation_computation_NL_subset_SPACE_logSquared
open Submission.Codes Submission.Dsl Submission.Prog Submission.Abs Submission.Bridge

universe u
variable {α : Type u} [Fintype α]

noncomputable section

def mu (S : ℕ → ℕ) (n : ℕ) : ℕ := max (max 2 (S n)) (Nat.log 2 n + 1)

def spaceB (M : ReadOnlyInputNTM α) (S : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((mu S n + 1) * kS M + 3) * mu S n + 1

theorem spaceB_bigO (M : ReadOnlyInputNTM α) (S : ℕ → ℕ) (hS : IsBigONat S logBound) :
    IsBigONat (spaceB M S) logSquaredBound := by
  obtain ⟨C, hC⟩ := Asymptotics.IsBigO.bound hS
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, C ≤ (c₀ : ℝ) := ⟨⌈C⌉₊, Nat.le_ceil C⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = kS M := ⟨_, rfl⟩
  refine Asymptotics.IsBigO.of_bound ((((c₀ + 2 + 1) * K + 3) * (c₀ + 2) + 1 : ℕ) : ℝ) ?_
  filter_upwards [hC] with n hn
  simp only [Real.norm_natCast] at hn ⊢
  have h1 : S n ≤ c₀ * logBound n := by
    have h2 : (S n : ℝ) ≤ (c₀ : ℝ) * (logBound n : ℝ) :=
      hn.trans (mul_le_mul_of_nonneg_right hc₀ (Nat.cast_nonneg _))
    exact_mod_cast h2
  have hL : 1 ≤ logBound n := Nat.log_pos (by norm_num) (by omega)
  have hlog : Nat.log 2 n ≤ logBound n := Nat.log_mono_right (by omega)
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = logBound n := ⟨_, rfl⟩
  rw [← hLdef] at h1 hL hlog
  have hμ : mu S n ≤ (c₀ + 2) * L := by
    unfold mu
    simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℕ, μ = mu S n := ⟨_, rfl⟩
  rw [← hμdef] at hμ
  have hsp : spaceB M S n = ((μ + 1) * K + 3) * μ + 1 := by
    rw [hK, hμdef]; rfl
  have hA : (μ + 1) * K + 3 ≤ ((c₀ + 2 + 1) * K + 3) * L := by
    calc (μ + 1) * K + 3 ≤ ((c₀ + 2) * L + 1) * K + 3 := by gcongr
      _ ≤ ((c₀ + 2 + 1) * K + 3) * L := by nlinarith [Nat.mul_le_mul_left (K + 3) hL]
  have hB : spaceB M S n ≤ ((c₀ + 2 + 1) * K + 3) * (c₀ + 2) * L ^ 2 + L ^ 2 := by
    rw [hsp]
    calc ((μ + 1) * K + 3) * μ + 1 ≤ (((c₀ + 2 + 1) * K + 3) * L) * ((c₀ + 2) * L) + L ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul hA hμ) (by nlinarith)
      _ = ((c₀ + 2 + 1) * K + 3) * (c₀ + 2) * L ^ 2 + L ^ 2 := by ring
  have hsq : logSquaredBound n = L ^ 2 := by rw [hLdef]; rfl
  have : spaceB M S n ≤ (((c₀ + 2 + 1) * K + 3) * (c₀ + 2) + 1) * logSquaredBound n := by
    rw [hsq]; nlinarith [hB]
  exact_mod_cast this

/-- The derived equality tests of `Cell` and `Reg` are not found by instance search here; the
machine only needs some decidable equality. -/
instance instDecEqCellC (M : ReadOnlyInputNTM α) : DecidableEq (Cell M) := Classical.decEq _

instance instDecEqRegC (M : ReadOnlyInputNTM α) : DecidableEq (Reg M) := Classical.decEq _

theorem nl_subset_space : NL (α := α) ⊆ SPACE (α := α) logSquaredBound := by
  rintro A ⟨M, S, hS, hdec⟩
  refine ⟨(machine (mainCmd (α := α) (M := M)) r0 ({} : Cell M) (fun r => r.fa)).toNTM,
    spaceB M S, Det.isDeterministic _, spaceB_bigO M S hS, ?_⟩
  apply decides_of_exec
  intro w
  have hμ2 : 2 ≤ mu S w.length := le_trans (le_max_left _ _) (le_max_left _ _)
  have hμ1 : S w.length ≤ mu S w.length := le_trans (le_max_right _ _) (le_max_left _ _)
  have hμ3 : Nat.log 2 w.length + 1 ≤ mu S w.length := le_max_right _ _
  obtain ⟨y, ey, hy⟩ := exec_all hdec w (mu S w.length) (spaceB M S w.length) hμ1 hμ3 hμ2
    (by unfold spaceB; omega)
  exact ⟨spaceB M S w.length, by unfold spaceB; omega, le_rfl, y, ey, hy⟩

end

end Submission.Tape
