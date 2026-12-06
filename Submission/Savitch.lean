import Mathlib

/-!
# Savitch's relation on a finite graph

`RB E k u v`: `v` is reached from `u` by a walk of at most `2^k` edges, through the recursion
`RB (k+1) u v ↔ ∃ z, RB k u z ∧ RB k z v`.  On a finite vertex type of at most `2^k` elements it
equals reflexive-transitive closure.
-/

namespace Submission.Sav

variable {V : Type*} (E : V → V → Prop)

/-- Walks with exactly `n` edges. -/
def W : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ z, E u z ∧ W n z v

theorem W_add {a b : ℕ} {u v : V} : W E (a + b) u v ↔ ∃ z, W E a u z ∧ W E b z v := by
  induction a generalizing u with
  | zero => simp [W]
  | succ a ih =>
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e]
    simp only [W]
    constructor
    · rintro ⟨z, hz, h⟩
      obtain ⟨y, h1, h2⟩ := ih.1 h
      exact ⟨y, ⟨z, hz, h1⟩, h2⟩
    · rintro ⟨y, ⟨z, hz, h1⟩, h2⟩
      exact ⟨z, hz, ih.2 ⟨y, h1, h2⟩⟩

/-- The Savitch recursion: base case `k = 0` allows `u = v` or one edge. -/
def RB : ℕ → V → V → Prop
  | 0, u, v => u = v ∨ E u v
  | k + 1, u, v => ∃ z, RB k u z ∧ RB k z v

theorem RB_iff_W (k : ℕ) (u v : V) : RB E k u v ↔ ∃ n ≤ 2 ^ k, W E n u v := by
  induction k generalizing u v with
  | zero =>
    constructor
    · rintro (rfl | h)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, v, h, rfl⟩
    · rintro ⟨n, hn, h⟩
      have : n = 0 ∨ n = 1 := by simp at hn; omega
      rcases this with rfl | rfl
      · exact Or.inl h
      · obtain ⟨z, hz, rfl⟩ := h
        exact Or.inr hz
  | succ k ih =>
    constructor
    · rintro ⟨z, h1, h2⟩
      obtain ⟨a, ha, hwa⟩ := (ih u z).1 h1
      obtain ⟨b, hb, hwb⟩ := (ih z v).1 h2
      exact ⟨a + b, by rw [pow_succ]; omega, (W_add E).2 ⟨z, hwa, hwb⟩⟩
    · rintro ⟨n, hn, h⟩
      rw [pow_succ] at hn
      obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, n = a + b ∧ a ≤ 2 ^ k ∧ b ≤ 2 ^ k :=
        ⟨min n (2 ^ k), n - min n (2 ^ k), by omega, by omega, by omega⟩
      subst hab
      obtain ⟨z, h1, h2⟩ := (W_add E).1 h
      exact ⟨z, (ih u z).2 ⟨a, ha, h1⟩, (ih z v).2 ⟨b, hb, h2⟩⟩

theorem rtg_iff_W {u v : V} : Relation.ReflTransGen E u v ↔ ∃ n, W E n u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, (W_add E (a := n) (b := 1)).2 ⟨_, hn, _, hbc, rfl⟩⟩
  · rintro ⟨n, h⟩
    induction n generalizing u with
    | zero =>
      have h' : u = v := h
      subst h'
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      obtain ⟨z, hz, h'⟩ := h
      exact Relation.ReflTransGen.head hz (ih h')

theorem W_fun {n : ℕ} {u v : V} (h : W E n u v) :
    ∃ f : ℕ → V, f 0 = u ∧ f n = v ∧ ∀ i < n, E (f i) (f (i + 1)) := by
  induction n generalizing u with
  | zero =>
    have h' : u = v := h
    exact ⟨fun _ => u, rfl, h', fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    obtain ⟨z, hz, h'⟩ := h
    obtain ⟨f, hf0, hfn, hfi⟩ := ih h'
    refine ⟨fun i => if i = 0 then u else f (i - 1), by simp, by simpa using hfn, ?_⟩
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simpa [hf0] using hz
    · have h1 : i ≠ 0 := by omega
      have h2 : i + 1 ≠ 0 := by omega
      simp only [h1, h2, if_false]
      have : i + 1 - 1 = (i - 1) + 1 := by omega
      rw [this]
      exact hfi (i - 1) (by omega)

theorem W_of_fun {N : ℕ} (f : ℕ → V) (h : ∀ i < N, E (f i) (f (i + 1))) :
    W E N (f 0) (f N) := by
  induction N generalizing f with
  | zero => rfl
  | succ N ih =>
    exact ⟨f 1, h 0 (by omega), ih (fun t => f (t + 1)) (fun i hi => h (i + 1) (by omega))⟩

theorem W_shortcut {n : ℕ} (f : ℕ → V) (hf : ∀ i < n, E (f i) (f (i + 1)))
    {i j : ℕ} (hij : i < j) (hj : j ≤ n) (heq : f i = f j) :
    W E (n - (j - i)) (f 0) (f n) := by
  let g : ℕ → V := fun t => if t ≤ i then f t else f (t + (j - i))
  have hg0 : g 0 = f 0 := by simp [g]
  have hgn : g (n - (j - i)) = f n := by
    have : ¬ (n - (j - i) ≤ i) ∨ n = j := by omega
    rcases this with h | h
    · simp only [g, if_neg h]
      congr 1
      omega
    · subst h
      have : n - (n - i) = i := by omega
      simp only [g, this, le_refl, if_true]
      exact heq
  have := W_of_fun E g (N := n - (j - i)) (by
    intro t ht
    by_cases h1 : t + 1 ≤ i
    · have h2 : t ≤ i := by omega
      simp only [g, if_pos h1, if_pos h2]
      exact hf t (by omega)
    · by_cases h2 : t = i
      · subst h2
        have h3 : ¬ (t + 1 ≤ t) := by omega
        simp only [g, le_refl, if_true, if_neg h3]
        have : t + 1 + (j - t) = j + 1 := by omega
        rw [this, heq]
        exact hf j (by omega)
      · have h3 : ¬ t ≤ i := by omega
        simp only [g, if_neg h1, if_neg h3]
        have : t + 1 + (j - i) = (t + (j - i)) + 1 := by omega
        rw [this]
        exact hf _ (by omega))
  rw [hg0, hgn] at this
  exact this

theorem W_bounded [Fintype V] {n : ℕ} {u v : V} (h : W E n u v) :
    ∃ n' < Fintype.card V, W E n' u v := by
  induction n using Nat.strong_induction_on generalizing u v with
  | _ n ih =>
    by_cases hn : n < Fintype.card V
    · exact ⟨n, hn, h⟩
    · obtain ⟨f, hf0, hfn, hfi⟩ := W_fun E h
      obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (n + 1) => f i) (by simp; omega)
      have key : ∀ i j : Fin (n + 1), (i : ℕ) < j → f i = f j →
          ∃ n' < Fintype.card V, W E n' u v := by
        intro i j hij heq
        have hs := W_shortcut E f hfi hij (by omega) heq
        rw [hf0, hfn] at hs
        obtain ⟨n', hn', hw⟩ := ih (n - (j - i)) (by omega) hs
        exact ⟨n', hn', hw⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact key i j hlt heq
      · exact key j i hlt heq.symm

theorem RB_iff_rtg [Fintype V] {k : ℕ} (hk : Fintype.card V ≤ 2 ^ k) (u v : V) :
    RB E k u v ↔ Relation.ReflTransGen E u v := by
  rw [RB_iff_W, rtg_iff_W]
  constructor
  · rintro ⟨n, _, h⟩
    exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    obtain ⟨n', hn', h'⟩ := W_bounded E h
    exact ⟨n', by omega, h'⟩

end Submission.Sav
