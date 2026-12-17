import Mathlib
import AnalysisIBook.Chapter2.Order

/-!
# Analysis I, Chapter 2 — The Natural Numbers: Induction

Three forms of induction beyond the basic principle: strong induction,
backwards induction, and induction from a base point.
-/

namespace AnalysisIBook.Chapter2

/-- Proposition 2.2.14: strong principle of induction from `m0`. -/
theorem strong_induction (m0 : ℕ) (P : ℕ → Prop)
    (h : ∀ m, le m0 m → (∀ m', le m0 m' → lt m' m → P m') → P m) :
    ∀ m, le m0 m → P m := by
  -- Prove the claim for all `m < n` by induction on `n`.
  have hQ : ∀ n, ∀ m, le m0 m → lt m n → P m := by
    intro n
    induction n with
    | zero =>
      intro m _ hlt
      obtain ⟨d, hd⟩ := hlt.1
      cases m with
      | zero => exact False.elim (hlt.2 rfl)
      | succ m =>
        rw [Nat.succ_add] at hd
        exact False.elim (Nat.succ_ne_zero (m + d) hd.symm)
    | succ n ih =>
      intro m hm hlt
      have hle : le (m + 1) (n + 1) := (lt_iff_succ_le m (n + 1)).1 hlt
      obtain ⟨d, hd⟩ := hle
      have hmn : le m n := by
        refine ⟨d, ?_⟩
        rw [Nat.succ_add] at hd
        exact Nat.succ.inj hd
      -- Split on whether `m` equals the bound `n`.
      by_cases heq : m = n
      · subst heq
        exact h m hm (fun m' hm' hlt' => ih m' hm' hlt')
      · exact ih m hm ⟨hmn, heq⟩
  intro m hm
  exact hQ (m + 1) m hm (lt_succ_self m)

/-- Exercise 2.2.6: backwards induction. -/
theorem backwards_induction (P : ℕ → Prop)
    (hstep : ∀ m, P (m + 1) → P m) :
    ∀ n, P n → ∀ m, le m n → P m := by
  intro n
  induction n with
  | zero =>
    intro hn m hmn
    obtain ⟨d, hd⟩ := hmn
    cases m with
    | zero => exact hn
    | succ m =>
      rw [Nat.succ_add] at hd
      -- A successor cannot be zero.
      exact False.elim (Nat.succ_ne_zero (m + d) hd.symm)
  | succ n ih =>
    intro hn m hmn
    obtain ⟨d, hd⟩ := hmn
    cases d with
    | zero =>
      rw [Nat.add_zero] at hd
      cases hd
      exact hn
    | succ d =>
      rw [Nat.add_succ] at hd
      have hle : le m n := ⟨d, Nat.succ.inj hd⟩
      -- Apply the induction hypothesis at the smaller bound `n`.
      exact ih (hstep n hn) m hle

/-- Exercise 2.2.7: induction starting from a base point `n`. -/
theorem induction_from_base (P : ℕ → Prop) (n : ℕ) (hn : P n)
    (hstep : ∀ m, P m → P (m + 1)) : ∀ m, le n m → P m := by
  -- Shift the index by `n` and use ordinary induction.
  have hk : ∀ k, P (n + k) := by
    intro k
    induction k with
    | zero => rw [Nat.add_zero]; exact hn
    | succ k ih => rw [Nat.add_succ]; exact hstep (n + k) ih
  intro m hm
  obtain ⟨d, hd⟩ := hm
  rw [hd]
  exact hk d

end AnalysisIBook.Chapter2
