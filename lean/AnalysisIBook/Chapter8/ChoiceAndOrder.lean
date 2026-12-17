/-
# Analysis I, Chapter 8: Infinite Sets

Lean 4 companion for Chapter 8 of the undergraduate rewrite of Terence Tao's
*Analysis I* (4th ed., Springer, 2023). All declarations use Mathlib v4.36.0.
-/

import Mathlib

open Filter Finset
open scoped Topology

namespace AnalysisIBook.Chapter8

/-- The axiom of choice as a choice function (Proposition 8.4.7). -/
theorem choice_function {X Y : Type*} {P : X → Y → Prop}
    (h : ∀ x, ∃ y, P x y) : ∃ f : X → Y, ∀ x, P x (f x) :=
  ⟨fun x => Classical.choose (h x), fun x => Classical.choose_spec (h x)⟩

/-- A bounded non-empty set of reals has a sequence in the set that tends to
its supremum (Lemma 8.4.5). -/
theorem seq_tendsto_sSup {E : Set ℝ} (hne : E.Nonempty) (hbdd : BddAbove E) :
    ∃ a : ℕ → ℝ, (∀ n, a n ∈ E) ∧ Tendsto a atTop (nhds (sSup E)) := by
  obtain ⟨a, _, hlim, hmem⟩ := exists_seq_tendsto_sSup hne hbdd
  exact ⟨a, hmem, hlim⟩

/-- Strong induction on a well-founded relation (Proposition 8.5.10). -/
theorem strong_induction {α : Type*} {r : α → α → Prop} (hwf : WellFounded r)
    {P : α → Prop} (h : ∀ n, (∀ m, r m n → P m) → P n) : ∀ n, P n := by
  intro n
  exact hwf.induction n h

/-- Zorn's lemma: a non-empty partially ordered set in which every chain has
an upper bound has a maximal element (Lemma 8.5.15). -/
theorem zorn_lemma {α : Type*} [PartialOrder α] [Nonempty α]
    (h : ∀ c : Set α, IsChain (· ≤ ·) c → c.Nonempty → ∃ ub, ∀ a ∈ c, a ≤ ub) :
    ∃ m : α, ∀ a : α, m ≤ a → a ≤ m := by
  apply exists_maximal_of_chains_bounded
  · intro c hc
    by_cases hne : c.Nonempty
    · exact h c hc hne
    · -- An empty chain is bounded by any element.
      refine ⟨Classical.arbitrary α, ?_⟩
      intro a ha
      exact (hne ⟨a, ha⟩).elim
  · intro a b c hab hbc
    exact le_trans hab hbc

end AnalysisIBook.Chapter8
