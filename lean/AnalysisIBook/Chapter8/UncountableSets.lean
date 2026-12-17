/-
# Analysis I, Chapter 8: Infinite Sets

Lean 4 companion for Chapter 8 of the undergraduate rewrite of Terence Tao's
*Analysis I* (4th ed., Springer, 2023). All declarations use Mathlib v4.36.0.
-/

import Mathlib
import AnalysisIBook.Chapter8.Countability

open Filter Finset
open scoped Topology

namespace AnalysisIBook.Chapter8

/-- Cantor's theorem: a set never has the same size as its power set
(Theorem 8.3.1). -/
theorem no_equiv_powerSet (X : Type*) : ¬ Nonempty (X ≃ Set X) := by
  intro h
  obtain ⟨e⟩ := h
  -- Diagonal set: the elements that are not in their own image.
  let A : Set X := {x | x ∉ e x}
  let x : X := e.symm A
  have hx : e x = A := e.apply_symm_apply A
  have hiff : x ∈ A ↔ x ∉ e x := Iff.rfl
  rw [hx] at hiff
  by_cases hmem : x ∈ A
  · exact (hiff.mp hmem) hmem
  · exact hmem (hiff.mpr hmem)

/-- The power set of `ℕ` is not countably infinite (Corollary 8.3.3). -/
theorem powerSet_nat_not_countablyInfinite : ¬ CountablyInfinite (Set ℕ) := by
  intro h
  exact no_equiv_powerSet ℕ h

/-- The reals are not countably infinite (Corollary 8.3.4). -/
theorem real_not_countablyInfinite : ¬ CountablyInfinite ℝ := by
  intro ⟨e⟩
  have : Countable ℝ := Countable.mk ⟨e.symm, e.symm.injective⟩
  exact Cardinal.not_countable_real Set.countable_univ

/-- The reals are uncountable (Corollary 8.3.4). -/
theorem real_uncountable : IsUncountable ℝ :=
  ⟨inferInstance, real_not_countablyInfinite⟩

end AnalysisIBook.Chapter8
