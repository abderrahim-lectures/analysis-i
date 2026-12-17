import Mathlib

/-!
# Analysis I, Chapter 1 — Introduction: Cancellation

A counterexample that shows why cancelling a zero factor is invalid.
-/

namespace AnalysisIBook.Chapter1

/-- Example 1.2.1: cancelling a zero factor is invalid. -/
theorem division_by_zero_counterexample :
    (1 * 0 = 2 * 0) ∧ (1 : ℕ) ≠ 2 := by
  constructor
  · -- Both products equal zero.
    rfl
  · -- The hypothesis `1 = 2` has no case to build from.
    intro h
    cases h

end AnalysisIBook.Chapter1
