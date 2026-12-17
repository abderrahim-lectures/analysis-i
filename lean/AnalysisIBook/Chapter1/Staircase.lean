import Mathlib

/-!
# Analysis I, Chapter 1 — Introduction: Staircase Length

The staircase example. Every step has length `1 / N`, and the total
length of the staircase is `2`.
-/

namespace AnalysisIBook.Chapter1

/-- Example 1.2.13: the staircase of `N` steps has total length 2. -/
theorem staircase_length (N : ℕ) (hN : 0 < N) : (2 * (N : ℝ)) / N = 2 := by
  have hN0 : (N : ℝ) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp hN
  rw [mul_div_cancel_right₀ 2 hN0]

end AnalysisIBook.Chapter1
