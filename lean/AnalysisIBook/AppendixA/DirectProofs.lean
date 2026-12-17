import Mathlib

/-!
# Analysis I, Appendix A — The Basics of Mathematical Logic: Direct Proofs

Direct proofs of trigonometric and algebraic statements.
-/

namespace AnalysisIBook.AppendixA

/-- Proposition A.3.1: if `x = π`, then `sin (x / 2) + 1 = 2`. -/
theorem sin_pi_div_two_add_one : Real.sin (Real.pi / 2) + 1 = 2 := by
  -- Rewrite sin(pi / 2) to 1 and close by ring.
  rw [Real.sin_pi_div_two]
  ring

/-- Section A.4: the square formula holds for every real number. -/
theorem square_expansion (x : ℝ) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by
  ring

/-- Section A.4: the equation `x^2 + 2x - 8 = 0` has a real solution. -/
theorem exists_root : ∃ x : ℝ, x ^ 2 + 2 * x - 8 = 0 := by
  -- The witness x = 2 is a root.
  refine ⟨2, ?_⟩
  ring


end AnalysisIBook.AppendixA
