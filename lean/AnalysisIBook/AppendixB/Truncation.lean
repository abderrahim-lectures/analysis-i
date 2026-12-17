import Mathlib

/-!
# Analysis I, Appendix B: Decimal Truncation

Every non-negative real number has a decimal cutoff at any fixed number of
decimal places (Theorem B.2.3).
-/

namespace AnalysisIBook.AppendixB

/-- Theorem B.2.3: every non-negative real has a cutoff to any fixed
number of decimal places. -/
theorem exists_decimal_truncation {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∃ s : ℕ, (s : ℝ) / 10 ^ n ≤ x ∧ x < (s + 1 : ℝ) / 10 ^ n := by
  refine ⟨Nat.floor (x * 10 ^ n), ?_, ?_⟩
  · -- Clearing the positive denominator `10 ^ n` gives the floor bound.
    have h10 : (0 : ℝ) < 10 ^ n := by positivity
    rw [div_le_iff₀ h10]
    exact Nat.floor_le (mul_nonneg hx (le_of_lt h10))
  · -- The strict upper bound follows from `Nat.lt_floor_add_one`.
    have h10 : (0 : ℝ) < 10 ^ n := by positivity
    rw [lt_div_iff₀ h10]
    exact Nat.lt_floor_add_one _

end AnalysisIBook.AppendixB
