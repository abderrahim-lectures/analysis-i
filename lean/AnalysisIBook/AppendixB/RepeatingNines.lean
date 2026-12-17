import Mathlib

/-!
# Analysis I, Appendix B: Repeating Nines

The decimal expansion `0.999...` is a geometric series with value `1`
(Proposition B.2.4).
-/

namespace AnalysisIBook.AppendixB

/-- Proposition B.2.4: the decimal `0.999...` equals the real number `1`. -/
theorem decimal_point_nines : (∑' n : ℕ, (9 : ℝ) / 10 ^ (n + 1)) = 1 := by
  -- Write the general term as `(9 / 10) * (1 / 10) ^ n`.
  have hterm : (fun n : ℕ => (9 : ℝ) / 10 ^ (n + 1)) =
      fun n : ℕ => (9 / 10 : ℝ) * ((1 : ℝ) / 10) ^ n := by
    funext n
    have h10 : (10 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    rw [pow_succ', one_div, inv_pow]
    ring
  -- Sum the geometric series, then simplify the resulting factor.
  rw [hterm, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have h9 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
  rw [h9]
  -- The factor `9 / 10` cancels its inverse.
  exact mul_inv_cancel₀ (by norm_num : (9 / 10 : ℝ) ≠ 0)

end AnalysisIBook.AppendixB
