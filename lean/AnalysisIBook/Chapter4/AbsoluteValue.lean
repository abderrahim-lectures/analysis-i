import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Analysis I — Chapter 4, Lean companion: AbsoluteValue

Lean 4 declarations for Chapter 4, Integers and Rationals, of the
undergraduate rewrite of Terence Tao's *Analysis I* (4th ed., Springer,
2023). Mathlib builds the integers and rationals as quotient types; the
statements below match Tao's results for these number systems.
-/

namespace AnalysisIBook.Chapter4

-- Proposition 4.3.3(a),(b),(d): basic properties of absolute value.
/-- The absolute value on `ℚ` is nonnegative, vanishes only at zero,
satisfies the triangle inequality and is multiplicative. -/
theorem abs_basic_properties (x y : ℚ) :
    0 ≤ |x| ∧ (|x| = 0 ↔ x = 0) ∧ |x + y| ≤ |x| + |y| ∧
      |x * y| = |x| * |y| :=
  ⟨abs_nonneg x, abs_eq_zero, abs_add_le x y, abs_mul x y⟩

-- Definition 4.3.2: the distance between two rationals.
/-- The distance between rationals `x` and `y` is `|x - y|`. -/
def distance (x y : ℚ) : ℚ := |x - y|

-- Proposition 4.3.3(e),(f),(g): distance properties.
/-- Distance on `ℚ` is nonnegative, vanishes only on equal points, is
symmetric and obeys the triangle inequality. -/
theorem distance_properties (x y z : ℚ) :
    0 ≤ distance x y ∧ (distance x y = 0 ↔ x = y) ∧
      distance x y = distance y x ∧
      distance x z ≤ distance x y + distance y z := by
  refine ⟨abs_nonneg (x - y), ?_, ?_, ?_⟩
  · rw [distance, abs_eq_zero, sub_eq_zero]
  · exact abs_sub_comm x y
  · exact abs_sub_le x y z

end AnalysisIBook.Chapter4
