import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Analysis I — Chapter 4, Lean companion: Rationals

Lean 4 declarations for Chapter 4, Integers and Rationals, of the
undergraduate rewrite of Terence Tao's *Analysis I* (4th ed., Springer,
2023). Mathlib builds the integers and rationals as quotient types; the
statements below match Tao's results for these number systems.
-/

namespace AnalysisIBook.Chapter4

-- Lemma 4.2.7: every rational is zero, positive or negative.
/-- For every rational `x`, exactly one of `x = 0`, `x > 0` and `x < 0`
holds. -/
theorem rat_trichotomy (x : ℚ) :
    (x = 0 ∧ ¬ 0 < x ∧ ¬ x < 0) ∨ (0 < x ∧ ¬ x = 0 ∧ ¬ x < 0) ∨
      (x < 0 ∧ ¬ x = 0 ∧ ¬ 0 < x) := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact Or.inr (Or.inr ⟨h, ne_of_lt h, lt_asymm h⟩)
  · exact Or.inl ⟨h, by rw [h]; exact lt_irrefl 0,
      by rw [h]; exact lt_irrefl 0⟩
  · exact Or.inr (Or.inl ⟨h, ne_of_gt h, lt_asymm h⟩)

-- Proposition 4.2.4: the ten laws of algebra for the rationals.
/-- The rationals satisfy the commutative ring laws and every nonzero
rational has a two-sided inverse. -/
theorem rat_field_laws (x y z : ℚ) :
    x + y = y + x ∧ (x + y) + z = x + (y + z) ∧ x + 0 = x ∧
      x + (-x) = 0 ∧ x * y = y * x ∧ (x * y) * z = x * (y * z) ∧
      x * 1 = x ∧ x * (y + z) = x * y + x * z ∧
      (y + z) * x = y * x + z * x ∧ (x ≠ 0 → x * x⁻¹ = 1 ∧ x⁻¹ * x = 1) := by
  refine ⟨add_comm x y, add_assoc x y z, add_zero x, add_neg_cancel x,
    mul_comm x y, mul_assoc x y z, mul_one x, mul_add x y z, add_mul y z x, ?_⟩
  intro hx
  exact ⟨Rat.mul_inv_cancel x hx, Rat.inv_mul_cancel x hx⟩

-- Proposition 4.2.9: order on the rationals is total and compatible
-- with addition and positive multiplication.
/-- The rationals are totally ordered, and addition and multiplication by
a positive rational preserve strict order. -/
theorem rat_order_properties (x y z : ℚ) :
    ((x = y ∧ ¬ x < y ∧ ¬ y < x) ∨
      (x < y ∧ ¬ x = y ∧ ¬ y < x) ∨
      (y < x ∧ ¬ x = y ∧ ¬ x < y)) ∧
      (x < y ↔ y > x) ∧ (x < y → y < z → x < z) ∧
      (x < y → x + z < y + z) ∧ (x < y → 0 < z → x * z < y * z) := by
  refine ⟨?_, Iff.rfl, fun h1 h2 => lt_trans h1 h2,
    fun h => add_lt_add_left h z, fun h hz => mul_lt_mul_of_pos_right h hz⟩
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inr (Or.inl ⟨h, ne_of_lt h, lt_asymm h⟩)
  · exact Or.inl ⟨h, by rw [h]; exact lt_irrefl y, by rw [h]; exact lt_irrefl y⟩
  · exact Or.inr (Or.inr ⟨h, ne_of_gt h, lt_asymm h⟩)

end AnalysisIBook.Chapter4
