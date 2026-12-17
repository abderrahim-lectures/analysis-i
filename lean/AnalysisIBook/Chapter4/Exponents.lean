import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Analysis I — Chapter 4, Lean companion: Exponents

Lean 4 declarations for Chapter 4, Integers and Rationals, of the
undergraduate rewrite of Terence Tao's *Analysis I* (4th ed., Springer,
2023). Mathlib builds the integers and rationals as quotient types; the
statements below match Tao's results for these number systems.
-/

namespace AnalysisIBook.Chapter4

-- Proposition 4.3.10(a): laws of exponents with natural exponents.
/-- For rationals `x` and `y` and natural numbers `n` and `m`,
`x^(n+m) = x^n x^m`, `(x^n)^m = x^(nm)` and `(xy)^n = x^n y^n`. -/
theorem nat_pow_laws (x y : ℚ) (n m : ℕ) :
    x ^ (n + m) = x ^ n * x ^ m ∧ (x ^ n) ^ m = x ^ (n * m) ∧
      (x * y) ^ n = x ^ n * y ^ n :=
  ⟨pow_add x n m, (pow_mul x n m).symm, mul_pow x y n⟩

-- Proposition 4.3.12(a): laws of exponents with integer exponents.
/-- For a nonzero rational `x`, `x^(n+m) = x^n x^m`,
`(x^n)^m = x^(nm)` and `(xy)^n = x^n y^n` for integers `n` and `m`. -/
theorem zpow_laws {x y : ℚ} (hx : x ≠ 0) (n m : ℤ) :
    x ^ (n + m) = x ^ n * x ^ m ∧ x ^ (n * m) = (x ^ n) ^ m ∧
      (x * y) ^ n = x ^ n * y ^ n :=
  ⟨zpow_add₀ hx n m, zpow_mul x n m, mul_zpow x y n⟩

end AnalysisIBook.Chapter4
