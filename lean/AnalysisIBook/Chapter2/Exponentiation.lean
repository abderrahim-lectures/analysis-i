import Mathlib

/-!
# Analysis I, Chapter 2 — The Natural Numbers: Exponentiation

Exponentiation of natural numbers by recursion, the first powers, and the
square of a sum.
-/

namespace AnalysisIBook.Chapter2

/-- Definition: exponentiation of a natural number by recursion. -/
def natPow (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => natPow m n * m

/-- Example 2.3.12: the first three powers of `x`. -/
theorem pow_examples (x : ℕ) :
    natPow x 1 = x ∧ natPow x 2 = x * x ∧
    natPow x 3 = x * x * x := by
  have h1 : natPow x 1 = x := by
    show 1 * x = x
    exact Nat.one_mul x
  have h2 : natPow x 2 = x * x := by
    show natPow x 1 * x = x * x
    rw [h1]
  refine ⟨h1, h2, ?_⟩
  -- Unfold the definition and use the previous power.
  show natPow x 2 * x = x * x * x
  rw [h2]

/-- Exercise 2.3.4: the square of a sum expands as
`(a + b)^2 = a^2 + 2 * a * b + b^2`. -/
theorem sq_expansion (a b : ℕ) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

end AnalysisIBook.Chapter2
