import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Analysis I — Chapter 4, Lean companion: RationalGaps

Lean 4 declarations for Chapter 4, Integers and Rationals, of the
undergraduate rewrite of Terence Tao's *Analysis I* (4th ed., Springer,
2023). Mathlib builds the integers and rationals as quotient types; the
statements below match Tao's results for these number systems.
-/

namespace AnalysisIBook.Chapter4

-- Proposition 4.4.1: every rational lies between two consecutive integers.
/-- For every rational `x` there is a unique integer `n` with
`n ≤ x < n + 1`. -/
theorem floor_property (x : ℚ) :
    ∃ n : ℤ, n ≤ x ∧ x < n + 1 ∧
      ∀ m : ℤ, m ≤ x → x < m + 1 → m = n := by
  refine ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x, ?_⟩
  intro m hm hlt
  exact (Int.floor_eq_iff.mpr ⟨hm, hlt⟩).symm

-- Proposition 4.4.3: between two distinct rationals there is another one.
/-- If rationals `x` and `y` satisfy `x < y`, then some rational `z`
satisfies `x < z < y`. -/
theorem rat_between {x y : ℚ} (h : x < y) : ∃ z : ℚ, x < z ∧ z < y := by
  refine ⟨(x + y) / 2, ?_, ?_⟩ <;> linarith

-- Proposition 4.4.4: no rational number has square equal to 2.
/-- There is no rational `x` with `x ^ 2 = 2`. -/
theorem sqrt_two_not_rational : ¬ ∃ x : ℚ, x ^ 2 = 2 := by
  rintro ⟨x, hx⟩
  have hcast : (x : ℝ) ^ 2 = 2 := by
    rw [← Rat.cast_pow]
    exact_mod_cast hx
  have hsqrt : Real.sqrt 2 = |(x : ℝ)| := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (abs_nonneg _)]
    rw [← sq, sq_abs]
    exact hcast.symm
  rcases le_total 0 (x : ℝ) with hx0 | hx0
  · have hxeq : Real.sqrt 2 = (x : ℝ) := by
      rw [hsqrt, abs_of_nonneg hx0]
    exact irrational_sqrt_two ⟨x, hxeq.symm⟩
  · have hxeq : Real.sqrt 2 = ((-x : ℚ) : ℝ) := by
      rw [hsqrt, abs_of_nonpos hx0, Rat.cast_neg]
    exact irrational_sqrt_two ⟨-x, hxeq.symm⟩

-- Exercise 4.4.2(a): no strictly descending sequence of natural numbers.
/-- There is no function `a : ℕ → ℕ` with `a (n + 1) < a n` for every
natural number `n`. -/
theorem no_infinite_descent : ¬ ∃ a : ℕ → ℕ, ∀ n, a (n + 1) < a n := by
  rintro ⟨a, ha⟩
  have h : ∀ n, a n + n ≤ a 0 := by
    intro n
    induction n with
    | zero => exact le_refl (a 0)
    | succ n ih =>
      have hlt : a (n + 1) < a n := ha n
      have hstep : a (n + 1) + 1 ≤ a n := hlt
      have hsum : a (n + 1) + (n + 1) ≤ a n + n := by
        calc a (n + 1) + (n + 1) = a (n + 1) + 1 + n := by ring
          _ ≤ a n + n := Nat.add_le_add_right hstep n
      exact le_trans hsum ih
  have hcontra := h (a 0 + 1)
  have hle : a 0 + 1 ≤ a 0 := by
    calc a 0 + 1 ≤ (a 0 + 1) + a (a 0 + 1) := Nat.le_add_right _ _
      _ = a (a 0 + 1) + (a 0 + 1) := Nat.add_comm _ _
      _ ≤ a 0 := hcontra
  exact Nat.not_succ_le_self (a 0) hle

end AnalysisIBook.Chapter4
