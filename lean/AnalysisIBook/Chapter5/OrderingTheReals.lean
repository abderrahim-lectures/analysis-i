import Mathlib.Data.Rat.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic

/-!
# Analysis I — Chapter 5, Lean companion: ordering the reals

Order properties of the real numbers: positive reciprocals reverse order,
the Archimedean property, and rationals between two distinct reals.
-/

namespace AnalysisIBook.Chapter5

/-- Proposition (the reciprocal is positive and reverses order). -/
theorem inv_positive_and_order {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < x⁻¹ ∧ (y < x → x⁻¹ < y⁻¹) := by
  constructor
  · exact inv_pos.mpr hx
  · intro hxy
    have hxinv : 0 < x⁻¹ := inv_pos.mpr hx
    -- Argue by contradiction: assume y⁻¹ ≤ x⁻¹.
    by_contra h
    push Not at h
    have h1 : y * x⁻¹ < 1 := by
      have h2 := mul_lt_mul_of_pos_right hxy hxinv
      rw [mul_inv_cancel₀ (ne_of_gt hx)] at h2
      exact h2
    have h2 : 1 ≤ y * x⁻¹ := by
      have h3 := mul_le_mul_of_nonneg_left h (le_of_lt hy)
      rwa [mul_inv_cancel₀ (ne_of_gt hy)] at h3
    linarith

/-- Corollary (Archimedean property). -/
theorem archimedean (x ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ x < (M : ℝ) * ε := by
  by_cases hx : x ≤ 0
  · -- For nonpositive x, the natural number 1 works.
    refine ⟨1, by norm_num, ?_⟩
    change x < (1 : ℝ) * ε
    rw [one_mul]
    linarith
  · push Not at hx
    -- Choose N > x / ε and take M = N + 1.
    obtain ⟨N, hN⟩ := exists_nat_gt (x / ε)
    refine ⟨N + 1, Nat.succ_pos N, ?_⟩
    have hNε : x < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have hle : (N : ℝ) * ε ≤ ((N + 1 : ℕ) : ℝ) * ε := by
      have hcast : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ N
      exact mul_le_mul_of_nonneg_right hcast (le_of_lt hε)
    exact lt_of_lt_of_le hNε hle

/-- Proposition (a rational lies between two reals). -/
theorem exists_rat_between {x y : ℝ} (h : x < y) :
    ∃ q : ℚ, x < (q : ℝ) ∧ (q : ℝ) < y :=
  exists_rat_btwn h

end AnalysisIBook.Chapter5
