import Mathlib

/-!
# Analysis I, Appendix A — The Basics of Mathematical Logic: Quantifiers

Universal and existential statements, nested quantifiers, and epsilon bounds.
-/

namespace AnalysisIBook.AppendixA

/-- Section A.4: not every positive real number exceeds its own square. -/
theorem not_forall_lt_square : ¬ ∀ x : ℝ, 0 < x → x < x ^ 2 := by
  intro h
  -- x = 1 / 2 is a counterexample.
  have hhalf := h (1 / 2) (by norm_num)
  norm_num at hhalf

/-- Statement (1) of Section A.5: every integer has a larger integer. -/
theorem forall_exists_greater : ∀ n : ℤ, ∃ m : ℤ, n < m := by
  -- Choose m = n + 1.
  intro n
  exact ⟨n + 1, Int.lt_succ_self n⟩

/-- Statement (2) of Section A.5: there is no largest integer. -/
theorem not_exists_forall_greater : ¬ ∃ m : ℤ, ∀ n : ℤ, n < m := by
  intro h
  obtain ⟨m, hm⟩ := h
  -- m + 1 is larger than any proposed bound m.
  exact (lt_asymm (hm (m + 1)) (Int.lt_succ_self m))

/-- Proposition A.6.1: for every `ε > 0` there is `δ > 0` with `2 * δ < ε`. -/
theorem exists_delta_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ < ε := by
  -- Take delta = epsilon / 3.
  refine ⟨ε / 3, ?_, ?_⟩
  · linarith
  · linarith

/-- Proposition A.6.2: for small positive `x`, we have `x / 2 < sin x`. -/
theorem exists_eps_sin_gt : ∃ ε : ℝ, 0 < ε ∧
    ∀ x : ℝ, 0 < x → x < ε → x / 2 < Real.sin x := by
  refine ⟨Real.pi / 2, by positivity, ?_⟩
  intro x hx hxε
  -- Bound sin x from below by 2 x / pi, then use pi < 4.
  have hsin := Real.mul_lt_sin hx hxε
  have hpi : (2 : ℝ) / Real.pi > 1 / 2 := by
    rw [gt_iff_lt, lt_div_iff₀ (by positivity)]
    have h4 := Real.pi_lt_four
    linarith
  nlinarith [hsin, hx, hpi]


end AnalysisIBook.AppendixA
