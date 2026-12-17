import Mathlib.Data.Rat.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic

/-!
# Analysis I — Chapter 5, Lean companion: least upper bounds

Uniqueness and existence of the least upper bound of a nonempty bounded set
of reals, and the existence of a positive square root of 2.
-/

namespace AnalysisIBook.Chapter5

/-- Proposition (uniqueness of least upper bound). -/
theorem lub_unique {E : Set ℝ} {M M' : ℝ} (hM : IsLUB E M)
    (hM' : IsLUB E M') : M = M' :=
  hM.unique hM'

/-- Theorem (existence and uniqueness of a least upper bound). -/
theorem least_upper_bound_exists (E : Set ℝ) (hne : E.Nonempty)
    (hb : BddAbove E) : ∃! M : ℝ, IsLUB E M := by
  -- sSup E is a least upper bound, and least upper bounds are unique.
  refine ⟨sSup E, isLUB_csSup hne hb, ?_⟩
  intro M hM
  exact hM.unique (isLUB_csSup hne hb)

/-- Proposition (there is a positive real square root of 2). -/
theorem exists_sqrt_two : ∃ x : ℝ, 0 < x ∧ x ^ 2 = 2 := by
  refine ⟨Real.sqrt 2, ?_, ?_⟩
  · rw [Real.sqrt_pos]
    exact two_pos
  · exact Real.sq_sqrt (by norm_num)

end AnalysisIBook.Chapter5
