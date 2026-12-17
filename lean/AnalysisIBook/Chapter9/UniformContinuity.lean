import Mathlib

/-!
# Analysis I, Chapter 9 — Continuous Functions on R: Uniform Continuity

Uniform continuity on a set, its metric form, its link with compact
intervals, and its action on Cauchy sequences.
-/

open Set Filter
open scoped Topology

namespace AnalysisIBook.Chapter9

/-- Definition 9.9.2: a function is uniformly continuous on `X` when one
positive `δ` works for every pair of points of `X`. -/
def UniformContinuousOnSet (f : ℝ → ℝ) (X : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, ∀ y ∈ X, |x - y| < δ → |f x - f y| < ε

/-- The `ε`-`δ` definition of uniform continuity matches Mathlib's
predicate. -/
theorem uniformContinuousOnSet_iff {f : ℝ → ℝ} {X : Set ℝ} :
    UniformContinuousOnSet f X ↔ UniformContinuousOn f X := by
  rw [Metric.uniformContinuousOn_iff]
  constructor
  · -- Translate absolute values into the metric `dist`.
    intro h ε hε
    obtain ⟨δ, hδ, hf⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    have hxy' : |x - y| < δ := by simpa [Real.dist_eq] using hxy
    have := hf x hx y hy hxy'
    simpa [Real.dist_eq] using this
  · -- Translate the metric `dist` back into absolute values.
    intro h ε hε
    obtain ⟨δ, hδ, hf⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    have hxy' : dist x y < δ := by simpa [Real.dist_eq] using hxy
    have := hf x hx y hy hxy'
    simpa [Real.dist_eq] using this

/-- Theorem 9.9.16: a continuous function on a closed bounded interval is
uniformly continuous. -/
theorem uniformContinuousOn_of_continuousOn_Icc {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    UniformContinuousOn f (Set.Icc a b) := by
  haveI : Fact (a ≤ b) := ⟨hab⟩
  exact isCompact_Icc.uniformContinuousOn_of_continuous hf

/-- Proposition 9.9.12: a uniformly continuous function maps Cauchy
sequences to Cauchy sequences. -/
theorem cauchySeq_of_uniformContinuousOn {f : ℝ → ℝ} {X : Set ℝ}
    (hf : UniformContinuousOn f X) {a : ℕ → ℝ} (ha : ∀ n, a n ∈ X)
    (hcauchy : CauchySeq a) : CauchySeq (fun n => f (a n)) := by
  rw [Metric.cauchySeq_iff] at hcauchy ⊢
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at hf
  -- The uniform `δ` works for every pair of terms in the sequence.
  obtain ⟨δ, hδ, hfδ⟩ := hf ε hε
  obtain ⟨N, hN⟩ := hcauchy δ hδ
  refine ⟨N, fun m hm n hn => ?_⟩
  have hmn : dist (a m) (a n) < δ := hN m hm n hn
  exact hfδ (a m) (ha m) (a n) (ha n) hmn

end AnalysisIBook.Chapter9
