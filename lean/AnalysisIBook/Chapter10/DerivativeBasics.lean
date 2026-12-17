import Mathlib

/-!
# Analysis I, Chapter 10 — Differentiation of Functions: Derivative Basics

The derivative on a set, the `ε`-`δ` form of the difference quotient,
basic examples, Newton's approximation, and continuity at a point.
-/

open Set Filter
open scoped Topology

namespace AnalysisIBook.Chapter10

/-- Definition 10.1.1: the difference quotient of `f` at `x0` over `X` tends
to `L` at `x0`. -/
def HasDerivativeOn (f : ℝ → ℝ) (X : Set ℝ) (x0 L : ℝ) : Prop :=
  HasDerivWithinAt f L X x0

/-- Definition 10.1.1: `f` is differentiable at `x0` on `X` when it has a
derivative there. -/
def DifferentiableAtOn (f : ℝ → ℝ) (X : Set ℝ) (x0 : ℝ) : Prop :=
  ∃ L : ℝ, HasDerivativeOn f X x0 L

/-- Definition 10.1.1: the derivative is the limit of the difference
quotients over `X` without the point `x0`. -/
theorem hasDerivWithinAt_iff_eps {f : ℝ → ℝ} {X : Set ℝ} {x0 L : ℝ} :
    HasDerivWithinAt f L X x0 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, x ≠ x0 → |x - x0| < δ →
        |(f x - f x0) / (x - x0) - L| ≤ ε := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · -- Convert the slope inequality into the `ε`-`δ` bound on quotients.
    intro h ε hε
    obtain ⟨δ, hδ, hb⟩ := h (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun x hxX hxne hxδ => ?_⟩
    have hmem : x ∈ X \ {x0} := ⟨hxX, by simpa using hxne⟩
    have hd := hb hmem (by simpa [Real.dist_eq] using hxδ)
    rw [Real.dist_eq, slope_def_field] at hd
    linarith
  · -- Conversely, the bound on quotients gives the slope inequality.
    intro h ε hε
    obtain ⟨δ, hδ, hb⟩ := h (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
    have hxX : x ∈ X := hx.1
    have hxne : x ≠ x0 := by simpa using hx.2
    have hle := hb x hxX hxne (by simpa [Real.dist_eq] using hxδ)
    rw [Real.dist_eq, slope_def_field]
    linarith

/-- Example 10.1.3: the derivative of `x ^ 2` at `x0` is `2 * x0`. -/
theorem hasDerivAt_sq (x0 : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2) (2 * x0) x0 := by
  -- Apply the power rule for exponent `2` and simplify.
  have h := hasDerivAt_pow 2 x0
  simpa [pow_one] using h

/-- Example 10.1.6: the absolute value function is not differentiable at
zero. -/
theorem abs_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
  simpa using _root_.not_differentiableAt_abs_zero

/-- Proposition 10.1.7 (Newton's approximation): differentiability at `x0`
is equivalent to a linear approximation with a small error. -/
theorem hasDerivAt_iff_newton_approx {f : ℝ → ℝ} {x0 L : ℝ} :
    HasDerivAt f L x0 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x, |x - x0| < δ →
        |f x - (f x0 + L * (x - x0))| ≤ ε * |x - x0| := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  constructor
  · -- The little-`o` estimate gives the linear approximation bound.
    intro h ε hε
    have hev := h hε
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have hb := hball (by simpa [Real.dist_eq] using hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hb
    have heq : f x - f x0 - (x - x0) • L = f x - (f x0 + L * (x - x0)) := by
      rw [smul_eq_mul]
      ring
    rw [heq] at hb
    exact hb
  · -- Conversely, the linear bound gives the little-`o` estimate.
    intro h
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := h ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have hle := hb x (by simpa [Real.dist_eq] using hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have heq : f x - f x0 - (x - x0) • L = f x - (f x0 + L * (x - x0)) := by
      rw [smul_eq_mul]
      ring
    rw [heq]
    exact hle

/-- Proposition 10.1.10: differentiability at a point implies continuity
there. -/
theorem continuousWithinAt_of_hasDerivWithinAt {f : ℝ → ℝ} {X : Set ℝ}
    {x0 L : ℝ} (h : HasDerivWithinAt f L X x0) : ContinuousWithinAt f X x0 :=
  h.continuousWithinAt

end AnalysisIBook.Chapter10
