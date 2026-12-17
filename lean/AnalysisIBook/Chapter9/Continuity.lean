import Mathlib
import AnalysisIBook.Chapter9.FunctionLimits
import AnalysisIBook.Chapter9.TopologyOfR

/-!
# Analysis I, Chapter 9 — Continuous Functions on R: Continuity

Continuity at a point in a set, the sequential criterion, algebraic rules,
and one-sided limits.
-/

open Set Filter
open scoped Topology

namespace AnalysisIBook.Chapter9

/-- Definition 9.4.1: a function is continuous at `x0` in `X` when it
converges to `f x0` at `x0` in `X`. -/
def ContinuousAtOn (f : ℝ → ℝ) (X : Set ℝ) (x0 : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, |x - x0| < δ → |f x - f x0| ≤ ε

/-- Definition 9.4.1: continuity at `x0` in `X` is convergence to `f x0` at
`x0` in `X`. -/
theorem continuousAtOn_iff_limitAt {f : ℝ → ℝ} {X : Set ℝ} {x0 : ℝ} :
    ContinuousAtOn f X x0 ↔ LimitAt f X x0 (f x0) :=
  Iff.rfl

/-- Proposition 9.4.7: continuity at a point is equivalent to sequential
continuity there. -/
theorem continuousAtOn_iff_seq {f : ℝ → ℝ} {X : Set ℝ} {x0 : ℝ}
    (_hx : x0 ∈ X) :
    ContinuousAtOn f X x0 ↔
      ∀ a : ℕ → ℝ, (∀ n, a n ∈ X) → Tendsto a atTop (𝓝 x0) →
        Tendsto (fun n => f (a n)) atTop (𝓝 (f x0)) := by
  rw [continuousAtOn_iff_limitAt]
  exact limitAt_iff_seq

/-- Proposition 9.4.9: sums and products of functions continuous at a point
are continuous there. -/
theorem continuousWithinAt_add_mul {f g : ℝ → ℝ} {X : Set ℝ} {x0 : ℝ}
    (hf : ContinuousWithinAt f X x0) (hg : ContinuousWithinAt g X x0) :
    ContinuousWithinAt (fun x => f x + g x) X x0 ∧
      ContinuousWithinAt (fun x => f x * g x) X x0 :=
  ⟨hf.add hg, hf.mul hg⟩

/-- Proposition 9.4.12: the absolute value function is continuous. -/
theorem abs_continuous : Continuous (fun x : ℝ => |x|) :=
  continuous_abs

/-- Proposition 9.4.13: a composition of continuous functions at a point is
continuous there. -/
theorem continuousWithinAt_comp {f g : ℝ → ℝ} {X Y : Set ℝ} {x0 : ℝ}
    (hf : ContinuousWithinAt f X x0) (hmap : Set.MapsTo f X Y)
    (hg : ContinuousWithinAt g Y (f x0)) :
    ContinuousWithinAt (g ∘ f) X x0 :=
  hg.comp hf hmap

/-- Definition 9.5.1: the right limit of `f` at `x0` in `X` is the limit of
`f` over `X ∩ (x0, ∞)`. -/
def RightLimit (f : ℝ → ℝ) (X : Set ℝ) (x0 L : ℝ) : Prop :=
  LimitAt f (X ∩ Set.Ioi x0) x0 L

/-- Definition 9.5.1: the left limit of `f` at `x0` in `X` is the limit of
`f` over `X ∩ (-∞, x0)`. -/
def LeftLimit (f : ℝ → ℝ) (X : Set ℝ) (x0 L : ℝ) : Prop :=
  LimitAt f (X ∩ Set.Iio x0) x0 L

/-- Proposition 9.5.3: a function is continuous at `x0` when its left and
right limits both exist and equal its value at `x0`. -/
theorem continuousAtOn_of_left_right {X : Set ℝ} {x0 : ℝ} (_hx : x0 ∈ X)
    (_hright : AdherentPoint (X ∩ Set.Ioi x0) x0)
    (_hleft : AdherentPoint (X ∩ Set.Iio x0) x0) {f : ℝ → ℝ}
    (hr : RightLimit f X x0 (f x0)) (hl : LeftLimit f X x0 (f x0)) :
    ContinuousAtOn f X x0 := by
  intro ε hε
  obtain ⟨δr, hδr, hfr⟩ := hr ε hε
  obtain ⟨δl, hδl, hfl⟩ := hl ε hε
  refine ⟨min δr δl, lt_min hδr hδl, ?_⟩
  intro x hxX hxd
  have hxr : |x - x0| < δr := lt_of_lt_of_le hxd (min_le_left _ _)
  have hxl : |x - x0| < δl := lt_of_lt_of_le hxd (min_le_right _ _)
  rcases lt_trichotomy x x0 with hlt | heq | hgt
  · -- The point lies to the left of `x0`.
    exact hfl x ⟨hxX, hlt⟩ hxl
  · -- The point equals `x0`, where the bound is trivial.
    subst heq
    rw [sub_self, abs_zero]
    exact le_of_lt hε
  · -- The point lies to the right of `x0`.
    exact hfr x ⟨hxX, hgt⟩ hxr

end AnalysisIBook.Chapter9
