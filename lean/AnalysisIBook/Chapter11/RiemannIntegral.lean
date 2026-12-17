import Mathlib
import AnalysisIBook.Chapter11.BoundedIntervals
import AnalysisIBook.Chapter11.Majorization
import AnalysisIBook.Chapter11.Partitions
import AnalysisIBook.Chapter11.PiecewiseConstant

/-!
# Analysis I, Chapter 11 — The Riemann Integral: Riemann Integrability

Upper and lower Riemann integrals, integrability, piecewise continuity, and
antiderivatives.
-/

open Set
open scoped Classical

namespace AnalysisIBook.Chapter11

noncomputable section

/-- Definition 11.3.2: the upper Riemann integral is the infimum of the
piecewise constant integrals of majorants. -/
def upperIntegral (f : ℝ → ℝ) (I : Set ℝ) : ℝ :=
  sInf {r : ℝ | ∃ g : ℝ → ℝ, IsPiecewiseConstantOn g I ∧ Majorizes g f I ∧
    r = piecewiseConstantIntegral g I}

/-- Definition 11.3.2: the lower Riemann integral is the supremum of the
piecewise constant integrals of minorants. -/
def lowerIntegral (f : ℝ → ℝ) (I : Set ℝ) : ℝ :=
  sSup {r : ℝ | ∃ g : ℝ → ℝ, IsPiecewiseConstantOn g I ∧ Minorizes g f I ∧
    r = piecewiseConstantIntegral g I}

/-- Definition 11.3.4: a bounded function is Riemann integrable when its upper
and lower Riemann integrals agree. -/
def RiemannIntegrable (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  IsBoundedInterval I ∧ Bornology.IsBounded (f '' I) ∧
    upperIntegral f I = lowerIntegral f I

/-- Definition 11.3.4: the Riemann integral is the common value of the upper
and lower Riemann integrals. -/
def riemannIntegral (f : ℝ → ℝ) (I : Set ℝ) : ℝ :=
  upperIntegral f I

/-- Definition 11.5.4: a function is piecewise continuous on an interval when
some partition makes its restriction continuous on every piece. -/
def IsPiecewiseContinuous (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ P : Finset (Set ℝ), IsPartition I P ∧ ∀ J ∈ P, ContinuousOn f J

/-- Definition 11.9.3: `F` is an antiderivative of `f` on `I` when its
derivative on `I` is `f`. -/
def IsAntiderivative (F f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, HasDerivWithinAt F (f x) I x

end

end AnalysisIBook.Chapter11
