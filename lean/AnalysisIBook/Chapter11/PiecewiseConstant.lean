import Mathlib
import AnalysisIBook.Chapter11.BoundedIntervals
import AnalysisIBook.Chapter11.Partitions

/-!
# Analysis I, Chapter 11 — The Riemann Integral: Piecewise Constant Functions

Piecewise constant functions and their piecewise constant integrals.
-/

open Set
open scoped Classical

namespace AnalysisIBook.Chapter11

noncomputable section

/-- Definition 11.2.1: a function is constant on a set when it takes a single
value on the whole set. -/
def IsConstantOn (f : ℝ → ℝ) (E : Set ℝ) : Prop :=
  ∃ c : ℝ, ∀ x ∈ E, f x = c

/-- Definition 11.2.3: a function is piecewise constant with respect to a
partition when it is constant on every piece. -/
def IsPiecewiseConstant (f : ℝ → ℝ) (I : Set ℝ) (P : Finset (Set ℝ)) : Prop :=
  IsPartition I P ∧ ∀ J ∈ P, IsConstantOn f J

/-- Definition 11.2.5: a function is piecewise constant on an interval when
some partition makes it constant on every piece. -/
def IsPiecewiseConstantOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ P : Finset (Set ℝ), IsPiecewiseConstant f I P

/-- Lemma 11.2.7: a function piecewise constant for `P` is also piecewise
constant for every partition finer than `P`. -/
theorem isPiecewiseConstant_of_finer {f : ℝ → ℝ} {I : Set ℝ}
    {P Q : Finset (Set ℝ)} (hP : IsPiecewiseConstant f I P)
    (hQ : IsPartition I Q) (hQP : IsFiner Q P) :
    IsPiecewiseConstant f I Q := by
  refine ⟨hQ, fun J hJ => ?_⟩
  -- A piece J of Q lies inside a piece K of P, where f is constant.
  obtain ⟨K, hKP, hJK⟩ := hQP J hJ
  obtain ⟨c, hc⟩ := hP.2 K hKP
  exact ⟨c, fun x hx => hc x (hJK hx)⟩

/-- Theorem 11.2.8 (part): the sum of two piecewise constant functions is
piecewise constant. -/
theorem isPiecewiseConstantOn_add {f g : ℝ → ℝ} {I : Set ℝ}
    (hf : IsPiecewiseConstantOn f I) (hg : IsPiecewiseConstantOn g I) :
    IsPiecewiseConstantOn (fun x => f x + g x) I := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  -- The common refinement works for both functions at once.
  have hPQ : IsPartition I (commonRefinement P Q) :=
    commonRefinement_isPartition hP.1 hQ.1
  refine ⟨commonRefinement P Q, hPQ, fun J hJ => ?_⟩
  -- On each refined piece, the values add to c + d.
  obtain ⟨c, hc⟩ :=
    (isPiecewiseConstant_of_finer hP hPQ commonRefinement_isFiner.1).2 J hJ
  obtain ⟨d, hd⟩ :=
    (isPiecewiseConstant_of_finer hQ hPQ commonRefinement_isFiner.2).2 J hJ
  exact ⟨c + d, fun x hx => by simp [hc x hx, hd x hx]⟩

/-- Definition 11.2.9: the piecewise constant integral of a function with
respect to a partition is the sum of value times length over the pieces. -/
def pcIntegral (f : ℝ → ℝ) (P : Finset (Set ℝ)) : ℝ :=
  ∑ J ∈ P,
    (if h : ∃ c : ℝ, ∀ x ∈ J, f x = c then Classical.choose h else 0) *
      intervalLength J

/-- Definition 11.2.14: the piecewise constant integral over an interval uses
any partition on which the function is piecewise constant. -/
def piecewiseConstantIntegral (f : ℝ → ℝ) (I : Set ℝ) : ℝ :=
  if h : ∃ P : Finset (Set ℝ), IsPiecewiseConstant f I P then
    pcIntegral f (Classical.choose h)
  else 0

end

end AnalysisIBook.Chapter11
