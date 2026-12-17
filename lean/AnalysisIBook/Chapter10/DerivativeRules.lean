import Mathlib

/-!
# Analysis I, Chapter 10 — Differentiation of Functions: Derivative Rules

The constant, identity, sum, product, scalar, difference, quotient, and
chain rules for derivatives on a set.
-/

open Set Filter
open scoped Topology

namespace AnalysisIBook.Chapter10

/-- Theorem 10.1.13 (a) and (b): the constant and identity functions have
derivatives zero and one. -/
theorem derivWithin_const_id (X : Set ℝ) (x0 c : ℝ) :
    HasDerivWithinAt (fun _ : ℝ => c) 0 X x0 ∧
      HasDerivWithinAt (fun x : ℝ => x) 1 X x0 :=
  ⟨hasDerivWithinAt_const x0 X c, hasDerivWithinAt_id x0 X⟩

/-- Theorem 10.1.13 (c)-(f): sum, product, scalar multiple and difference
rules for derivatives on a set. -/
theorem derivWithin_calculus {f g : ℝ → ℝ} {X : Set ℝ} {x0 L M c : ℝ}
    (hf : HasDerivWithinAt f L X x0) (hg : HasDerivWithinAt g M X x0) :
    HasDerivWithinAt (fun x => f x + g x) (L + M) X x0 ∧
      HasDerivWithinAt (fun x => f x * g x) (L * g x0 + f x0 * M) X x0 ∧
      HasDerivWithinAt (fun x => c * f x) (c * L) X x0 ∧
      HasDerivWithinAt (fun x => f x - g x) (L - M) X x0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- Each component is a Mathlib rule for `HasDerivWithinAt`.
  · exact hf.add hg
  · exact hf.mul hg
  · exact hf.const_mul c
  · exact hf.sub hg

/-- Theorem 10.1.13 (h): the quotient rule for derivatives on a set. -/
theorem derivWithin_div {f g : ℝ → ℝ} {X : Set ℝ} {x0 L M : ℝ}
    (hf : HasDerivWithinAt f L X x0) (hg : HasDerivWithinAt g M X x0)
    (hx : g x0 ≠ 0) :
    HasDerivWithinAt (fun x => f x / g x)
      ((L * g x0 - f x0 * M) / (g x0) ^ 2) X x0 :=
  hf.div hg hx

/-- Theorem 10.1.15 (chain rule): the derivative of a composition is the
product of the derivatives. -/
theorem derivWithin_comp {f g : ℝ → ℝ} {X Y : Set ℝ} {x0 L M : ℝ}
    (hf : HasDerivWithinAt f L X x0) (hmap : Set.MapsTo f X Y)
    (hg : HasDerivWithinAt g M Y (f x0)) :
    HasDerivWithinAt (g ∘ f) (M * L) X x0 :=
  hg.comp x0 hf hmap

end AnalysisIBook.Chapter10
