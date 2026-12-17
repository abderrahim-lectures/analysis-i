import Mathlib

/-!
# Analysis I, Chapter 10 — Differentiation of Functions: Inverse Function Theorem

The local inverse function theorem in its left-inverse form.
-/

open Set Filter
open scoped Topology

namespace AnalysisIBook.Chapter10

/-- Theorem 10.4.2 (inverse function theorem, local form): if a left inverse
of `f` is continuous and `f` has a nonzero derivative, then the inverse has
derivative `1 / f'`. -/
theorem inverse_function_theorem {f g : ℝ → ℝ} {x0 y0 f' : ℝ}
    (hfg : ∀ᶠ y in 𝓝 y0, f (g y) = y) (hg : ContinuousAt g y0)
    (hf : HasDerivAt f f' x0) (hy : g y0 = x0) (hf' : f' ≠ 0) :
    HasDerivAt g (1 / f') y0 := by
  -- Apply Mathlib's local left-inverse rule and rewrite the reciprocal.
  have h := HasDerivAt.of_local_left_inverse (f := f) (g := g) (a := y0)
    hg (by simpa [hy] using hf) hf' hfg
  simpa [one_div] using h

end AnalysisIBook.Chapter10
