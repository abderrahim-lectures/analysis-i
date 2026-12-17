import Mathlib

/-!
# Analysis I, Chapter 11 — The Riemann Integral: Majorization

Pointwise comparison of functions (majorants and minorants) and its laws.
-/

open Set
open scoped Classical

namespace AnalysisIBook.Chapter11

noncomputable section

/-- Definition 11.3.1: `g` majorizes `f` on `I` when `g ≥ f` on `I`. -/
def Majorizes (g f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, f x ≤ g x

/-- Definition 11.3.1: `g` minorizes `f` on `I` when `g ≤ f` on `I`. -/
def Minorizes (g f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, g x ≤ f x

/-- Exercise 11.3.1: majorization is transitive. -/
theorem majorizes_trans {f g h : ℝ → ℝ} {I : Set ℝ}
    (hfg : Majorizes g f I) (hgh : Majorizes h g I) : Majorizes h f I :=
  -- Apply the two pointwise bounds in order.
  fun x hx => le_trans (hfg x hx) (hgh x hx)

/-- Exercise 11.3.1: two functions that majorize each other agree. -/
theorem majorizes_antisymm {f g : ℝ → ℝ} {I : Set ℝ}
    (hfg : Majorizes g f I) (hgf : Majorizes f g I) :
    ∀ x ∈ I, f x = g x :=
  fun x hx => le_antisymm (hfg x hx) (hgf x hx)

/-- Exercise 11.3.2: adding the same function preserves majorization. -/
theorem majorizes_add {f g h : ℝ → ℝ} {I : Set ℝ}
    (hfg : Majorizes g f I) :
    Majorizes (fun x => g x + h x) (fun x => f x + h x) I :=
  -- Add h x to both sides at every point.
  fun x hx => by linarith [hfg x hx]

/-- Exercise 11.3.2: a nonnegative scalar multiple preserves majorization. -/
theorem majorizes_const_mul {f g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hfg : Majorizes g f I) :
    Majorizes (fun x => c * g x) (fun x => c * f x) I :=
  -- Multiply the inequality by the nonnegative scalar c.
  fun x hx => mul_le_mul_of_nonneg_left (hfg x hx) hc

end

end AnalysisIBook.Chapter11
