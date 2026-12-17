import Mathlib

/-!
# Analysis I, Chapter 10 — Differentiation of Functions: Mean Value Theorem

Stationary points, Rolle's theorem, the mean value theorem, and the
monotonicity and constancy tests.
-/

open Set Filter
open scoped Topology

namespace AnalysisIBook.Chapter10

/-- Proposition 10.2.6: a local maximum or minimum of a differentiable
function is a stationary point. -/
theorem localExtr_deriv_eq_zero {f : ℝ → ℝ} {x0 L : ℝ}
    (h : IsLocalExtr f x0) (hd : HasDerivAt f L x0) : L = 0 :=
  h.hasDerivAt_eq_zero hd

/-- Theorem 10.2.7 (Rolle's theorem). -/
theorem rolle_theorem {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (heq : f a = f b)
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.Ioo a b, f' c = 0 :=
  exists_hasDerivAt_eq_zero hab hcont heq hderiv

/-- Corollary 10.2.9 (mean value theorem). -/
theorem mean_value_theorem {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.Ioo a b, f' c = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f f' hab hcont hderiv

/-- Proposition 10.3.3 (first part): a positive derivative makes a function
strictly increasing. -/
theorem strictMonoOn_of_deriv_pos {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < f' x) :
    StrictMonoOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  -- Restrict the hypotheses to the smaller interval `[x, y]`.
  have hcontxy : ContinuousOn f (Set.Icc x y) :=
    hcont.mono (Set.Icc_subset_Icc hx.1 hy.2)
  have hderivxy : ∀ z ∈ Set.Ioo x y, HasDerivAt f (f' z) z := fun z hz =>
    hderiv z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
  -- The mean value theorem gives the positive slope.
  obtain ⟨c, hc, hcval⟩ := exists_hasDerivAt_eq_slope f f' hxy hcontxy hderivxy
  have hcpos : 0 < f' c := hpos c
    ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  have hden : 0 < y - x := sub_pos.mpr hxy
  have hquot : 0 < (f y - f x) / (y - x) := by
    rw [← hcval]
    exact hcpos
  have hmul := mul_pos hquot hden
  rw [div_mul_cancel₀ _ hden.ne'] at hmul
  linarith

/-- Proposition 10.3.3 (third part): a function with zero derivative on an
interval is constant. -/
theorem const_of_deriv_eq_zero {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hzero : ∀ x ∈ Set.Ioo a b, f' x = 0) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, f x = f y := by
  -- First prove the claim for any pair `x < y` in the interval.
  have key : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x < y → f x = f y := by
    intro x hx y hy hxy
    have hcontxy : ContinuousOn f (Set.Icc x y) :=
      hcont.mono (Set.Icc_subset_Icc hx.1 hy.2)
    have hderivxy : ∀ z ∈ Set.Ioo x y, HasDerivAt f (f' z) z := fun z hz =>
      hderiv z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
    obtain ⟨c, hc, hcval⟩ := exists_hasDerivAt_eq_slope f f' hxy hcontxy hderivxy
    have hc0 : f' c = 0 := hzero c
      ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
    -- The slope is zero, so the difference of values is zero.
    have hden : y - x ≠ 0 := (sub_pos.mpr hxy).ne'
    have hq : (f y - f x) / (y - x) = 0 := by rw [← hcval, hc0]
    have hdiff : f y - f x = 0 := (div_eq_zero_iff.mp hq).resolve_right hden
    linarith
  -- Compare any two points by the order on the real line.
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact key x hx y hy hxy
  · subst hxy
    rfl
  · exact (key y hy x hx hxy).symm

end AnalysisIBook.Chapter10
