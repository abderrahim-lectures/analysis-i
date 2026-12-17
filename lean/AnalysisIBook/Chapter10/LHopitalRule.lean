import Mathlib

/-!
# Analysis I, Chapter 10 — Differentiation of Functions: L'Hopital's Rule

L'Hopital's rule for the indeterminate form `0 / 0` from the right.
-/

open Set Filter
open scoped Topology

namespace AnalysisIBook.Chapter10

/-- Proposition 10.5.2 (L'Hopital's rule II, right-hand form): when `f` and
`g` vanish at `a`, `g'` is nonzero on `(a, b]`, and `f'/g'` tends to `L`,
then `g` is nonzero on `(a, b]` and `f/g` tends to `L`. -/
theorem lhopital_zero_right {a b L : ℝ} (hab : a < b) {f g f' g' : ℝ → ℝ}
    (hcontf : ContinuousOn f (Set.Icc a b))
    (hcontg : ContinuousOn g (Set.Icc a b))
    (hderf : ∀ x ∈ Set.Ioc a b, HasDerivAt f (f' x) x)
    (hderg : ∀ x ∈ Set.Ioc a b, HasDerivAt g (g' x) x)
    (hfa : f a = 0) (hga : g a = 0)
    (hne : ∀ x ∈ Set.Ioc a b, g' x ≠ 0)
    (hlim : Tendsto (fun x => f' x / g' x) (𝓝[>] a) (𝓝 L)) :
    (∀ x ∈ Set.Ioc a b, g x ≠ 0) ∧
      Tendsto (fun x => f x / g x) (𝓝[Set.Ioc a b] a) (𝓝 L) := by
  constructor
  · -- A zero of `g` in `(a, b]` would make Rolle's theorem give a zero of `g'`.
    intro x hx hgx
    have hcontg' : ContinuousOn g (Set.Icc a x) :=
      hcontg.mono (Set.Icc_subset_Icc le_rfl hx.2)
    have hderg' : ∀ y ∈ Set.Ioo a x, HasDerivAt g (g' y) y := fun y hy =>
      hderg y ⟨hy.1, le_trans (le_of_lt hy.2) hx.2⟩
    have heq : g a = g x := by rw [hga, hgx]
    obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_zero hx.1 hcontg' heq hderg'
    exact hne c ⟨hc.1, le_of_lt (lt_of_lt_of_le hc.2 hx.2)⟩ hgc
  · -- Restrict the hypotheses to `(a, b)` and use Mathlib's rule.
    have hff' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x := fun x hx =>
      hderf x ⟨hx.1, le_of_lt hx.2⟩
    have hgg' : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x := fun x hx =>
      hderg x ⟨hx.1, le_of_lt hx.2⟩
    have hcf : ContinuousOn f (Set.Ico a b) :=
      hcontf.mono (Set.Ico_subset_Icc_self)
    have hcg : ContinuousOn g (Set.Ico a b) :=
      hcontg.mono (Set.Ico_subset_Icc_self)
    have hg' : ∀ x ∈ Set.Ioo a b, g' x ≠ 0 := fun x hx =>
      hne x ⟨hx.1, le_of_lt hx.2⟩
    have hres :=
      HasDerivAt.lhopital_zero_right_on_Ico hab hff' hgg' hcf hcg hg' hfa hga hlim
    rwa [nhdsWithin_Ioc_eq_nhdsGT hab]

end AnalysisIBook.Chapter10
