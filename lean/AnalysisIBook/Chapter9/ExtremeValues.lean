import Mathlib

/-!
# Analysis I, Chapter 9 — Continuous Functions on R: Extreme Values

Boundedness on a closed interval, the maximum principle, the intermediate
value theorem, and monotone bijections.
-/

open Set Filter
open scoped Topology

namespace AnalysisIBook.Chapter9

/-- Definition 9.6.1: a function is bounded on `X` when its values there
have a common absolute bound. -/
def BoundedOn (f : ℝ → ℝ) (X : Set ℝ) : Prop :=
  ∃ M : ℝ, ∀ x ∈ X, |f x| ≤ M

/-- Lemma 9.6.3: a continuous function on a closed bounded interval is
bounded. -/
theorem boundedOn_of_continuousOn_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : BoundedOn f (Set.Icc a b) := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  -- The compact interval attains its largest and smallest values.
  obtain ⟨xmax, _hxmax, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf
  obtain ⟨xmin, _hxmin, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  refine ⟨max |f xmax| |f xmin|, ?_⟩
  intro x hx
  have hup : f x ≤ f xmax := hmax hx
  have hlow : f xmin ≤ f x := hmin hx
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : -|f xmin| ≤ f xmin := neg_abs_le (f xmin)
    have h2 : -max |f xmax| |f xmin| ≤ -|f xmin| := by
      have := le_max_right |f xmax| |f xmin|
      linarith
    linarith
  · have h1 : f xmax ≤ |f xmax| := le_abs_self (f xmax)
    have h2 : |f xmax| ≤ max |f xmax| |f xmin| := le_max_left _ _
    linarith

/-- Proposition 9.6.7 (maximum principle): a continuous function on a closed
bounded interval attains a maximum and a minimum. -/
theorem exists_attains_max_and_min {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∃ xmax ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f x ≤ f xmax) ∧
      (∃ xmin ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f xmin ≤ f x) := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  constructor
  · obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf
    exact ⟨x, hx, fun y hy => hmax hy⟩
  · obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
    exact ⟨x, hx, fun y hy => hmin hy⟩

/-- Theorem 9.7.1 (intermediate value theorem): a continuous function on
`[a, b]` attains every value between its endpoint values. -/
theorem intermediate_value {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {y : ℝ}
    (hy : (f a ≤ y ∧ y ≤ f b) ∨ (f b ≤ y ∧ y ≤ f a)) :
    ∃ c ∈ Set.Icc a b, f c = y := by
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- The value lies between the values at `a` and at `b`.
    have hmem : y ∈ f '' Set.Icc a b :=
      intermediate_value_Icc (le_of_lt hab) hf ⟨h1, h2⟩
    obtain ⟨c, hc, hfc⟩ := hmem
    exact ⟨c, hc, hfc⟩
  · -- The value lies between the values at `b` and at `a`.
    have hmem : y ∈ f '' Set.Icc a b :=
      intermediate_value_Icc' (le_of_lt hab) hf ⟨h1, h2⟩
    obtain ⟨c, hc, hfc⟩ := hmem
    exact ⟨c, hc, hfc⟩

/-- Proposition 9.8.3 (first part): a continuous strictly increasing function
on `[a, b]` is a bijection onto `[f a, f b]`. -/
theorem bijOn_of_strictMonoOn_continuous {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hmono : StrictMonoOn f (Set.Icc a b)) :
    Set.BijOn f (Set.Icc a b) (Set.Icc (f a) (f b)) := by
  -- A monotone continuous map sends the interval onto the endpoint interval.
  have himage : f '' Set.Icc a b = Set.Icc (f a) (f b) :=
    hf.image_Icc_of_monotoneOn hab hmono.monotoneOn
  refine ⟨?_, hmono.injOn, ?_⟩
  · intro x hx
    rw [← himage]
    exact mem_image_of_mem f hx
  · intro y hy
    rw [← himage] at hy
    exact hy

end AnalysisIBook.Chapter9
