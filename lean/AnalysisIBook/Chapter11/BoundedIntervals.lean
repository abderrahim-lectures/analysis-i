import Mathlib

/-!
# Analysis I, Chapter 11 — The Riemann Integral: Bounded Intervals

Connected subsets of the real line, bounded intervals, and their lengths.
-/

open Set
open scoped Classical

namespace AnalysisIBook.Chapter11

noncomputable section

/-- A subset of the real line is connected when it is nonempty and contains
every point between any two of its points (Definition 11.1.1). -/
def IsConnectedSet (X : Set ℝ) : Prop :=
  X.Nonempty ∧ X.OrdConnected

/-- A bounded interval is an order-connected bounded subset of the real line
(Lemma 11.1.4 and Definition 11.1.8). -/
def IsBoundedInterval (X : Set ℝ) : Prop :=
  X.OrdConnected ∧ Bornology.IsBounded X

/-- Lemma 11.1.4: a nonempty subset of the real line is a bounded interval
exactly when it is bounded and connected. -/
theorem isBoundedInterval_iff_connected_bounded {X : Set ℝ} (hne : X.Nonempty) :
    IsBoundedInterval X ↔ Bornology.IsBounded X ∧ IsConnectedSet X := by
  constructor
  · -- Unpack the definitions on the right and left.
    rintro ⟨hord, hbdd⟩
    exact ⟨hbdd, hne, hord⟩
  · rintro ⟨hbdd, _, hord⟩
    exact ⟨hord, hbdd⟩

/-- Lemma 11.1.4 in explicit form: a bounded interval is empty, a point, or
one of the four interval forms with finite endpoints. -/
theorem isBoundedInterval_iff_form (X : Set ℝ) :
    IsBoundedInterval X ↔
      X = ∅ ∨ ∃ a b : ℝ, a ≤ b ∧
        (X = Set.Icc a b ∨ X = Set.Ioo a b ∨ X = Set.Ioc a b ∨ X = Set.Ico a b) := by
  constructor
  · rintro ⟨hord, hbdd⟩
    by_cases hne : X.Nonempty
    · -- Let a be the infimum and b the supremum of X.
      have hbddA : BddAbove X := hbdd.bddAbove
      have hbddB : BddBelow X := hbdd.bddBelow
      set a := sInf X with ha_def
      set b := sSup X with hb_def
      obtain ⟨x₀, hx₀⟩ := hne
      have hne' : X.Nonempty := ⟨x₀, hx₀⟩
      have hab : a ≤ b := le_trans (csInf_le hbddB hx₀) (le_csSup hbddA hx₀)
      by_cases ha : a ∈ X
      · by_cases hb : b ∈ X
        · -- Both endpoints lie in X, so X is closed.
          refine Or.inr ⟨a, b, hab, Or.inl ?_⟩
          ext x
          constructor
          · intro hx
            exact ⟨csInf_le hbddB hx, le_csSup hbddA hx⟩
          · intro hx
            exact hord.out ha hb hx
        · -- b is missing from X, so X is open on the right.
          refine Or.inr ⟨a, b, hab, Or.inr (Or.inr (Or.inr ?_))⟩
          ext x
          constructor
          · intro hx
            refine ⟨csInf_le hbddB hx, lt_of_le_of_ne (le_csSup hbddA hx) ?_⟩
            intro hxb
            exact hb (hxb ▸ hx)
          · intro hx
            obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hne' hx.2
            exact hord.out ha hy ⟨hx.1, le_of_lt hxy⟩
      · by_cases hb : b ∈ X
        · -- a is missing from X, so X is open on the left.
          refine Or.inr ⟨a, b, hab, Or.inr (Or.inr (Or.inl ?_))⟩
          ext x
          constructor
          · intro hx
            refine ⟨lt_of_le_of_ne (csInf_le hbddB hx) ?_, le_csSup hbddA hx⟩
            intro hxa
            exact ha (hxa ▸ hx)
          · intro hx
            obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne' hx.1
            exact hord.out hy hb ⟨le_of_lt hyx, hx.2⟩
        · -- Both endpoints are missing, so X is open.
          refine Or.inr ⟨a, b, hab, Or.inr (Or.inl ?_)⟩
          ext x
          constructor
          · intro hx
            refine ⟨lt_of_le_of_ne (csInf_le hbddB hx) ?_,
              lt_of_le_of_ne (le_csSup hbddA hx) ?_⟩
            · intro hxa
              exact ha (hxa ▸ hx)
            · intro hxb
              exact hb (hxb ▸ hx)
          · intro hx
            obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne' hx.1
            obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup hne' hx.2
            exact hord.out hy hz ⟨le_of_lt hyx, le_of_lt hxz⟩
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hne
  · rintro (rfl | ⟨a, b, hab, rfl | rfl | rfl | rfl⟩)
    · exact ⟨ordConnected_empty, Bornology.isBounded_empty⟩
    · exact ⟨ordConnected_Icc, Metric.isBounded_Icc a b⟩
    · exact ⟨ordConnected_Ioo, Metric.isBounded_Ioo a b⟩
    · exact ⟨ordConnected_Ioc, Metric.isBounded_Ioc a b⟩
    · exact ⟨ordConnected_Ico, Metric.isBounded_Ico a b⟩

/-- Corollary 11.1.6: the intersection of two bounded intervals is a bounded
interval. -/
theorem isBoundedInterval_inter {X Y : Set ℝ} (hX : IsBoundedInterval X)
    (hY : IsBoundedInterval Y) : IsBoundedInterval (X ∩ Y) := by
  refine ⟨hX.1.inter hY.1, ?_⟩
  -- Boundedness passes to the intersection from each factor.
  have h1 : BddBelow X ∧ BddAbove X := isBounded_iff_bddBelow_bddAbove.mp hX.2
  have h2 : BddBelow Y ∧ BddAbove Y := isBounded_iff_bddBelow_bddAbove.mp hY.2
  exact isBounded_iff_bddBelow_bddAbove.mpr
    ⟨h1.1.mono inter_subset_left, h2.2.mono inter_subset_right⟩

/-- The length of a set is the difference between its supremum and its
infimum, with the empty set assigned length zero (Definition 11.1.8). -/
def intervalLength (X : Set ℝ) : ℝ :=
  if X.Nonempty then sSup X - sInf X else 0

/-- Example 11.1.9: the empty set has length zero. -/
theorem intervalLength_empty : intervalLength (∅ : Set ℝ) = 0 := by
  simp [intervalLength]

/-- Example 11.1.9: a point has length zero. -/
theorem intervalLength_singleton (a : ℝ) : intervalLength ({a} : Set ℝ) = 0 := by
  simp [intervalLength]

/-- Definition 11.1.8: the closed interval from `a` to `b` has length `b - a`. -/
theorem intervalLength_Icc {a b : ℝ} (h : a ≤ b) :
    intervalLength (Set.Icc a b) = b - a := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, h⟩
  -- The supremum and infimum of a closed interval are its endpoints.
  simp [intervalLength, hne, csSup_Icc h, csInf_Icc h]

/-- Definition 11.1.8: the open interval from `a` to `b` has length `b - a`. -/
theorem intervalLength_Ioo {a b : ℝ} (h : a < b) :
    intervalLength (Set.Ioo a b) = b - a := by
  have hne : (Set.Ioo a b).Nonempty := nonempty_Ioo.mpr h
  -- The open interval has the same supremum and infimum.
  simp [intervalLength, hne, csSup_Ioo h, csInf_Ioo h]

/-- Definition 11.1.8: the half-open interval `(a, b]` has length `b - a`. -/
theorem intervalLength_Ioc {a b : ℝ} (h : a < b) :
    intervalLength (Set.Ioc a b) = b - a := by
  have hne : (Set.Ioc a b).Nonempty := ⟨b, h, le_rfl⟩
  -- The half-open interval has the same endpoints.
  simp [intervalLength, hne, csSup_Ioc h, csInf_Ioc h]

/-- Definition 11.1.8: the half-open interval `[a, b)` has length `b - a`. -/
theorem intervalLength_Ico {a b : ℝ} (h : a < b) :
    intervalLength (Set.Ico a b) = b - a := by
  have hne : (Set.Ico a b).Nonempty := ⟨a, le_rfl, h⟩
  -- The half-open interval has the same endpoints.
  simp [intervalLength, hne, csSup_Ico h, csInf_Ico h]

/-- Definition 11.1.8: every bounded interval has nonnegative length. -/
theorem intervalLength_nonneg {X : Set ℝ} (hX : IsBoundedInterval X) :
    0 ≤ intervalLength X := by
  classical
  by_cases hne : X.Nonempty
  · simp only [intervalLength, hne, ↓reduceIte]
    obtain ⟨x, hx⟩ := hne
    -- The infimum is below x, and x is below the supremum.
    have h1 : sInf X ≤ x := csInf_le hX.2.bddBelow hx
    have h2 : x ≤ sSup X := le_csSup hX.2.bddAbove hx
    linarith
  · simp [intervalLength, hne]

end

end AnalysisIBook.Chapter11
