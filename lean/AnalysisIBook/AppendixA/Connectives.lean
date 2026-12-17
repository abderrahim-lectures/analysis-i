import Mathlib

/-!
# Analysis I, Appendix A — The Basics of Mathematical Logic: Connectives

Conjunction, disjunction, and their basic laws.
-/

namespace AnalysisIBook.AppendixA

/-- Example A.1.4: `2 + 2 = 4` is true and `2 + 2 = 5` is false. -/
theorem two_add_two : (2 : ℕ) + 2 = 4 ∧ ¬ ((2 : ℕ) + 2 = 5) := by
  constructor
  · -- The first statement holds by computation.
    rfl
  · -- The second statement has no proof.
    intro h
    cases h

/-- Example A.1.4: conjunction is symmetric. -/
theorem conjunction_comm (X Y : Prop) : X ∧ Y ↔ Y ∧ X := by
  constructor
  · intro h
    exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨h.2, h.1⟩

/-- Remark A.1.5: negation turns a disjunction into a conjunction. -/
theorem not_or (X Y : Prop) : ¬ (X ∨ Y) ↔ ¬ X ∧ ¬ Y := by
  constructor
  · -- Each component contradicts the disjunction.
    intro h
    exact ⟨fun hx => h (Or.inl hx), fun hy => h (Or.inr hy)⟩
  · intro h hxy
    cases hxy with
    | inl hx => exact h.1 hx
    | inr hy => exact h.2 hy


end AnalysisIBook.AppendixA
