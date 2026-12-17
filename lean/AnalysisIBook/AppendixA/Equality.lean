import Mathlib

/-!
# Analysis I, Appendix A — The Basics of Mathematical Logic: Equality

Substitution and congruence laws for equality.
-/

namespace AnalysisIBook.AppendixA

/-- Exercise A.7.1: if `a = b` and `c = d`, then `a + d = b + c`. -/
theorem add_eq_add_of_eq {a b c d : ℝ} (hab : a = b) (hcd : c = d) :
    a + d = b + c := by
  -- Rewrite a to b and d to c.
  rw [hab, ← hcd]

/-- Section A.7: equal inputs give equal function values. -/
theorem apply_eq_apply {α β : Type*} (f : α → β) {x y : α} (h : x = y) :
    f x = f y := by
  -- Rewrite x to y under f.
  rw [h]

end AnalysisIBook.AppendixA
