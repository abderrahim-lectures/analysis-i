import Mathlib

/-!
# Analysis I, Appendix A — The Basics of Mathematical Logic: Implication

Implications, contrapositives, vacuous truth, and a parity example.
-/

namespace AnalysisIBook.AppendixA

/-- Proposition A.2.4: an implication is equivalent to its contrapositive. -/
theorem contrapositive (X Y : Prop) : (X → Y) ↔ (¬ Y → ¬ X) := by
  constructor
  · -- Apply the forward implication to X.
    intro h hnY hX
    exact hnY (h hX)
  · intro h hX
    by_contra hnY
    exact h hnY hX

/-- Definition A.2.1: a false hypothesis gives a vacuously true implication. -/
theorem vacuous_implication (X Y : Prop) (hX : ¬ X) : X → Y := by
  -- A false premise gives no case to check.
  intro h
  exact False.elim (hX h)

/-- Theorem A.2.7: for every integer `n`, the product `n * (n + 1)` is even. -/
theorem even_mul_succ (n : ℤ) : Even (n * (n + 1)) := by
  -- Mathlib already proves the parity of n * (n + 1).
  exact Int.even_mul_succ_self n


end AnalysisIBook.AppendixA
