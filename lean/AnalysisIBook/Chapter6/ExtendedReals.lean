import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.EReal.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Order.Basic

/-!
# Analysis I — Chapter 6, Lean companion: the extended real number system

Order properties of the extended real numbers (Proposition 6.2.5).
-/

open Filter
open scoped Topology

namespace AnalysisIBook.Chapter6

/-- Order properties of the extended real number system
(Proposition 6.2.5). -/
theorem ereal_order_properties (x y z : EReal) :
    x ≤ x ∧ (x < y ∨ x = y ∨ y < x) ∧
      (x ≤ y → y ≤ z → x ≤ z) ∧ (x ≤ y → -y ≤ -x) := by
  refine ⟨le_refl x, ?_, ?_, ?_⟩
  · -- Every pair of extended reals is comparable.
    rcases lt_trichotomy x y with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro hxy hyz
    exact le_trans hxy hyz
  · intro hxy
    exact (EReal.neg_le_neg_iff (a := y) (b := x)).mpr hxy

end AnalysisIBook.Chapter6
