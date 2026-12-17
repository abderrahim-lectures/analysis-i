import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.EReal.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Order.Basic

/-!
# Analysis I — Chapter 6, Lean companion: real powers

The addition, multiplication and negation laws for real exponents
(Proposition 6.7.3).
-/

open Filter
open scoped Topology

namespace AnalysisIBook.Chapter6

/-- The addition law for real powers (Proposition 6.7.3). -/
theorem rpow_add_law {x : ℝ} (hx : 0 < x) (q r : ℝ) :
    x ^ (q + r) = x ^ q * x ^ r :=
  Real.rpow_add hx q r

/-- The power law for real exponents (Proposition 6.7.3). -/
theorem rpow_mul_law {x : ℝ} (hx : 0 ≤ x) (q r : ℝ) :
    x ^ (q * r) = (x ^ q) ^ r :=
  Real.rpow_mul hx q r

/-- The negative-exponent law for real powers (Proposition 6.7.3). -/
theorem rpow_neg_law {x : ℝ} (hx : 0 ≤ x) (q : ℝ) :
    x ^ (-q) = (x ^ q)⁻¹ :=
  Real.rpow_neg hx q

end AnalysisIBook.Chapter6
