import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.EReal.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Order.Basic
import AnalysisIBook.Chapter6.Convergence

/-!
# Analysis I — Chapter 6, Lean companion: limit laws

The limit laws for sums, products, constant multiples, differences,
reciprocals, quotients, maxima and minima (Theorem 6.1.19).
-/

open Filter
open scoped Topology

namespace AnalysisIBook.Chapter6

/-- (a) The limit of a sum is the sum of the limits (Theorem 6.1.19(a)). -/
theorem limit_add {a b : ℕ → ℝ} {x y : ℝ}
    (ha : ConvergesTo a x) (hb : ConvergesTo b y) :
    ConvergesTo (fun n => a n + b n) (x + y) := by
  rw [convergesTo_iff_tendsto] at ha hb ⊢
  exact ha.add hb

/-- (b) The limit of a product is the product of the limits
(Theorem 6.1.19(b)). -/
theorem limit_mul {a b : ℕ → ℝ} {x y : ℝ}
    (ha : ConvergesTo a x) (hb : ConvergesTo b y) :
    ConvergesTo (fun n => a n * b n) (x * y) := by
  rw [convergesTo_iff_tendsto] at ha hb ⊢
  exact ha.mul hb

/-- (c) A constant multiple of a sequence converges to the constant
multiple of the limit (Theorem 6.1.19(c)). -/
theorem limit_const_mul {a : ℕ → ℝ} {x : ℝ} (c : ℝ)
    (ha : ConvergesTo a x) :
    ConvergesTo (fun n => c * a n) (c * x) := by
  rw [convergesTo_iff_tendsto] at ha ⊢
  exact ha.const_mul c

/-- (d) The limit of a difference is the difference of the limits
(Theorem 6.1.19(d)). -/
theorem limit_sub {a b : ℕ → ℝ} {x y : ℝ}
    (ha : ConvergesTo a x) (hb : ConvergesTo b y) :
    ConvergesTo (fun n => a n - b n) (x - y) := by
  rw [convergesTo_iff_tendsto] at ha hb ⊢
  exact ha.sub hb

/-- (e) The limit of a reciprocal is the reciprocal of the limit
(Theorem 6.1.19(e)). -/
theorem limit_inv {a : ℕ → ℝ} {x : ℝ}
    (ha : ConvergesTo a x) (hx : x ≠ 0) :
    ConvergesTo (fun n => (a n)⁻¹) x⁻¹ := by
  rw [convergesTo_iff_tendsto] at ha ⊢
  exact ha.inv₀ hx

/-- (f) The limit of a quotient is the quotient of the limits
(Theorem 6.1.19(f)). -/
theorem limit_div {a b : ℕ → ℝ} {x y : ℝ}
    (ha : ConvergesTo a x) (hb : ConvergesTo b y) (hy : y ≠ 0) :
    ConvergesTo (fun n => a n / b n) (x / y) := by
  rw [convergesTo_iff_tendsto] at ha hb ⊢
  exact ha.div hb hy

/-- (g) The limit of the maximum is the maximum of the limits
(Theorem 6.1.19(g)). -/
theorem limit_max {a b : ℕ → ℝ} {x y : ℝ}
    (ha : ConvergesTo a x) (hb : ConvergesTo b y) :
    ConvergesTo (fun n => max (a n) (b n)) (max x y) := by
  rw [convergesTo_iff_tendsto] at ha hb ⊢
  exact ha.max hb

/-- (h) The limit of the minimum is the minimum of the limits
(Theorem 6.1.19(h)). -/
theorem limit_min {a b : ℕ → ℝ} {x y : ℝ}
    (ha : ConvergesTo a x) (hb : ConvergesTo b y) :
    ConvergesTo (fun n => min (a n) (b n)) (min x y) := by
  rw [convergesTo_iff_tendsto] at ha hb ⊢
  exact ha.min hb

end AnalysisIBook.Chapter6
