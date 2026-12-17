import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Analysis I — Chapter 4, Lean companion: Integers

Lean 4 declarations for Chapter 4, Integers and Rationals, of the
undergraduate rewrite of Terence Tao's *Analysis I* (4th ed., Springer,
2023). Mathlib builds the integers and rationals as quotient types; the
statements below match Tao's results for these number systems.
-/

namespace AnalysisIBook.Chapter4

-- Lemma 4.1.5: every integer is zero, positive or negative.
/-- For every integer `x`, exactly one of `x = 0`, `x > 0` and `x < 0`
holds. -/
theorem int_trichotomy (x : ℤ) :
    (x = 0 ∧ ¬ 0 < x ∧ ¬ x < 0) ∨ (0 < x ∧ ¬ x = 0 ∧ ¬ x < 0) ∨
      (x < 0 ∧ ¬ x = 0 ∧ ¬ 0 < x) := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact Or.inr (Or.inr ⟨h, ne_of_lt h, lt_asymm h⟩)
  · exact Or.inl ⟨h, by rw [h]; exact lt_irrefl 0,
      by rw [h]; exact lt_irrefl 0⟩
  · exact Or.inr (Or.inl ⟨h, ne_of_gt h, lt_asymm h⟩)

-- Proposition 4.1.6: the nine laws of algebra for the integers.
/-- The integers satisfy the commutative ring laws: commutativity and
associativity of addition, identity and inverse for addition,
commutativity and associativity of multiplication, identity for
multiplication, and distributivity. -/
theorem int_ring_laws (x y z : ℤ) :
    x + y = y + x ∧ (x + y) + z = x + (y + z) ∧ x + 0 = x ∧
      x + (-x) = 0 ∧ x * y = y * x ∧ (x * y) * z = x * (y * z) ∧
      x * 1 = x ∧ x * (y + z) = x * y + x * z ∧
      (y + z) * x = y * x + z * x :=
  ⟨add_comm x y, add_assoc x y z, add_zero x, add_neg_cancel x,
    mul_comm x y, mul_assoc x y z, mul_one x, mul_add x y z, add_mul y z x⟩

-- Proposition 4.1.8: the integers have no zero divisors.
/-- If `a * b = 0` for integers `a` and `b`, then `a = 0` or `b = 0`. -/
theorem int_no_zero_divisors {a b : ℤ} (h : a * b = 0) : a = 0 ∨ b = 0 :=
  Int.mul_eq_zero.mp h

-- Corollary 4.1.9: cancellation law for the integers.
/-- If `a * c = b * c` and `c ≠ 0`, then `a = b`. -/
theorem int_cancel_mul {a b c : ℤ} (h : a * c = b * c) (hc : c ≠ 0) :
    a = b := by
  have h0 : (a - b) * c = 0 := by
    rw [sub_mul, h, sub_self]
  rcases int_no_zero_divisors h0 with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd h' hc

-- Lemma 4.1.11(b): addition preserves order on the integers.
/-- If `a > b`, then `a + c > b + c`. -/
theorem int_add_order {a b c : ℤ} (h : a > b) : a + c > b + c :=
  add_lt_add_left h c

-- Lemma 4.1.11(c): multiplication by a positive integer preserves order.
/-- If `a > b` and `c > 0`, then `a * c > b * c`. -/
theorem int_mul_pos_order {a b c : ℤ} (h : a > b) (hc : 0 < c) :
    a * c > b * c :=
  mul_lt_mul_of_pos_right h hc

-- Lemma 4.1.11(d): negation reverses order on the integers.
/-- If `a > b`, then `-a < -b`. -/
theorem int_neg_order {a b : ℤ} (h : a > b) : -a < -b :=
  neg_lt_neg h

-- Lemma 4.1.11(e): order on the integers is transitive.
/-- If `a > b` and `b > c`, then `a > c`. -/
theorem int_order_trans {a b c : ℤ} (h1 : a > b) (h2 : b > c) : a > c :=
  lt_trans h2 h1

-- Lemma 4.1.11(f): order trichotomy on the integers.
/-- For integers `a` and `b`, exactly one of `a < b`, `a = b` and `b < a`
holds. -/
theorem int_order_trichotomy (a b : ℤ) :
    (a < b ∧ ¬ a = b ∧ ¬ b < a) ∨ (a = b ∧ ¬ a < b ∧ ¬ b < a) ∨
      (b < a ∧ ¬ a < b ∧ ¬ a = b) := by
  rcases lt_trichotomy a b with h | h | h
  · exact Or.inl ⟨h, ne_of_lt h, lt_asymm h⟩
  · exact Or.inr (Or.inl ⟨h, by rw [h]; exact lt_irrefl b,
      by rw [h]; exact lt_irrefl b⟩)
  · exact Or.inr (Or.inr ⟨h, lt_asymm h, ne_of_gt h⟩)

end AnalysisIBook.Chapter4
