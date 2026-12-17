import Mathlib
import AnalysisIBook.Chapter2.Addition
import AnalysisIBook.Chapter2.Order
import AnalysisIBook.Chapter2.Induction

/-!
# Analysis I, Chapter 2 — The Natural Numbers: Multiplication

Multiplication on `ℕ`, its basic laws, order preservation, cancellation,
and Euclid's division lemma.
-/

namespace AnalysisIBook.Chapter2

/-- Lemma 2.3.2: multiplication is commutative. -/
theorem mul_comm (n m : ℕ) : n * m = m * n := by
  induction n with
  | zero => rw [Nat.zero_mul, Nat.mul_zero]
  | succ n ih =>
    -- Pull out the successor on both sides and apply the hypothesis.
    rw [Nat.succ_mul, Nat.mul_succ, ih]

/-- Lemma 2.3.3: a product is zero exactly when a factor is zero. -/
theorem mul_eq_zero (n m : ℕ) : n * m = 0 ↔ n = 0 ∨ m = 0 := by
  constructor
  · intro h
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      have h' : n * m + m = 0 := by
        rw [← Nat.succ_mul]
        exact h
      -- The second factor is zero by Corollary 2.2.9.
      exact Or.inr (add_eq_zero (n * m) m h').2
  · intro h
    cases h with
    | inl hn => rw [hn]; exact Nat.zero_mul m
    | inr hm => rw [hm]; exact Nat.mul_zero n

/-- Proposition 2.3.4: the right distributive law. -/
theorem mul_add (a b c : ℕ) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rw [Nat.add_zero, Nat.mul_zero, Nat.add_zero]
  | succ c ih =>
    rw [Nat.add_succ, Nat.mul_succ, ih, Nat.mul_succ, Nat.add_assoc]

/-- Proposition 2.3.4: the left distributive law. -/
theorem add_mul (a b c : ℕ) : (a + b) * c = a * c + b * c := by
  -- Commute all products and use the right distributive law.
  rw [mul_comm (a + b) c, mul_comm a c, mul_comm b c, mul_add]

/-- Proposition 2.3.5: multiplication is associative. -/
theorem mul_assoc (a b c : ℕ) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ c ih =>
    rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_add]

/-- Lemma 2.3.3: a product of two positive numbers is positive. -/
theorem mul_pos (n m : ℕ) (hn : IsPositive n) (hm : IsPositive m) :
    IsPositive (n * m) := by
  intro h
  -- A zero product has a zero factor, which contradicts positivity.
  cases (mul_eq_zero n m).1 h with
  | inl hn0 => exact hn hn0
  | inr hm0 => exact hm hm0

/-- Proposition 2.3.6: multiplication by a positive number preserves `lt`. -/
theorem mul_lt_mul_right (a b c : ℕ) (hab : lt a b) (hc : IsPositive c) :
    lt (a * c) (b * c) := by
  obtain ⟨d, hdpos, hbd⟩ := (lt_iff_exists_pos a b).1 hab
  have hbc : b * c = a * c + d * c := by
    rw [hbd, add_mul]
  constructor
  · exact ⟨d * c, hbc⟩
  · intro heq
    have hz : d * c = 0 := by
      apply add_cancel_left (a * c) (d * c) 0
      rw [Nat.add_zero, ← hbc]
      exact heq.symm
    -- The product `d * c` is positive, so it cannot be zero.
    exact mul_pos d c hdpos hc hz

/-- Corollary 2.3.7: cancellation law for multiplication. -/
theorem mul_cancel_right (a b c : ℕ) (h : a * c = b * c)
    (hc : c ≠ 0) : a = b := by
  cases (trichotomy a b).1 with
  | inl hab =>
    -- Strict order is preserved and cannot give equality.
    exact False.elim ((mul_lt_mul_right a b c hab hc).2 h)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hba =>
      exact False.elim ((mul_lt_mul_right b a c hba hc).2 h.symm)

/-- Proposition 2.3.9: Euclid's division lemma. -/
theorem euclid_div (n q : ℕ) (hq : IsPositive q) :
    ∃ m r, lt r q ∧ n = m * q + r := by
  -- Use strong induction on the dividend `n`.
  refine strong_induction 0
    (fun n => ∃ m r, lt r q ∧ n = m * q + r) ?_ n (le_zero n)
  intro m _ ih
  cases (trichotomy m q).1 with
  | inl hmq => exact ⟨0, m, hmq, by rw [Nat.zero_mul, Nat.zero_add]⟩
  | inr hrest =>
    cases hrest with
    | inl heq =>
      exact ⟨1, 0, ⟨le_zero q, fun h0 => hq h0.symm⟩,
        by rw [heq, Nat.one_mul, Nat.add_zero]⟩
    | inr hqm =>
      obtain ⟨d, hdpos, hmd⟩ := (lt_iff_exists_pos q m).1 hqm
      have hdm : lt d m := by
        constructor
        · exact ⟨q, by rw [hmd, Nat.add_comm]⟩
        · intro heq
          have h' : d + 0 = d + q := by
            rw [Nat.add_zero]
            calc
              d = m := heq
              _ = q + d := hmd
              _ = d + q := Nat.add_comm q d
          exact hq (add_cancel_left d 0 q h').symm
      obtain ⟨m', r, hrq, hdr⟩ := ih d (le_zero d) hdm
      refine ⟨m' + 1, r, hrq, ?_⟩
      rw [hmd, hdr, Nat.succ_mul, ← Nat.add_assoc]
      rw [Nat.add_comm q (m' * q)]

end AnalysisIBook.Chapter2
