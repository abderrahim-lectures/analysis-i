import Mathlib

/-!
# Analysis I, Chapter 2 — The Natural Numbers: Addition

Addition on `ℕ` is defined by recursion on the second input. This file
proves its basic laws, cancellation, positivity, and the predecessor.
-/

namespace AnalysisIBook.Chapter2

/-- Lemma 2.2.2: adding zero on the right changes nothing. -/
theorem add_zero_right (n : ℕ) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Rewrite `succ n + 0` as `succ (n + 0)` and use the hypothesis.
    rw [Nat.succ_add, ih]

/-- Lemma 2.2.3: adding a successor moves it to the right. -/
theorem add_succ_right (n m : ℕ) : n + (m + 1) = n + m + 1 :=
  Nat.add_succ n m

/-- Proposition 2.2.4: addition is commutative. -/
theorem add_comm (n m : ℕ) : n + m = m + n := by
  induction n with
  | zero => rw [Nat.zero_add, Nat.add_zero]
  | succ n ih =>
    -- Move both successors and apply the induction hypothesis.
    rw [Nat.succ_add, Nat.add_succ, ih]

/-- Proposition 2.2.5: addition is associative. -/
theorem add_assoc (a b c : ℕ) : a + b + c = a + (b + c) := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add]
  | succ a ih =>
    -- Peel off the successors on both sides.
    calc
      (a + 1) + b + c = ((a + b) + c) + 1 := by rw [Nat.succ_add, Nat.succ_add]
      _ = (a + (b + c)) + 1 := by rw [ih]
      _ = (a + 1) + (b + c) := by rw [Nat.succ_add]

/-- Proposition 2.2.6: cancellation law for addition on the left. -/
theorem add_cancel_left (a b c : ℕ) (h : a + b = a + c) : b = c := by
  induction a with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    -- Injectivity of the successor reduces to the previous case.
    exact ih (Nat.succ.inj h)

/-- Cancellation law for addition on the right. -/
theorem add_cancel_right (a b c : ℕ) (h : a + c = b + c) : a = b := by
  apply add_cancel_left c
  -- Commute both sides so the common term sits on the left.
  rw [add_comm c a, add_comm c b]
  exact h

/-- Definition: a natural number is positive when it is not zero. -/
def IsPositive (n : ℕ) : Prop := n ≠ 0

/-- Proposition 2.2.8: a positive left summand gives a positive sum. -/
theorem add_pos (a b : ℕ) (ha : IsPositive a) : IsPositive (a + b) := by
  cases a with
  | zero => exact False.elim (ha rfl)
  | succ a => rw [Nat.succ_add]; exact Nat.succ_ne_zero (a + b)

/-- Corollary 2.2.9: a zero sum has zero terms. -/
theorem add_eq_zero (a b : ℕ) (h : a + b = 0) : a = 0 ∧ b = 0 := by
  cases a with
  | zero =>
    rw [Nat.zero_add] at h
    exact ⟨rfl, h⟩
  | succ a =>
    rw [Nat.succ_add] at h
    -- A successor cannot be zero.
    exact False.elim (Nat.succ_ne_zero (a + b) h)

/-- Lemma 2.2.10: every positive number has a unique predecessor. -/
theorem exists_unique_pred (a : ℕ) (ha : IsPositive a) :
    ∃! b, b + 1 = a := by
  cases a with
  | zero => exact False.elim (ha rfl)
  | succ a =>
    refine ⟨a, rfl, ?_⟩
    -- Any predecessor of `a + 1` equals `a` by injectivity.
    intro b hb
    exact Nat.succ.inj hb

end AnalysisIBook.Chapter2
