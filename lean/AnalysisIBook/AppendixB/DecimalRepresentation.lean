import Mathlib

/-!
# Analysis I, Appendix B: Decimal Representation

Existence and uniqueness of the list of decimal digits of a positive integer,
stated with the library function `Nat.digits`.
-/

namespace AnalysisIBook.AppendixB

/-- Theorem B.1.4: every positive integer has exactly one decimal list,
read from the units end. -/
theorem decimal_representation_unique {m : ℕ} (hm : 0 < m) :
    ∃! L : List ℕ, (∀ d ∈ L, d < 10) ∧
      (∀ h : L ≠ [], L.getLast h ≠ 0) ∧
      Nat.ofDigits 10 L = m := by
  refine ⟨Nat.digits 10 m, ?_, ?_⟩
  · -- The standard digits satisfy all three conditions.
    refine ⟨?_, ?_, Nat.ofDigits_digits 10 m⟩
    · -- Every digit of `m` in base ten is below ten.
      intro d hd
      exact Nat.digits_lt_base (by omega) hd
    · -- The last digit is non-zero when `m` is positive.
      intro h
      exact Nat.getLast_digit_ne_zero 10 (by omega)
  · -- Any list with these three properties equals `Nat.digits`.
    intro L ⟨hdigits, hlast, hval⟩
    rw [← hval]
    exact (Nat.digits_ofDigits 10 (by omega) L hdigits hlast).symm

end AnalysisIBook.AppendixB
