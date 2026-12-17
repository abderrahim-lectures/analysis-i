import Mathlib

/-!
# Analysis I, Appendix B: Decimal Values

The value of a finite string of decimal digits, read from left to right, and
the worked example of the string `3049`.
-/

namespace AnalysisIBook.AppendixB

/-- Definition B.1.2: the value of a string of digits, read left to right. -/
def decimalValue (L : List ℕ) : ℕ :=
  L.foldl (fun acc d => 10 * acc + d) 0

/-- Example B.1: the decimal string `3049` has value `3049`. -/
theorem decimalValue_3049 : decimalValue [3, 0, 4, 9] = 3049 := rfl

end AnalysisIBook.AppendixB
