import Mathlib

/-!
# Analysis I, Appendix B: Digits and Ten

The definitions of a decimal digit and of the number ten, together with the
remark that the decimal string `10` equals ten.
-/

namespace AnalysisIBook.AppendixB

/-- Definition B.1.1: a digit is one of the numbers from zero to nine. -/
def IsDigit (d : ℕ) : Prop := d < 10

/-- Definition B.1.1: ten is the successor of nine. -/
def Ten : ℕ := 9 + 1

/-- Remark B.1.3: the decimal string `10` equals `ten`. -/
theorem ten_eq : Ten = 10 := rfl

end AnalysisIBook.AppendixB
