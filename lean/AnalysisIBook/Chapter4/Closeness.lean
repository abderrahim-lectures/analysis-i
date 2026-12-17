import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Analysis I — Chapter 4, Lean companion: Closeness

Lean 4 declarations for Chapter 4, Integers and Rationals, of the
undergraduate rewrite of Terence Tao's *Analysis I* (4th ed., Springer,
2023). Mathlib builds the integers and rationals as quotient types; the
statements below match Tao's results for these number systems.
-/

namespace AnalysisIBook.Chapter4

-- Definition 4.3.4: ε-closeness of rationals.
/-- A rational `y` is `ε`-close to a rational `x` when `|y - x| ≤ ε`. -/
def EpsClose (ε x y : ℚ) : Prop := |y - x| ≤ ε

-- Proposition 4.3.7(a)-(c): basic properties of ε-closeness.
/-- Equal rationals are `ε`-close for every `ε > 0`, and conversely;
closeness is symmetric; and closeness adds. -/
theorem eps_close_basic {x y z : ℚ} :
    (x = y ↔ ∀ ε : ℚ, 0 < ε → EpsClose ε x y) ∧
      (∀ ε : ℚ, 0 < ε → EpsClose ε x y → EpsClose ε y x) ∧
      (∀ ε δ : ℚ, 0 < ε → 0 < δ → EpsClose ε x y → EpsClose δ y z →
        EpsClose (ε + δ) x z) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h ε hε
      have h0 : y - x = 0 := sub_eq_zero.mpr h.symm
      rw [EpsClose, h0, abs_zero]
      exact le_of_lt hε
    · intro h
      by_contra hne
      have hne' : y - x ≠ 0 := sub_ne_zero.mpr (fun h' => hne h'.symm)
      have hpos : 0 < |y - x| := abs_pos.mpr hne'
      have hle := h (|y - x| / 2) (by positivity)
      rw [EpsClose] at hle
      linarith
  · intro ε hε h
    rw [EpsClose] at h ⊢
    rw [abs_sub_comm]
    exact h
  · intro ε δ hε hδ h1 h2
    rw [EpsClose] at h1 h2 ⊢
    have hsum : |z - x| ≤ |z - y| + |y - x| := by
      have hz : z - x = (z - y) + (y - x) := by ring
      rw [hz]
      exact abs_add_le (z - y) (y - x)
    have hswap : |z - y| ≤ δ := h2
    linarith

-- Proposition 4.3.7(d): sums of close pairs are close.
/-- If `x` and `y` are `ε`-close and `z` and `w` are `δ`-close, then
`x + z` and `y + w` are `(ε + δ)`-close. -/
theorem eps_close_add {x y z w ε δ : ℚ} (hxy : EpsClose ε x y)
    (hzw : EpsClose δ z w) : EpsClose (ε + δ) (x + z) (y + w) := by
  rw [EpsClose] at hxy hzw ⊢
  have hsum : (y + w) - (x + z) = (y - x) + (w - z) := by ring
  rw [hsum]
  have h1 := abs_add_le (y - x) (w - z)
  linarith

-- Proposition 4.3.7(h): closeness is preserved under multiplication.
/-- If `x` and `y` are `ε`-close and `z` and `w` are `δ`-close, then
`x * z` and `y * w` are `(ε|z| + δ|x| + εδ)`-close. -/
theorem eps_close_mul {x y z w ε δ : ℚ} (hε : 0 < ε) (_hδ : 0 < δ)
    (hxy : EpsClose ε x y) (hzw : EpsClose δ z w) :
    EpsClose (ε * |z| + δ * |x| + ε * δ) (x * z) (y * w) := by
  rw [EpsClose] at hxy hzw ⊢
  have ha : |y - x| ≤ ε := hxy
  have hb : |w - z| ≤ δ := hzw
  have hkey : y * w - x * z =
      (y - x) * z + x * (w - z) + (y - x) * (w - z) := by ring
  rw [hkey]
  have hsplit : |(y - x) * z + x * (w - z) + (y - x) * (w - z)| ≤
      |(y - x) * z| + |x * (w - z)| + |(y - x) * (w - z)| := by
    have h1 := abs_add_le ((y - x) * z + x * (w - z)) ((y - x) * (w - z))
    have h2 := abs_add_le ((y - x) * z) (x * (w - z))
    linarith
  have h1 : |(y - x) * z| = |y - x| * |z| := abs_mul _ _
  have h2 : |x * (w - z)| = |x| * |w - z| := abs_mul _ _
  have h3 : |(y - x) * (w - z)| = |y - x| * |w - z| := abs_mul _ _
  have h4 : |y - x| * |z| ≤ ε * |z| :=
    mul_le_mul_of_nonneg_right ha (abs_nonneg z)
  have h5 : |x| * |w - z| ≤ |x| * δ :=
    mul_le_mul_of_nonneg_left hb (abs_nonneg x)
  have h6 : |y - x| * |w - z| ≤ ε * δ :=
    mul_le_mul ha hb (abs_nonneg _) (le_of_lt hε)
  linarith

end AnalysisIBook.Chapter4
