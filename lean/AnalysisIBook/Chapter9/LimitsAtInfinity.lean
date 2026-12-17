import Mathlib

/-!
# Analysis I, Chapter 9 — Continuous Functions on R: Limits at Infinity

Adherence to `+∞` and convergence of functions at `+∞`.
-/

open Set Filter
open scoped Topology

namespace AnalysisIBook.Chapter9

/-- Definition 9.10.1: `+∞` is adherent to `X` when `X` has no upper
bound. -/
def TopAdherent (X : Set ℝ) : Prop :=
  ∀ M : ℝ, ∃ x ∈ X, M < x

/-- Definition 9.10.3: `f` converges to `L` at `+∞` on `X` when it is
eventually `ε`-close to `L` for every positive `ε`. -/
def TendstoAtTopOn (f : ℝ → ℝ) (X : Set ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, ∀ x ∈ X, M < x → |f x - L| ≤ ε

/-- Example 9.10.4: the reciprocal function tends to zero at `+∞`. -/
theorem tendstoAtTopOn_inv : TendstoAtTopOn (fun x : ℝ => x⁻¹) (Set.Ioi 0) 0 := by
  intro ε hε
  refine ⟨1 / ε, ?_⟩
  intro x hx hM
  have hxpos : 0 < x := hx
  have hxinvpos : 0 < x⁻¹ := inv_pos.mpr hxpos
  -- Rewrite `1 < x * ε` as `x⁻¹ < ε`.
  have hlt : x⁻¹ < ε := by
    have hmul : 1 < x * ε := by
      have h := mul_lt_mul_of_pos_right hM hε
      rwa [one_div, inv_mul_cancel₀ hε.ne'] at h
    rw [inv_eq_one_div, div_lt_iff₀ hxpos]
    linarith
  rw [sub_zero, abs_of_pos hxinvpos]
  exact le_of_lt hlt

end AnalysisIBook.Chapter9
