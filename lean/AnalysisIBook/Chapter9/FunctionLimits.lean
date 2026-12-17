import Mathlib
import AnalysisIBook.Chapter9.TopologyOfR

/-!
# Analysis I, Chapter 9 — Continuous Functions on R: Limits of Functions

Limits of functions at a point in a set, the sequential criterion, and
uniqueness of the limit.
-/

open Set Filter
open scoped Topology

namespace AnalysisIBook.Chapter9

/-- Definition 9.3.1: a function is `ε`-close to `L` on `X` when its values
on `X` are `ε`-close to `L`. -/
def IsEpsCloseFun (f : ℝ → ℝ) (X : Set ℝ) (L ε : ℝ) : Prop :=
  ∀ x ∈ X, |f x - L| ≤ ε

/-- Definition 9.3.3: `f` is `ε`-close to `L` near `x0` when it is
`ε`-close to `L` on `X` inside some interval `(x0 - δ, x0 + δ)`. -/
def LocalEpsClose (f : ℝ → ℝ) (X : Set ℝ) (x0 L ε : ℝ) : Prop :=
  ∃ δ > 0, IsEpsCloseFun f (X ∩ Set.Ioo (x0 - δ) (x0 + δ)) L ε

/-- Definition 9.3.6: `f` converges to `L` at `x0` in `E` when its values on
`E` are `ε`-close to `L` near `x0` for every positive `ε`. -/
def LimitAt (f : ℝ → ℝ) (E : Set ℝ) (x0 L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - x0| < δ → |f x - L| ≤ ε

/-- Proposition 9.3.9: convergence of a function at a point is equivalent to
sequential convergence. -/
theorem limitAt_iff_seq {f : ℝ → ℝ} {E : Set ℝ} {x0 L : ℝ} :
    LimitAt f E x0 L ↔
      ∀ a : ℕ → ℝ, (∀ n, a n ∈ E) → Tendsto a atTop (𝓝 x0) →
        Tendsto (fun n => f (a n)) atTop (𝓝 L) := by
  constructor
  · -- Use `ε / 2` for the function and for the sequence.
    intro h a ha hlim
    rw [Metric.tendsto_nhds] at hlim ⊢
    intro ε hε
    obtain ⟨δ, hδ, hf⟩ := h (ε / 2) (by positivity)
    filter_upwards [hlim δ hδ] with n hn
    have hn' : |a n - x0| < δ := by simpa [Real.dist_eq] using hn
    have hle := hf (a n) (ha n) hn'
    rw [Real.dist_eq]
    linarith
  · -- Suppose the limit fails, and build a sequence converging to `x0`.
    intro h ε hε
    by_contra hno
    push_neg at hno
    have hchoose : ∀ n : ℕ, ∃ x ∈ E, |x - x0| < 1 / (n + 1 : ℝ) ∧ ε < |f x - L| := by
      intro n
      exact hno (1 / (n + 1 : ℝ)) (by positivity)
    choose a haE hax haf using hchoose
    have hxa : Tendsto a atTop (𝓝 x0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)
      filter_upwards [hsmall] with n hn
      rw [Real.dist_eq]
      exact lt_trans (hax n) hn
    have hconv := h a haE hxa
    rw [Metric.tendsto_nhds] at hconv
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hconv ε hε)
    have hlt : |f (a N) - L| < ε := by
      have := hN N le_rfl
      simpa [Real.dist_eq] using this
    linarith [haf N]

/-- Corollary 9.3.13: a function has at most one limit at a point in a
set. -/
theorem limitAt_unique {f : ℝ → ℝ} {E : Set ℝ} {x0 L L' : ℝ}
    (hE : AdherentPoint E x0) (hL : LimitAt f E x0 L)
    (hL' : LimitAt f E x0 L') : L = L' := by
  refine eq_of_forall_dist_le ?_
  intro ε hε
  obtain ⟨δ1, hδ1, hf1⟩ := hL (ε / 2) (by positivity)
  obtain ⟨δ2, hδ2, hf2⟩ := hL' (ε / 2) (by positivity)
  have hδpos : 0 < min δ1 δ2 / 2 := by positivity
  -- Pick a point of `E` close enough to `x0` for both tolerances.
  obtain ⟨y, hyE, hyx⟩ := hE (min δ1 δ2 / 2) hδpos
  have hyx' : |y - x0| ≤ min δ1 δ2 / 2 := by rwa [abs_sub_comm]
  have h1 : |y - x0| < δ1 := by
    have : min δ1 δ2 / 2 < δ1 := by
      have := min_le_left δ1 δ2
      linarith
    exact lt_of_le_of_lt hyx' this
  have h2 : |y - x0| < δ2 := by
    have : min δ1 δ2 / 2 < δ2 := by
      have := min_le_right δ1 δ2
      linarith
    exact lt_of_le_of_lt hyx' this
  rw [Real.dist_eq]
  have hle1 : |L - f y| ≤ ε / 2 := by
    have h1' := hf1 y hyE h1
    rwa [abs_sub_comm] at h1'
  have hle2 : |f y - L'| ≤ ε / 2 := hf2 y hyE h2
  -- Apply the triangle inequality through `f y`.
  calc |L - L'| = |(L - f y) + (f y - L')| := by ring_nf
    _ ≤ |L - f y| + |f y - L'| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hle1 hle2
    _ = ε := by ring

end AnalysisIBook.Chapter9
