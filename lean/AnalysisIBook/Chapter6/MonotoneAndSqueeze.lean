import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.EReal.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Order.Basic
import AnalysisIBook.Chapter6.Convergence

/-!
# Analysis I — Chapter 6, Lean companion: monotone sequences and the
squeeze test

Monotone bounded sequences converge to their supremum, geometric sequences
with ratio below one converge to zero, and the squeeze and zero tests.
-/

open Filter
open scoped Topology

namespace AnalysisIBook.Chapter6

/-- A monotone bounded sequence converges to its supremum
(Proposition 6.3.8). -/
theorem monotone_bounded_converges {a : ℕ → ℝ} (hmono : Monotone a)
    (hbdd : BddAbove (Set.range a)) :
    ConvergesTo a (⨆ n, a n) := by
  rw [convergesTo_iff_tendsto]
  exact tendsto_atTop_ciSup hmono hbdd

/-- For 0 < x < 1, the powers x^n converge to 0
(Proposition 6.3.10). -/
theorem pow_tendsto_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ConvergesTo (fun n : ℕ => x ^ n) 0 := by
  rw [convergesTo_iff_tendsto]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hx0) hx1

/-- The squeeze test (Corollary 6.4.14). -/
theorem squeeze_test {a b c : ℕ → ℝ} {L : ℝ}
    (hab : ∀ n : ℕ, a n ≤ b n) (hbc : ∀ n : ℕ, b n ≤ c n)
    (ha : ConvergesTo a L) (hc : ConvergesTo c L) :
    ConvergesTo b L := by
  rw [convergesTo_iff_tendsto] at ha hc ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hc
    (Eventually.of_forall hab) (Eventually.of_forall hbc)

/-- The zero test for sequences (Corollary 6.4.17). -/
theorem zero_test_iff {a : ℕ → ℝ} :
    ConvergesTo a 0 ↔ ConvergesTo (fun n => |a n|) 0 := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro n hn
    have h1 : abs (a n - 0) ≤ ε := hN n hn
    rw [sub_zero] at h1
    -- |a n| is already nonnegative, so the outer absolute value drops.
    have h2 : abs (abs (a n)) = abs (a n) := abs_abs (a n)
    rwa [sub_zero, h2]
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro n hn
    have h1 : abs (abs (a n) - 0) ≤ ε := hN n hn
    rw [sub_zero] at h1
    have h2 : abs (abs (a n)) = abs (a n) := abs_abs (a n)
    rw [h2] at h1
    rwa [sub_zero]

/-- A sequence of reals is Cauchy if and only if it is convergent
(Theorem 6.4.18). -/
theorem cauchy_iff_convergent {a : ℕ → ℝ} :
    CauchySeqReal a ↔ ∃ L : ℝ, ConvergesTo a L := by
  constructor
  · intro h
    -- Convert the ε-steady condition into a Mathlib Cauchy sequence.
    have hc : CauchySeq a := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
      refine ⟨N, ?_⟩
      intro m hm n hn
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hN m n hm hn) (by linarith)
    -- The real line is complete, so the Cauchy sequence has a limit.
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨L, (convergesTo_iff_tendsto).mpr hL⟩
  · rintro ⟨L, hL⟩
    exact convergent_isCauchy hL

end AnalysisIBook.Chapter6
