/-
# Analysis I, Chapter 7: Series

Lean 4 companion for Chapter 7 of the undergraduate rewrite of Terence Tao's
*Analysis I* (4th ed., Springer, 2023). All declarations use Mathlib v4.36.0.
-/

import Mathlib
import AnalysisIBook.Chapter7.InfiniteSeries

open Filter Finset
open scoped Topology

namespace AnalysisIBook.Chapter7

/-- The geometric series (Lemma 7.3.3). -/
theorem geometric_series {x : ℝ} (hx : |x| < 1) :
    SeriesConvergesTo (fun n => x ^ n) (1 - x)⁻¹ := by
  have h := (hasSum_geometric_of_abs_lt_one hx).tendsto_sum_nat
  exact h.comp (tendsto_add_atTop_nat 1)

/-- Bounded partial sums of non-negative terms give a convergent series
(Proposition 7.3.1). -/
theorem converges_of_bounded_partialSum {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {M : ℝ} (hM : ∀ N, partialSum a N ≤ M) : SeriesConverges a := by
  -- Non-negative terms make the partial sums monotone.
  have hstep : ∀ N, partialSum a N ≤ partialSum a (N + 1) := by
    intro N
    rw [partialSum_succ]
    exact le_add_of_nonneg_right (ha (N + 1))
  have hmono : Monotone (fun N => partialSum a N) :=
    monotone_nat_of_le_succ hstep
  have hbdd : BddAbove (Set.range (fun N => partialSum a N)) := by
    refine ⟨M, ?_⟩
    rintro y ⟨N, rfl⟩
    exact hM N
  exact ⟨⨆ N, partialSum a N, tendsto_atTop_ciSup hmono hbdd⟩

/-- A convergent series of non-negative terms is summable
(Proposition 7.3.1). -/
theorem summable_of_seriesConvergesTo_nonneg {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) {L : ℝ} (h : SeriesConvergesTo a L) :
    Summable a := by
  have h' : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i)
      atTop (nhds L) := (tendsto_add_atTop_iff_nat 1).mp h
  exact (hasSum_iff_tendsto_nat_of_nonneg ha L).mpr h' |>.summable

/-- A summable series has convergent partial sums (Definition 7.2.2). -/
theorem seriesConvergesTo_of_summable {a : ℕ → ℝ} (h : Summable a) :
    SeriesConvergesTo a (∑' n, a n) := by
  have h1 : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i)
      atTop (nhds (∑' n, a n)) :=
    (Summable.hasSum_iff_tendsto_nat h).mp h.hasSum
  exact h1.comp (tendsto_add_atTop_nat 1)

/-- Absolute convergence test (Proposition 7.2.9). -/
theorem series_abs_converges {a : ℕ → ℝ} {M : ℝ}
    (h : SeriesConvergesTo (fun n => |a n|) M) :
    ∃ L, SeriesConvergesTo a L ∧ |L| ≤ M := by
  have hsum : Summable (fun n => |a n|) :=
    summable_of_seriesConvergesTo_nonneg (fun n => abs_nonneg (a n)) h
  have ha : Summable a := Summable.of_abs hsum
  refine ⟨∑' n, a n, seriesConvergesTo_of_summable ha, ?_⟩
  -- The limit of the absolute series equals `M`.
  have htsum : (∑' n, |a n|) = M :=
    tendsto_nhds_unique (seriesConvergesTo_of_summable hsum) h
  -- The triangle inequality for infinite sums bounds the absolute value.
  have habs : |∑' n, a n| ≤ ∑' n, |a n| := by
    have hbound : ‖∑' n, a n‖ ≤ ∑' n, |a n| :=
      ha.hasSum.norm_le_of_bounded hsum.hasSum (fun n => by
        rw [Real.norm_eq_abs])
    rwa [Real.norm_eq_abs] at hbound
  exact le_trans habs (le_of_eq htsum)

/-- Comparison test for series (Corollary 7.3.2). -/
theorem comparison_test {a b : ℕ → ℝ} {M : ℝ}
    (hab : ∀ n, |a n| ≤ b n)
    (hb : ∀ N, partialSum b N ≤ M) :
    ∃ L, SeriesConvergesTo a L := by
  have hbound : ∀ N, partialSum (fun n => |a n|) N ≤ M := by
    intro N
    unfold partialSum
    exact le_trans (Finset.sum_le_sum fun i _ => hab i) (hb N)
  obtain ⟨L, hL⟩ :=
    converges_of_bounded_partialSum (fun n => abs_nonneg (a n)) hbound
  obtain ⟨L', hL', _⟩ := series_abs_converges hL
  exact ⟨L', hL'⟩

/-- The `q`-series converges for `q > 1` (Corollary 7.3.7). -/
theorem p_series_converges {q : ℝ} (hq : 1 < q) :
    SeriesConverges (fun n : ℕ => ((n : ℝ) ^ q)⁻¹) := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ q)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hq
  exact ⟨∑' n : ℕ, ((n : ℝ) ^ q)⁻¹, seriesConvergesTo_of_summable hs⟩

end AnalysisIBook.Chapter7
