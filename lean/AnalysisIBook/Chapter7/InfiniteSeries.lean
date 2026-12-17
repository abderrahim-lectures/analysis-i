/-
# Analysis I, Chapter 7: Series

Lean 4 companion for Chapter 7 of the undergraduate rewrite of Terence Tao's
*Analysis I* (4th ed., Springer, 2023). All declarations use Mathlib v4.36.0.
-/

import Mathlib

open Filter Finset
open scoped Topology

namespace AnalysisIBook.Chapter7

/-- The `N`th partial sum of a series (Definition 7.2.2). -/
def partialSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), a n

/-- A series converges to `L` when its partial sums tend to `L`
(Definition 7.2.2). -/
def SeriesConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun N => partialSum a N) atTop (nhds L)

/-- A series converges when it converges to some real number
(Definition 7.2.2). -/
def SeriesConverges (a : ℕ → ℝ) : Prop :=
  ∃ L, SeriesConvergesTo a L

/-- The zeroth partial sum is the first term (Definition 7.2.2). -/
theorem partialSum_zero (a : ℕ → ℝ) : partialSum a 0 = a 0 := by
  rw [partialSum, Finset.sum_range_succ, Finset.sum_range_zero]
  exact zero_add (a 0)

/-- Recursive step of the partial sums (Definition 7.2.2). -/
theorem partialSum_succ (a : ℕ → ℝ) (N : ℕ) :
    partialSum a (N + 1) = partialSum a N + a (N + 1) := by
  rw [partialSum, partialSum]
  exact Finset.sum_range_succ a (N + 1)

/-- Terms are the differences of consecutive partial sums (Definition 7.2.2). -/
theorem partialSum_sub (a : ℕ → ℝ) (N : ℕ) :
    partialSum a (N + 1) - partialSum a N = a (N + 1) := by
  rw [partialSum_succ]
  exact add_sub_cancel_left (partialSum a N) (a (N + 1))

/-- Zero test: the terms of a convergent series tend to `0`
(Corollary 7.2.6). -/
theorem series_tendsto_zero {a : ℕ → ℝ} {L : ℝ}
    (h : SeriesConvergesTo a L) : Tendsto a atTop (nhds 0) := by
  -- The shifted partial sums converge to the same limit `L`.
  have hshift : Tendsto (fun N => partialSum a (N + 1)) atTop (nhds L) :=
    h.comp (tendsto_add_atTop_nat 1)
  -- The difference of the two limits is `L - L = 0`.
  have hsub : Tendsto (fun N => partialSum a (N + 1) - partialSum a N)
      atTop (nhds (L - L)) := hshift.sub h
  rw [sub_self] at hsub
  -- This difference is the next term `a (N + 1)`.
  have heq : (fun N => partialSum a (N + 1) - partialSum a N) =
      fun N => a (N + 1) := by
    funext N
    exact partialSum_sub a N
  rw [heq] at hsub
  exact (tendsto_add_atTop_iff_nat 1).mp hsub

/-- Sum of two convergent series (Proposition 7.2.13(a)). -/
theorem series_add {a b : ℕ → ℝ} {x y : ℝ}
    (ha : SeriesConvergesTo a x) (hb : SeriesConvergesTo b y) :
    SeriesConvergesTo (fun n => a n + b n) (x + y) := by
  have hs : (fun N => partialSum (fun n => a n + b n) N) =
      fun N => partialSum a N + partialSum b N := by
    funext N
    unfold partialSum
    exact Finset.sum_add_distrib
  rw [SeriesConvergesTo, hs]
  exact ha.add hb

/-- Scalar multiple of a convergent series (Proposition 7.2.13(b)). -/
theorem series_const_mul (c : ℝ) {a : ℕ → ℝ} {x : ℝ}
    (ha : SeriesConvergesTo a x) :
    SeriesConvergesTo (fun n => c * a n) (c * x) := by
  have hs : (fun N => partialSum (fun n => c * a n) N) =
      fun N => c * partialSum a N := by
    funext N
    unfold partialSum
    exact (Finset.mul_sum _ _ _).symm
  rw [SeriesConvergesTo, hs]
  exact ha.const_mul c

/-- Telescoping series converge to their first term (Lemma 7.2.14). -/
theorem telescoping_series {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto a atTop (nhds L)) :
    SeriesConvergesTo (fun n => a n - a (n + 1)) (a 0 - L) := by
  -- The `N`th partial sum collapses to `a 0 - a (N + 1)`.
  have hsum : ∀ N : ℕ,
      partialSum (fun n => a n - a (n + 1)) N = a 0 - a (N + 1) := by
    intro N
    induction N with
    | zero =>
        rw [partialSum_zero]
    | succ N ih =>
        rw [partialSum_succ, ih]
        exact sub_add_sub_cancel (a 0) (a (N + 1)) (a (N + 2))
  have hfun : (fun N => partialSum (fun n => a n - a (n + 1)) N) =
      fun N => a 0 - a (N + 1) := funext hsum
  rw [SeriesConvergesTo, hfun]
  exact tendsto_const_nhds.sub (h.comp (tendsto_add_atTop_nat 1))

end AnalysisIBook.Chapter7
