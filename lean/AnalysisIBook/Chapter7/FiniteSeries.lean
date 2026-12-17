/-
# Analysis I, Chapter 7: Series

Lean 4 companion for Chapter 7 of the undergraduate rewrite of Terence Tao's
*Analysis I* (4th ed., Springer, 2023). All declarations use Mathlib v4.36.0.
-/

import Mathlib

open Filter Finset
open scoped Topology

namespace AnalysisIBook.Chapter7

/-- Finite sum from `m` to `n` inclusive (Definition 7.1.1). -/
def finiteSeries (a : ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico m (n + 1), a i

/-- A finite series with `n < m` is `0` (Definition 7.1.1). -/
theorem finiteSeries_empty {a : ℕ → ℝ} {m n : ℕ} (h : n < m) :
    finiteSeries a m n = 0 := by
  unfold finiteSeries
  rw [Finset.Ico_eq_empty (Nat.not_lt.mpr (Nat.succ_le_of_lt h))]
  exact Finset.sum_empty

/-- Recursive step of a finite series (Definition 7.1.1). -/
theorem finiteSeries_succ {a : ℕ → ℝ} {m n : ℕ} (h : m ≤ n + 1) :
    finiteSeries a m (n + 1) = finiteSeries a m n + a (n + 1) := by
  unfold finiteSeries
  exact Finset.sum_Ico_succ_top h a

/-- Splitting a finite series at an index (Lemma 7.1.4(a)). -/
theorem finiteSeries_split {a : ℕ → ℝ} {m n p : ℕ} (hmn : m ≤ n)
    (hnp : n < p) :
    finiteSeries a m n + finiteSeries a (n + 1) p = finiteSeries a m p := by
  unfold finiteSeries
  exact Finset.sum_Ico_consecutive a (Nat.le_succ_of_le hmn)
    (Nat.succ_le_succ (Nat.le_of_lt hnp))

/-- Shifting the index of a finite series (Lemma 7.1.4(b)). -/
theorem finiteSeries_shift (a : ℕ → ℝ) (m n k : ℕ) :
    finiteSeries a m n =
      finiteSeries (fun j => a (j - k)) (m + k) (n + k) := by
  unfold finiteSeries
  have h := Finset.sum_Ico_add (fun j => a (j - k)) m (n + 1) k
  rw [Nat.add_right_comm n 1 k] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  -- Undo the shift in the index.
  exact congrArg a (Nat.add_sub_cancel_left k i).symm

/-- Sum of a sum of two sequences (Lemma 7.1.4(c)). -/
theorem finiteSeries_add (a b : ℕ → ℝ) (m n : ℕ) :
    finiteSeries (fun i => a i + b i) m n =
      finiteSeries a m n + finiteSeries b m n := by
  unfold finiteSeries
  exact Finset.sum_add_distrib

/-- Scalar multiple of a finite series (Lemma 7.1.4(d)). -/
theorem finiteSeries_const_mul (c : ℝ) (a : ℕ → ℝ) (m n : ℕ) :
    finiteSeries (fun i => c * a i) m n = c * finiteSeries a m n := by
  unfold finiteSeries
  exact (Finset.mul_sum _ _ _).symm

/-- Triangle inequality for a finite series (Lemma 7.1.4(e)). -/
theorem finiteSeries_abs_le (a : ℕ → ℝ) (m n : ℕ) :
    |finiteSeries a m n| ≤ finiteSeries (fun i => |a i|) m n := by
  unfold finiteSeries
  exact Finset.abs_sum_le_sum_abs a _

/-- Comparison test for a finite series (Lemma 7.1.4(f)). -/
theorem finiteSeries_le {a b : ℕ → ℝ} {m n : ℕ}
    (h : ∀ i ∈ Finset.Ico m (n + 1), a i ≤ b i) :
    finiteSeries a m n ≤ finiteSeries b m n := by
  unfold finiteSeries
  exact Finset.sum_le_sum h

end AnalysisIBook.Chapter7
