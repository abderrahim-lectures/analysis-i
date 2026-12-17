/-
# Analysis I, Chapter 8: Infinite Sets

Lean 4 companion for Chapter 8 of the undergraduate rewrite of Terence Tao's
*Analysis I* (4th ed., Springer, 2023). All declarations use Mathlib v4.36.0.
-/

import Mathlib

open Filter Finset
open scoped Topology

namespace AnalysisIBook.Chapter8

/-- Fubini's theorem for absolutely convergent double series (Theorem 8.2.2). -/
theorem fubini_tsum {f : ℕ → ℕ → ℝ}
    (hf : Summable (fun p : ℕ × ℕ => f p.1 p.2)) :
    (∑' n, ∑' m, f n m) = (∑' p : ℕ × ℕ, f p.1 p.2) ∧
      (∑' p : ℕ × ℕ, f p.1 p.2) = ∑' m, ∑' n, f n m := by
  constructor
  · exact (Summable.tsum_prod hf).symm
  · exact (Summable.tsum_prod hf).trans (Summable.tsum_comm hf).symm

/-- An absolutely convergent series on a set has countable support
(Lemma 8.2.5). -/
theorem summable_support_countable {X : Type*} {f : X → ℝ} (hf : Summable f) :
    (Function.support f).Countable :=
  hf.countable_support

end AnalysisIBook.Chapter8
