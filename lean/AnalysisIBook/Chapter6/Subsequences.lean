import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.EReal.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Order.Basic
import AnalysisIBook.Chapter6.Convergence

/-!
# Analysis I — Chapter 6, Lean companion: subsequences

Convergence of subsequences, the subsequence criterion for convergence, and
the Bolzano--Weierstrass theorem.
-/

open Filter
open scoped Topology

namespace AnalysisIBook.Chapter6

/-- A tail of a convergent sequence converges to the same limit
(Proposition 6.6.5, direct implication). -/
theorem subsequence_limit {a : ℕ → ℝ} {L : ℝ} (ha : ConvergesTo a L)
    {f : ℕ → ℕ} (hf : StrictMono f) : ConvergesTo (a ∘ f) L := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, ?_⟩
  intro n hn
  -- A strictly increasing map satisfies n ≤ f n.
  have hnf : n ≤ f n := hf.id_le n
  exact hN (f n) (le_trans hn hnf)

/-- A sequence converges to L if and only if every subsequence
converges to L (Proposition 6.6.5). -/
theorem convergesTo_iff_subsequences {a : ℕ → ℝ} {L : ℝ} :
    ConvergesTo a L ↔
      ∀ f : ℕ → ℕ, StrictMono f → ConvergesTo (a ∘ f) L := by
  constructor
  · intro ha f hf
    exact subsequence_limit ha hf
  · intro h
    -- The identity map is strictly increasing.
    exact h id strictMono_id

/-- The Bolzano--Weierstrass theorem (Theorem 6.6.8). -/
theorem bolzano_weierstrass {a : ℕ → ℝ} {M : ℝ} (_hM : 0 < M)
    (ha : ∀ n : ℕ, |a n| ≤ M) :
    ∃ L : ℝ, ∃ f : ℕ → ℕ, StrictMono f ∧ ConvergesTo (a ∘ f) L := by
  -- All terms lie in the compact interval [-M, M].
  have hmem : ∀ n : ℕ, a n ∈ Set.Icc (-M) M := by
    intro n
    have h := (abs_le.mp (ha n))
    exact ⟨h.1, h.2⟩
  obtain ⟨L, _, f, hf, hconv⟩ := isCompact_Icc.tendsto_subseq hmem
  exact ⟨L, f, hf, (convergesTo_iff_tendsto).mpr hconv⟩

end AnalysisIBook.Chapter6
