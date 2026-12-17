import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.EReal.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Order.Basic

/-!
# Analysis I — Chapter 6, Lean companion: convergence of sequences

Lean 4 companion for Chapter 6 of the undergraduate rewrite of Terence Tao's
*Analysis I* (4th ed., Springer, 2023). This file covers the definitions of
convergence, Cauchy sequences and boundedness, their first properties, and
the comparison with the Mathlib filter definition.
-/

open Filter
open scoped Topology

namespace AnalysisIBook.Chapter6

/-- Two real numbers are ε-close when their distance is at most ε
(Definition 6.1.2). -/
def EpsilonClose (x y ε : ℝ) : Prop :=
  |x - y| ≤ ε

/-- A sequence of real numbers converges to L when it is eventually
ε-close to L for every ε > 0 (Definition 6.1.5). -/
def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |a n - L| ≤ ε

/-- A sequence of real numbers is Cauchy when it is eventually
ε-steady for every ε > 0 (Definition 6.1.3). -/
def CauchySeqReal (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k → |a j - a k| ≤ ε

/-- A sequence of real numbers is bounded by M when |a n| ≤ M for all
n (Definition 6.1.16). -/
def BoundedSeq (a : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, |a n| ≤ M

/-- Convergence in the sense of Definition 6.1.5 agrees with the
Mathlib filter definition. -/
theorem convergesTo_iff_tendsto {a : ℕ → ℝ} {L : ℝ} :
    ConvergesTo a L ↔ Tendsto a atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    -- Use ε / 2 to get a strict inequality for the metric.
    obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
    refine ⟨N, ?_⟩
    intro n hn
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hN n hn) (by linarith)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro n hn
    have hdist : dist (a n) L < ε := hN n hn
    rw [Real.dist_eq] at hdist
    exact le_of_lt hdist

/-- Limits are unique (Proposition 6.1.7). -/
theorem limits_unique {a : ℕ → ℝ} {L L' : ℝ}
    (hL : ConvergesTo a L) (hL' : ConvergesTo a L') : L = L' := by
  by_contra hne
  have hpos : 0 < |L - L'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  -- Take ε = |L - L'| / 3 and read the sequence far enough out.
  let ε := |L - L'| / 3
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := hL ε hε
  obtain ⟨M, hM⟩ := hL' ε hε
  let n := max N M
  have hnN : N ≤ n := le_max_left _ _
  have hnM : M ≤ n := le_max_right _ _
  have h1 : |a n - L| ≤ ε := hN n hnN
  have h2 : |a n - L'| ≤ ε := hM n hnM
  have htri : |L - L'| ≤ |L - a n| + |a n - L'| := by
    calc
      |L - L'| = |(L - a n) + (a n - L')| := by ring_nf
      _ ≤ |L - a n| + |a n - L'| := abs_add_le _ _
  have hsym : |L - a n| = |a n - L| := abs_sub_comm _ _
  rw [hsym] at htri
  -- The triangle inequality bounds |L - L'| by 2ε = 2/3 |L - L'|.
  have h2ε : |L - L'| ≤ 2 * ε := by linarith
  have hval : 2 * ε = 2 * |L - L'| / 3 := by
    dsimp [ε]
    ring
  linarith

/-- The sequence 1/(n+1) converges to 0 (Proposition 6.1.11). -/
theorem one_div_nat_tendsto_zero :
    ConvergesTo (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) 0 := by
  intro ε hε
  -- Pick N with N > 1 / ε.
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  have hNpos : 0 < (N : ℝ) + 1 := by positivity
  have hden : 0 < (n : ℝ) + 1 := by positivity
  -- The denominator grows, so the term is at most the term at index N.
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    apply one_div_le_one_div_of_le
    · exact hNpos
    · exact_mod_cast Nat.succ_le_succ hn
  have hlt : 1 / ((N : ℝ) + 1) < ε := by
    have h1 : (1 : ℝ) < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN
      simpa [mul_comm] using this
    have h2 : (1 : ℝ) < ε * ((N : ℝ) + 1) := by nlinarith
    exact (div_lt_iff₀ hNpos).mpr h2
  have habs : |(1 : ℝ) / ((n : ℝ) + 1) - 0| = 1 / ((n : ℝ) + 1) := by
    rw [sub_zero, abs_of_nonneg]
    positivity
  rw [habs]
  exact le_of_lt (lt_of_le_of_lt hle hlt)

/-- Every convergent sequence is Cauchy (Proposition 6.1.12). -/
theorem convergent_isCauchy {a : ℕ → ℝ} {L : ℝ}
    (h : ConvergesTo a L) : CauchySeqReal a := by
  intro ε hε
  -- Apply convergence with the smaller bound ε / 2.
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro j k hj hk
  have hj' : |a j - L| ≤ ε / 2 := hN j hj
  have hk' : |a k - L| ≤ ε / 2 := hN k hk
  -- Insert L between a j and a k, then use the triangle inequality.
  have htri : |a j - a k| ≤ |a j - L| + |L - a k| := by
    calc
      |a j - a k| = |(a j - L) + (L - a k)| := by ring_nf
      _ ≤ |a j - L| + |L - a k| := abs_add_le _ _
  have hLk : |L - a k| = |a k - L| := abs_sub_comm _ _
  rw [hLk] at htri
  linarith

/-- Every finite sequence of reals is bounded. -/
theorem finite_bounded (N : ℕ) (a : ℕ → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n < N, |a n| ≤ M := by
  induction N with
  | zero =>
      exact ⟨0, le_refl 0, by intro n hn; exact absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
      obtain ⟨M, hM0, hM⟩ := ih
      -- Take the larger of the old bound and |a N|.
      refine ⟨max M |a N|, le_trans hM0 (le_max_left _ _), ?_⟩
      intro n hn
      have hle : n ≤ N := Nat.lt_succ_iff.mp hn
      rcases lt_or_eq_of_le hle with h | h
      · exact le_trans (hM n h) (le_max_left _ _)
      · rw [h]
        exact le_max_right _ _

/-- Every convergent sequence of reals is bounded (Corollary 6.1.17). -/
theorem bounded_of_convergent {a : ℕ → ℝ} {L : ℝ}
    (h : ConvergesTo a L) : BoundedSeq a := by
  obtain ⟨N, hN⟩ := h 1 (by norm_num)
  obtain ⟨M, hM0, hM⟩ := finite_bounded N a
  -- From index N on, the sequence is at most |L| + 1 in absolute value.
  have hTail : ∀ n ≥ N, |a n| ≤ |L| + 1 := by
    intro n hn
    have hclose : |a n - L| ≤ 1 := hN n hn
    calc
      |a n| = |(a n - L) + L| := by ring_nf
      _ ≤ |a n - L| + |L| := abs_add_le _ _
      _ ≤ 1 + |L| := by linarith
      _ = |L| + 1 := by ring
  refine ⟨max M (|L| + 1), ?_, ?_⟩
  · have h2 : (0 : ℝ) < |L| + 1 := by
      have := abs_nonneg L
      linarith
    exact lt_of_lt_of_le h2 (le_max_right _ _)
  · intro n
    by_cases hn : n < N
    · exact le_trans (hM n hn) (le_max_left _ _)
    · push Not at hn
      exact le_trans (hTail n hn) (le_max_right _ _)

end AnalysisIBook.Chapter6
