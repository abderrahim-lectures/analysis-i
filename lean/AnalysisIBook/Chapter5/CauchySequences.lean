import Mathlib.Data.Rat.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic

/-!
# Analysis I — Chapter 5, Lean companion: Cauchy sequences of rationals

Definitions of ε-steadiness, Cauchy sequences and bounded sequences of
rationals, with their basic properties.
-/

namespace AnalysisIBook.Chapter5

/-- Definition (ε-steadiness). -/
def EpsilonSteady (N : ℕ) (ε : ℚ) (a : ℕ → ℚ) : Prop :=
  ∀ j k : ℕ, N ≤ j → N ≤ k → |a j - a k| ≤ ε

/-- Definition (eventual ε-steadiness). -/
def EventuallyEpsilonSteady (ε : ℚ) (a : ℕ → ℚ) : Prop :=
  ∃ N : ℕ, EpsilonSteady N ε a

/-- Definition (Cauchy sequences of rationals). -/
def CauchySeqRat (a : ℕ → ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → EventuallyEpsilonSteady ε a

/-- Definition (bounded sequence). -/
def BoundedSeqRat (a : ℕ → ℚ) : Prop :=
  ∃ M : ℚ, 0 ≤ M ∧ ∀ n : ℕ, |a n| ≤ M

/-- Proposition (sum of Cauchy sequences is Cauchy). -/
theorem sum_cauchy {a b : ℕ → ℚ} (ha : CauchySeqRat a) (hb : CauchySeqRat b) :
    CauchySeqRat (fun n => a n + b n) := by
  intro ε hε
  -- Apply each Cauchy property with the smaller bound ε / 2.
  obtain ⟨N1, h1⟩ := ha (ε / 2) (by positivity)
  obtain ⟨N2, h2⟩ := hb (ε / 2) (by positivity)
  -- Use the larger of the two thresholds.
  refine ⟨max N1 N2, ?_⟩
  intro j k hj hk
  have hj1 : N1 ≤ j := le_trans (le_max_left _ _) hj
  have hk1 : N1 ≤ k := le_trans (le_max_left _ _) hk
  have hj2 : N2 ≤ j := le_trans (le_max_right _ _) hj
  have hk2 : N2 ≤ k := le_trans (le_max_right _ _) hk
  have hajk : |a j - a k| ≤ ε / 2 := h1 j k hj1 hk1
  have hbjk : |b j - b k| ≤ ε / 2 := h2 j k hj2 hk2
  calc
    |(a j + b j) - (a k + b k)|
        = |(a j - a k) + (b j - b k)| := by ring_nf
    _ ≤ |a j - a k| + |b j - b k| := abs_add_le _ _
    _ ≤ ε := by linarith

/-- Proposition (1/n is a Cauchy sequence). -/
theorem cauchy_one_div_nat :
    CauchySeqRat (fun n : ℕ => (1 : ℚ) / ((n : ℚ) + 1)) := by
  intro ε hε
  -- Pick N with N > 1 / ε.
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℚ) / ε)
  refine ⟨N, ?_⟩
  intro j k hj hk
  -- The value at index N is already below ε.
  have hNlt : (1 : ℚ) / ((N : ℚ) + 1) < ε := by
    have h1 : (1 : ℚ) < (N : ℚ) * ε := by
      have := (div_lt_iff₀ hε).mp hN
      simpa [mul_comm] using this
    have hstep : (N : ℚ) * ε < ((N : ℚ) + 1) * ε := by
      nlinarith
    have h2 : (1 : ℚ) < ε * ((N : ℚ) + 1) := by
      have h2' : (1 : ℚ) < ((N : ℚ) + 1) * ε := lt_trans h1 hstep
      simpa [mul_comm] using h2'
    exact (div_lt_iff₀ (by positivity : (0 : ℚ) < (N : ℚ) + 1)).mpr h2
  -- Both terms are at most the term at index N.
  have hjle : (1 : ℚ) / ((j : ℚ) + 1) ≤ 1 / ((N : ℚ) + 1) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast Nat.succ_le_succ hj
  have hkle : (1 : ℚ) / ((k : ℚ) + 1) ≤ 1 / ((N : ℚ) + 1) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast Nat.succ_le_succ hk
  -- Bound the difference in each direction, then use the absolute value.
  have hdiff1 : (1 : ℚ) / ((j : ℚ) + 1) - 1 / ((k : ℚ) + 1) ≤ 1 / ((N : ℚ) + 1) := by
    have hpos : (0 : ℚ) ≤ 1 / ((k : ℚ) + 1) := by positivity
    exact le_trans (sub_le_self _ hpos) hjle
  have hdiff2 : (1 : ℚ) / ((k : ℚ) + 1) - 1 / ((j : ℚ) + 1) ≤ 1 / ((N : ℚ) + 1) := by
    have hpos : (0 : ℚ) ≤ 1 / ((j : ℚ) + 1) := by positivity
    exact le_trans (sub_le_self _ hpos) hkle
  have habs : |(1 : ℚ) / ((j : ℚ) + 1) - 1 / ((k : ℚ) + 1)| ≤ 1 / ((N : ℚ) + 1) :=
    abs_sub_le_iff.mpr ⟨hdiff1, hdiff2⟩
  exact le_trans habs (le_of_lt hNlt)

/-- Lemma (every finite sequence is bounded). -/
theorem finite_bounded (N : ℕ) (a : ℕ → ℚ) :
    ∃ M : ℚ, 0 ≤ M ∧ ∀ n < N, |a n| ≤ M := by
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

/-- Lemma (Cauchy sequences are bounded). -/
theorem cauchy_bounded {a : ℕ → ℚ} (ha : CauchySeqRat a) : BoundedSeqRat a := by
  obtain ⟨N, hN⟩ := ha 1 (by norm_num)
  obtain ⟨M, hM0, hM⟩ := finite_bounded N a
  -- From index N on, the sequence is at most |a N| + 1 in absolute value.
  have hTail : ∀ n ≥ N, |a n| ≤ |a N| + 1 := by
    intro n hn
    have hclose : |a n - a N| ≤ 1 := hN n N hn (le_refl N)
    calc
      |a n| = |(a n - a N) + a N| := by rw [sub_add_cancel]
      _ ≤ |a n - a N| + |a N| := abs_add_le _ _
      _ ≤ 1 + |a N| := by linarith
      _ = |a N| + 1 := by ring
  refine ⟨max M (|a N| + 1), ?_, ?_⟩
  · have h1 : (0 : ℚ) ≤ M := hM0
    have h2 : (0 : ℚ) ≤ |a N| + 1 := by
      have := abs_nonneg (a N)
      linarith
    exact le_trans h1 (le_max_left _ _)
  · intro n
    by_cases hn : n < N
    · exact le_trans (hM n hn) (le_max_left _ _)
    · push Not at hn
      exact le_trans (hTail n hn) (le_max_right _ _)

end AnalysisIBook.Chapter5
