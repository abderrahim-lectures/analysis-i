import Mathlib.Data.Rat.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic
import AnalysisIBook.Chapter5.CauchySequences

/-!
# Analysis I — Chapter 5, Lean companion: equivalent sequences

Eventual ε-closeness and equivalence of sequences of rationals. Equivalence
of sequences is an equivalence relation and preserves the Cauchy property.
-/

namespace AnalysisIBook.Chapter5

/-- Definition (eventual ε-closeness). -/
def EventuallyEpsilonClose (a b : ℕ → ℚ) (ε : ℚ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |a n - b n| ≤ ε

/-- Definition (equivalent sequences). -/
def EquivalentSeq (a b : ℕ → ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → EventuallyEpsilonClose a b ε

/-- Proposition (equality of formal limits is an equivalence relation). -/
theorem equivalentSeq_refl (a : ℕ → ℚ) : EquivalentSeq a a := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro n hn
  -- The difference of two equal terms is zero.
  have h : a n - a n = 0 := sub_self (a n)
  rw [h, abs_zero]
  exact le_of_lt hε

/-- Symmetry of equivalence of sequences. -/
theorem equivalentSeq_symm {a b : ℕ → ℚ} (hab : EquivalentSeq a b) :
    EquivalentSeq b a := by
  intro ε hε
  obtain ⟨N, hN⟩ := hab ε hε
  refine ⟨N, ?_⟩
  intro n hn
  rw [abs_sub_comm]
  exact hN n hn

/-- Transitivity of equivalence of sequences. -/
theorem equivalentSeq_trans {a b c : ℕ → ℚ}
    (hab : EquivalentSeq a b) (hbc : EquivalentSeq b c) :
    EquivalentSeq a c := by
  intro ε hε
  -- Split the error into two parts of size ε / 3.
  obtain ⟨N1, h1⟩ := hab (ε / 3) (by positivity)
  obtain ⟨N2, h2⟩ := hbc (ε / 3) (by positivity)
  refine ⟨max N1 N2, ?_⟩
  intro n hn
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  have h1n : |a n - b n| ≤ ε / 3 := h1 n hn1
  have h2n : |b n - c n| ≤ ε / 3 := h2 n hn2
  calc
    |a n - c n| = |(a n - b n) + (b n - c n)| := by rw [sub_add_sub_cancel]
    _ ≤ |a n - b n| + |b n - c n| := abs_add_le _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add h1n h2n
    _ ≤ ε := by linarith

/-- Equivalence of sequences is an equivalence relation. -/
theorem equivalentSeq_equivalence : Equivalence EquivalentSeq where
  refl := equivalentSeq_refl
  symm := equivalentSeq_symm
  trans := equivalentSeq_trans

/-- Exercise (equivalence preserves the Cauchy property). -/
theorem equivalent_preserves_cauchy {a b : ℕ → ℚ} (hab : EquivalentSeq a b) :
    CauchySeqRat a ↔ CauchySeqRat b := by
  -- One direction first: equivalent sequences share the Cauchy property.
  have key : ∀ {u v : ℕ → ℚ}, EquivalentSeq u v →
      CauchySeqRat u → CauchySeqRat v := by
    intro u v huv hu ε hε
    obtain ⟨N1, h1⟩ := hu (ε / 3) (by positivity)
    obtain ⟨N2, h2⟩ := huv (ε / 3) (by positivity)
    refine ⟨max N1 N2, ?_⟩
    intro j k hj hk
    have hj1 : N1 ≤ j := le_trans (le_max_left _ _) hj
    have hk1 : N1 ≤ k := le_trans (le_max_left _ _) hk
    have hj2 : N2 ≤ j := le_trans (le_max_right _ _) hj
    have hk2 : N2 ≤ k := le_trans (le_max_right _ _) hk
    have h1jk : |u j - u k| ≤ ε / 3 := h1 j k hj1 hk1
    have h2j : |u j - v j| ≤ ε / 3 := h2 j hj2
    have h2k : |u k - v k| ≤ ε / 3 := h2 k hk2
    -- Insert u j and u k between v j and v k, then use the triangle inequality.
    calc
      |v j - v k| = |(v j - u j) + (u j - u k) + (u k - v k)| := by ring_nf
      _ ≤ |(v j - u j) + (u j - u k)| + |u k - v k| := abs_add_le _ _
      _ ≤ |v j - u j| + |u j - u k| + |u k - v k| := by
            have h := abs_add_le (v j - u j) (u j - u k)
            linarith
      _ = |u j - v j| + |u j - u k| + |u k - v k| := by
            rw [abs_sub_comm (v j) (u j)]
      _ ≤ ε := by linarith
  exact ⟨key hab, key (equivalentSeq_symm hab)⟩

end AnalysisIBook.Chapter5
