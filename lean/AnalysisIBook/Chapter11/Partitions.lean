import Mathlib
import AnalysisIBook.Chapter11.BoundedIntervals

/-!
# Analysis I, Chapter 11 — The Riemann Integral: Partitions

Partitions of a bounded interval, refinement, and common refinements.
-/

open Set
open scoped Classical

namespace AnalysisIBook.Chapter11

noncomputable section

/-- Definition 11.1.10: a partition of a bounded interval is a finite set of
bounded subintervals such that every point lies in exactly one piece. -/
def IsPartition (I : Set ℝ) (P : Finset (Set ℝ)) : Prop :=
  (∀ J ∈ P, IsBoundedInterval J ∧ J ⊆ I) ∧
  ∀ x ∈ I, ∃! J, J ∈ P ∧ x ∈ J

/-- Definition 11.1.14: a partition is finer than another when every piece of
the first lies in a piece of the second. -/
def IsFiner (P Q : Finset (Set ℝ)) : Prop :=
  ∀ J ∈ P, ∃ K ∈ Q, J ⊆ K

/-- The fineness relation is transitive. -/
theorem isFiner_trans {P Q R : Finset (Set ℝ)} (hPQ : IsFiner P Q)
    (hQR : IsFiner Q R) : IsFiner P R := by
  intro J hJ
  -- Compose the containing pieces through Q.
  obtain ⟨K, hKQ, hJK⟩ := hPQ J hJ
  obtain ⟨L, hLR, hKL⟩ := hQR K hKQ
  exact ⟨L, hLR, subset_trans hJK hKL⟩

/-- Definition 11.1.16: the common refinement `P # Q` consists of all
intersections of a piece of `P` with a piece of `Q`. -/
def commonRefinement (P Q : Finset (Set ℝ)) : Finset (Set ℝ) :=
  (P.product Q).image (fun p => p.1 ∩ p.2)

/-- Membership in the common refinement: a set lies in `P # Q` exactly when it
is an intersection of a piece of `P` and a piece of `Q`. -/
theorem commonRefinement_mem {P Q : Finset (Set ℝ)} {L : Set ℝ} :
    L ∈ commonRefinement P Q ↔ ∃ K ∈ P, ∃ J ∈ Q, L = K ∩ J := by
  classical
  rw [commonRefinement, Finset.mem_image]
  -- The image of the product holds exactly the pairwise intersections.
  constructor
  · rintro ⟨⟨K, J⟩, hp, rfl⟩
    have hp := Finset.mem_product.mp hp
    exact ⟨K, hp.1, J, hp.2, rfl⟩
  · rintro ⟨K, hK, J, hJ, rfl⟩
    exact ⟨(K, J), by simp [hK, hJ], rfl⟩

/-- Lemma 11.1.18: the common refinement of two partitions is a partition. -/
theorem commonRefinement_isPartition {I : Set ℝ} {P Q : Finset (Set ℝ)}
    (hP : IsPartition I P) (hQ : IsPartition I Q) :
    IsPartition I (commonRefinement P Q) := by
  classical
  constructor
  · -- Each piece K ∩ J is bounded and lies inside I.
    intro L hL
    obtain ⟨K, hKP, J, hJQ, rfl⟩ := commonRefinement_mem.mp hL
    exact ⟨isBoundedInterval_inter (hP.1 K hKP).1 (hQ.1 J hJQ).1,
      fun x hx => (hP.1 K hKP).2 hx.1⟩
  · -- A point x lies in a unique piece of P and a unique piece of Q.
    intro x hx
    obtain ⟨K, ⟨hKP, hKx⟩, hKuniq⟩ := hP.2 x hx
    obtain ⟨J, ⟨hJQ, hJx⟩, hJuniq⟩ := hQ.2 x hx
    refine ⟨K ∩ J, ⟨?_, ⟨hKx, hJx⟩⟩, ?_⟩
    · rw [commonRefinement_mem]
      exact ⟨K, hKP, J, hJQ, rfl⟩
    · intro L hL
      -- Any piece containing x must equal K ∩ J by uniqueness.
      obtain ⟨K', hK'P, J', hJ'Q, rfl⟩ := commonRefinement_mem.mp hL.1
      have hK'x : x ∈ K' := hL.2.1
      have hJ'x : x ∈ J' := hL.2.2
      rw [hKuniq K' ⟨hK'P, hK'x⟩, hJuniq J' ⟨hJ'Q, hJ'x⟩]

/-- Lemma 11.1.18: the common refinement is finer than both partitions. -/
theorem commonRefinement_isFiner {P Q : Finset (Set ℝ)} :
    IsFiner (commonRefinement P Q) P ∧ IsFiner (commonRefinement P Q) Q := by
  constructor
  · -- Each intersection lies inside its first factor.
    intro L hL
    obtain ⟨K, hKP, J, hJQ, rfl⟩ := commonRefinement_mem.mp hL
    exact ⟨K, hKP, inter_subset_left⟩
  · -- Each intersection also lies inside its second factor.
    intro L hL
    obtain ⟨K, hKP, J, hJQ, rfl⟩ := commonRefinement_mem.mp hL
    exact ⟨J, hJQ, inter_subset_right⟩

end

end AnalysisIBook.Chapter11
