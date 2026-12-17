import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Analysis I — Chapter 3, Lean companion: Sets

Lean 4 declarations for Chapter 3, Set Theory, of the undergraduate rewrite
of Terence Tao's *Analysis I* (4th ed., Springer, 2023).
-/

namespace AnalysisIBook.Chapter3

-- Proposition 3.1.17: the subset relation is transitive.
/-- If `A ⊆ B` and `B ⊆ C`, then `A ⊆ C`. -/
theorem subset_trans {α : Type*} {A B C : Set α}
    (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  intro x hx
  exact hBC (hAB hx)

-- Proposition 3.1.17: two sets with each inside the other are equal.
/-- If `A ⊆ B` and `B ⊆ A`, then `A = B`. -/
theorem subset_antisymm {α : Type*} {A B : Set α}
    (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B :=
  Set.Subset.antisymm hAB hBA

-- Lemma 3.1.12: basic laws of union with the empty set.
/-- Union is idempotent, has `∅` as identity, and is commutative
and associative. -/
theorem union_laws {α : Type*} (A B C : Set α) :
    A ∪ A = A ∧ A ∪ ∅ = A ∧ ∅ ∪ A = A ∧
      A ∪ B = B ∪ A ∧ (A ∪ B) ∪ C = A ∪ (B ∪ C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Set.union_self A
  · exact Set.union_empty A
  · exact Set.empty_union A
  · exact Set.union_comm A B
  · exact Set.union_assoc A B C

-- Proposition 3.1.27: the two De Morgan laws for set difference.
/-- For sets `X`, `A` and `B`, the complement in `X` of a union is the
intersection of the complements, and dually for intersections. -/
theorem de_morgan_laws {α : Type*} (X A B : Set α) :
    X \ (A ∪ B) = (X \ A) ∩ (X \ B) ∧
      X \ (A ∩ B) = (X \ A) ∪ (X \ B) := by
  classical
  constructor
  · ext x
    constructor
    · intro hx
      exact ⟨⟨hx.1, fun hA => hx.2 (Or.inl hA)⟩,
        ⟨hx.1, fun hB => hx.2 (Or.inr hB)⟩⟩
    · intro hx
      exact ⟨hx.1.1, fun h => h.elim hx.1.2 hx.2.2⟩
  · ext x
    constructor
    · intro hx
      by_cases hA : x ∈ A
      · exact Or.inr ⟨hx.1, fun hB => hx.2 ⟨hA, hB⟩⟩
      · exact Or.inl ⟨hx.1, hA⟩
    · intro hx
      rcases hx with ⟨hx, hA⟩ | ⟨hx, hB⟩
      · exact ⟨hx, fun hAB => hA hAB.1⟩
      · exact ⟨hx, fun hAB => hB hAB.2⟩

-- Exercise 3.4.11: De Morgan laws for arbitrary families of sets.
/-- For a non-empty index type `ι` and subsets `A i` of `α`, the
complement in `X` of a union is the intersection of the complements,
and dually for intersections. -/
theorem iUnion_de_morgan {α ι : Type*} [Nonempty ι] (X : Set α)
    (A : ι → Set α) :
    X \ (⋃ i, A i) = ⋂ i, X \ A i ∧
      X \ (⋂ i, A i) = ⋃ i, X \ A i :=
  ⟨Set.sdiff_iUnion X A, Set.sdiff_iInter X A⟩

end AnalysisIBook.Chapter3
