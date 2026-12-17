import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Analysis I — Chapter 3, Lean companion: Cardinality

Lean 4 declarations for Chapter 3, Set Theory, of the undergraduate rewrite
of Terence Tao's *Analysis I* (4th ed., Springer, 2023).
-/

namespace AnalysisIBook.Chapter3

-- Lemma 3.5.11: finite choice picks one element from each of finitely many
-- non-empty sets.
/-- For any finite family of non-empty types, there is a choice function. -/
theorem finite_choice {n : ℕ} {X : Fin n → Type*}
    (h : ∀ i, Nonempty (X i)) : Nonempty (∀ i, X i) := by
  classical
  exact ⟨fun i => Classical.choice (h i)⟩

-- Proposition 3.6.14(e): the product of two finite sets has size the product
-- of the sizes.
/-- For finite types `α` and `β`, the number of pairs in `α × β` is the
product of the two sizes. -/
theorem card_prod (α β : Type*) [Fintype α] [Fintype β] :
    Fintype.card (α × β) = Fintype.card α * Fintype.card β :=
  Fintype.card_prod α β

-- Proposition 3.6.14(f): the set of functions from X to Y has
-- #(Y)^(#(X)) elements.
/-- For finite types `α` and `β`, the number of functions `α → β` is
`#(β) ^ #(α)`. -/
theorem card_fun (α β : Type*) [DecidableEq α] [Fintype α] [Fintype β] :
    Fintype.card (α → β) = Fintype.card β ^ Fintype.card α :=
  Fintype.card_fun

-- Remark 3.4.11: a finite set with n elements has 2^n subsets.
/-- For a finite type `α`, the power set of `α` has `2 ^ #(α)`
elements. -/
theorem card_power_set (α : Type*) [Fintype α] :
    Fintype.card (Set α) = 2 ^ Fintype.card α :=
  Fintype.card_set

end AnalysisIBook.Chapter3
