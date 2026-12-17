import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Analysis I — Chapter 3, Lean companion: Functions

Lean 4 declarations for Chapter 3, Set Theory, of the undergraduate rewrite
of Terence Tao's *Analysis I* (4th ed., Springer, 2023).
-/

namespace AnalysisIBook.Chapter3

-- Lemma 3.3.15: composition of functions is associative.
/-- For functions `f`, `g` and `h` with matching domains, we have
`(f ∘ g) ∘ h = f ∘ (g ∘ h)`. -/
theorem comp_assoc {α β γ δ : Type*} (f : γ → δ) (g : β → γ)
    (h : α → β) : (f ∘ g) ∘ h = f ∘ (g ∘ h) := by
  funext x
  rfl

-- Exercise 3.3.2: a composition of two one-to-one functions is one-to-one.
/-- If `f : α → β` and `g : β → γ` are injective, then `g ∘ f` is
injective. -/
theorem injective_comp {α β γ : Type*} {f : α → β} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) :=
  Function.Injective.comp hg hf

-- Exercise 3.3.2: a composition of two onto functions is onto.
/-- If `f : α → β` and `g : β → γ` are surjective, then `g ∘ f` is
surjective. -/
theorem surjective_comp {α β γ : Type*} {f : α → β} {g : β → γ}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (g ∘ f) :=
  Function.Surjective.comp hg hf

-- Exercise 3.3.6: a bijective function has a two-sided inverse.
/-- Every bijective function `f : α → β` has a map `g : β → α` with
`g (f x) = x` and `f (g y) = y`. -/
theorem bijective_has_inverse {α β : Type*} {f : α → β}
    (hf : Function.Bijective f) :
    ∃ g : β → α, (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  rcases Function.bijective_iff_has_inverse.mp hf with ⟨g, hg⟩
  exact ⟨g, hg.1, hg.2⟩

-- Example 3.3.11: there is only one function from the empty set.
/-- Any two functions `Empty → α` are equal. -/
theorem empty_function_unique {α : Type*} (f g : Empty → α) : f = g := by
  funext x
  exact x.elim

-- Example 3.4.4: a function is onto exactly when its range is the whole
-- target set.
/-- A function `f : α → β` is surjective if and only if its range is
`Set.univ`. -/
theorem range_eq_univ_iff {α β : Type*} (f : α → β) :
    Set.range f = Set.univ ↔ Function.Surjective f :=
  Set.range_eq_univ

end AnalysisIBook.Chapter3
