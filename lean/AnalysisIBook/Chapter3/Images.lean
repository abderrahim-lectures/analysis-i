import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Analysis I — Chapter 3, Lean companion: Images

Lean 4 declarations for Chapter 3, Set Theory, of the undergraduate rewrite
of Terence Tao's *Analysis I* (4th ed., Springer, 2023).
-/

namespace AnalysisIBook.Chapter3

-- Exercise 3.4.3: forward image preserves unions.
/-- For any function `f` and sets `A` and `B`, the image of `A ∪ B` is
the union of the images. -/
theorem image_union {α β : Type*} (f : α → β) (A B : Set α) :
    f '' (A ∪ B) = f '' A ∪ f '' B :=
  Set.image_union f A B

-- Exercise 3.4.3: image of an intersection lies inside the intersection
-- of the images.
/-- For any function `f`, the image of `A ∩ B` is a subset of
`f '' A ∩ f '' B`. -/
theorem image_inter_subset {α β : Type*} (f : α → β) (A B : Set α) :
    f '' (A ∩ B) ⊆ f '' A ∩ f '' B := by
  rintro y ⟨x, ⟨hA, hB⟩, rfl⟩
  exact ⟨⟨x, hA, rfl⟩, ⟨x, hB, rfl⟩⟩

-- Exercise 3.4.4: inverse image preserves unions, intersections and
-- differences.
/-- For any function `f` and sets `U` and `V`, the inverse image of a
union, an intersection or a difference is the union, intersection or
difference of the inverse images. -/
theorem preimage_operations {α β : Type*} (f : α → β) (U V : Set β) :
    f ⁻¹' (U ∪ V) = f ⁻¹' U ∪ f ⁻¹' V ∧
      f ⁻¹' (U ∩ V) = f ⁻¹' U ∩ f ⁻¹' V ∧
      f ⁻¹' (U \ V) = f ⁻¹' U \ f ⁻¹' V := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    exact Iff.rfl
  · ext x
    exact Iff.rfl
  · ext x
    exact Iff.rfl

-- Exercise 3.4.5: injective functions and inverse images of images.
/-- A function `f : α → β` is injective if and only if
`f ⁻¹' (f '' S) = S` for every subset `S` of `α`. -/
theorem preimage_image_eq_iff {α β : Type*} (f : α → β) :
    (∀ S : Set α, f ⁻¹' (f '' S) = S) ↔ Function.Injective f := by
  constructor
  · intro h x y hxy
    have hy : y ∈ f ⁻¹' (f '' ({x} : Set α)) := by
      change f y ∈ f '' ({x} : Set α)
      rw [← hxy]
      exact ⟨x, rfl, rfl⟩
    rw [h ({x} : Set α)] at hy
    exact (Set.mem_singleton_iff.mp hy).symm
  · intro hf S
    exact Set.preimage_image_eq S hf

end AnalysisIBook.Chapter3
