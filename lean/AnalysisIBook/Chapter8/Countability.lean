/-
# Analysis I, Chapter 8: Infinite Sets

Lean 4 companion for Chapter 8 of the undergraduate rewrite of Terence Tao's
*Analysis I* (4th ed., Springer, 2023). All declarations use Mathlib v4.36.0.
-/

import Mathlib

open Filter Finset
open scoped Topology

namespace AnalysisIBook.Chapter8

/-- A set is countably infinite when it has the same size as `ℕ`
(Definition 8.1.1). -/
def CountablyInfinite (X : Type*) : Prop := Nonempty (ℕ ≃ X)

/-- A set is at most countable when it is countable in Mathlib. The theorem
`atMostCountable_iff_finite_or_countablyInfinite` connects this with
Definition 8.1.1. -/
def AtMostCountable (X : Type*) : Prop := Countable X

/-- A set is uncountable when it is infinite and not countably infinite
(Definition 8.1.1). -/
def IsUncountable (X : Type*) : Prop := Infinite X ∧ ¬ CountablyInfinite X

/-- Every non-empty set of natural numbers has a minimum
(Proposition 8.1.4). -/
theorem wellOrderingPrinciple {S : Set ℕ} (hS : S.Nonempty) :
    ∃ n ∈ S, ∀ m ∈ S, n ≤ m := by
  classical
  obtain ⟨n, hn⟩ := hS
  -- Search only among the members of `S` that are at most `n`.
  let p : ℕ → Prop := fun k => k ∈ S ∧ k ≤ n
  have hp : ∃ k, p k := ⟨n, hn, le_refl n⟩
  refine ⟨Nat.find hp, (Nat.find_spec hp).1, ?_⟩
  intro m hm
  by_contra hlt
  have hlt' : m < Nat.find hp := Nat.lt_of_not_le hlt
  have hpm : p m := ⟨hm, le_trans (Nat.le_of_lt hlt') (Nat.find_spec hp).2⟩
  exact Nat.find_min hp hlt' hpm

/-- An infinite subset of `ℕ` has the same size as `ℕ`
(Proposition 8.1.5). -/
theorem infinite_subset_nat_equiv {X : Set ℕ} (hX : X.Infinite) :
    Nonempty (ℕ ≃ X) := by
  classical
  let p : ℕ → Prop := fun n => n ∈ X
  have hp : (Set.ofPred p).Infinite := hX
  -- Enumeration of the predicate `p` in increasing order.
  have hmem : ∀ k : ℕ, p (Nat.nth p k) := by
    intro k
    exact Nat.nth_mem k (fun hf => (hp hf).elim)
  let f : ℕ → X := fun k => ⟨Nat.nth p k, hmem k⟩
  have hf : Function.Bijective f := by
    constructor
    · -- The enumeration is strictly increasing, so it is injective.
      intro a b hab
      exact Nat.nth_injective hp (congrArg Subtype.val hab)
    · -- Every member of `X` appears at its index in the enumeration.
      intro x
      refine ⟨Nat.count p x.1, ?_⟩
      exact Subtype.ext (Nat.nth_count x.2)
  exact ⟨Equiv.ofBijective f hf⟩

/-- The Mathlib notion of a countable set matches Tao's "finite or countably
infinite" (Definition 8.1.1). -/
theorem atMostCountable_iff_finite_or_countablyInfinite (X : Type*) :
    AtMostCountable X ↔ Finite X ∨ CountablyInfinite X := by
  constructor
  · intro hc
    have : Countable X := hc
    by_cases hfin : Finite X
    · exact Or.inl hfin
    · right
      have : Infinite X := Infinite.mk hfin
      have : Nonempty X := Infinite.nonempty X
      obtain ⟨f, hf⟩ := exists_surjective_nat X
      classical
      -- Choose the first index that maps to each element.
      let g : X → ℕ := fun x => Nat.find (hf x)
      have hg : Function.Injective g := by
        intro x y hxy
        have hx : f (g x) = x := Nat.find_spec (hf x)
        have hy : f (g y) = y := Nat.find_spec (hf y)
        calc
          x = f (g x) := hx.symm
          _ = f (g y) := by rw [hxy]
          _ = y := hy
      let e : X ≃ Set.range g := Equiv.ofInjective g hg
      have hrange : (Set.range g).Infinite := by
        intro hfinr
        exact (not_finite_iff_infinite.mpr (inferInstance : Infinite X))
          (e.symm.finite_iff.mp hfinr)
      obtain ⟨e'⟩ := infinite_subset_nat_equiv hrange
      exact ⟨e'.trans e.symm⟩
  · rintro (hfin | hne)
    · have : Finite X := hfin
      exact (inferInstance : Countable X)
    · obtain ⟨e⟩ := hne
      exact Countable.mk ⟨e.symm, e.symm.injective⟩

/-- Every subset of `ℕ` is at most countable (Corollary 8.1.6). -/
theorem subset_nat_atMostCountable (X : Set ℕ) : AtMostCountable X := by
  by_cases hfin : X.Finite
  · have : Finite X := hfin
    exact (inferInstance : Countable X)
  · obtain ⟨e⟩ := infinite_subset_nat_equiv hfin
    exact Countable.mk ⟨e.symm, e.symm.injective⟩

/-- A countable infinite type is countably infinite (Definition 8.1.1). -/
theorem countablyInfinite_of_countable_of_infinite (X : Type*) [Countable X]
    [Infinite X] : CountablyInfinite X := by
  have hc : AtMostCountable X := (inferInstance : Countable X)
  rcases (atMostCountable_iff_finite_or_countablyInfinite X).mp hc with hfin | hci
  · exact ((not_finite_iff_infinite.mpr (inferInstance : Infinite X)) hfin).elim
  · exact hci

/-- A subset of an at most countable set is at most countable
(Corollary 8.1.7). -/
theorem subset_atMostCountable {α : Type*} {s t : Set α} (hts : t ⊆ s)
    (hs : AtMostCountable s) : AtMostCountable ↥t :=
  Set.Countable.mono hts hs

/-- The image of `ℕ` under a function is at most countable
(Proposition 8.1.8). -/
theorem range_nat_atMostCountable {Y : Type*} (f : ℕ → Y) :
    AtMostCountable ↥(Set.range f) :=
  Set.countable_range f

/-- The image of an at most countable set is at most countable
(Corollary 8.1.9). -/
theorem image_atMostCountable {X Y : Type*} (f : X → Y)
    (hX : AtMostCountable X) : AtMostCountable ↥(Set.range f) := by
  have : Countable X := hX
  exact Set.countable_range f

/-- The union of two at most countable sets is at most countable
(Proposition 8.1.10). -/
theorem union_atMostCountable {α : Type*} {s t : Set α}
    (hs : AtMostCountable s) (ht : AtMostCountable t) :
    AtMostCountable ↥(s ∪ t) :=
  Set.Countable.union hs ht

/-- The integers are countably infinite (Corollary 8.1.11). -/
theorem int_countablyInfinite : CountablyInfinite ℤ :=
  ⟨Equiv.intEquivNat.symm⟩

/-- The product `ℕ × ℕ` is countably infinite (Corollary 8.1.13). -/
theorem natProdNat_countablyInfinite : CountablyInfinite (ℕ × ℕ) :=
  ⟨Nat.pairEquiv.symm⟩

/-- A product of two at most countable sets is at most countable
(Corollary 8.1.14). -/
theorem prod_atMostCountable {X Y : Type*} (hX : AtMostCountable X)
    (hY : AtMostCountable Y) : AtMostCountable (X × Y) := by
  have : Countable X := hX
  have : Countable Y := hY
  exact (inferInstance : Countable (X × Y))

/-- The rationals are countably infinite (Corollary 8.1.15). -/
theorem rat_countablyInfinite : CountablyInfinite ℚ :=
  countablyInfinite_of_countable_of_infinite ℚ

end AnalysisIBook.Chapter8
