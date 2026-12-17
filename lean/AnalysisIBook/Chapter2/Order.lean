import Mathlib
import AnalysisIBook.Chapter2.Addition

/-!
# Analysis I, Chapter 2 — The Natural Numbers: Order

The order on `ℕ`: `le m n` means `n = m + a` for some `a`, and `lt m n`
adds `m ≠ n`. This file proves the basic properties and trichotomy.
-/

namespace AnalysisIBook.Chapter2

/-- Definition: `le m n` means that `n = m + a` for some natural number `a`. -/
def le (m n : ℕ) : Prop := ∃ a, n = m + a

/-- Definition: `lt m n` means `le m n` together with `m ≠ n`. -/
def lt (m n : ℕ) : Prop := le m n ∧ m ≠ n

/-- Reflexivity of `le`. -/
theorem le_refl (a : ℕ) : le a a := ⟨0, (Nat.add_zero a).symm⟩

/-- Zero is below every natural number. -/
theorem le_zero (a : ℕ) : le 0 a := ⟨a, (Nat.zero_add a).symm⟩

/-- Every number is below its successor. -/
theorem le_succ (a : ℕ) : le a (a + 1) := ⟨1, rfl⟩

/-- A number is not equal to its successor. -/
theorem succ_ne_self (a : ℕ) : a + 1 ≠ a := by
  induction a with
  | zero => exact Nat.succ_ne_zero 0
  | succ a ih =>
    intro h
    rw [Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

/-- Every number is strictly below its successor. -/
theorem lt_succ_self (a : ℕ) : lt a (a + 1) :=
  ⟨le_succ a, fun h => succ_ne_self a h.symm⟩

/-- Transitivity of `le`. -/
theorem le_trans {a b c : ℕ} (hab : le a b) (hbc : le b c) : le a c := by
  obtain ⟨x, hx⟩ := hab
  obtain ⟨y, hy⟩ := hbc
  refine ⟨x + y, ?_⟩
  rw [hy, hx, add_assoc]

/-- Antisymmetry of `le`. -/
theorem le_antisymm {a b : ℕ} (hab : le a b) (hba : le b a) : a = b := by
  obtain ⟨x, hx⟩ := hab
  obtain ⟨y, hy⟩ := hba
  have hxy : a + (x + y) = a + 0 := by
    rw [← add_assoc, ← hx, ← hy, Nat.add_zero]
  -- Cancel `a` to get `x + y = 0`.
  have hsum : x + y = 0 := add_cancel_left a (x + y) 0 hxy
  have hx0 : x = 0 := (add_eq_zero x y hsum).1
  rw [hx, hx0, Nat.add_zero]

/-- Adding the same number on the right preserves and reflects `le`. -/
theorem add_le_add_iff (a b c : ℕ) : le a b ↔ le (a + c) (b + c) := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    calc
      b + c = (a + d) + c := by rw [hd]
      _ = (a + c) + d := by rw [add_assoc, add_comm d c, ← add_assoc]
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    apply add_cancel_right b (a + d) c
    calc
      b + c = (a + c) + d := hd
      _ = (a + d) + c := by rw [add_assoc, add_comm c d, ← add_assoc]

/-- `lt a b` holds exactly when `le (a + 1) b`. -/
theorem lt_iff_succ_le (a b : ℕ) : lt a b ↔ le (a + 1) b := by
  constructor
  · rintro ⟨⟨d, hd⟩, hne⟩
    cases d with
    | zero =>
      rw [Nat.add_zero] at hd
      -- A zero witness would give `a = b`.
      exact False.elim (hne hd.symm)
    | succ d =>
      refine ⟨d, ?_⟩
      rw [hd, Nat.add_succ, Nat.succ_add]
  · rintro ⟨d, hd⟩
    constructor
    · refine ⟨d + 1, ?_⟩
      rw [hd, Nat.succ_add, Nat.add_succ]
    · intro h
      have h' : a + 0 = a + (1 + d) := by
        calc
          a + 0 = a := Nat.add_zero a
          _ = b := h
          _ = (a + 1) + d := hd
          _ = a + (1 + d) := add_assoc a 1 d
      have h1 : 0 = 1 + d := add_cancel_left a 0 (1 + d) h'
      have h2 : 1 + d = d + 1 := add_comm 1 d
      rw [h2] at h1
      exact Nat.succ_ne_zero d h1.symm

/-- `lt a b` holds exactly when `b = a + d` for a positive `d`. -/
theorem lt_iff_exists_pos (a b : ℕ) :
    lt a b ↔ ∃ d, IsPositive d ∧ b = a + d := by
  constructor
  · rintro ⟨⟨d, hd⟩, hne⟩
    refine ⟨d, ?_, hd⟩
    -- A zero witness would give `a = b`.
    intro hd0
    apply hne
    rw [hd, hd0, Nat.add_zero]
  · rintro ⟨d, hpos, hd⟩
    constructor
    · exact ⟨d, hd⟩
    · intro h
      have h' : a + 0 = a + d := by
        calc
          a + 0 = a := Nat.add_zero a
          _ = b := h
          _ = a + d := hd
      exact hpos (add_cancel_left a 0 d h').symm

/-- Proposition 2.2.12: basic properties of the order on `ℕ`. -/
theorem order_basic (a b c : ℕ) :
    le a a ∧ (le a b → le b c → le a c) ∧
    (le a b → le b a → a = b) ∧
    (le a b ↔ le (a + c) (b + c)) ∧
    (lt a b ↔ le (a + 1) b) ∧
    (lt a b ↔ ∃ d, IsPositive d ∧ b = a + d) :=
  ⟨le_refl a, fun h1 h2 => le_trans h1 h2, fun h1 h2 => le_antisymm h1 h2,
    add_le_add_iff a b c, lt_iff_succ_le a b, lt_iff_exists_pos a b⟩

/-- The order on `ℕ` is total. -/
theorem le_total (a b : ℕ) : le a b ∨ le b a := by
  induction a with
  | zero => exact Or.inl (le_zero b)
  | succ a ih =>
    cases ih with
    | inl hab =>
      obtain ⟨d, hd⟩ := hab
      cases d with
      | zero =>
        rw [Nat.add_zero] at hd
        exact Or.inr ⟨1, by rw [← hd]⟩
      | succ d =>
        refine Or.inl ⟨d, ?_⟩
        rw [hd, Nat.add_succ, Nat.succ_add]
    | inr hba => exact Or.inr (le_trans hba (le_succ a))

/-- Proposition 2.2.13: trichotomy of the order on `ℕ`. -/
theorem trichotomy (a b : ℕ) :
    (lt a b ∨ a = b ∨ lt b a) ∧
    ¬ (lt a b ∧ lt b a) ∧
    ¬ (lt a b ∧ a = b) ∧
    ¬ (lt b a ∧ a = b) := by
  have hex : lt a b ∨ a = b ∨ lt b a := by
    cases le_total a b with
    | inl hab =>
      by_cases h : a = b
      · exact Or.inr (Or.inl h)
      · exact Or.inl ⟨hab, h⟩
    | inr hba =>
      by_cases h : b = a
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr ⟨hba, h⟩)
  refine ⟨hex, ?_, ?_, ?_⟩
  · rintro ⟨⟨hab, hne⟩, ⟨hba, _⟩⟩
    -- Both directions of `le` force equality.
    exact hne (le_antisymm hab hba)
  · rintro ⟨⟨_, hne⟩, heq⟩
    exact hne heq
  · rintro ⟨⟨_, hne⟩, heq⟩
    exact hne heq.symm

end AnalysisIBook.Chapter2
