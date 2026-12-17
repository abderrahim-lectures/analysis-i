import Mathlib

/-!
# Analysis I, Chapter 1 — Introduction: Summation

Finite sums may be interchanged. For infinite sums the order can matter.
This file gives a matrix whose row sums and column sums differ.
-/

namespace AnalysisIBook.Chapter1

/-- Example 1.2.5: row totals and column totals of a finite matrix agree. -/
theorem matrix_sum_example :
    (1 + 2 + 3) + (4 + 5 + 6) + (7 + 8 + 9) = 45 ∧
    (1 + 4 + 7) + (2 + 5 + 8) + (3 + 6 + 9) = 45 := by
  -- Both sides reduce to the same numeral.
  constructor <;> rfl

/-- Finite sums may be interchanged (the finite form of Example 1.2.5). -/
theorem finite_double_sum_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ → ℕ) :
    (∑ i, ∑ j, a i j) = (∑ j, ∑ i, a i j) := by
  exact Finset.sum_comm

/-- The infinite matrix of Example 1.2.5: `1` on the diagonal and `-1`
just below the diagonal. -/
def counterMatrix (i j : ℕ) : ℤ :=
  if i = j then 1 else if i = j + 1 then -1 else 0

/-- Row `0` of `counterMatrix` sums to `1`. -/
private lemma counterMatrix_row_zero : (∑' j : ℕ, counterMatrix 0 j) = 1 := by
  rw [tsum_eq_single 0]
  · -- The only nonzero entry in row `0` is on the diagonal.
    rw [counterMatrix, if_pos rfl]
  · -- Every other entry in row `0` is zero.
    intro j hj
    rw [counterMatrix, if_neg (fun h => hj h.symm),
      if_neg (fun h => Nat.succ_ne_zero j h.symm)]

/-- Every row `i + 1` of `counterMatrix` sums to `0`. -/
private lemma counterMatrix_row_succ (i : ℕ) :
    (∑' j : ℕ, counterMatrix (i + 1) j) = 0 := by
  -- Only the entries at columns `i` and `i + 1` are nonzero.
  rw [tsum_eq_sum (s := ({i, i + 1} : Finset ℕ))]
  · rw [Finset.sum_pair (a := i) (b := i + 1) (Nat.succ_ne_self i).symm]
    -- The term at `i` is `-1` and the term at `i + 1` is `1`.
    rw [counterMatrix, counterMatrix]
    rw [if_neg (Nat.succ_ne_self i)]
    rw [if_pos rfl]
    rw [if_pos rfl]
    rfl
  · -- Every other column has entry `0` in row `i + 1`.
    intro j hj
    rw [counterMatrix]
    have h1 : i + 1 ≠ j := by
      intro h
      apply hj
      rw [← h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (i + 1))
    have h2 : i + 1 ≠ j + 1 := by
      intro h
      apply hj
      have hij : i = j := Nat.succ.inj h
      rw [hij]
      exact Finset.mem_insert_self _ _
    rw [if_neg h1, if_neg h2]

/-- Every column `j` of `counterMatrix` sums to `0`. -/
private lemma counterMatrix_col (j : ℕ) :
    (∑' i : ℕ, counterMatrix i j) = 0 := by
  -- Only the entries in rows `j` and `j + 1` are nonzero.
  rw [tsum_eq_sum (s := ({j, j + 1} : Finset ℕ))]
  · rw [Finset.sum_pair (a := j) (b := j + 1) (Nat.succ_ne_self j).symm]
    -- The term at `j` is `1` and the term at `j + 1` is `-1`.
    rw [counterMatrix, counterMatrix]
    rw [if_pos rfl]
    rw [if_neg (Nat.succ_ne_self j)]
    rw [if_pos rfl]
    rfl
  · -- Every other row has entry `0` in column `j`.
    intro i hi
    rw [counterMatrix]
    have h1 : i ≠ j := by
      intro h
      apply hi
      rw [h]
      exact Finset.mem_insert_self _ _
    have h2 : i ≠ j + 1 := by
      intro h
      apply hi
      rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (j + 1))
    rw [if_neg h1, if_neg h2]

/-- Example 1.2.5: one order of summation gives `1`, the other gives `0`. -/
theorem infinite_matrix_row_column_sums :
    (∑' i : ℕ, ∑' j : ℕ, counterMatrix i j) = 1 ∧
    (∑' j : ℕ, ∑' i : ℕ, counterMatrix i j) = 0 := by
  constructor
  · -- Row `0` sums to `1` and every other row sums to `0`.
    have hrow : (fun i : ℕ => ∑' j : ℕ, counterMatrix i j) =
        (fun i : ℕ => if i = 0 then (1 : ℤ) else 0) := by
      funext i
      cases i with
      | zero => rw [counterMatrix_row_zero]; rfl
      | succ i => rw [counterMatrix_row_succ]; rfl
    rw [hrow, tsum_eq_single 0]
    · rw [if_pos rfl]
    · intro i hi
      rw [if_neg hi]
  · -- Every column sums to `0`.
    have hcol : (fun j : ℕ => ∑' i : ℕ, counterMatrix i j) =
        (fun _ : ℕ => (0 : ℤ)) := by
      funext j
      exact counterMatrix_col j
    rw [hcol]
    exact tsum_zero

end AnalysisIBook.Chapter1
