import Mathlib

/-!
# Analysis I, Chapter 9 — Continuous Functions on R: Topology of R

Adherent points, closures, closed sets, limit points, and bounded subsets
of the real line.
-/

open Set Filter
open scoped Topology

namespace AnalysisIBook.Chapter9

/-- Definition 9.1.5: a point is `ε`-adherent to a set when it lies within
distance `ε` of a point of the set. -/
def EpsAdherent (X : Set ℝ) (ε x : ℝ) : Prop :=
  ∃ y ∈ X, |x - y| ≤ ε

/-- Definition 9.1.8: an adherent point of a set is `ε`-adherent for every
positive `ε`. -/
def AdherentPoint (X : Set ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, EpsAdherent X ε x

/-- Definition 9.1.10: the closure of a set is the set of its adherent
points. -/
def closureSet (X : Set ℝ) : Set ℝ :=
  {x | AdherentPoint X x}

/-- Definition 9.1.10: a point lies in the closure of `X` exactly when it is
an adherent point of `X`. -/
theorem mem_closureSet_iff {X : Set ℝ} {x : ℝ} :
    x ∈ closureSet X ↔ AdherentPoint X x :=
  Iff.rfl

/-- Definition 9.1.8: an adherent point lies in the closure of the set. -/
theorem adherentPoint_iff_mem_closure {X : Set ℝ} {x : ℝ} :
    AdherentPoint X x ↔ x ∈ closure X := by
  rw [Metric.mem_closure_iff]
  constructor
  · -- Turn an `ε / 2`-close point into an `ε`-close point.
    intro h ε hε
    obtain ⟨y, hy, hxy⟩ := h (ε / 2) (by positivity)
    refine ⟨y, hy, ?_⟩
    rw [Real.dist_eq]
    linarith [abs_sub_comm x y]
  · -- The metric closure gives a point at distance at most `ε`.
    intro h ε hε
    obtain ⟨y, hy, hxy⟩ := h ε hε
    refine ⟨y, hy, ?_⟩
    rw [Real.dist_eq] at hxy
    linarith [abs_sub_comm x y]

/-- Lemma 9.1.14: a point is adherent to `X` exactly when a sequence in `X`
converges to it. -/
theorem adherentPoint_iff_seq_limit {X : Set ℝ} {x : ℝ} :
    AdherentPoint X x ↔ ∃ a : ℕ → ℝ, (∀ n, a n ∈ X) ∧ Tendsto a atTop (𝓝 x) := by
  rw [adherentPoint_iff_mem_closure]
  exact mem_closure_iff_seq_limit

/-- Definition 9.1.15: a set is closed when it contains every adherent
point. -/
def IsClosedSet (X : Set ℝ) : Prop :=
  ∀ x, AdherentPoint X x → x ∈ X

/-- Definition 9.1.15: the condition of containing all adherent points is
the usual closed-set condition. -/
theorem isClosedSet_iff_isClosed {X : Set ℝ} :
    IsClosedSet X ↔ IsClosed X := by
  rw [← closure_subset_iff_isClosed]
  constructor
  · -- Each point of the closure is an adherent point.
    intro h x hx
    rw [← adherentPoint_iff_mem_closure] at hx
    exact h x hx
  · -- Each adherent point lies in the closure.
    intro h x hx
    exact h (adherentPoint_iff_mem_closure.mp hx)

/-- Definition 9.1.18: a limit point of `X` is an adherent point of `X`
without the point itself. -/
def IsLimitPoint (X : Set ℝ) (x : ℝ) : Prop :=
  AdherentPoint (X \ {x}) x

/-- Remark 9.1.20: a point is a limit point of `X` exactly when a sequence
of points of `X`, all distinct from the point, converges to it. -/
theorem isLimitPoint_iff_distinct_seq {X : Set ℝ} {x : ℝ} :
    IsLimitPoint X x ↔
      ∃ a : ℕ → ℝ, (∀ n, a n ∈ X ∧ a n ≠ x) ∧ Tendsto a atTop (𝓝 x) := by
  unfold IsLimitPoint
  rw [adherentPoint_iff_seq_limit]
  constructor
  · -- Unpack the membership in `X \ {x}` at each index.
    rintro ⟨a, ha, hlim⟩
    refine ⟨a, fun n => ?_, hlim⟩
    have hmem := ha n
    simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hmem
    exact hmem
  · -- Pack the two conditions back into membership in `X \ {x}`.
    rintro ⟨a, ha, hlim⟩
    refine ⟨a, fun n => ?_, hlim⟩
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨(ha n).1, (ha n).2⟩

/-- Definition 9.1.22: a subset of the real line is bounded when it lies in
some interval `[-M, M]` with `M > 0`. -/
def IsBoundedSet (X : Set ℝ) : Prop :=
  ∃ M > 0, ∀ x ∈ X, |x| ≤ M

/-- Definition 9.1.22: bounded subsets of the real line are exactly the sets
bounded for the metric on `ℝ`. -/
theorem isBoundedSet_iff_bornology {X : Set ℝ} :
    IsBoundedSet X ↔ Bornology.IsBounded X := by
  constructor
  · -- A bound `M` on absolute values gives diameter at most `2 * M`.
    rintro ⟨M, hM, hMX⟩
    rw [Metric.isBounded_iff]
    refine ⟨2 * M, ?_⟩
    intro x hx y hy
    rw [Real.dist_eq]
    calc |x - y| ≤ |x| + |y| := abs_sub x y
      _ ≤ M + M := add_le_add (hMX x hx) (hMX y hy)
      _ = 2 * M := by ring
  · -- For a nonempty set, bound distances to one fixed point.
    intro hX
    rw [Metric.isBounded_iff] at hX
    obtain ⟨C, hC⟩ := hX
    by_cases hne : X.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      refine ⟨|x0| + |C| + 1, by positivity, ?_⟩
      intro x hx
      have hdist0 : |x - x0| ≤ C := by
        simpa [Real.dist_eq] using hC hx hx0
      have hdist : |x - x0| ≤ |C| := le_trans hdist0 (le_abs_self C)
      calc |x| = |(x - x0) + x0| := by rw [sub_add_cancel]
        _ ≤ |x - x0| + |x0| := abs_add_le (x - x0) x0
        _ ≤ |C| + |x0| := by gcongr
        _ ≤ |x0| + |C| + 1 := by linarith
    · -- The empty set is bounded by `1`.
      refine ⟨1, one_pos, ?_⟩
      intro x hx
      exact (hne ⟨x, hx⟩).elim

end AnalysisIBook.Chapter9
