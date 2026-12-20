module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Real.Basic

public section

/-!
# Polynomial growth of distinct-distance subsets

Let d be the dimension and n ≥ 3 the desired subset size.
The set X consists of distinct real coordinate vectors.
The sums in the conclusion are squared Euclidean distances.
The final implication identifies pairs only up to swapping endpoints.
The bound is polynomial in d for each fixed n.
-/

/-- A threshold guaranteeing an n-point subset whose unordered pairs
have different squared Euclidean distances. -/
theorem erdos1088_polynomial {d n : ℕ} (hn : 3 ≤ n) (X : Finset (Fin d → ℝ))
    (hX : 3 + (n.choose 2).choose 2 *
      (d + (n*((n-1).choose 2)-1)).choose (n*((n-1).choose 2)-1) < X.card) :
    ∃ Y ⊆ X, Y.card = n ∧
      ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ∀ c ∈ Y, ∀ e ∈ Y, c ≠ e →
        (∑ i, (a i - b i)^2) = (∑ i, (c i - e i)^2) →
        (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  sorry
