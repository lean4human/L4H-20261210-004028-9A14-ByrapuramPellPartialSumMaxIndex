import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Bounds.Basic

open scoped BigOperators

/-- The Pell sequence with initial values zero and one. -/
def byrapuramPell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * byrapuramPell (n + 1) + byrapuramPell n

/-- The sum through index n, with the zero term contributing zero. -/
def byrapuramPellPartialSum (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), byrapuramPell i

/-- Byrapuram et al., Conjecture 18. -/
def wishpool_target_prop : Prop :=
  (∀ k : ℕ, IsGreatest {j : ℕ | 1 ≤ j ∧ byrapuramPell j ∣ byrapuramPellPartialSum (4 * k + 1)} 1) ∧
  (∀ k : ℕ, IsGreatest {j : ℕ | 1 ≤ j ∧ byrapuramPell j ∣ byrapuramPellPartialSum (4 * k + 2)} 1) ∧
  (∀ k : ℕ, 1 ≤ k →
    IsGreatest {j : ℕ | 1 ≤ j ∧ byrapuramPell j ∣ byrapuramPellPartialSum (4 * k - 1)} (2 * k)) ∧
  (∀ k : ℕ, 1 ≤ k →
    IsGreatest {j : ℕ | 1 ≤ j ∧ byrapuramPell j ∣ byrapuramPellPartialSum (4 * k)} (2 * k + 1))
