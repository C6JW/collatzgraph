import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

namespace Collatz.S

open Classical in
/-- Zero-one law for `T`-invariant sets: if `A n ↔ A (T n)` for all `n > 0`, then either the
`1/n`-weighted share of `A` in `[1, x]` tends to 0, or the share of the complement of `A`
in `[1, x]` tends to 0 (so the logarithmic density of `A` is 0 or 1). -/
def S0313 : Prop :=
  ∀ A : ℕ → Prop, (∀ n, 0 < n → (A n ↔ A (T n))) →
    (∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
      (∑ n ∈ Finset.Icc 1 x, (if A n then (1 : ℝ) / n else 0))
        ≤ ε * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n) ∨
    (∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
      (∑ n ∈ Finset.Icc 1 x, (if ¬ A n then (1 : ℝ) / n else 0))
        ≤ ε * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n)

end Collatz.S
