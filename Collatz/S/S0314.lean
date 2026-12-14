import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

namespace Collatz.S

open Classical in
/-- The set of `n` whose `T`-orbit reaches 1 has positive lower logarithmic density: there is
`c > 0` such that, for all large `x`, the `1/n`-weighted share of `n ∈ [1, x]` reaching 1
is at least `c`. -/
def S0314 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ, ∀ x, X ≤ x →
    c * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n ≤
      ∑ n ∈ Finset.Icc 1 x, (if Reaches T n 1 then (1 : ℝ) / n else 0)

end Collatz.S
