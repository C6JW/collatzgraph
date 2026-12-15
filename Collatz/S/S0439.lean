import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

namespace Collatz.S

open Classical in
/-- Logarithmically almost all orbits are bounded: the `1/n`-weighted share of those
`n ∈ [1, x]` whose `T`-orbit is unbounded (for every `M` some `T^[k] n > M`) tends to 0. -/
def S0439 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
    (∑ n ∈ Finset.Icc 1 x,
        (if (∀ M : ℕ, ∃ k, M < T^[k] n) then (1 : ℝ) / n else 0))
      ≤ ε * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n

end Collatz.S
