import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

namespace Collatz.S

open Classical in
/-- A single grand-orbit component carries log-almost everything: there is `m > 0` such that
the `1/n`-weighted share of those `n ∈ [1, x]` whose orbit does NOT merge with the orbit of `m`
(no `i, j` with `T^[i] n = T^[j] m`) tends to 0 (the component of `m` has log density 1). -/
def S0438 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
    (∑ n ∈ Finset.Icc 1 x,
        (if (∃ i j : ℕ, T^[i] n = T^[j] m) then (0 : ℝ) else (1 : ℝ) / n))
      ≤ ε * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n

end Collatz.S
