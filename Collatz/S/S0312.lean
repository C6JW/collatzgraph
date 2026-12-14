import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

namespace Collatz.S

open Classical in
/-- Some grand-orbit component of `T` has positive lower logarithmic density: there is `m > 0`
and `c > 0` such that, for all large `x`, the `1/n`-weighted share of those `n ∈ [1, x]` whose
orbit merges with the orbit of `m` (`T^[i] n = T^[j] m` for some `i, j`) is at least `c`. -/
def S0312 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ, ∀ x, X ≤ x →
    c * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n ≤
      ∑ n ∈ Finset.Icc 1 x, (if (∃ i j : ℕ, T^[i] n = T^[j] m) then (1 : ℝ) / n else 0)

end Collatz.S
