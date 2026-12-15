import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

namespace Collatz.S

open Classical in
/-- No nontrivial cycle has a basin of positive lower logarithmic density: if `m > 0` lies on a
`T`-cycle (`T^[p] m = m` for some `p > 0`) and does not reach 1, then for every `c > 0` there
are arbitrarily large `x` at which the `1/n`-weighted share of `n ∈ [1, x]` reaching `m`
is below `c`. -/
def S0440 : Prop :=
  ∀ m : ℕ, 0 < m → (∃ p : ℕ, 0 < p ∧ T^[p] m = m) → ¬ Reaches T m 1 →
    ∀ c : ℝ, 0 < c → ∀ X : ℕ, ∃ x, X ≤ x ∧
      (∑ n ∈ Finset.Icc 1 x, (if Reaches T n m then (1 : ℝ) / n else 0))
        < c * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n

end Collatz.S
