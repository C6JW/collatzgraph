import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Collatz.S

open Classical in
/-- `T`-invariant sets are equidistributed in scale (log-mantissa): if `A n ↔ A (T n)` for all
`n > 0`, then for every `0 ≤ a ≤ b ≤ 1` the `1/n`-weighted mass of those `n ∈ A ∩ [1, x]` whose
fractional part of `log₂ n` lies in `[a, b)` minus `(b - a)` times the mass of `A ∩ [1, x]` is at
most `ε` times the harmonic sum, for all large `x`. -/
def S0433 : Prop :=
  ∀ A : ℕ → Prop, (∀ n, 0 < n → (A n ↔ A (T n))) →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
      |(∑ n ∈ Finset.Icc 1 x,
          (if (A n ∧ Int.fract (Real.logb 2 (n : ℝ)) ∈ Set.Ico a b) then (1 : ℝ) / n else 0))
          - (b - a) * ∑ n ∈ Finset.Icc 1 x, (if A n then (1 : ℝ) / n else 0)|
        ≤ ε * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n

end Collatz.S
