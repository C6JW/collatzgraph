import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

namespace Collatz.S

open Classical in
/-- `T`-invariant sets are equidistributed over residue classes mod `2^k` in logarithmic
density: if `A n ↔ A (T n)` for all `n > 0`, then for every `k` and `r < 2^k` the
`1/n`-weighted mass of `A ∩ {n ≡ r mod 2^k}` in `[1, x]` minus `2^(-k)` times the mass of `A`
in `[1, x]` is `o(log x)` (at most `ε` times the harmonic sum, for large `x`). -/
def S0315 : Prop :=
  ∀ A : ℕ → Prop, (∀ n, 0 < n → (A n ↔ A (T n))) →
    ∀ k r : ℕ, r < 2 ^ k → ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
      |(∑ n ∈ Finset.Icc 1 x, (if (A n ∧ n % 2 ^ k = r) then (1 : ℝ) / n else 0))
          - (1 / (2 : ℝ) ^ k) * ∑ n ∈ Finset.Icc 1 x, (if A n then (1 : ℝ) / n else 0)|
        ≤ ε * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n

end Collatz.S
