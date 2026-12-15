import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace Collatz.S

open BigOperators

/-- Exact parity-series threshold for divergence (positive mirror of `S0241`): for `n > 0`,
the orbit of `n` is unbounded if and only if every partial sum
`∑_{t<N} 2^t / 3^(a_t)` (with `a_t = oddCount T n t`) is strictly below `4n - 1`.
Thus a positive integer diverges exactly when its parity series behaves like that of the
negative integer `-n` under `3x+1`, which by `S0241` always stays below `4n - 1`. -/
def S0384 : Prop :=
  ∀ n : ℕ, 0 < n →
    ((∀ B : ℕ, ∃ j, B < T^[j] n) ↔
      ∀ N : ℕ,
        ∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount T n t) < 4 * (n : ℝ) - 1)

end Collatz.S
