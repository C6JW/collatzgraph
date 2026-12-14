import Collatz.Defs
import Collatz.D.ThreeXMinusOne
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace Collatz.S

open BigOperators

/-- 3x-1 (negative integers): bounded orbit iff the real parity sum equals its 2-adic sum.
For every `m > 0`, the `3x-1` orbit of `m` (map `Um3`) is bounded if and only if the partial
sums `∑_{t<N} 2^t / 3^(b_t)` converge to exactly `4m - 1` (in ε–N form: for every `ε > 0`
they are eventually within `ε` of `4m - 1`), where `b_t = oddCount Um3 m t`.
(`4m - 1 = -(4(-m)+1)` is the 2-adic sum of the parity series of `-m`. By the `3x-1` form of
`S0240`, the partial sum is `4m - 1 - 2^N (4 Um3^N m - 1) / 3^(b_N)`; the claim is that the
correction term tends to `0` exactly when the orbit is bounded.) -/
def S0351 : Prop :=
  ∀ m : ℕ, 0 < m →
    ((∃ B : ℕ, ∀ j : ℕ, Collatz.D.Um3^[j] m ≤ B) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |(∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount Collatz.D.Um3 m t)) -
          (4 * (m : ℝ) - 1)| < ε)

end Collatz.S
