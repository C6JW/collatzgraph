import Collatz.Defs
import Collatz.D.RationalT
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace Collatz.S

open BigOperators

/-- Real sum = 2-adic sum exactly at negative bounded rational orbits (S0351 extended from the
negative integers to `ℚ ∩ ℤ₂`). For every rational `x` with odd denominator, the partial sums
`∑_{t<N} 2^t / 3^(a_t)` of its parity series (`a_t` = number of odd-numerator points among
`x, TQ x, …, TQ^[t-1] x`) converge in `ℝ` to `-(4x+1)` (their 2-adic limit) if and only if the
`TQ`-orbit of `x` is bounded and consists only of negative numbers. -/
def S0468 : Prop :=
  ∀ x : ℚ, x.den % 2 = 1 →
    ((∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |(∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (Collatz.D.oddCountQ x t)) -
          ((-(4 * x + 1) : ℚ) : ℝ)| < ε) ↔
      ((∃ B : ℚ, ∀ j : ℕ, |Collatz.D.TQ^[j] x| ≤ B) ∧ ∀ j : ℕ, Collatz.D.TQ^[j] x < 0))

end Collatz.S
