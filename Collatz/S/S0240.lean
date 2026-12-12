import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace Collatz.S

open BigOperators

/-- Exact parity-series identity. For every `n` and `N`,
`∑_{t<N} 2^t / 3^(a_t) + 4n + 1 = 2^N (4 T^[N] n + 1) / 3^(a_N)`, where
`a_t = oddCount T n t`. (The affine function `x ↦ -4x - 1` satisfies
`g(x) = 1 + (2 / 3^[x odd]) g(T x)`, the same recursion as the parity series.)
So the parity partial sums are an exact affine function of the normalized trajectory
`2^N T^[N] n / 3^(a_N)`, and `S0130` is `S0088` rewritten. -/
def S0240 : Prop :=
  ∀ n N : ℕ,
    (∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount T n t)) + 4 * (n : ℝ) + 1 =
      (2 : ℝ) ^ N * (4 * (T^[N] n : ℝ) + 1) / (3 : ℝ) ^ (oddCount T n N)

end Collatz.S
