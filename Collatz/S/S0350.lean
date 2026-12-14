import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace Collatz.S

open BigOperators

/-- Sublinear parity series at the low points of divergent orbits. There is a constant `C`
such that for every `r ≥ 1` and every `ρ ≥ max 2 (C · r^60)` whose orbit is unbounded and
never goes below `ρ`, every partial sum of the parity series satisfies
`r · ∑_{t<N} 2^t / 3^(a_t) ≤ 4ρ + r`, where `a_t = oddCount T ρ t`. In other words, the parity
series of the minimum of a divergent orbit sums to `o(ρ)` (at most about `ρ^(59/60)`), while
its 2-adic sum is `-(4ρ+1)` (via `S0240`: the real sum is `4 R_∞ - 4ρ - 1`, and `R_∞ ≤ (1+1/r)ρ`
by `S0131`). -/
def S0350 : Prop :=
  ∃ C : ℕ, ∀ r : ℕ, 0 < r → ∀ ρ : ℕ, 2 ≤ ρ → C * r ^ 60 ≤ ρ →
    (∀ B : ℕ, ∃ j, B < T^[j] ρ) → (∀ j, ρ ≤ T^[j] ρ) →
      ∀ N : ℕ,
        (r : ℝ) * ∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount T ρ t) ≤
          4 * (ρ : ℝ) + r

end Collatz.S
