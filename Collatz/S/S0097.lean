import Collatz.Defs

namespace Collatz.S

/-- Infinite-coefficient-stopping-time points fill every scale of a divergent orbit:
if the orbit of `n > 0` is unbounded, then for every `r ≥ 1` there is `X0` such that every
scale `[X, (3/2)(1 + 1/r) X]` with `X ≥ X0` contains an orbit point `m = T^[s] n` whose
coefficient never drops below 1: `2^k ≤ 3^(oddCount T m k)` for every `k`.
(Route: the future-minimum argument of `S0064`, applied to the linear model
`ℓ_t = n · 3^(a_t) / 2^t` instead of the orbit; `S0088` bounds `T^[t] n / ℓ_t`, which is
nondecreasing, so it converges and the scale ratio `3/2` is lost only by a factor `1 + 1/r`.) -/
def S0097 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ B : ℕ, ∃ j, B < T^[j] n) →
    ∀ r : ℕ, 0 < r → ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      ∃ s : ℕ, X ≤ T^[s] n ∧ 2 * r * T^[s] n ≤ 3 * (r + 1) * X ∧
        ∀ k : ℕ, 2 ^ k ≤ 3 ^ (oddCount T (T^[s] n) k)

end Collatz.S
