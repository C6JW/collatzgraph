import Collatz.Defs

namespace Collatz.S

/-- Clean scales exclude divergence: suppose that for arbitrarily large `X` every integer `m`
with `X ≤ m < 3X/2` drops below itself at some step. Then every orbit is bounded.
(Reason: if `n < X` diverges, take the last time the orbit is below `X`; the next value is in
`[X, 3X/2)`, so the minimum of the rest of the orbit lies in `[X, 3X/2)` and never drops.) -/
def S0049 : Prop :=
  (∀ N : ℕ, ∃ X, N ≤ X ∧ ∀ m, X ≤ m → 2 * m < 3 * X → ∃ k, T^[k] m < m) →
    ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ j, T^[j] n ≤ B

end Collatz.S
