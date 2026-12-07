import Collatz.Defs

namespace Collatz.S

/-- Closed-form Diophantine reduction, valid for every length `k` (pure arithmetic, no Collatz
map): if `n > 0`, `3^a < 2^k` and `2^k · n^a ≤ (3n+1)^a` (the odd-heavy inequality of
`S0007`/`S0051`), then `3n · (2^k - 3^a) ≤ a · 2^k`, i.e. `n ≤ a / (3 (1 - 3^a/2^k))`.
(Bernoulli: `(1 + 1/(3n))^a ≤ 1/(1 - a/(3n))`.) -/
def S0062 : Prop :=
  ∀ n a k : ℕ, 0 < n → 3 ^ a < 2 ^ k →
    2 ^ k * n ^ a ≤ (3 * n + 1) ^ a → 3 * n * (2 ^ k - 3 ^ a) ≤ a * 2 ^ k

end Collatz.S
