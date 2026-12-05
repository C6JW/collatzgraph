import Collatz.Defs

namespace Collatz.S

/-- Adjusted coefficient stopping (a parity-only strengthening of Terras's CST for `n ≥ 64`):
if `n ≥ 64` and `k` is the coefficient stopping time of `n` (the first `k` with `3^a < 2^k`,
`a` = number of odd values among `n, …, T^[k-1] n`; so `2^j ≤ 3^(a_j)` for every `j < k`), then
already the `n`-adjusted coefficient is below 1: `(3n+1)^a < 2^k · n^a`, i.e. `(3 + 1/n)^a < 2^k`.
(Fails for `n ∈ {27, 31, 47, 63}`; no other failure for `n < 4·10^7`.) -/
def S0027 : Prop :=
  ∀ n k : ℕ, 64 ≤ n → 3 ^ (oddCount T n k) < 2 ^ k →
    (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount T n j)) →
    (3 * n + 1) ^ (oddCount T n k) < 2 ^ k * n ^ (oddCount T n k)

end Collatz.S
