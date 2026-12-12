import Collatz.Defs

namespace Collatz.S

/-- Adjusted coefficient stopping for short coefficient stopping times (`S0027` restricted to
`k ≤ 100000`): if `n ≥ 64`, `k ≤ 100000`, and `k` is the coefficient stopping time of `n`
(`3^a < 2^k` with `a` = number of odd values among `n, …, T^[k-1] n`, and `2^j ≤ 3^(a_j)` for
every `j < k`), then the `n`-adjusted coefficient is already below 1:
`(3n+1)^a < 2^k · n^a`. -/
def S0246 : Prop :=
  ∀ n k : ℕ, 64 ≤ n → k ≤ 100000 → 3 ^ (oddCount T n k) < 2 ^ k →
    (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount T n j)) →
    (3 * n + 1) ^ (oddCount T n k) < 2 ^ k * n ^ (oddCount T n k)

end Collatz.S
