import Collatz.Defs

namespace Collatz.S

/-- Unconditional near-return at the coefficient stopping time: if `k` is the first time
the parity coefficient `3^a / 2^k` drops below 1 (`3^(a_k) < 2^k` and `2^j ≤ 3^(a_j)` for all
`j < k`, where `a_j = oddCount T n j`), then `T^[k] n` lies in `[n/2, n + k/4)`:
`n ≤ 2 · T^[k] n` and `4 · T^[k] n < 4 · n + k`. No size condition on `n` and no
non-dropping hypothesis. -/
def S0306 : Prop :=
  ∀ n k : ℕ, 3 ^ (oddCount T n k) < 2 ^ k →
    (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount T n j)) →
    n ≤ 2 * T^[k] n ∧ 4 * T^[k] n < 4 * n + k

end Collatz.S
