import Collatz.Defs

namespace Collatz.S

/-- Terras's coefficient stopping time conjecture holds whenever `n` is large compared with
`k`: if `n ≥ 2`, `k ≥ 1`, `k^15 ≤ n` and `3^a < 2^k` (`a` = number of odd values among
`n, …, T^[k-1] n`), then the orbit drops below `n` at some step `j ≤ k`.
So every counterexample `(n, k)` to `S0001` has `n < k^15`. Expected route: a non-dropping
prefix forces `2^k ≤ (3 + 1/n)^a` (see `S0007`), while Rhin's (1987) bound
`|k log 2 − a log 3| ≥ k^(-13.3)` makes `2^k / 3^a − 1` too large when `n ≥ k^15`. -/
def S0008 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ^ 15 ≤ n → 3 ^ (oddCount T n k) < 2 ^ k →
    ∃ j, j ≤ k ∧ T^[j] n < n

end Collatz.S
