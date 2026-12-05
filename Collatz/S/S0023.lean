import Collatz.Defs

namespace Collatz.S

/-- Long coefficient stopping times only occur for large starting values: if `n ≥ 2` and `k`
is the coefficient stopping time of `n` (the first `k` with `3^a < 2^k`, where `a` counts odd
values among `n, …, T^[k-1] n`; i.e. `2^j ≤ 3^(a_j)` for all `j < k`), then
`k ≤ 100000` or `k^15 ≤ n`. (Does not assert that such `k` exists.) -/
def S0023 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 3 ^ (oddCount T n k) < 2 ^ k →
    (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount T n j)) →
    k ≤ 100000 ∨ k ^ 15 ≤ n

end Collatz.S
