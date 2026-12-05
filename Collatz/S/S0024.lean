import Collatz.Defs

namespace Collatz.S

/-- Logarithmic bound on the coefficient stopping time: if `n ≥ 2` and `k` is the first index
with `3^a < 2^k` (`a` = number of odd values among `n, …, T^[k-1] n`; so `2^j ≤ 3^(a_j)` for
all `j < k`), then `2^k ≤ n^50`, i.e. `k ≤ 50 · log₂ n`. (Does not assert that such `k`
exists.) -/
def S0024 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 3 ^ (oddCount T n k) < 2 ^ k →
    (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount T n j)) →
    2 ^ k ≤ n ^ 50

end Collatz.S
