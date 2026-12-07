import Collatz.Defs
import Mathlib.Data.Nat.Log

namespace Collatz.S

/-- Additive term at the coefficient stopping time is at most the bit length of `n`:
if `n ≥ 2` and `k` is the coefficient stopping time of `n` (`3^a < 2^k` with `a` = number of odd
values among `n, …, T^[k-1] n`, and `2^j ≤ 3^(a_j)` for every `j < k`), then writing
`T^[k] n = (3^a/2^k)·n + d`, the additive term satisfies `d ≤ log₂ n + 1`, i.e.
`2^k · T^[k] n ≤ 3^a · n + 2^k · (⌊log₂ n⌋ + 1)`. -/
def S0043 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 3 ^ (oddCount T n k) < 2 ^ k →
    (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount T n j)) →
    2 ^ k * T^[k] n ≤ 3 ^ (oddCount T n k) * n + 2 ^ k * (Nat.log 2 n + 1)

end Collatz.S
