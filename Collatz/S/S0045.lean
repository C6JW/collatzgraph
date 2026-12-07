import Collatz.Defs

namespace Collatz.S

/-- Paradoxical coefficient stopping with short length needs a small start: if `n ≥ 2`, `k ≤ 100000`
is the coefficient stopping time of `n` (`3^a < 2^k`, and `2^j ≤ 3^(a_j)` for every `j < k`)
and the orbit has not dropped at that time (`n ≤ T^[k] n`), then `n ≤ 2000000`. -/
def S0045 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → k ≤ 100000 → 3 ^ (oddCount T n k) < 2 ^ k →
    (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount T n j)) →
    n ≤ T^[k] n → n ≤ 2000000

end Collatz.S
