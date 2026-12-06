import Collatz.Defs

namespace Collatz.S

/-- Diophantine reduction of short CST failures (pure arithmetic, no Collatz map):
if `n > 0`, `k ≤ 100000`, `3^a < 2^k` and `2^k · n^a ≤ (3n+1)^a` (the odd-heavy inequality
of `S0007`), then `n ≤ 1500000000`. -/
def S0041 : Prop :=
  ∀ n a k : ℕ, 0 < n → k ≤ 100000 → 3 ^ a < 2 ^ k →
    2 ^ k * n ^ a ≤ (3 * n + 1) ^ a → n ≤ 1500000000

end Collatz.S
