import Collatz.Defs

namespace Collatz.S

/-- Odd-count-proportional Diophantine reduction (pure arithmetic, no Collatz map):
if `n > 0`, `k ≤ 100000`, `3^a < 2^k` and `2^k · n^a ≤ (3n+1)^a` (the odd-heavy inequality
of `S0007`/`S0051`), then `n ≤ 30700 · a`. (Sharpens `S0041`'s uniform `n ≤ 1.5·10^9`
for small `a`; the extremal ratio is about `30498` at `k = 75235`, `a = 47468`.) -/
def S0057 : Prop :=
  ∀ n a k : ℕ, 0 < n → k ≤ 100000 → 3 ^ a < 2 ^ k →
    2 ^ k * n ^ a ≤ (3 * n + 1) ^ a → n ≤ 30700 * a

end Collatz.S
