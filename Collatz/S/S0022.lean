import Collatz.Defs

namespace Collatz.S

/-- Coefficient stopping time conjecture for short coefficient stopping times (Garner-type):
for `n ≥ 2` and `k ≤ 100000`, if `3^a < 2^k` (`a` = number of odd values among
`n, T n, …, T^[k-1] n`), then the orbit drops below `n` at some step `j ≤ k`. -/
def S0022 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → k ≤ 100000 → 3 ^ (oddCount T n k) < 2 ^ k →
    ∃ j, j ≤ k ∧ T^[j] n < n

end Collatz.S
