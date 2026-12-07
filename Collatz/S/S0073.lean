import Collatz.Defs

namespace Collatz.S

/-- Coefficient stopping time conjecture along counterexample orbits: assume every
`1 ≤ x ≤ 1.5·10^9` reaches 1. If `n ≥ 2` does not reach 1 and `3^q < 2^k`, where `q` is the
number of odd values among `n, …, T^[k-1] n`, then the orbit drops below `n` within `k` steps:
some `j ≤ k` has `T^[j] n < n`. (Terras's CST `S0001`, restricted to numbers that do not reach 1.) -/
def S0073 : Prop :=
  VerifiedUpTo 1500000000 →
    ∀ n k : ℕ, 2 ≤ n → ¬ Reaches T n 1 → 3 ^ (oddCount T n k) < 2 ^ k →
      ∃ j, j ≤ k ∧ T^[j] n < n

end Collatz.S
