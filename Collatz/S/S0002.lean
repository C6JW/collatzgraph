import Collatz.Defs

namespace Collatz.S

/-- Finite coefficient stopping time: every `n ≥ 2` has some `k` with `3^a < 2^k`, where
`a` is the number of odd values among the first `k` orbit points. This depends only on the
parity sequence of `n`. -/
def S0002 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ k, 3 ^ (oddCount T n k) < 2 ^ k

end Collatz.S
