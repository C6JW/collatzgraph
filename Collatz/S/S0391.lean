import Collatz.Defs

namespace Collatz.S

/-- Finite coefficient stopping time is polynomially bounded (threshold 1.5e9).
If `m > 1500000000` is odd and has a finite coefficient stopping time (some `K` with
`3^(q_K) < 2^K`), then it already has one at most `(4m)^20`: some `k ≤ (4m)^20` with
`3^(q_k) < 2^k`. Here `q_k = oddCount T m k` is the number of odd values among
`m, …, T^[k-1] m`. For each `m` and `K` the conclusion is a finite check, so this is `Π₁`. -/
def S0391 : Prop :=
  ∀ m K : ℕ, m % 2 = 1 → 1500000000 < m → 3 ^ (oddCount T m K) < 2 ^ K →
    ∃ k, k ≤ (4 * m) ^ 20 ∧ 3 ^ (oddCount T m k) < 2 ^ k

end Collatz.S
