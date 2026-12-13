import Collatz.Defs

namespace Collatz.S

/-- Polynomial coefficient stopping time above `1.5e9`: every odd `m > 1500000000` has some
`k ≤ (4m)^20` with `3^(q_k) < 2^k`, where `q_k = oddCount T m k` is the number of odd values
among `m, …, T^[k-1] m`. (For each `m` this is a finite check, so the statement is `Π₁`.) -/
def S0268 : Prop :=
  ∀ m : ℕ, m % 2 = 1 → 1500000000 < m →
    ∃ k, k ≤ (4 * m) ^ 20 ∧ 3 ^ (oddCount T m k) < 2 ^ k

end Collatz.S
