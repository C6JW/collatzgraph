import Collatz.Defs

namespace Collatz.S

/-- Unconditional tight dichotomy (`S0142` without its non-dropping hypothesis). For every
`m > 0`, either
(A) some `k ≤ (4m)^20` has `3^(q_k) < 2^k` (coefficient stopping time at most `(4m)^20`), or
(B) there are `k ≥ 1` and `e` with `k + e ≤ (4m)^20`, `3^(q_k) < 2^(k+e)` and
`3m · 2^(k+e) ≤ (3m+1) · 3^(q_k)`, i.e. `1 < 2^(k+e) / 3^(q_k) ≤ 1 + 1/(3m)`.
Here `q_k = oddCount T m k` is the number of odd values among `m, …, T^[k-1] m`. -/
def S0267 : Prop :=
  ∀ m : ℕ, 0 < m →
    (∃ k, k ≤ (4 * m) ^ 20 ∧ 3 ^ (oddCount T m k) < 2 ^ k) ∨
    (∃ k e : ℕ, 1 ≤ k ∧ k + e ≤ (4 * m) ^ 20 ∧
      3 ^ (oddCount T m k) < 2 ^ (k + e) ∧
      3 * m * 2 ^ (k + e) ≤ (3 * m + 1) * 3 ^ (oddCount T m k))

end Collatz.S
