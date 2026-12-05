import Collatz.Defs

namespace Collatz.S

/-- Applegate–Lagarias (2003): infinitely many `n` reach 1 with total stopping time
`σ(n) ≥ 29/(29 log 2 − 14 log 3) · log n ≈ 6.14316 log n`. Without logs: every `k` with
`T^k n = 1` satisfies `n^29 · 3^(14k) ≤ 2^(29k)`. -/
def S0021 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ Reaches T n 1 ∧
    ∀ k, T^[k] n = 1 → n ^ 29 * 3 ^ (14 * k) ≤ 2 ^ (29 * k)

end Collatz.S
