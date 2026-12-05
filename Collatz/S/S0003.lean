import Collatz.Defs

namespace Collatz.S

/-- Parity balance infinitely often: for every `n > 0` there are arbitrarily large `k` such
that fewer than 5/8 of the first `k` orbit points are odd (`8 · oddCount < 5 · k`).
(5/8 < log 2 / log 3 ≈ 0.6309.) -/
def S0003 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ K : ℕ, ∃ k, K ≤ k ∧ 8 * oddCount T n k < 5 * k

end Collatz.S
