import Collatz.Defs

namespace Collatz.S

/-- Terras's Coefficient Stopping Time Conjecture (Terras 1976; Lagarias 1985, Conjecture B):
for every `n ≥ 2`, as soon as the parity coefficient `3^a / 2^k` of the first `k` steps
(`a` = number of odd values among `n, T n, …, T^[k-1] n`) is below 1, the orbit has already
dropped below `n` at some step `j ≤ k`. Equivalently, the stopping time equals the
coefficient stopping time whenever the latter is finite. -/
def S0001 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 3 ^ (oddCount T n k) < 2 ^ k → ∃ j, j ≤ k ∧ T^[j] n < n

end Collatz.S
