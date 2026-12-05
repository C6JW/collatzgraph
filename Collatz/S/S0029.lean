import Collatz.Defs

namespace Collatz.S

/-- Finite 5/8-stopping time: every `n > 0` has some prefix length `k ≥ 1` at which at most
5/8 of the orbit points `n, …, T^[k-1] n` are odd (`8 · oddCount ≤ 5 · k`).
This is the coefficient stopping condition of `S0002` with the threshold `log 2 / log 3`
lowered to `5/8`. By `S0007` (the method of `S0004`) it forces every `n ≥ 32` to drop below
itself, so it implies the Goal; and the Goal implies it (the orbit ends in `1, 2, 1, 2, …`). -/
def S0029 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k, 0 < k ∧ 8 * oddCount T n k ≤ 5 * k

end Collatz.S
