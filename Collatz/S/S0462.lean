import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Polynomial run telescoping over `ℤ` (between the proved subexponential `S0334` and the open
linear `S0204`): there are constants `C d : ℕ` such that for every `n` and every `k`,
`2 ^ a ≤ (n + 1) ^ (C · (m + 1) ^ d)`, i.e. `a ≤ C (m+1)^d log₂ (n+1)`, where
`a = oddCount T n k` and `m` counts the indices `i < k` with `T^[i] n` even and `T^[i+1] n` odd. -/
def S0462 : Prop :=
  ∃ C d : ℕ, ∀ n k : ℕ,
    2 ^ (oddCount T n k) ≤
      (n + 1) ^ (C * (((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) ^ d)

end Collatz.S
