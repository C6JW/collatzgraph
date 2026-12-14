import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- The Legendre regime of paradoxical segments is empty (run-indexed quadratic dip): if
`n > 0`, `3^q < 2^j` (`q` = number of odd values among `n, …, T^[j-1] n`) and `T^[j] n ≥ n`,
then some `T^[i] n` with `i < j` is odd and `< 3 q (m+1)`, where `m` counts the indices `i < j`
with `T^[i] n` even and `T^[i+1] n` odd. -/
def S0324 : Prop :=
  ∀ n j : ℕ, 0 < n → 3 ^ (oddCount T n j) < 2 ^ j → n ≤ T^[j] n →
    ∃ i, i < j ∧ T^[i] n % 2 = 1 ∧
      T^[i] n < 3 * oddCount T n j * (((Finset.range j).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1)

end Collatz.S
