import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Run-charge inequality at an odd floor (no rise or non-dropping hypothesis). If `n > 0`,
`y > 0` and every odd value among `n, …, T^[j-1] n` is at least `y`, then
`2^j · T^[j] n · y^(m+1) ≤ 3^q · n · (y+1)^(m+1)`, where `q` = number of odd values among
`n, …, T^[j-1] n` and `m` counts the indices `i < j` with `T^[i] n` even and `T^[i+1] n` odd.
Each odd run starting at `x ≥ y` multiplies the error factor by at most `1 + 1/y`. -/
def S0322 : Prop :=
  ∀ n j y : ℕ, 0 < n → 0 < y → (∀ i, i < j → T^[i] n % 2 = 1 → y ≤ T^[i] n) →
    2 ^ j * T^[j] n * y ^ (((Finset.range j).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) ≤
      3 ^ (oddCount T n j) * n * (y + 1) ^ (((Finset.range j).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1)

end Collatz.S
