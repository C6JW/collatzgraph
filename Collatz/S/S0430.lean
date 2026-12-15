import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Run-and-step near-return at every weak record of the coefficient walk (no size, floor or
non-dropping hypothesis). Let `a_i = oddCount T n i` and `m` = number of indices `i < j` with
`T^[i] n` even and `T^[i+1] n` odd. If the coefficient `3^(a_j)/2^j` is at most every earlier
coefficient (`2^i · 3^(a_j) ≤ 2^j · 3^(a_i)` for all `i < j`), then
`3 · 2^j · T^[j] n ≤ 3 · 3^(a_j) · n + 2^j · min (a_j) (3(m+1))`, i.e.
`T^[j] n ≤ (3^(a_j)/2^j) · n + min (a_j/3, m+1)`. -/
def S0430 : Prop :=
  ∀ n j : ℕ,
    (∀ i, i < j → 2 ^ i * 3 ^ (oddCount T n j) ≤ 2 ^ j * 3 ^ (oddCount T n i)) →
    3 * 2 ^ j * T^[j] n ≤
      3 * 3 ^ (oddCount T n j) * n +
        2 ^ j * min (oddCount T n j) (3 * (((Finset.range j).filter
          (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1))

end Collatz.S
