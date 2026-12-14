import Collatz.Defs

namespace Collatz.S

/-- Late non-contracting windows inside an excursion: for every `N` there are `n ≥ max N 2`
and times `j, w` with `n^2 ≤ 2^j` (the window starts after `2 · log₂ n` steps, i.e. beyond the
2-adic horizon of `n`) and `n ≤ 2^w` (the window has length at least `log₂ n`), such that the
window `[j, j+w)` is non-contracting (`2^w ≤ 3^b`, `b` = odd values among
`T^[j] n, …, T^[j+w-1] n`), and the whole prefix up to `j + w` lies inside the coefficient
excursion of `n` (`2^i ≤ 3^(oddCount T n i)` for every `i ≤ j + w`). -/
def S0330 : Prop :=
  ∀ N : ℕ, ∃ n j w : ℕ, N ≤ n ∧ 2 ≤ n ∧ n ^ 2 ≤ 2 ^ j ∧ n ≤ 2 ^ w ∧
    2 ^ w ≤ 3 ^ (oddCount T (T^[j] n) w) ∧
    ∀ i, i ≤ j + w → 2 ^ i ≤ 3 ^ (oddCount T n i)

end Collatz.S
