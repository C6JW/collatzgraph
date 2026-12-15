import Collatz.Defs

namespace Collatz.S

/-- Glide pinning: if `n ≥ 2` first goes below itself at step `s` (`T^[s] n < n` and
`n ≤ T^[j] n` for all `j < s`), then the parity coefficient stays above `1/2` before the drop
(`2^j < 2 · 3^(a_j)` for every `j < s`) and at the drop `2^s < 4 · 3^(a_s)`
(`a_j = oddCount T n j`). So the stopping time lies between the coefficient-1 and the
coefficient-1/2 stopping times of the parity walk, and `s` is `⌈a_s log₂ 3⌉` or one more. -/
def S0385 : Prop :=
  ∀ n s : ℕ, 2 ≤ n → T^[s] n < n → (∀ j, j < s → n ≤ T^[j] n) →
    (∀ j, j < s → 2 ^ j < 2 * 3 ^ (oddCount T n j)) ∧
      2 ^ s < 4 * 3 ^ (oddCount T n s)

end Collatz.S
