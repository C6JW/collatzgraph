import Collatz.Defs

namespace Collatz.S

/-- Near-return at every record of the coefficient walk (S0306 iterated along the chain of
coefficient stopping times): for every `n` and every `j > 0` that is a strict record of
`2^i / 3^(a_i)` (`a_i = oddCount T n i`), i.e. `2^i · 3^(a_j) < 2^j · 3^(a_i)` for all
`i < j`, we have `4 · T^[j] n < 4 · n + j`, i.e. `T^[j] n < n + j/4`.
(The first record is the coefficient stopping time, where this is `S0306`.) -/
def S0424 : Prop :=
  ∀ n j : ℕ, 0 < j →
    (∀ i, i < j → 2 ^ i * 3 ^ (oddCount T n j) < 2 ^ j * 3 ^ (oddCount T n i)) →
    4 * T^[j] n < 4 * n + j

end Collatz.S
