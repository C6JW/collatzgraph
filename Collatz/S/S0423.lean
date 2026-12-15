import Collatz.Defs

namespace Collatz.S

/-- The period is the strict maximum of the coefficient walk from the cycle minimum:
if `m ≥ 2` is periodic (`T^[p] m = m`, `p > 0`) and is the minimum of its orbit
(`m ≤ T^[j] m` for all `j`), then for every `j < p` we have
`2^j / 3^(a_j) < 2^p / 3^(a_p)` (with `a_j = oddCount T m j`), stated without division as
`2^j · 3^(a_p) < 2^p · 3^(a_j)`. Equivalently every suffix of the period ending at the
minimum is coefficient-contracting (`3^(a_p - a_j) < 2^(p - j)`), and the chain of
coefficient stopping times started at `m` returns to `m` exactly at time `p`. -/
def S0423 : Prop :=
  ∀ m p : ℕ, 2 ≤ m → 0 < p → T^[p] m = m → (∀ j, m ≤ T^[j] m) →
    ∀ j, j < p → 2 ^ j * 3 ^ (oddCount T m p) < 2 ^ p * 3 ^ (oddCount T m j)

end Collatz.S
