import Collatz.Defs

namespace Collatz.S

/-- Every divergent orbit passes through a point of infinite coefficient stopping time:
if the orbit of `n > 0` is unbounded, then some orbit point `m = T^[t] n ≥ 2` has
`2^k ≤ 3^a` for every `k` (`a` = number of odd values among `m, …, T^[k-1] m`), i.e. the
coefficient `3^a / 2^k` of `m` never drops below 1. -/
def S0048 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ B : ℕ, ∃ j, B < T^[j] n) →
    ∃ t, 2 ≤ T^[t] n ∧ ∀ k, 2 ^ k ≤ 3 ^ (oddCount T (T^[t] n) k)

end Collatz.S
