import Collatz.Defs

namespace Collatz.S

/-- Divergent orbits are uniformly odd-heavy from infinitely many starting times:
if the orbit of `n > 0` is unbounded and `c/d < log 2 / log 3` (i.e. `3^c < 2^d`), then for
every `N` there is a time `t ≥ N` such that EVERY window of the orbit starting at `t` has odd
fraction above `c/d`: `c · k < d · oddCount T (T^[t] n) k` for all `k ≥ 1`.
(Expected route: take `t` at a record-low point `m = T^[t] n` that never drops below itself
(`K012`), large enough that `2^d > (3 + 1/m)^c`, and apply `S0007` to every prefix from `m`.) -/
def S0030 : Prop :=
  ∀ n c d : ℕ, 0 < n → 3 ^ c < 2 ^ d → (∀ B : ℕ, ∃ j, B < T^[j] n) →
    ∀ N : ℕ, ∃ t, N ≤ t ∧ ∀ k, 0 < k → c * k < d * oddCount T (T^[t] n) k

end Collatz.S
