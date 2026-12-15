import Collatz.Defs

namespace Collatz.S

/-- Upper mirror of slow ancestry: backward paths into any node have odd density at most 5/8 up
to a constant. For every `m > 0` there is `C` such that every `n, k` with `T^[k] n = m` satisfy
`8 · oddCount T n k ≤ 5 · k + C`. (Paths that wind around a cycle through `m` are included, so
this fails at every point of a nontrivial cycle, whose odd density exceeds 5/8 by S0004.) -/
def S0406 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℕ, ∀ n k : ℕ, T^[k] n = m → 8 * oddCount T n k ≤ 5 * k + C

end Collatz.S
