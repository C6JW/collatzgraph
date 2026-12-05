import Collatz.Defs

namespace Collatz.S

/-- No nontrivial cycle has odd density at most 5/8: if `n > 0` is periodic,
`T^[p] n = n` with `p > 0`, and at most 5/8 of the `p` points `n, …, T^[p-1] n` are odd,
then `n` is 1 or 2 (the trivial cycle). -/
def S0004 : Prop :=
  ∀ n p : ℕ, 0 < n → 0 < p → T^[p] n = n → 8 * oddCount T n p ≤ 5 * p → n = 1 ∨ n = 2

end Collatz.S
