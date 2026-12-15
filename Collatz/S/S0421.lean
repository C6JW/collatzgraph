import Collatz.Defs

namespace Collatz.S

/-- Legendre-regime CST failures below Eliahou's denominator sit at one point: if `n ≥ 2`,
`2k² ≤ n`, `a = oddCount T n k < 10781274`, `3^a < 2^k`, and the orbit does not go below `n`
within `k` steps (`n ≤ T^[j] n` for all `j ≤ k`), then `(k, a)` is `(301994, 190537)` or
`(603988, 381074)` and `n < 985000000000`. -/
def S0421 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 2 * k ^ 2 ≤ n → oddCount T n k < 10781274 →
    3 ^ (oddCount T n k) < 2 ^ k →
    (∀ j, j ≤ k → n ≤ T^[j] n) →
    ((k = 301994 ∧ oddCount T n k = 190537) ∨ (k = 603988 ∧ oddCount T n k = 381074)) ∧
      n < 985000000000

end Collatz.S
