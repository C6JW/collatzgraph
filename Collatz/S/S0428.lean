import Collatz.Defs

namespace Collatz.S

/-- Line rigidity of the coefficient walk on Legendre-scale non-dropping stretches: if `n ≥ 2`,
`K^2 ≤ n`, and the orbit does not go below `n` during the first `K` steps
(`n ≤ T^[t] n` for all `t ≤ K`), then any two times `j, j' ≤ K` at which the parity
coefficient is contracting (`3^(a_j) < 2^j`, `3^(a_j') < 2^j'`, where `a_t = oddCount T n t`)
lie on one line through the origin: `j · a_j' = j' · a_j`. -/
def S0428 : Prop :=
  ∀ n K j j' : ℕ, 2 ≤ n → K ^ 2 ≤ n → (∀ t, t ≤ K → n ≤ T^[t] n) →
    j ≤ K → j' ≤ K →
    3 ^ (oddCount T n j) < 2 ^ j → 3 ^ (oddCount T n j') < 2 ^ j' →
    j * oddCount T n j' = j' * oddCount T n j

end Collatz.S
