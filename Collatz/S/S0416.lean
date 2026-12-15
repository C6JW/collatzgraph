import Collatz.Defs

namespace Collatz.S

/-- Slow descenders in every residue class: for every modulus `m > 0` and residue `r`, there are
arbitrarily large `n ≡ r (mod m)` that reach 1 and satisfy the Applegate–Lagarias slowness
`n^29 · 3^(14k) ≤ 2^(29k)` at every `k` with `T^[k] n = 1`. -/
def S0416 : Prop :=
  ∀ m r : ℕ, 0 < m → ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ n % m = r % m ∧ Reaches T n 1 ∧
    ∀ k, T^[k] n = 1 → n ^ 29 * 3 ^ (14 * k) ≤ 2 ^ (29 * k)

end Collatz.S
