import Collatz.Defs

namespace Collatz.S

/-- Quantitative Rozier–Terracol construction: if `m > 0` never drops below itself
(`m ≤ T^[i] m` for every `i`), then some `2^e · m` starts a paradoxical segment of length
`j ≤ (4m)^20`: `3^q < 2^j` (`q` = number of odd values among the first `j` terms of the orbit
of `2^e · m`) and `T^[j] (2^e · m) ≥ 2^e · m`. -/
def S0077 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ i, m ≤ T^[i] m) →
    ∃ e j : ℕ, j ≤ (4 * m) ^ 20 ∧
      3 ^ (oddCount T (2 ^ e * m) j) < 2 ^ j ∧ 2 ^ e * m ≤ T^[j] (2 ^ e * m)

end Collatz.S
