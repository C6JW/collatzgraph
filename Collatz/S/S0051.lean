import Collatz.Defs

namespace Collatz.S

/-- Rising segments are odd-heavy, with the least odd term as the scale (product formula;
Rozier–Terracol 2026, Thm 4.2 with the minimum in place of the harmonic mean). If `n > 0`,
`T^[j] n ≥ n`, and every odd value among `n, T n, …, T^[j-1] n` is at least `m > 0`, then
`2^j · m^q ≤ (3m+1)^q`, where `q` is the number of those odd values.
Unlike `S0007`, the segment may go below `n` in between. -/
def S0051 : Prop :=
  ∀ n j m : ℕ, 0 < n → 0 < m → n ≤ T^[j] n →
    (∀ i, i < j → T^[i] n % 2 = 1 → m ≤ T^[i] n) →
    2 ^ j * m ^ (oddCount T n j) ≤ (3 * m + 1) ^ (oddCount T n j)

end Collatz.S
