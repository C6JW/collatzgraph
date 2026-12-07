import Collatz.Defs

namespace Collatz.S

/-- Divergent orbits eventually have no odd-light short rising windows (unconditional, no
`VerifiedUpTo`): if `n > 0` and the orbit of `n` is unbounded, then there is a time `i0` such that
for every `i ≥ i0` and every window length `j ≤ 100000` with `T^[i] n ≤ T^[j] (T^[i] n)`, the
window is odd-heavy: `2^j ≤ 3^q`, where `q` is the number of odd values among
`T^[i] n, …, T^[i+j-1] n`. -/
def S0058 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ M : ℕ, ∃ i, M < T^[i] n) →
    ∃ i0 : ℕ, ∀ i j : ℕ, i0 ≤ i → j ≤ 100000 → T^[i] n ≤ T^[j] (T^[i] n) →
      2 ^ j ≤ 3 ^ (oddCount T (T^[i] n) j)

end Collatz.S
