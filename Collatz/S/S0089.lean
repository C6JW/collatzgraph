import Collatz.Defs

namespace Collatz.S

/-- All-length odd-heaviness with vanishing slack on divergent tails. If `n > 0` has an
unbounded orbit, then for every `r ≥ 1` there is a time `i0` such that every window of ANY
length `j` starting at a time `i ≥ i0` that does not end lower than it started satisfies
`r · 2^j ≤ (r+1) · 3^q`, i.e. `2^j / 3^q ≤ 1 + 1/r`, where `q` is the number of odd values among
`T^[i] n, …, T^[i+j-1] n`. -/
def S0089 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ B : ℕ, ∃ j, B < T^[j] n) →
    ∀ r : ℕ, 0 < r → ∃ i0 : ℕ, ∀ i j : ℕ, i0 ≤ i → T^[i] n ≤ T^[j] (T^[i] n) →
      r * 2 ^ j ≤ (r + 1) * 3 ^ (oddCount T (T^[i] n) j)

end Collatz.S
