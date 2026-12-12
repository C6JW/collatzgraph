import Collatz.Defs

namespace Collatz.S

/-- Length-free margin dip (vanishing slack by window minimum, not by start).
For every `r ≥ 1` there is `M` such that every repetition-free rising window
(`T^[i] x ≠ T^[i'] x` for `i < i' ≤ j`, and `x ≤ T^[j] x`) whose coefficient is below
`r/(r+1)` — i.e. `(r+1) · 3^q < r · 2^j`, `q` = number of odd values among
`x, …, T^[j-1] x` — passes through an odd value `T^[i] x < M` at some step `i < j`.
No bound on the length `j` is assumed. -/
def S0252 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ M : ℕ, ∀ x j : ℕ,
    (∀ i i' : ℕ, i < i' → i' ≤ j → T^[i] x ≠ T^[i'] x) →
    x ≤ T^[j] x →
    (r + 1) * 3 ^ (oddCount T x j) < r * 2 ^ j →
    ∃ i, i < j ∧ T^[i] x % 2 = 1 ∧ T^[i] x < M

end Collatz.S
