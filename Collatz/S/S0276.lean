import Collatz.Defs

namespace Collatz.S

/-- No late paradox above 4614 (the non-CST half of Rozier–Terracol `S0036`): if `n > 4614`,
the orbit of `n` has already gone below `n` at some step `i ≤ j` (`T^[i] n < n`), and
`3^q < 2^j` (`q` = number of odd values among `n, …, T^[j-1] n`), then `T^[j] n < n`.
That is, once an orbit has dropped, it never comes back to `≥ n` at a moment when its
parity coefficient `3^q / 2^j` is below 1. -/
def S0276 : Prop :=
  ∀ n i j : ℕ, 4614 < n → i ≤ j → T^[i] n < n →
    3 ^ (oddCount T n j) < 2 ^ j → T^[j] n < n

end Collatz.S
