import Collatz.Defs

namespace Collatz.S

/-- No divergent orbit with an eventually balanced (Sturmian-type) parity word. If `n > 0` and,
from some time `i0` on, the parity word of the orbit of `n` is balanced (any two windows of the
same length `L` starting at times `i, j ≥ i0` contain numbers of odd values that differ by at
most 1), then the orbit of `n` is bounded. -/
def S0242 : Prop :=
  ∀ n : ℕ, 0 < n →
    (∃ i0 : ℕ, ∀ i j L : ℕ, i0 ≤ i → i0 ≤ j →
      oddCount T (T^[i] n) L ≤ oddCount T (T^[j] n) L + 1) →
    ∃ B : ℕ, ∀ j : ℕ, T^[j] n ≤ B

end Collatz.S
