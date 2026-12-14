import Collatz.Defs

namespace Collatz.S

/-- No divergent orbit has an eventually `C`-balanced parity word, i.e. one of bounded
discrepancy. Let `n > 0` and let `C` be any constant. Suppose that from some time `i0` on,
any two equal-length windows of the parity word contain numbers of odd values differing by at
most `C`. Then the orbit of `n` is bounded. `C = 1` is S0242. -/
def S0341 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ C : ℕ,
    (∃ i0 : ℕ, ∀ i j L : ℕ, i0 ≤ i → i0 ≤ j →
      oddCount T (T^[i] n) L ≤ oddCount T (T^[j] n) L + C) →
    ∃ B : ℕ, ∀ j : ℕ, T^[j] n ≤ B

end Collatz.S
