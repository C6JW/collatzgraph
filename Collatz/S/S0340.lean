import Collatz.Defs
import Mathlib.Data.Set.Card

namespace Collatz.S

/-- Low factor complexity of the parity tail forces a bounded orbit. Let `n > 0` and `i0`
be a time. Suppose that for infinitely many `k`, the tail parity word from time `i0` has at
most `1.7 k` distinct factors of length `k`. Then the orbit of `n` is bounded. A length-`k`
factor at time `i` is the word `t ↦ T^[i+t] n % 2` for `t < k`. The threshold `1.7` lies
below `1 / log₂(3/2) ≈ 1.7095`. -/
def S0340 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i0 : ℕ,
    (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      10 * ((fun i : ℕ => fun t : Fin k => T^[i + (t : ℕ)] n % 2) '' Set.Ici i0).ncard
        ≤ 17 * k) →
    ∃ B : ℕ, ∀ j : ℕ, T^[j] n ≤ B

end Collatz.S
