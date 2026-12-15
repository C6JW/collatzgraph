import Collatz.Defs
import Mathlib.Data.Set.Card

namespace Collatz.S

/-- Fast descenders (those reaching 1 faster than the Applegate–Lagarias 14/29 rate, i.e.
with some `k`, `T^[k] n = 1` and `2^(29k) < n^29 · 3^(14k)`) have natural density zero:
for every `m > 0`, eventually `m · #{0 < n ≤ x fast} ≤ x`. -/
def S0415 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    m * Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧
      ∃ k, T^[k] n = 1 ∧ 2 ^ (29 * k) < n ^ 29 * 3 ^ (14 * k)} ≤ x

end Collatz.S
