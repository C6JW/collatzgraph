import Collatz.Defs

namespace Collatz.S

/-- No nontrivial cycle has a balanced (Sturmian/Christoffel-type) parity word. If `n > 0` is
periodic, `T^[p] n = n` with `p > 0`, and the parity word of its orbit is balanced (any two
windows of the same length `L`, starting at any times `i` and `j`, contain numbers of odd values
that differ by at most 1), then `n` is 1 or 2 (the trivial cycle). This is the cycle-side
companion of S0242/S0340. -/
def S0453 : Prop :=
  ∀ n p : ℕ, 0 < n → 0 < p → T^[p] n = n →
    (∀ i j L : ℕ, oddCount T (T^[i] n) L ≤ oddCount T (T^[j] n) L + 1) →
    n = 1 ∨ n = 2

end Collatz.S
