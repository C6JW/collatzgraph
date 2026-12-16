import Collatz.Defs
import Mathlib.Data.Set.Card

namespace Collatz.S

/-- Trade-off between factor complexity and odd density on divergent orbits. Let `n > 0` have an
unbounded orbit, and let `i0`, `c`, `d > 0` be such that for infinitely many `k` the parity word
from time `i0` has at most `(c/d) k` distinct factors of length `k` (a length-`k` factor at time
`i` is `t ↦ T^[i+t] n % 2`, `t < k`). Then there is a constant `D` such that for arbitrarily
large `t`, `2^((c+d) t) ≤ D · 3^(c · a_t)`, where `a_t = oddCount T n t`. In other words the
odd density is at least `(1 + d/c) / log₂ 3` along a sequence of times (the orbit grows at
exponential rate at least `d/c` bits per step). -/
def S0454 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ B : ℕ, ∃ j : ℕ, B < T^[j] n) →
    ∀ i0 c d : ℕ, 0 < d →
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        d * ((fun i : ℕ => fun t : Fin k => T^[i + (t : ℕ)] n % 2) '' Set.Ici i0).ncard
          ≤ c * k) →
      ∃ D : ℕ, ∀ t0 : ℕ, ∃ t : ℕ, t0 ≤ t ∧
        2 ^ ((c + d) * t) ≤ D * 3 ^ (c * oddCount T n t)

end Collatz.S
