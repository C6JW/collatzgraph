import Collatz.Defs

namespace Collatz.S

/-- Divergence = bounded normalized trajectory. For `n > 0`, the orbit of `n` is unbounded
if and only if there is a constant `C` with `2^t · T^[t] n ≤ C · 3^(a_t)` for every `t`,
where `a_t = oddCount T n t` is the number of odd values among `n, …, T^[t-1] n`.
(So a divergent orbit stays within a bounded factor of its linear model `n · 3^(a_t) / 2^t`:
the `+1` corrections multiply up to a finite total.) -/
def S0088 : Prop :=
  ∀ n : ℕ, 0 < n →
    ((∀ B : ℕ, ∃ j, B < T^[j] n) ↔
      ∃ C : ℕ, ∀ t : ℕ, 2 ^ t * T^[t] n ≤ C * 3 ^ (oddCount T n t))

end Collatz.S
