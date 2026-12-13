import Collatz.Defs
import Mathlib.Data.Set.Card

namespace Collatz.S

/-- Counterexamples to the Collatz conjecture are absent or polynomially many: if some `n0 > 0`
does not reach `1`, then there is `C > 0` such that for every `x ≥ n0`, `x ≤ C · E(x)^3`, where
`E(x)` is the number of `n` with `0 < n ≤ x` that do not reach `1`. -/
def S0286 : Prop :=
  ∀ n0 : ℕ, 0 < n0 → ¬ Reaches T n0 1 →
    ∃ C : ℕ, 0 < C ∧ ∀ x : ℕ, n0 ≤ x →
      x ≤ C * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ ¬ Reaches T n 1}) ^ 3

end Collatz.S
