import Collatz.Defs
import Mathlib.Data.Set.Card

namespace Collatz.S

/-- Cycle half of S0171: if `p > 0` lies on a cycle of `T` (`T^[k] p = p`, `k > 0`) and `p` does
not reach `1` (a nontrivial cycle), then there is `C > 0` such that for every `x ≥ p`,
`x ≤ C · B(x)^3`, where `B(x)` is the number of `n` with `0 < n ≤ x` whose orbit reaches `p`. -/
def S0285 : Prop :=
  ∀ p k : ℕ, 0 < p → 0 < k → T^[k] p = p → ¬ Reaches T p 1 →
    ∃ C : ℕ, 0 < C ∧ ∀ x : ℕ, p ≤ x →
      x ≤ C * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n p}) ^ 3

end Collatz.S
