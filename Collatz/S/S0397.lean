import Collatz.Defs
import Mathlib.Data.Set.Card

namespace Collatz.S

/-- Universal polynomial basin: every `m > 0` not divisible by 3 is reached from at least
`(x/C)^(1/3)` starting points in `(0, x]`: there is `C > 0` such that for every `x ≥ m`,
`x ≤ C · #{n : 0 < n ≤ x, the orbit of n hits m}^3`. No assumption on whether `m` reaches 1,
lies on a cycle, or diverges. -/
def S0397 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ 3 ∣ m →
    ∃ C : ℕ, 0 < C ∧ ∀ x : ℕ, m ≤ x →
      x ≤ C * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n m}) ^ 3

end Collatz.S
