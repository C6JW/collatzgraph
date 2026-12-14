import Collatz.Defs

namespace Collatz.S

/-- Polynomial height ceiling for cycles: every element `x ≥ 3` of a cycle of period `p > 0`
(`T^[p] x = x`) satisfies `x ≤ p^48`. So the whole cycle, not just its minimum (`S0183`:
minimum `< p^15`), lies below a fixed power of its period. -/
def S0372 : Prop :=
  ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x → x ≤ p ^ 48

end Collatz.S
