import Collatz.Defs
import Collatz.Goal

namespace Collatz.S

/-- Window reduction: if for some `q > 0` there are arbitrarily large `x` such that every `n`
in the window `[x, x + x/q]` reaches 1 (stated as `x ≤ n`, `q · n ≤ (q + 1) · x`), then every
positive integer reaches 1. -/
def S0401 : Prop :=
  (∃ q : ℕ, 0 < q ∧ ∀ X : ℕ, ∃ x : ℕ, X ≤ x ∧
      ∀ n : ℕ, x ≤ n → q * n ≤ (q + 1) * x → Reaches T n 1) →
    Goal

end Collatz.S
