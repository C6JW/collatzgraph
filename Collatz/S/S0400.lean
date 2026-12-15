import Collatz.Defs

namespace Collatz.S

/-- Basins are multiplicatively dense: for every `m > 0` not divisible by 3 and every `q > 0`,
there is `X` such that every window `[x, x + x/q]` with `x ≥ X` contains some `n` whose orbit
hits `m` (stated without division: `x ≤ n` and `q · n ≤ (q + 1) · x`). No assumption on whether
`m` reaches 1. -/
def S0400 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ 3 ∣ m →
    ∀ q : ℕ, 0 < q →
      ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
        ∃ n : ℕ, x ≤ n ∧ q * n ≤ (q + 1) * x ∧ Reaches T n m

end Collatz.S
