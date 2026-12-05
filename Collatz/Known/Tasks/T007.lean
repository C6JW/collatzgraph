import Collatz.Known.Tasks.T006
import Mathlib.Data.Set.Card

namespace Collatz.Loop

/-- T007 (PROVE, bridge; Terras's density theorem from T006). If T006 holds then the integers
`n ≥ 2` with infinite stopping time have natural density 0: for every `m ≥ 1`, eventually
fewer than `x/m` of them lie in `[2, x]`.
(Route: for `n > 6^k`, `n` not dropping by step `k` forces `n mod 2^k ∈ coeffBad k`,
because `2^k T^k n = 3^a n + corr n k` and `corr n k ≤ 6^k`.) -/
def T007_statement : Prop :=
  T006_statement →
    ∀ m : ℕ, 0 < m → ∃ X, ∀ x, X ≤ x →
      m * Set.ncard {n : ℕ | 2 ≤ n ∧ n ≤ x ∧ NoStop n} ≤ x

end Collatz.Loop
