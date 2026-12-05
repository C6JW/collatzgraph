import Collatz.Known.Defs.Dichotomy

namespace Collatz.Loop

/-- T010 (PROVE, converse of T004). For `n > 0`: the orbit is unbounded iff for every
ratio `c/d < log 2 / log 3` (i.e. `3^c < 2^d`) the odd-step fraction is eventually `≥ c/d`.
I.e. divergence ⟺ liminf of the odd-step density ≥ log 2 / log 3; bounded orbits end in a
cycle whose odd density `a/p` is strictly below it (`3^a < 2^p`, from T003). -/
def T010_statement : Prop :=
  ∀ n : ℕ, 0 < n →
    (¬ BoundedOrbit n ↔
      ∀ c d : ℕ, 3 ^ c < 2 ^ d → ∃ K, ∀ k, K ≤ k → c * k ≤ d * oddCount T n k)

end Collatz.Loop
