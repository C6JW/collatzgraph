import Collatz.Defs
import Collatz.Known.Defs.Dichotomy

namespace Collatz.Loop

/-- T004 (IMPORT / own elementary derivation). A divergent orbit must be "odd-heavy":
if the orbit of `n` is unbounded then, for every ratio `c/d < log 2 / log 3`
(i.e. `3^c < 2^d`), eventually at least a fraction `c/d` of the steps are odd.
So any divergent orbit has liminf odd-density ≥ log 2 / log 3 ≈ 0.6309. -/
def T004_statement : Prop :=
  ∀ n c d : ℕ, ¬ BoundedOrbit n → 3 ^ c < 2 ^ d →
    ∃ K, ∀ k, K ≤ k → c * k ≤ d * oddCount T n k

end Collatz.Loop
