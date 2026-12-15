import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Short nontrivial cycles are highly fragmented: every nontrivial cycle of `T`
(`x ≥ 3`, `T^[p] x = x`, `p > 0`) with fewer than `10781274` odd steps per period
(`oddCount T x p < 10781274`) has at least `97` local minima per period, counted as in
`S0294` (indices `i < p` with `T^i x` even and `T^(i+1) x` odd). -/
def S0422 : Prop :=
  ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x → oddCount T x p < 10781274 →
    97 ≤ ((Finset.range p).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card

end Collatz.S
