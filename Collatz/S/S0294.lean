import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Unconditional "no m-cycles for m ≤ 20": every nontrivial cycle of `T`
(`x ≥ 3`, `T^[p] x = x`, `p > 0`) has at least 21 local minima per period, counted as in
`S0020`/`S0122` (indices `i < p` with `T^i x` even and `T^(i+1) x` odd).
No verification hypothesis: the only computation used is the kernel-checked `S0166`. -/
def S0294 : Prop :=
  ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
    21 ≤ ((Finset.range p).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card

end Collatz.S
