import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

namespace Collatz.S

/-- Near-linear run count for cycles: there is a constant `C` such that every nontrivial cycle
(`x ≥ 3`, `T^[p] x = x`, `p > 0`) satisfies `p ≤ C · (m + 1) · (⌊log₂ p⌋ + 1)`, where `m` is the
number of local minima per period (indices `i < p` with `T^i x` even and `T^(i+1) x` odd, as in
`S0221`). Exponentially stronger than `S0221` (`5p ≤ 120 · 2^m · log₂ p`). -/
def S0371 : Prop :=
  ∃ C : ℕ, ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
    p ≤ C * (((Finset.range p).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card + 1) * (Nat.log 2 p + 1)

end Collatz.S
