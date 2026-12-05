import Collatz.Defs
import Mathlib.Data.Finset.Card

/-! Loop round 2 (DEFINE). Stopping-time notions (Terras 1976). -/

namespace Collatz.Loop

/-- `n` never drops below itself: infinite stopping time. (By T001, Goal holds iff no
`n ≥ 2` has this property.) -/
def NoStop (n : ℕ) : Prop := ∀ j, 1 ≤ j → n ≤ T^[j] n

/-- Residues `r < 2^k` whose coefficient `3^(odd steps)/2^k` after `k` steps is still `≥ 1`
(the "bad" residue classes mod `2^k` in Terras's argument). -/
def coeffBad (k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ oddCount T r k)

end Collatz.Loop
