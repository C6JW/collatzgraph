import Collatz.Defs
import Collatz.Known.Defs.CarryLess

namespace Collatz.Loop

/-- T005 (SIMILAR WORLD). The Goal in the carry-less world: every positive `n` reaches 1
under `CL` (Collatz with `3n+1` computed in GF(2)[x], i.e. without carries).
Known theorem (Hicks–Mullen–Yucas–Zavislak 2008). -/
def T005_statement : Prop := ∀ n : ℕ, 0 < n → Reaches CL n 1

end Collatz.Loop
