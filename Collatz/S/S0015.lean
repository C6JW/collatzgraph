import Collatz.Goal
import Collatz.S.S0012

namespace Collatz.S

/-- Bridge: Tag halting implies G -/
def S0015 : Prop := Collatz.S.S0012 → Collatz.S.Goal

end Collatz.S
