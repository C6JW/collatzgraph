import Collatz.Goal
import Collatz.S.S0010

namespace Collatz.S

/-- Bridge: SRS termination implies G -/
def S0013 : Prop := Collatz.S.S0010 → Collatz.S.Goal

end Collatz.S
