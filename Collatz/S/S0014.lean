import Collatz.Goal
import Collatz.S.S0010
import Collatz.S.S0011

namespace Collatz.S

/-- Bridge: G plus the one-marker lemmas give SRS termination -/
def S0014 : Prop := Collatz.S.Goal → Collatz.S.S0011 → Collatz.S.S0010

end Collatz.S
