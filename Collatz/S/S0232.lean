import Collatz.Goal
import Collatz.S.S0229

namespace Collatz.S

/-- Bridge: Collatz implies no positive integer has a doubled parity word -/
def S0232 : Prop := Collatz.S.Goal → Collatz.S.S0229

end Collatz.S
