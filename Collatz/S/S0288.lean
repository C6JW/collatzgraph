import Collatz.S.S0171
import Collatz.S.S0285
import Collatz.S.S0286

namespace Collatz.S

/-- Bridge: Divergent basin count plus cycle basin count give the counterexample count -/
def S0288 : Prop := Collatz.S.S0171 → Collatz.S.S0285 → Collatz.S.S0286

end Collatz.S
