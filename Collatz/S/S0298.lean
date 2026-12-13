import Collatz.S.S0008
import Collatz.S.S0022
import Collatz.S.S0297

namespace Collatz.S

/-- Bridge: Short-k and large-n CST give the cycle-minimum tau bound -/
def S0298 : Prop := Collatz.S.S0022 → Collatz.S.S0008 → Collatz.S.S0297

end Collatz.S
