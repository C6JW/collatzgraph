import Collatz.S.S0001
import Collatz.S.S0008
import Collatz.S.S0022
import Collatz.S.S0023

namespace Collatz.S

/-- Bridge: Short-k CST + large-n CST + long-tau growth bound give CST -/
def S0025 : Prop := Collatz.S.S0022 → Collatz.S.S0008 → Collatz.S.S0023 → Collatz.S.S0001

end Collatz.S
