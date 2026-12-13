import Collatz.S.S0023
import Collatz.S.S0035
import Collatz.S.S0040
import Collatz.S.S0263

namespace Collatz.S

/-- Bridge: Long-tau growth + Rhin + S0040 give X_tf -/
def S0266 : Prop := Collatz.S.S0023 → Collatz.S.S0035 → Collatz.S.S0040 → Collatz.S.S0263

end Collatz.S
