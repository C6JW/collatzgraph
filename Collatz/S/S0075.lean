import Collatz.S.S0008
import Collatz.S.S0023
import Collatz.S.S0053
import Collatz.S.S0073

namespace Collatz.S

/-- Bridge: Odd-heavy rising windows + large-n CST + long-tau growth give CST on counterexample orbits -/
def S0075 : Prop := Collatz.S.S0053 → Collatz.S.S0008 → Collatz.S.S0023 → Collatz.S.S0073

end Collatz.S
