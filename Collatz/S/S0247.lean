import Collatz.S.S0023
import Collatz.S.S0027
import Collatz.S.S0035
import Collatz.S.S0246

namespace Collatz.S

/-- Bridge: Short adjusted CST + long-tau growth + Rhin give adjusted CST -/
def S0247 : Prop := Collatz.S.S0246 → Collatz.S.S0023 → Collatz.S.S0035 → Collatz.S.S0027

end Collatz.S
