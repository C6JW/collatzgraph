import Collatz.S.S0093
import Collatz.S.S0346
import Collatz.S.S0347

namespace Collatz.S

/-- Bridge: Ratio-3 window plus infinite-tau-diverges give the explicit one-window certificate -/
def S0349 : Prop := Collatz.S.S0346 → Collatz.S.S0093 → Collatz.S.S0347

end Collatz.S
