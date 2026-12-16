import Collatz.S.S0024
import Collatz.S.S0093
import Collatz.S.S0346
import Collatz.S.S0484

namespace Collatz.S

/-- Bridge: 50 log2 n tau bound plus ratio-3 window plus infinite-tau-diverges give the quantitative certificate -/
def S0485 : Prop := Collatz.S.S0024 → Collatz.S.S0346 → Collatz.S.S0093 → Collatz.S.S0484

end Collatz.S
