import Collatz.S.S0004
import Collatz.S.S0007

namespace Collatz.S

/-- Bridge: Odd-heavy prefixes exclude cycles of odd density <= 5/8 -/
def S0009 : Prop := Collatz.S.S0007 → Collatz.S.S0004

end Collatz.S
