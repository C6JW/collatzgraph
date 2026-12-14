import Collatz.S.S0007
import Collatz.S.S0008
import Collatz.S.S0333
import Collatz.S.S0353

namespace Collatz.S

/-- Bridge: Sub-log2-3 prefix telescoping + large-n CST + odd-heavy prefixes give Brox for CST failures -/
def S0355 : Prop := Collatz.S.S0333 → Collatz.S.S0008 → Collatz.S.S0007 → Collatz.S.S0353

end Collatz.S
