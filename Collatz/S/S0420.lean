import Collatz.S.S0007
import Collatz.S.S0008
import Collatz.S.S0293
import Collatz.S.S0417
import Collatz.S.S0418
import Collatz.S.S0419

namespace Collatz.S

/-- Bridge: Segment run-sum + continued fraction + large-n CST + odd-heavy prefixes + sharp telescoping confine few-run CST failures -/
def S0420 : Prop := Collatz.S.S0417 → Collatz.S.S0293 → Collatz.S.S0008 → Collatz.S.S0007 → Collatz.S.S0418 → Collatz.S.S0419

end Collatz.S
