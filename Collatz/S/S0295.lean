import Collatz.S.S0004
import Collatz.S.S0183
import Collatz.S.S0219
import Collatz.S.S0292
import Collatz.S.S0293
import Collatz.S.S0294

namespace Collatz.S

/-- Bridge: Run-sum + continued fraction + telescoping + cycle-length + density exclude m<=20 cycles -/
def S0295 : Prop := Collatz.S.S0292 → Collatz.S.S0293 → Collatz.S.S0219 → Collatz.S.S0183 → Collatz.S.S0004 → Collatz.S.S0294

end Collatz.S
