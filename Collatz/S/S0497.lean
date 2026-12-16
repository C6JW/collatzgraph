import Collatz.S.S0022
import Collatz.S.S0360
import Collatz.S.S0424
import Collatz.S.S0495

namespace Collatz.S

/-- Bridge: Record near-returns + CST(<=1e5) + S0360 give the orbit-minimum record-gap bound -/
def S0497 : Prop := Collatz.S.S0424 → Collatz.S.S0360 → Collatz.S.S0022 → Collatz.S.S0495

end Collatz.S
