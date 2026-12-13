import Collatz.S.S0001
import Collatz.S.S0149
import Collatz.S.S0268

namespace Collatz.S

/-- Bridge: CST plus polynomial coefficient stopping time give polynomial stopping time -/
def S0270 : Prop := Collatz.S.S0001 → Collatz.S.S0268 → Collatz.S.S0149

end Collatz.S
