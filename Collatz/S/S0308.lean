import Collatz.S.S0022
import Collatz.S.S0210
import Collatz.S.S0307

namespace Collatz.S

/-- Bridge: Eliahou CST bound + short-k CST give the CST-K018 import form -/
def S0308 : Prop := Collatz.S.S0210 → Collatz.S.S0022 → Collatz.S.S0307

end Collatz.S
