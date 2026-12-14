import Collatz.S.S0023
import Collatz.S.S0182
import Collatz.S.S0319

namespace Collatz.S

/-- Bridge: Height bound over 3x+d plus no cycles give the CST wall S0023 -/
def S0321 : Prop := Collatz.S.S0319 → Collatz.S.S0182 → Collatz.S.S0023

end Collatz.S
