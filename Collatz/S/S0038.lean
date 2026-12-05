import Collatz.S.S0001
import Collatz.S.S0036

namespace Collatz.S

/-- Bridge: No large paradoxical start implies CST -/
def S0038 : Prop := Collatz.S.S0036 → Collatz.S.S0001

end Collatz.S
