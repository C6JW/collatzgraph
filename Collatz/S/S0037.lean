import Collatz.S.S0007
import Collatz.S.S0008
import Collatz.S.S0035

namespace Collatz.S

/-- Bridge: Rhin's bound plus odd-heavy prefixes give S0008 -/
def S0037 : Prop := Collatz.S.S0035 → Collatz.S.S0007 → Collatz.S.S0008

end Collatz.S
