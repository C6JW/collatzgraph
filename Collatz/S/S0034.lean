import Collatz.S.S0011
import Collatz.S.S0032

namespace Collatz.S

/-- Bridge: One-marker lemmas give termination without the halving rule -/
def S0034 : Prop := Collatz.S.S0011 → Collatz.S.S0032

end Collatz.S
