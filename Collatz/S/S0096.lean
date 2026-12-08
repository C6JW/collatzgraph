import Collatz.S.S0048
import Collatz.S.S0093
import Collatz.S.S0094

namespace Collatz.S

/-- Bridge: Converse of S0048 plus S0048 give S0002 <-> NoDivergent -/
def S0096 : Prop := Collatz.S.S0093 → Collatz.S.S0048 → Collatz.S.S0094

end Collatz.S
