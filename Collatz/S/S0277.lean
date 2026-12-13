import Collatz.S.S0001
import Collatz.S.S0036
import Collatz.S.S0276

namespace Collatz.S

/-- Bridge: Late-paradox bound plus CST give Rozier-Terracol S0036 -/
def S0277 : Prop := Collatz.S.S0276 → Collatz.S.S0001 → Collatz.S.S0036

end Collatz.S
