import Collatz.S.S0088
import Collatz.S.S0130
import Collatz.S.S0240

namespace Collatz.S

/-- Bridge: Exact identity turns S0088 into S0130 without the harmonic bound -/
def S0243 : Prop := Collatz.S.S0240 → Collatz.S.S0088 → Collatz.S.S0130

end Collatz.S
