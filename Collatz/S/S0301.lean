import Collatz.S.S0002
import Collatz.S.S0094
import Collatz.S.S0196
import Collatz.S.S0197

namespace Collatz.S

/-- Bridge: No divergence plus S0197 give the 6 mod 8 core -/
def S0301 : Prop := Collatz.S.S0002 → Collatz.S.S0094 → Collatz.S.S0197 → Collatz.S.S0196

end Collatz.S
