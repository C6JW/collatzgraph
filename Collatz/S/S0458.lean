import Collatz.S.S0250
import Collatz.S.S0376
import Collatz.S.S0457

namespace Collatz.S

/-- Bridge: First-passage rule plus sharp linearization give the orbit-height certificate -/
def S0458 : Prop := Collatz.S.S0250 → Collatz.S.S0376 → Collatz.S.S0457

end Collatz.S
