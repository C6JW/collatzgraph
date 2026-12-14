import Collatz.S.S0183
import Collatz.S.S0310
import Collatz.S.S0372

namespace Collatz.S

/-- Bridge: Cubic glide ceiling at the cycle minimum plus min < p^15 give the cycle height ceiling -/
def S0373 : Prop := Collatz.S.S0310 → Collatz.S.S0183 → Collatz.S.S0372

end Collatz.S
