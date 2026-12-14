import Collatz.S.S0007
import Collatz.S.S0008
import Collatz.S.S0205
import Collatz.S.S0310

namespace Collatz.S

/-- Bridge: Cubic glide ceiling + large-n CST + odd-heavy prefixes give near-linear run count for CST failures -/
def S0311 : Prop := Collatz.S.S0310 → Collatz.S.S0008 → Collatz.S.S0007 → Collatz.S.S0205

end Collatz.S
