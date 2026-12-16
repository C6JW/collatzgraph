import Collatz.S.S0008
import Collatz.S.S0205
import Collatz.S.S0472

namespace Collatz.S

/-- Bridge: Free-window telescoping + large-n CST give near-linear run count for CST failures -/
def S0475 : Prop := Collatz.S.S0472 → Collatz.S.S0008 → Collatz.S.S0205

end Collatz.S
