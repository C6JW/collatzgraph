import Collatz.S.S0312
import Collatz.S.S0314
import Collatz.S.S0439
import Collatz.S.S0440

namespace Collatz.S

/-- Bridge: Positive component + no positive divergent mass + no positive cycle basin give S0314 -/
def S0443 : Prop := Collatz.S.S0312 → Collatz.S.S0439 → Collatz.S.S0440 → Collatz.S.S0314

end Collatz.S
