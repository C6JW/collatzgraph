import Collatz.S.S0035
import Collatz.S.S0424
import Collatz.S.S0425

namespace Collatz.S

/-- Bridge: Record near-returns plus Rhin give the record-gap bound for cycle minima -/
def S0427 : Prop := Collatz.S.S0424 → Collatz.S.S0035 → Collatz.S.S0425

end Collatz.S
