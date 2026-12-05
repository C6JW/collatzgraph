import Collatz.S.S0001
import Collatz.S.S0007
import Collatz.S.S0027

namespace Collatz.S

/-- Bridge: Adjusted coefficient stopping plus S0007 gives CST -/
def S0028 : Prop := Collatz.S.S0027 → Collatz.S.S0007 → Collatz.S.S0001

end Collatz.S
