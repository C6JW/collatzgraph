import Collatz.S.S0130
import Collatz.S.S0384
import Collatz.S.S0467

namespace Collatz.S

/-- Bridge: Uniform sign-blind gap plus S0130 give the 4n-1 series threshold -/
def S0470 : Prop := Collatz.S.S0467 → Collatz.S.S0130 → Collatz.S.S0384

end Collatz.S
