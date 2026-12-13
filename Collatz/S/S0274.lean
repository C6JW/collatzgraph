import Collatz.S.S0149
import Collatz.S.S0182
import Collatz.S.S0273

namespace Collatz.S

/-- Bridge: No cycles plus polynomial glide ceiling give polynomial stopping time -/
def S0274 : Prop := Collatz.S.S0273 → Collatz.S.S0182 → Collatz.S.S0149

end Collatz.S
