import Collatz.S.S0283
import Collatz.S.S0376
import Collatz.S.S0383

namespace Collatz.S

/-- Bridge: Sharp linearization turns the parity-only glide ceiling into S0283 -/
def S0386 : Prop := Collatz.S.S0383 → Collatz.S.S0376 → Collatz.S.S0283

end Collatz.S
