import Collatz.Defs
import Collatz.D.CarryLessFamily
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Carry-less linear telescoping with *some* constant: there is `C : ℕ` such that for every `n`
and every `k`, `2 ^ a ≤ (n + 1) ^ (C · (m + 1))`, where `a = oddCount CL5 n k` and `m` counts the
indices `i < k` with `CL5^[i] n` even and `CL5^[i+1] n` odd. (`S0257`, the case `C = 3`, is
refuted; this asks whether the linear shape survives with any constant.) -/
def S0461 : Prop :=
  ∃ C : ℕ, ∀ n k : ℕ,
    2 ^ (oddCount CL5 n k) ≤
      (n + 1) ^ (C * (((Finset.range k).filter
        (fun i => CL5^[i] n % 2 = 0 ∧ CL5^[i + 1] n % 2 = 1)).card + 1))

end Collatz.S
