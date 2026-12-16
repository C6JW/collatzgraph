import Collatz.Defs
import Collatz.D.CarryLessGeneral
import Collatz.D.StretchCL

namespace Collatz.S

open Collatz.D.CarryLessGeneral Collatz.D.StretchCL

/-- k-fold stretch semiconjugacy between carry-less worlds: if `m` is odd and `m^k = m'(x^k)`
in GF(2)[x], put `A = Σ_{j<k} m^(k-1-j) x^j` and `D_k(g) = A · g(x^k)`. Then for every `g`
the first `k` letters of the `CLG m`-parity sequence of `D_k(g)` all equal the parity of `g`,
and `(CLG m)^[k] (D_k g) = D_k (CLG m' g)`. (For `k = 2` this is the doubling map of `S0125`.) -/
def S0491 : Prop :=
  ∀ k m m' g : ℕ, 1 ≤ k → m % 2 = 1 → clPow m k = spread k m' →
    (∀ j : ℕ, j < k →
        (CLG m)^[j] (clMulG (stretchMul m k) (spread k g)) % 2 = g % 2) ∧
      (CLG m)^[k] (clMulG (stretchMul m k) (spread k g)) =
        clMulG (stretchMul m k) (spread k (CLG m' g))

end Collatz.S
