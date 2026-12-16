import Collatz.Defs
import Collatz.D.CarryLessFamily
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessFamily Collatz.D.CarryLessGeneral

/-- A self-doubling `CL5` orbit: some `y ≥ 2` reaches its own Frobenius double
`D(y) = (x^2+x+1) · y(x)^2` (computed in GF(2)[x] as `clMulG 7 (clMulG y y)`, the map of `S0125`
for `m = 5`) after `k > 0` steps of `CL5`. -/
def S0460 : Prop :=
  ∃ y k : ℕ, 2 ≤ y ∧ 0 < k ∧ CL5^[k] y = clMulG 7 (clMulG y y)

end Collatz.S
