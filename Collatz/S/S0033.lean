import Collatz.D.MixedSRS

namespace Collatz.S

open Collatz.D.MixedSRS

/-- Every single-rule deletion of the 11-rule Yolcu–Aaronson–Heule system is terminating:
for each index `i < 11`, the system `rulesAll` with its `i`-th rule removed is terminating.
(Yolcu–Aaronson–Heule, arXiv:2105.14697, Section 4.3: matrix-interpretation proofs were
found for all 11 subproblems.) -/
def S0033 : Prop := ∀ i : ℕ, i < rulesAll.length → Terminating (rulesAll.eraseIdx i)

end Collatz.S
