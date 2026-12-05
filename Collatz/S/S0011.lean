import Collatz.D.MixedSRS

namespace Collatz.S

open Collatz.D.MixedSRS

/-- The two "one-marker" subsystems of the Yolcu–Aaronson–Heule system are terminating:
`𝒜 ∪ ℬ` (no dynamic rules) and `𝒜 ∪ 𝒟` (no leading-digit rules).
(Yolcu–Aaronson–Heule 2021, Lemma 3.15, proved there by matrix interpretations.) -/
def S0011 : Prop := Terminating (rulesA ++ rulesB) ∧ Terminating (rulesA ++ rulesD)

end Collatz.S
