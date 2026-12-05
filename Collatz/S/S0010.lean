import Collatz.D.MixedSRS

namespace Collatz.S

open Collatz.D.MixedSRS

/-- Yolcu–Aaronson–Heule translation: the 11-rule mixed binary–ternary string rewriting
system `𝒯 = 𝒜 ∪ ℬ ∪ 𝒟` (see `Collatz.D.MixedSRS`) is terminating, i.e. no string over
`{f, t, 0, 1, 2, ⊲, ⊳}` admits an infinite rewrite sequence. -/
def S0010 : Prop := Terminating rulesAll

end Collatz.S
