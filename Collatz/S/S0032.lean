import Collatz.D.MixedSRS

namespace Collatz.S

open Collatz.D.MixedSRS

/-- The Yolcu–Aaronson–Heule system with the halving rule `f⊳ → ⊳` deleted, i.e.
`𝒜 ∪ ℬ ∪ {t⊳ → 2⊳}`, is terminating. On a segment `⊲w⊳` the only dynamic step left is
`v ↦ (3v+1)/2` for odd values, and no positive integer stays odd forever under that map. -/
def S0032 : Prop := Terminating (rulesA ++ rulesB ++ [([Sym.t, Sym.R], [Sym.d2, Sym.R])])

end Collatz.S
