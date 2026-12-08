import Collatz.D.MixedSRS

namespace Collatz.S

open Collatz.D.MixedSRS

/-- Halving allowed only for values `≡ 2 (mod 8)`, via the rule `ftf⊳ → ft⊳`, separates the
two worlds. The 3x-1 twin `𝒜 ∪ ℬ ∪ {ftf⊳ → ft⊳, t⊳ → 1⊳}` is NOT terminating (cycle
5 → 7 → 10 → 5, where 10 ≡ 2 mod 8), while the real system
`𝒜 ∪ ℬ ∪ {ftf⊳ → ft⊳, t⊳ → 2⊳}` IS terminating: the even value `E` reached before each halving
satisfies `E ↦ (3E+2)/4 < E`. -/
def S0101 : Prop :=
  ¬ Terminating (rulesA ++ rulesB ++
      [([Sym.f, Sym.t, Sym.f, Sym.R], [Sym.f, Sym.t, Sym.R]), ([Sym.t, Sym.R], [Sym.d1, Sym.R])]) ∧
  Terminating (rulesA ++ rulesB ++
      [([Sym.f, Sym.t, Sym.f, Sym.R], [Sym.f, Sym.t, Sym.R]), ([Sym.t, Sym.R], [Sym.d2, Sym.R])])

end Collatz.S
