import Collatz.D.MixedSRS

namespace Collatz.S

open Collatz.D.MixedSRS

/-- The 3x-1 twin of the Yolcu–Aaronson–Heule system (replace `t⊳ → 2⊳` by `t⊳ → 1⊳`, so an odd
value `v` goes to `(3v-1)/2`) is NOT terminating (there is a loop from `⊲ft⊳` back to `⊲ft⊳`
following the cycle 5 → 7 → 10 → 5), while its halving-free part `𝒜 ∪ ℬ ∪ {t⊳ → 1⊳}` IS
terminating (same ranking as `S0032`, with `v2(v-1)` in place of `v2(v+1)`). -/
def S0065 : Prop :=
  ¬ Terminating (rulesA ++ rulesB ++
      [([Sym.f, Sym.R], [Sym.R]), ([Sym.t, Sym.R], [Sym.d1, Sym.R])]) ∧
  Terminating (rulesA ++ rulesB ++ [([Sym.t, Sym.R], [Sym.d1, Sym.R])])

end Collatz.S
