import Collatz.D.DeMolTag

namespace Collatz.S

open Collatz.D.DeMolTag

/-- De Mol's translation into tag systems: for every `n > 0`, the 2-tag system
`a → bc, b → a, c → aaa` started on the word `a^n` halts (reaches a word of length `< 2`). -/
def S0012 : Prop := ∀ n : ℕ, 0 < n → Halts (List.replicate n Sym.a)

end Collatz.S
