import Collatz.Defs
import Mathlib.Data.Set.Card

namespace Collatz.Loop

/-- T015 (PROVE, quantitative strengthening of T011; direction D5). Exponent 1/3 for the
integers that reach 1: `#{n ≤ x : n reaches 1} ≥ (x/C)^(1/3)`. (T011 proved exponent 1/5 with
a binary tree of children `< 22·m`, which caps that method at `log 2/log 22 ≈ 0.224`.)
Hint from the central's arithmetic (unverified): an odd node `m ≢ 0 mod 3` has odd preimages
`c_t` with `3 c_t + 1 = 2^(j0+1)·4^t·m` (`j0 ∈ {0,1}`), exactly one residue class of `t` mod 3
is dead (`≡ 0 mod 3`), and a weighted count over children of different sizes,
`Σ_live (size ratio)^(-1/3) ≥ 1`, holds in the worst case only if the child `(2m−1)/3 < m`
(case `m ≡ 2 mod 3`) is used too. Known: exponent 3/7 (Krasikov 1989), 0.84 (Krasikov–Lagarias). -/
def T015_statement : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ x : ℕ,
    x ≤ C * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n 1}) ^ 3

end Collatz.Loop
