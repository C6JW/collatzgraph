import Collatz.Defs

namespace Collatz.Loop

/-- T018 (IMPORT + TRANSLATE, stated whole: Eliahou 1993, Discrete Math. 118, 45–56;
direction D1). If every `n ≤ 2^40` reaches 1, then every nontrivial cycle of `T` has period
at least 17 087 915. (External computation enters only as the hypothesis `VerifiedUpTo`.)
Translation: as in T017, a cycle forces `3^a < 2^p ≤ (3 + 1/2^40)^a`, i.e. `p/a` is an
extremely good upper approximation of `log₂ 3`; continued fraction of `log₂ 3` =
[1;1,1,2,2,3,1,5,2,23,2,2,1,1,55,1,4,…], convergents …, 301994/190537, 16785921/10590737,
17087915/10781274, …; the first admissible `(p, a)` is `(17087915, 10781274)` (central's
check, 50-digit arithmetic, all `a < 7·10^7`). Needs certified bounds on `log₂ 3` to about
`10^-14` and a best-approximation argument; brute force is far too large for the kernel. -/
def T018_statement : Prop :=
  VerifiedUpTo (2 ^ 40) →
    ∀ x p : ℕ, 0 < x → 0 < p → T^[p] x = x → x ≤ 2 ∨ 17087915 ≤ p

end Collatz.Loop
