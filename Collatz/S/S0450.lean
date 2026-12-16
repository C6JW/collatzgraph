import Collatz.Defs
import Collatz.D.ThreeXPlusD
import Mathlib.Data.Nat.Log

namespace Collatz.S

open Collatz.D

/-- The run-count factor of `S0326` cannot be dropped at the height scale: for every `B` there
are an odd `d` not divisible by 3, a start `x` and a period `p > 0` such that `x` lies on a
primitive cycle of `T3d d` (`(T3d d)^[p] x = x` and `x, …, (T3d d)^[p-1] x` pairwise distinct)
with more than `B · (⌊log₂ d⌋ + 1)` odd values per period. So no bound `K ≤ C · (log₂ d + 1)`
holds uniformly for primitive cycles of all `3x+d` maps. -/
def S0450 : Prop :=
  ∀ B : ℕ, ∃ d x p : ℕ, d % 2 = 1 ∧ d % 3 ≠ 0 ∧ 0 < p ∧ (T3d d)^[p] x = x ∧
    (∀ i j : ℕ, i < j → j < p → (T3d d)^[i] x ≠ (T3d d)^[j] x) ∧
    B * (Nat.log 2 d + 1) < oddCount (T3d d) x p

end Collatz.S
