import Collatz.S.S0455
import Collatz.P.S0242

namespace Collatz.P

open Collatz

private lemma iter_one_mem (m : ℕ) : T^[m] 1 = 1 ∨ T^[m] 1 = 2 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    rcases ih with h | h
    · right
      rw [Function.iterate_succ_apply', h]
      rfl
    · left
      rw [Function.iterate_succ_apply', h]
      rfl

theorem S0455 : Collatz.S.S0455 := by
  intro _ _ n p hn hp hper hbal
  obtain ⟨j, hj, h1⟩ :=
    Collatz.P.S0242Aux.cycle hn hp hper (fun i j L _ _ => hbal i j L)
  have hret : T^[p - j] 1 = n := by
    rw [← h1, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le, hper]
  rw [← hret]
  exact iter_one_mem (p - j)

end Collatz.P
