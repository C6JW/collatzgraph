import Collatz.S.S0385
import Collatz.P.S0249

namespace Collatz.P

open Collatz

theorem S0385 : Collatz.S.S0385 := by
  intro n s hn2 hlt hge
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0] at hlt
    exact Nat.lt_irrefl n hlt
  have hsimple : ∀ j ≤ s, S0224Aux.Simple n j := by
    intro j hj i l hil hlj heq
    have hdj : s - l + l = s := by omega
    have hdi : s - l + i < s := by omega
    have hval : T^[s - l + i] n = T^[s] n := by
      rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply, hdj]
    have hge_i := hge (s - l + i) hdi
    omega
  have habove : ∀ j ≤ s, S0224Aux.Above n j := by
    intro j hj i hi
    have hge_i := hge i (by omega)
    omega
  have hbefore : ∀ j, j < s → 2 ^ j < 2 * 3 ^ (oddCount T n j) := by
    intro j hj
    have hsharp := S0249Aux.sharp (by omega : 0 < n) (hsimple j hj.le) (habove j hj.le)
    have hmul : 2 ^ j * n ≤ 2 ^ j * T^[j] n := Nat.mul_le_mul_left (2 ^ j) (hge j hj)
    have hlt_mul : 2 ^ j * n < (2 * 3 ^ (oddCount T n j)) * n := by
      calc
        2 ^ j * n ≤ 2 ^ j * T^[j] n := hmul
        _ < 2 * n * 3 ^ (oddCount T n j) := hsharp
        _ = (2 * 3 ^ (oddCount T n j)) * n := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  refine ⟨hbefore, ?_⟩
  have hprev := hbefore (s - 1) (by omega)
  have hodd : oddCount T n (s - 1) ≤ oddCount T n s := by
    conv_rhs => rw [show s = (s - 1) + 1 by omega, oddCount]
    omega
  have hpow3 : 3 ^ (oddCount T n (s - 1)) ≤ 3 ^ (oddCount T n s) :=
    Nat.pow_le_pow_right (by decide) hodd
  have h2s : 2 ^ s = 2 * 2 ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  omega

end Collatz.P
