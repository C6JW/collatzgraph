import Collatz.S.S0045
import Collatz.P.S0022

open Collatz

namespace Collatz.P.S0045Aux

private theorem lower_bound (n j : ℕ) :
    3 ^ oddCount T n j * n ≤ 2 ^ j * T^[j] n := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [oddCount, Function.iterate_succ_apply']
    set x := T^[j] n
    by_cases h : x % 2 = 0
    · have hT : 2 * T x = x := by simp only [T, h, ↓reduceIte]; omega
      rw [h, Nat.add_zero, pow_succ, mul_assoc, hT]
      exact ih
    · have hm : x % 2 = 1 := by omega
      have hT : 3 * x ≤ 2 * T x := by simp only [T, h, ↓reduceIte]; omega
      rw [hm, pow_succ]
      calc
        3 ^ oddCount T n j * 3 * n = 3 * (3 ^ oddCount T n j * n) := by ring
        _ ≤ 3 * (2 ^ j * x) := Nat.mul_le_mul_left 3 ih
        _ = 2 ^ j * (3 * x) := by ring
        _ ≤ 2 ^ j * (2 * T x) := Nat.mul_le_mul_left (2 ^ j) hT
        _ = 2 ^ (j + 1) * T x := by rw [pow_succ]; ring

end Collatz.P.S0045Aux

theorem Collatz.P.S0045 : Collatz.S.S0045 := by
  intro n k hn hk hstop hfirst hret
  obtain ⟨j, hjle, hjlt⟩ := Collatz.P.S0022 n k hn hk hstop
  by_cases hjk : j = k
  · rw [hjk] at hjlt
    omega
  · have hj : j < k := by omega
    have h1 : 2 ^ j * n ≤ 2 ^ j * T^[j] n :=
      (Nat.mul_le_mul_right n (hfirst j hj)).trans (Collatz.P.S0045Aux.lower_bound n j)
    have h2 : n ≤ T^[j] n :=
      Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by omega : 0 < 2))
    omega
