import Collatz.S.S0091

namespace Collatz.P.S0091Aux

open Collatz

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T; split_ifs <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos ih

end Collatz.P.S0091Aux

theorem Collatz.P.S0091 : Collatz.S.S0091 := by
  intro N L hd n hn hle
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    · obtain ⟨j, _, hj⟩ := hd n (by omega) hle
      obtain ⟨k, hk⟩ := ih (Collatz.T^[j] n) hj (Collatz.P.S0091Aux.T_iter_pos hn j) (by omega)
      exact ⟨k + j, by rw [Function.iterate_add_apply, hk]⟩
