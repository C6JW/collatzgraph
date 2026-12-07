import Collatz.S.S0076

open Collatz

namespace Collatz.P.S0076Aux

theorem T_pos {m : ℕ} (hm : 0 < m) : 0 < T m := by
  unfold T
  split <;> omega

theorem iterate_T_pos {m : ℕ} (hm : 0 < m) : ∀ j, 0 < T^[j] m
  | 0 => hm
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact T_pos (iterate_T_pos hm j)

theorem reaches_of_iterate {n m j : ℕ} (h : Reaches T (T^[j] n) m) : Reaches T n m := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + j, by rw [Function.iterate_add_apply]; exact hk⟩

end Collatz.P.S0076Aux

open Collatz.P.S0076Aux in
theorem Collatz.P.S0076 : Collatz.S.S0076 := by
  intro h73 hV h02 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h1 : n = 1
    · exact ⟨0, by simp [h1]⟩
    have h2 : 2 ≤ n := by omega
    by_contra hnot
    obtain ⟨k, hk⟩ := h02 n h2
    obtain ⟨j, _, hj⟩ := h73 hV n k h2 hnot hk
    exact hnot (reaches_of_iterate (ih _ hj (iterate_T_pos hn j)))
