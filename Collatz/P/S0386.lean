import Collatz.S.S0386

namespace Collatz.P.S0386Aux

open Collatz

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs with h <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos ih

private lemma T_iter_one_le_two (k : ℕ) : T^[k] 1 = 1 ∨ T^[k] 1 = 2 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · right; rw [h]; decide
    · left; rw [h]; decide

private lemma T_iter_periodic_tail {n a d : ℕ} (heq : T^[a] n = T^[a + d] n) :
    ∀ t : ℕ, T^[a + t] n = T^[a + t % d] n := by
  have hmul : ∀ q : ℕ, T^[a + d * q] n = T^[a] n := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have h1 : a + d * (q + 1) = d + (a + d * q) := by ring
      rw [h1, Function.iterate_add_apply, ih, ← Function.iterate_add_apply, add_comm, ← heq]
  intro t
  have h1 : a + t = (t % d) + (a + d * (t / d)) := by
    have := Nat.div_add_mod t d
    omega
  rw [h1, Function.iterate_add_apply, hmul (t / d), ← Function.iterate_add_apply, add_comm]

end Collatz.P.S0386Aux

open Collatz Collatz.P.S0386Aux

theorem Collatz.P.S0386 : Collatz.S.S0386 := by
  intro h383 h376 m i hm hi hge
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hrep : ∃ a b : ℕ, a < b ∧ b < i ∧ T^[a] m = T^[b] m
    · obtain ⟨a, b, hab, hbi, heq⟩ := hrep
      have hd : 0 < b - a := by omega
      have heq' : T^[a] m = T^[a + (b - a)] m := by
        rw [Nat.add_sub_cancel' (le_of_lt hab)]; exact heq
      set i' := a + (i - a) % (b - a)
      have hi'_lt : i' < i := by
        have hmod : (i - a) % (b - a) < b - a := Nat.mod_lt _ hd
        dsimp [i']; omega
      have hTi_eq : T^[i] m = T^[i'] m := by
        have h1 : i = a + (i - a) := by omega
        conv_lhs => rw [h1]
        exact T_iter_periodic_tail heq' (i - a)
      rw [hTi_eq]
      exact ih i' hi'_lt (le_trans (le_of_lt hi'_lt) hi)
        (fun j hj => hge j (le_trans hj (le_of_lt hi'_lt)))
    · push_neg at hrep
      by_cases hone : ∃ a : ℕ, a < i ∧ T^[a] m ≤ 1
      · obtain ⟨a, hai, ha1⟩ := hone
        have hpos : 0 < T^[a] m := T_iter_pos (by omega) a
        have heq1 : T^[a] m = 1 := by omega
        have hTi : T^[i] m = T^[i - a] 1 := by
          have h1 : i = (i - a) + a := by omega
          conv_lhs => rw [h1]
          rw [Function.iterate_add_apply, heq1]
        rw [hTi]
        have hbig : 2 < (4 * m) ^ 6 := by
          have h4m : 4 ≤ 4 * m := by omega
          calc
            2 < 4 ^ 6 := by norm_num
            _ ≤ (4 * m) ^ 6 := Nat.pow_le_pow_left h4m 6
        rcases T_iter_one_le_two (i - a) with h | h <;> omega
      · push_neg at hone
        have hlin := h376 m i (by omega) hrep hone
        have hceil := h383 m i hm hi hge
        have hlt : 2 ^ i * T^[i] m < 2 ^ i * (4 * m) ^ 6 := by
          calc
            2 ^ i * T^[i] m < 2 * m * 3 ^ (oddCount T m i) := hlin
            _ ≤ (4 * m) ^ 6 * 2 ^ i := hceil
            _ = 2 ^ i * (4 * m) ^ 6 := by ring
        exact Nat.lt_of_mul_lt_mul_left hlt
