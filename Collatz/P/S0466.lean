import Collatz.S.S0466

namespace Collatz.P.S0466Aux

open Collatz

lemma oddCount_le (n j : ℕ) : oddCount T n j ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [oddCount]
    have : T^[j] n % 2 ≤ 1 := by omega
    omega

lemma pow_two_le_pow_three (q : ℕ) : 2 ^ q ≤ 3 ^ q :=
  Nat.pow_le_pow_left (by decide) q

lemma affine_upper (n j : ℕ) :
    2 ^ j * T^[j] n + 2 ^ j ≤
      3 ^ (oddCount T n j) * n + 2 ^ (j - oddCount T n j) * 3 ^ (oddCount T n j) := by
  induction j with
  | zero =>
    simp [oddCount]
  | succ j ih =>
    have hq_le : oddCount T n j ≤ j := oddCount_le n j
    rw [Function.iterate_succ_apply']
    by_cases he : T^[j] n % 2 = 0
    · have hstep : 2 * T (T^[j] n) = T^[j] n := by
        rw [T, ite_eq_left he]
        omega
      have hq : oddCount T n (j + 1) = oddCount T n j := by
        simp [oddCount, he]
      rw [hq]
      have hlhs : 2 ^ (j + 1) * T (T^[j] n) = 2 ^ j * T^[j] n := by
        calc
          2 ^ (j + 1) * T (T^[j] n) = 2 ^ j * (2 * T (T^[j] n)) := by
            rw [pow_succ]; ring
          _ = 2 ^ j * T^[j] n := by rw [hstep]
      have hsub : j + 1 - oddCount T n j = (j - oddCount T n j) + 1 := by omega
      have h2le : 2 ^ j ≤ 2 ^ (j - oddCount T n j) * 3 ^ (oddCount T n j) := by
        have h1 : 2 ^ j = 2 ^ (j - oddCount T n j) * 2 ^ (oddCount T n j) := by
          rw [← pow_add, Nat.sub_add_cancel hq_le]
        rw [h1]
        exact Nat.mul_le_mul_left _ (pow_two_le_pow_three _)
      rw [hlhs, hsub, pow_succ, pow_succ]
      linarith
    · have hmod1 : T^[j] n % 2 = 1 := by omega
      have hstep : 2 * T (T^[j] n) = 3 * T^[j] n + 1 := by
        rw [T, ite_eq_right he]
        omega
      have hq : oddCount T n (j + 1) = oddCount T n j + 1 := by
        simp [oddCount, hmod1]
      rw [hq]
      have hsub : j + 1 - (oddCount T n j + 1) = j - oddCount T n j := by omega
      rw [hsub]
      have hlhs : 2 ^ (j + 1) * T (T^[j] n) = 3 * (2 ^ j * T^[j] n) + 2 ^ j := by
        calc
          2 ^ (j + 1) * T (T^[j] n) = 2 ^ j * (2 * T (T^[j] n)) := by
            rw [pow_succ]; ring
          _ = 2 ^ j * (3 * T^[j] n + 1) := by rw [hstep]
          _ = 3 * (2 ^ j * T^[j] n) + 2 ^ j := by ring
      rw [hlhs, pow_succ, pow_succ]
      linarith

lemma small_j_check :
    ∀ j : Fin 17, ∀ q : Fin 17, q.1 ≤ j.1 → 3 ^ q.1 < 2 ^ j.1 →
      2 ^ (j.1 - q.1) * 3 ^ q.1 ≤ j.1 ^ 3 * (2 ^ j.1 - 3 ^ q.1) + 2 ^ j.1 := by
  decide

end Collatz.P.S0466Aux

open Collatz Collatz.P.S0466Aux in
theorem Collatz.P.S0466 : Collatz.S.S0466 := by
  intro h36 n j hn hlt hge
  by_cases hj : 17 ≤ j
  · have h17 : 4614 ≤ j ^ 3 := by
      have : 17 ^ 3 ≤ j ^ 3 := Nat.pow_le_pow_left hj 3
      omega
    by_cases hn2 : 2 < n
    · exact (h36 n j hn2 hlt hge).trans h17
    · omega
  · have hj_lt : j < 17 := by omega
    have hq_le : oddCount T n j ≤ j := oddCount_le n j
    have hq_lt : oddCount T n j < 17 := by omega
    have hchk := small_j_check ⟨j, hj_lt⟩ ⟨oddCount T n j, hq_lt⟩ hq_le hlt
    dsimp only at hchk
    have haff := affine_upper n j
    have hmul : 2 ^ j * n ≤ 2 ^ j * T^[j] n := Nat.mul_le_mul_left _ hge
    have hineq : (2 ^ j - 3 ^ (oddCount T n j)) * n ≤
        (2 ^ j - 3 ^ (oddCount T n j)) * j ^ 3 := by
      have h1 : 2 ^ j * n + 2 ^ j ≤
          3 ^ (oddCount T n j) * n + 2 ^ (j - oddCount T n j) * 3 ^ (oddCount T n j) :=
        by omega
      have h2 : (2 ^ j - 3 ^ (oddCount T n j)) * n + 3 ^ (oddCount T n j) * n = 2 ^ j * n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlt)]
      have h3 : (2 ^ j - 3 ^ (oddCount T n j)) * j ^ 3 = j ^ 3 * (2 ^ j - 3 ^ (oddCount T n j)) :=
        Nat.mul_comm _ _
      omega
    exact Nat.le_of_mul_le_mul_left hineq (Nat.sub_pos_of_lt hlt)
