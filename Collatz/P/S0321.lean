import Collatz.S.S0321

namespace Collatz.P.S0321Aux

open Collatz Collatz.D

private lemma T3d_one_eq_T : T3d 1 = T := by
  funext n
  rfl

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos ih

private lemma two_mul_T_ge (y : ℕ) : 3 ^ (y % 2) * y ≤ 2 * T y := by
  unfold T
  split_ifs with h
  · rw [h]; omega
  · have h1 : y % 2 = 1 := by omega
    rw [h1]; omega

private lemma iter_lower_bound (n : ℕ) :
    ∀ m, 3 ^ (oddCount T n m) * n ≤ 2 ^ m * T^[m] n := by
  intro m
  induction m with
  | zero => simp [oddCount]
  | succ m ih =>
    rw [oddCount, pow_add, Function.iterate_succ_apply', pow_succ]
    have hstep := two_mul_T_ge (T^[m] n)
    calc 3 ^ oddCount T n m * 3 ^ (T^[m] n % 2) * n
        = 3 ^ (T^[m] n % 2) * (3 ^ oddCount T n m * n) := by ring
      _ ≤ 3 ^ (T^[m] n % 2) * (2 ^ m * T^[m] n) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ m * (3 ^ (T^[m] n % 2) * T^[m] n) := by ring
      _ ≤ 2 ^ m * (2 * T (T^[m] n)) := Nat.mul_le_mul_left _ hstep
      _ = 2 ^ m * 2 * T (T^[m] n) := by ring

private lemma linear_le_pow_two : ∀ q, 15 ≤ q → 1500 * (q + 1) ≤ 2 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

private lemma pow_1500_le_pow_two {k : ℕ} (hk : 100000 ≤ k) : k ^ 1500 ≤ 2 ^ k := by
  set q := k / 1500
  have hq : 15 ≤ q := by omega
  have hkq : k ≤ 1500 * (q + 1) := by omega
  have hlin : 1500 * (q + 1) ≤ 2 ^ q := linear_le_pow_two q hq
  have hk2q : k ≤ 2 ^ q := le_trans hkq hlin
  have hq1500 : q * 1500 ≤ k := by omega
  calc k ^ 1500
      ≤ (2 ^ q) ^ 1500 := Nat.pow_le_pow_left hk2q 1500
    _ = 2 ^ (q * 1500) := by rw [← pow_mul]
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hq1500

end Collatz.P.S0321Aux

theorem Collatz.P.S0321 : Collatz.S.S0321 := by
  intro h319 h182 n k hn hlt hmin
  by_cases hk : k ≤ 100000
  · exact Or.inl hk
  · right
    have hk_ge : 100000 ≤ k := by omega
    have hn3 : 3 ≤ n := by
      by_contra hlt3
      have hn2 : n = 2 := by omega
      subst hn2
      have h1 : 1 < k := by omega
      have hmin1 := hmin 1 h1
      simp [Collatz.oddCount] at hmin1
    have hdistinct : ∀ i j : ℕ, i < j → j ≤ k →
        (Collatz.D.T3d 1)^[i] n ≠ (Collatz.D.T3d 1)^[j] n := by
      rw [Collatz.P.S0321Aux.T3d_one_eq_T]
      intro i j hij hjk heq
      have hi_lt : i < k := lt_of_lt_of_le hij hjk
      have hge_n : n ≤ Collatz.T^[i] n := by
        have hlb := Collatz.P.S0321Aux.iter_lower_bound n i
        have hmi := hmin i hi_lt
        have hmul : 2 ^ i * n ≤ 2 ^ i * Collatz.T^[i] n :=
          le_trans (Nat.mul_le_mul_right n hmi) hlb
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      have hper : Collatz.T^[j - i] (Collatz.T^[i] n) = Collatz.T^[i] n := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hij)]
        exact heq.symm
      have hpos : 0 < Collatz.T^[i] n := Collatz.P.S0321Aux.T_iter_pos (by omega) i
      have hcyc := h182 (Collatz.T^[i] n) (j - i) hpos (by omega) hper
      omega
    have hbound : 2 ^ k ≤ n ^ 100 := by
      have h := h319 1 n k (by decide) (by decide) (by omega)
      rw [Collatz.P.S0321Aux.T3d_one_eq_T] at h
      exact h hlt hmin (by rw [← Collatz.P.S0321Aux.T3d_one_eq_T]; exact hdistinct)
    have hpow : (k ^ 15) ^ 100 ≤ n ^ 100 := by
      calc (k ^ 15) ^ 100
          = k ^ 1500 := by rw [← pow_mul]
        _ ≤ 2 ^ k := Collatz.P.S0321Aux.pow_1500_le_pow_two hk_ge
        _ ≤ n ^ 100 := hbound
    exact (Nat.pow_le_pow_iff_left (by norm_num : 100 ≠ 0)).mp hpow
