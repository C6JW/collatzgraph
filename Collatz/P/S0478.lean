import Collatz.S.S0478

namespace Collatz.P.S0478Aux

open Collatz

lemma T_pos {x : ℕ} (hx : 0 < x) : 0 < T x := by
  rw [T]
  split_ifs <;> omega

lemma T_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos ih

lemma pow_two_le_four_pow_oddCount (n k : ℕ) (hn : 0 < n) :
    2 ^ k * T^[k] n ≤ 4 ^ (oddCount T n k) * n := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hpos : 0 < T^[k] n := T_iter_pos hn k
    by_cases he : T^[k] n % 2 = 0
    · have hstep : 2 * T (T^[k] n) = T^[k] n := by
        rw [T, ite_eq_left he]
        omega
      have hq : oddCount T n (k + 1) = oddCount T n k := by
        simp [oddCount, he]
      rw [hq]
      calc
        2 ^ (k + 1) * T (T^[k] n) = 2 ^ k * (2 * T (T^[k] n)) := by
          rw [pow_succ]; ring
        _ = 2 ^ k * T^[k] n := by rw [hstep]
        _ ≤ 4 ^ oddCount T n k * n := ih
    · have hmod1 : T^[k] n % 2 = 1 := by omega
      have hstep : 2 * T (T^[k] n) ≤ 4 * T^[k] n := by
        rw [T, ite_eq_right he]
        omega
      have hq : oddCount T n (k + 1) = oddCount T n k + 1 := by
        simp [oddCount, hmod1]
      rw [hq, pow_succ]
      calc
        2 ^ (k + 1) * T (T^[k] n) = 2 ^ k * (2 * T (T^[k] n)) := by
          rw [pow_succ]; ring
        _ ≤ 2 ^ k * (4 * T^[k] n) := Nat.mul_le_mul_left _ hstep
        _ = (2 ^ k * T^[k] n) * 4 := by ring
        _ ≤ (4 ^ oddCount T n k * n) * 4 := Nat.mul_le_mul_right 4 ih
        _ = 4 ^ oddCount T n k * 4 * n := by ring

lemma k_le_two_oddCount_add_logb (n k : ℕ) (hn : 0 < n) :
    (k : ℝ) ≤ 2 * (oddCount T n k : ℝ) + Real.logb 2 ((n : ℝ) + 1) := by
  have hnat : 2 ^ k ≤ 4 ^ (oddCount T n k) * (n + 1) := by
    have h1 := pow_two_le_four_pow_oddCount n k hn
    have hpos : 1 ≤ T^[k] n := T_iter_pos hn k
    have h2 : 2 ^ k ≤ 2 ^ k * T^[k] n := Nat.le_mul_of_pos_right _ hpos
    have h3 : 4 ^ oddCount T n k * n ≤ 4 ^ oddCount T n k * (n + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ n)
    omega
  have hreal : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * oddCount T n k) * ((n : ℝ) + 1) := by
    have h4 : (4 : ℕ) ^ oddCount T n k = 2 ^ (2 * oddCount T n k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [h4] at hnat
    exact_mod_cast hnat
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlog := Real.logb_le_logb_of_le one_lt_two h2pos hreal
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  push_cast at hlog
  linarith

end Collatz.P.S0478Aux

open Collatz Collatz.P.S0478Aux in
theorem Collatz.P.S0478 : Collatz.S.S0478 := by
  intro h334 c hc
  set β : ℝ := Real.exp (1 / c)
  have hβ_gt1 : 1 < β := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨C0, hC0⟩ := h334 β hβ_gt1
  set C1 : ℝ := max C0 1
  have hC1_ge1 : 1 ≤ C1 := le_max_right _ _
  have hC1_geC0 : C0 ≤ C1 := le_max_left _ _
  refine ⟨c * Real.log (2 * C1 + 2), ?_⟩
  intro n k hn
  set s : ℕ :=
    ((Finset.range k).filter
      (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card
  have hlog2_ge1 : 1 ≤ Real.logb 2 ((n : ℝ) + 1) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 ((n : ℝ) + 1) := Real.logb_le_logb_of_le one_lt_two two_pos hn2
  have hlog2_pos : 0 < Real.logb 2 ((n : ℝ) + 1) := by linarith
  have hβs_ge1 : 1 ≤ β ^ s := one_le_pow₀ (le_of_lt hβ_gt1)
  have hβs_pos : 0 < β ^ s := by linarith
  have ha_le : (oddCount T n k : ℝ) ≤ C1 * β ^ s * Real.logb 2 ((n : ℝ) + 1) := by
    have h0 := hC0 n k hn
    have hmul : C0 * β ^ s * Real.logb 2 ((n : ℝ) + 1) ≤
        C1 * β ^ s * Real.logb 2 ((n : ℝ) + 1) := by
      have h1 : C0 * β ^ s ≤ C1 * β ^ s := mul_le_mul_of_nonneg_right hC1_geC0 (le_of_lt hβs_pos)
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
    exact h0.trans hmul
  have hk_le : (k : ℝ) + 1 ≤ (2 * C1 + 2) * β ^ s * Real.logb 2 ((n : ℝ) + 1) := by
    have hk := k_le_two_oddCount_add_logb n k hn
    have h1 : Real.logb 2 ((n : ℝ) + 1) ≤ β ^ s * Real.logb 2 ((n : ℝ) + 1) :=
      le_mul_of_one_le_left (le_of_lt hlog2_pos) hβs_ge1
    have h2 : (1 : ℝ) ≤ β ^ s * Real.logb 2 ((n : ℝ) + 1) :=
      hlog2_ge1.trans h1
    linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2C1_pos : (0 : ℝ) < 2 * C1 + 2 := by linarith
  have hlog_le : Real.log ((k : ℝ) + 1) ≤
      Real.log ((2 * C1 + 2) * β ^ s * Real.logb 2 ((n : ℝ) + 1)) :=
    Real.log_le_log hk1_pos hk_le
  rw [Real.log_mul (by positivity) (ne_of_gt hlog2_pos),
    Real.log_mul (ne_of_gt h2C1_pos) (ne_of_gt hβs_pos),
    Real.log_pow, Real.log_exp] at hlog_le
  have hmul_c := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hc)
  have hc_cancel : c * ((s : ℝ) * (1 / c)) = (s : ℝ) := by
    field_simp
  linarith
