import Collatz.S.S0474
import Collatz.P.S0334

namespace Collatz.P

open Real

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos ih

private lemma two_pow_mul_T_iter_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    2 ^ k * T^[k] n ≤ 4 ^ oddCount T n k * n := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [Function.iterate_succ_apply', oddCount]
    have hpos := T_iter_pos hn k
    by_cases hpar : T^[k] n % 2 = 0
    · simp only [hpar, add_zero]
      have hT : 2 * T (T^[k] n) = T^[k] n := by
        simp only [T, hpar, ↓reduceIte]
        omega
      calc
        2 ^ (k + 1) * T (T^[k] n) = 2 ^ k * (2 * T (T^[k] n)) := by ring
        _ = 2 ^ k * T^[k] n := by rw [hT]
        _ ≤ 4 ^ oddCount T n k * n := ih
    · have h1 : T^[k] n % 2 = 1 := by omega
      simp only [h1]
      have hT : 2 * T (T^[k] n) ≤ 4 * T^[k] n := by
        simp only [T, hpar, ↓reduceIte]
        omega
      calc
        2 ^ (k + 1) * T (T^[k] n) = 2 ^ k * (2 * T (T^[k] n)) := by ring
        _ ≤ 2 ^ k * (4 * T^[k] n) := Nat.mul_le_mul_left _ hT
        _ = 4 * (2 ^ k * T^[k] n) := by ring
        _ ≤ 4 * (4 ^ oddCount T n k * n) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (oddCount T n k + 1) * n := by rw [pow_succ']; ring

private lemma steps_le_two_oddCount_add_logb {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (k : ℝ) ≤ 2 * (oddCount T n k : ℝ) + Real.logb 2 ((n : ℝ) + 1) := by
  have h1 : 2 ^ k ≤ 2 ^ (2 * oddCount T n k) * n := by
    have hpos := T_iter_pos hn k
    have hle := two_pow_mul_T_iter_le hn k
    have h4 : 4 ^ oddCount T n k = 2 ^ (2 * oddCount T n k) := by
      rw [pow_mul]
      norm_num
    rw [h4] at hle
    exact le_trans (Nat.le_mul_of_pos_right (2 ^ k) hpos) hle
  have h1R : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * oddCount T n k) * ((n : ℝ) + 1) := by
    have hcast : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * oddCount T n k) * (n : ℝ) := by
      exact_mod_cast h1
    have hle_n : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    exact le_trans hcast (mul_le_mul_of_nonneg_left hle_n (by positivity))
  have hlog := Real.log_le_log (by positivity) h1R
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := (div_le_div_iff_of_pos_right hlog2).mpr hlog
  rw [mul_div_cancel_right₀ _ hlog2.ne', add_div, mul_div_cancel_right₀ _ hlog2.ne'] at hdiv
  simpa [Real.logb, Nat.cast_mul] using hdiv

theorem S0474 : Collatz.S.S0474 := by
  intro c hc
  set β : ℝ := Real.exp (1 / c)
  have hβ : 1 < β := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨C₀, hC₀⟩ := Collatz.P.S0334 β hβ
  set C₁ : ℝ := max C₀ 0
  have hC₁_nonneg : 0 ≤ C₁ := le_max_right _ _
  have hC₁_ge : C₀ ≤ C₁ := le_max_left _ _
  refine ⟨c * Real.log (2 * C₁ + 2), ?_⟩
  intro n k hn
  set s : ℕ :=
    ((Finset.range k).filter
      (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card
  have hlogb_ge_one : 1 ≤ Real.logb 2 ((n : ℝ) + 1) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ n + 1)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, le_div_iff₀ hlog2, one_mul]
    exact Real.log_le_log (by norm_num) h2
  have hlogb_pos : 0 < Real.logb 2 ((n : ℝ) + 1) := by linarith
  have hβs_ge_one : 1 ≤ β ^ s := one_le_pow₀ hβ.le
  have hodd : (oddCount T n k : ℝ) ≤ C₁ * β ^ s * Real.logb 2 ((n : ℝ) + 1) := by
    have h0 := hC₀ n k hn
    have hmul : C₀ * β ^ s * Real.logb 2 ((n : ℝ) + 1) ≤
        C₁ * β ^ s * Real.logb 2 ((n : ℝ) + 1) := by
      gcongr
    exact le_trans h0 hmul
  have hk_step := steps_le_two_oddCount_add_logb hn k
  have hk1 : (k : ℝ) + 1 ≤ (2 * C₁ + 2) * β ^ s * Real.logb 2 ((n : ℝ) + 1) := by
    calc
      (k : ℝ) + 1 ≤ 2 * (oddCount T n k : ℝ) + Real.logb 2 ((n : ℝ) + 1) + 1 := by linarith
      _ ≤ 2 * (C₁ * β ^ s * Real.logb 2 ((n : ℝ) + 1)) +
            Real.logb 2 ((n : ℝ) + 1) + Real.logb 2 ((n : ℝ) + 1) := by linarith
      _ = (2 * C₁ * β ^ s + 2) * Real.logb 2 ((n : ℝ) + 1) := by ring
      _ ≤ (2 * C₁ * β ^ s + 2 * β ^ s) * Real.logb 2 ((n : ℝ) + 1) := by
            have : 2 ≤ 2 * β ^ s := by linarith
            gcongr
      _ = (2 * C₁ + 2) * β ^ s * Real.logb 2 ((n : ℝ) + 1) := by ring
  have hlog_k := Real.log_le_log (by positivity) hk1
  have hβs_pos : 0 < β ^ s := by positivity
  have hC2_pos : 0 < 2 * C₁ + 2 := by linarith
  rw [Real.log_mul (by positivity) hlogb_pos.ne',
      Real.log_mul hC2_pos.ne' hβs_pos.ne',
      Real.log_pow, Real.log_exp] at hlog_k
  have hmul_c := mul_le_mul_of_nonneg_left hlog_k hc.le
  have hsimp : c * (Real.log (2 * C₁ + 2) + (s : ℝ) * (1 / c) +
      Real.log (Real.logb 2 ((n : ℝ) + 1))) =
      (s : ℝ) + c * Real.log (Real.logb 2 ((n : ℝ) + 1)) + c * Real.log (2 * C₁ + 2) := by
    field_simp [hc.ne']
    ring
  linarith

end Collatz.P
