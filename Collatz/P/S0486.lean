import Collatz.S.S0486
import Collatz.P.S0474
import Collatz.P.S0417
import Collatz.P.S0035

namespace Collatz.P

open Real Finset

private lemma s0486_T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T; split_ifs <;> omega

private lemma s0486_T_le_two_mul {n : ℕ} (hn : 0 < n) : T n ≤ 2 * n := by
  unfold T; split_ifs <;> omega

private lemma s0486_T_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact s0486_T_pos ih

private lemma s0486_T_iter_le_two_pow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    T^[k] n ≤ 2 ^ k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc
      T (T^[k] n) ≤ 2 * T^[k] n := s0486_T_le_two_mul (s0486_T_iter_pos hn k)
      _ ≤ 2 * (2 ^ k * n) := Nat.mul_le_mul_left 2 ih
      _ = 2 * 2 ^ k * n := by ring

private lemma s0486_T_iter_two_pow_mul (m e : ℕ) :
    ∀ i, i ≤ e → T^[i] (2 ^ e * m) = 2 ^ (e - i) * m := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hsub : e - i = (e - (i + 1)) + 1 := by omega
    rw [hsub, pow_succ', mul_assoc]
    have hev : (2 * (2 ^ (e - (i + 1)) * m)) % 2 = 0 := by omega
    simp only [T, hev, ↓reduceIte]
    exact Nat.mul_div_cancel_left _ (by decide)

private lemma s0486_log_le_linear {x A : ℝ} (hx : 0 < x) (hA : 0 < A) :
    log x ≤ x / A + log A := by
  have h := log_le_sub_one_of_pos (div_pos hx hA)
  rw [log_div hx.ne' hA.ne'] at h
  linarith

theorem S0486 : Collatz.S.S0486 := by
  intro c
  set c' : ℝ := max c 1
  have hc'_ge : c ≤ c' := le_max_left _ _
  have hc'_one : 1 ≤ c' := le_max_right _ _
  have hc'_pos : 0 < c' := by linarith
  set c₁ : ℝ := 28 * c'
  have hc₁_pos : 0 < c₁ := by positivity
  obtain ⟨C₁, hC₁⟩ := Collatz.P.S0474 c₁ hc₁_pos
  set K : ℝ := 1 / (20 * c') + log (20 * c') +
    (133 / 10 : ℝ) * (log 2 + log 200 + max C₁ 0 / c₁)
  set B : ℕ := max 2 (Nat.ceil (Real.exp (5 * K)))
  refine ⟨B, ?_⟩
  intro m e j hm_odd hBm h3q2j hge hodd_floor
  have hm_ge3 : 3 ≤ m := by
    have : 2 ≤ B := le_max_left _ _
    omega
  have hm_pos : 0 < m := by omega
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
  have hlogm_pos : 0 < log (m : ℝ) := log_pos (by linarith)
  set n : ℕ := 2 ^ e * m
  have hn_pos : 0 < n := Nat.mul_pos (Nat.two_pow_pos e) hm_pos
  set q : ℕ := oddCount T n j
  set s : ℕ :=
    ((range j).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card
  by_contra hlt_c
  have hlt : (s : ℝ) < c' * log (m : ℝ) := by
    have h1 : (s : ℝ) < c * log (m : ℝ) := lt_of_not_ge hlt_c
    have h2 : c * log (m : ℝ) ≤ c' * log (m : ℝ) :=
      mul_le_mul_of_nonneg_right hc'_ge hlogm_pos.le
    linarith
  have hj_ge2 : 2 ≤ j := by
    by_contra hj_lt
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · simp [q, oddCount] at h3q2j
    · have hq0 : q = 0 := by
        by_contra hqne
        have hq1 : 1 ≤ q := by omega
        have : 3 ≤ 3 ^ q := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ q := Nat.pow_le_pow_right (by decide) hq1
        omega
      have hn_even : n % 2 = 0 := by
        simp only [q, oddCount, Function.iterate_zero, id_eq, zero_add] at hq0
        exact hq0
      have hT1 : T^[1] n < n := by
        simp only [Function.iterate_one, T, hn_even, ↓reduceIte]
        omega
      exact hT1.not_ge hge
  have hq_lt_j : q < j := by
    by_contra hqj
    have hjq : j ≤ q := le_of_not_gt hqj
    have h1 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) j
    have h2 : 3 ^ j ≤ 3 ^ q := Nat.pow_le_pow_right (by decide) hjq
    omega
  have hrhin : ((j : ℝ) ^ (-(133 / 10 : ℝ))) ≤ (j : ℝ) * log 2 - (q : ℝ) * log 3 := by
    have hmax : max |(j : ℤ)| |(-(q : ℤ))| = (j : ℤ) := by
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg j), abs_of_nonneg (Nat.cast_nonneg q)]
      exact max_eq_left (by exact_mod_cast hq_lt_j.le)
    have hr := Collatz.P.S0035 0 (j : ℤ) (-(q : ℤ)) (by rw [hmax]; exact_mod_cast hj_ge2)
    rw [hmax] at hr
    have hpos_diff : 0 < (j : ℝ) * log 2 - (q : ℝ) * log 3 := by
      have h3q2jR : (3 : ℝ) ^ q < (2 : ℝ) ^ j := by exact_mod_cast h3q2j
      have hl := log_lt_log (by positivity) h3q2jR
      rw [log_pow, log_pow] at hl
      linarith
    have habs : |((0 : ℤ) : ℝ) + ((j : ℤ) : ℝ) * log 2 + ((-(q : ℤ) : ℤ) : ℝ) * log 3| =
        (j : ℝ) * log 2 - (q : ℝ) * log 3 := by
      push_cast
      rw [zero_add, neg_mul, ← sub_eq_add_neg, abs_of_pos hpos_diff]
    rw [habs] at hr
    simpa using hr
  have hrun : (j : ℝ) * log 2 - (q : ℝ) * log 3 < ((s + 1 : ℕ) : ℝ) / (m : ℝ) := by
    exact Collatz.P.S0417 n j m hn_pos hm_pos hge hodd_floor
  have hmj : (m : ℝ) < ((s : ℝ) + 1) * (j : ℝ) ^ ((133 / 10 : ℝ)) := by
    have h1 : (j : ℝ) ^ (-(133 / 10 : ℝ)) < ((s : ℝ) + 1) / (m : ℝ) := by
      have : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; rfl
      rw [this] at hrun
      linarith
    have h2 : (m : ℝ) * (j : ℝ) ^ (-(133 / 10 : ℝ)) < (s : ℝ) + 1 := by
      have := (lt_div_iff₀ (by positivity)).mp h1
      linarith
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have h3 := mul_lt_mul_of_pos_right h2 (rpow_pos_of_pos hj_pos ((133 / 10 : ℝ)))
    have hcancel : (j : ℝ) ^ (-(133 / 10 : ℝ)) * (j : ℝ) ^ ((133 / 10 : ℝ)) = 1 := by
      rw [← rpow_add hj_pos]; norm_num
    rw [mul_assoc, hcancel, mul_one] at h3
    exact h3
  have hlogm_lt : log (m : ℝ) < log ((s : ℝ) + 1) + (133 / 10 : ℝ) * log (j : ℝ) := by
    have hl := log_lt_log (by positivity) hmj
    rw [log_mul (by positivity) (by positivity), log_rpow (by positivity)] at hl
    exact hl
  have he_lt_j : e < j := by
    by_contra hje
    have hle : j ≤ e := le_of_not_gt hje
    have hTj := s0486_T_iter_two_pow_mul m e j hle
    have hpow_lt : 2 ^ (e - j) < 2 ^ e := Nat.pow_lt_pow_right (by decide) (by omega)
    have hlt_n : T^[j] n < n := by
      dsimp [n]
      rw [hTj]
      exact Nat.mul_lt_mul_of_pos_right hpow_lt hm_pos
    exact hlt_n.not_ge hge
  set j' : ℕ := j - e
  have hj'_pos : 0 < j' := by omega
  have hTe : T^[e] n = m := by
    simpa [n] using s0486_T_iter_two_pow_mul m e e le_rfl
  have hTj'_eq : T^[j'] m = T^[j] n := by
    rw [← hTe, ← Function.iterate_add_apply, show j' + e = j by omega]
  have he_le_j' : e ≤ j' := by
    have h1 : 2 ^ e * m ≤ 2 ^ j' * m := by
      calc 2 ^ e * m = n := rfl
        _ ≤ T^[j] n := hge
        _ = T^[j'] m := hTj'_eq.symm
        _ ≤ 2 ^ j' * m := s0486_T_iter_le_two_pow hm_pos j'
    have h2 : 2 ^ e ≤ 2 ^ j' := Nat.le_of_mul_le_mul_right h1 hm_pos
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have hj_le_2j' : j ≤ 2 * j' := by omega
  set s' : ℕ :=
    ((range j').filter (fun i => T^[i] m % 2 = 0 ∧ T^[i + 1] m % 2 = 1)).card
  have hs'_le_s : s' ≤ s := by
    apply card_le_card_of_injOn (fun i => i + e)
    · intro i hi
      simp only [mem_coe, mem_filter, mem_range] at hi ⊢
      refine ⟨by omega, ?_, ?_⟩
      · rw [Function.iterate_add_apply, hTe]; exact hi.2.1
      · rw [show i + e + 1 = (i + 1) + e by omega, Function.iterate_add_apply, hTe]
        exact hi.2.2
    · intro a _ b _ hab
      dsimp at hab; omega
  have hs0474 := hC₁ m j' hm_pos
  have hlogj_bound :
      log (j : ℝ) ≤ log 2 + (s : ℝ) / c₁ + log (logb 2 ((m : ℝ) + 1)) + max C₁ 0 / c₁ := by
    have hj_lt : (j : ℝ) ≤ 2 * ((j' : ℝ) + 1) := by exact_mod_cast (show j ≤ 2 * (j' + 1) by omega)
    have hlj : log (j : ℝ) ≤ log 2 + log ((j' : ℝ) + 1) := by
      have hl := log_le_log (by positivity) hj_lt
      rwa [log_mul (by norm_num) (by positivity)] at hl
    have hlj' : log ((j' : ℝ) + 1) ≤ (s : ℝ) / c₁ + log (logb 2 ((m : ℝ) + 1)) + max C₁ 0 / c₁ := by
      have hs'_real : (s' : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs'_le_s
      have hC1_le : C₁ ≤ max C₁ 0 := le_max_left _ _
      have hmul : c₁ * log ((j' : ℝ) + 1) ≤
          (s : ℝ) + c₁ * log (logb 2 ((m : ℝ) + 1)) + max C₁ 0 := by linarith
      have hdiv := (div_le_div_iff_of_pos_right hc₁_pos).mpr hmul
      rw [mul_div_cancel_left₀ _ hc₁_pos.ne', add_div, add_div,
          mul_div_cancel_left₀ _ hc₁_pos.ne'] at hdiv
      exact hdiv
    linarith
  have hlogs1 : log ((s : ℝ) + 1) ≤ (1 / 20 : ℝ) * log (m : ℝ) + 1 / (20 * c') + log (20 * c') := by
    have h1 := s0486_log_le_linear (show (0 : ℝ) < (s : ℝ) + 1 by positivity) (show (0 : ℝ) < 20 * c' by positivity)
    have h2 : ((s : ℝ) + 1) / (20 * c') ≤ (c' * log (m : ℝ) + 1) / (20 * c') :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h3 : (c' * log (m : ℝ) + 1) / (20 * c') = (1 / 20 : ℝ) * log (m : ℝ) + 1 / (20 * c') := by
      field_simp [hc'_pos.ne']
    linarith
  have hloglogm : log (logb 2 ((m : ℝ) + 1)) ≤ (1 / 50 : ℝ) * log (m : ℝ) + log 200 := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h2 : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          exact le_trans Real.exp_one_lt_d9.le (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hl := log_le_log (Real.exp_pos _) h1
      rwa [log_exp] at hl
    have hlog2_pos : 0 < log 2 := by linarith
    have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
    have hlog_m1 : log ((m : ℝ) + 1) ≤ 2 * log (m : ℝ) := by
      have h1 := log_le_log (by positivity) hm1_le
      rw [log_mul (by norm_num) (by positivity)] at h1
      have h2 : log 2 ≤ log (m : ℝ) := log_le_log (by norm_num) (by linarith)
      linarith
    have hlogb_le : logb 2 ((m : ℝ) + 1) ≤ 4 * log (m : ℝ) := by
      rw [logb, div_le_iff₀ hlog2_pos]
      nlinarith
    have hlogb_pos : 0 < logb 2 ((m : ℝ) + 1) := by
      rw [logb]
      exact div_pos (log_pos (by linarith)) hlog2_pos
    have h1 := log_le_log hlogb_pos hlogb_le
    have h2 := s0486_log_le_linear (show (0 : ℝ) < 4 * log (m : ℝ) by positivity) (by norm_num : (0 : ℝ) < 200)
    linarith
  have hsc1 : (s : ℝ) / c₁ ≤ (1 / 28 : ℝ) * log (m : ℝ) := by
    have h1 : (s : ℝ) / c₁ ≤ (c' * log (m : ℝ)) / (28 * c') :=
      div_le_div_of_nonneg_right hlt.le (by positivity)
    have h2 : (c' * log (m : ℝ)) / (28 * c') = (1 / 28 : ℝ) * log (m : ℝ) := by
      field_simp [hc'_pos.ne']
    linarith
  have hfinal_lt : log (m : ℝ) < (4 / 5 : ℝ) * log (m : ℝ) + K := by
    dsimp [K]
    linarith
  have hlogm_lt_5K : log (m : ℝ) < 5 * K := by linarith
  have h5K_lt_logm : 5 * K < log (m : ℝ) := by
    have h1 : Real.exp (5 * K) ≤ (B : ℝ) := by
      have : Nat.ceil (Real.exp (5 * K)) ≤ B := le_max_right _ _
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    have h2 : (B : ℝ) < (m : ℝ) := by exact_mod_cast hBm
    have hl := log_lt_log (Real.exp_pos _) (lt_of_le_of_lt h1 h2)
    rwa [log_exp] at hl
  linarith

end Collatz.P
