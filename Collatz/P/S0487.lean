import Collatz.S.S0487

namespace Collatz.P.S0487Aux

open Collatz

lemma oddCount_le (n j : ℕ) : oddCount T n j ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [oddCount]
    have : T^[j] n % 2 ≤ 1 := by omega
    omega

lemma T_le_two_mul (x : ℕ) : T x ≤ 2 * x := by
  rw [T]
  split_ifs <;> omega

lemma T_iter_le_pow_two_mul (x t : ℕ) : T^[t] x ≤ 2 ^ t * x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc
      T (T^[t] x) ≤ 2 * T^[t] x := T_le_two_mul _
      _ ≤ 2 * (2 ^ t * x) := Nat.mul_le_mul_left 2 ih
      _ = 2 * 2 ^ t * x := by ring

lemma even_run (e m : ℕ) : ∀ i : ℕ, i ≤ e → T^[i] (2 ^ e * m) = 2 ^ (e - i) * m := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_lt : i < e := by omega
    rw [Function.iterate_succ_apply', ih (le_of_lt hi_lt)]
    have hei : e - i = (e - (i + 1)) + 1 := by omega
    have heq : 2 ^ (e - i) * m = 2 * (2 ^ (e - (i + 1)) * m) := by
      rw [hei, pow_succ]; ring
    have heven : (2 * (2 ^ (e - (i + 1)) * m)) % 2 = 0 := by omega
    rw [heq, T, ite_eq_left heven]
    omega

lemma sw_tail_le (m e j : ℕ) (hej : e ≤ j) :
    ((Finset.range (j - e)).filter
      (fun i => T^[i] m % 2 = 0 ∧ T^[i + 1] m % 2 = 1)).card ≤
    ((Finset.range j).filter
      (fun i => T^[i] (2 ^ e * m) % 2 = 0 ∧ T^[i + 1] (2 ^ e * m) % 2 = 1)).card := by
  have hTe : T^[e] (2 ^ e * m) = m := by
    have := even_run e m e le_rfl
    simpa using this
  refine Finset.card_le_card_of_injOn (fun i => i + e) ?_ ?_
  · intro i hi
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hi ⊢
    refine ⟨by omega, ?_, ?_⟩
    · rw [Function.iterate_add_apply, hTe]
      exact hi.2.1
    · rw [show i + e + 1 = (i + 1) + e by omega, Function.iterate_add_apply, hTe]
      exact hi.2.2
  · intro a _ b _ hab
    dsimp only at hab
    omega

lemma log_le_div_add_log {u K : ℝ} (hu : 0 < u) (hK : 0 < K) :
    Real.log u ≤ u / K + Real.log K := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hK)
  rw [Real.log_div (ne_of_gt hu) (ne_of_gt hK)] at h
  linarith

lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
    linarith
  rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)] at h1
  linarith

lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 :=
  (Real.lt_log_iff_exp_lt two_pos).mpr exp_half_lt_two

lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]
    norm_num
  rw [h]
  nlinarith [exp_half_lt_two, Real.exp_pos (1 / 2 : ℝ)]

end Collatz.P.S0487Aux

open Collatz Collatz.P.S0487Aux in
theorem Collatz.P.S0487 : Collatz.S.S0487 := by
  intro h0474 h0417 h0035 c
  set c0 : ℝ := max c 1
  have hc0_ge1 : 1 ≤ c0 := le_max_right c 1
  have hc0_gec : c ≤ c0 := le_max_left c 1
  have hc0_pos : 0 < c0 := by linarith
  obtain ⟨C', hC'⟩ := h0474 (28 * c0) (by positivity)
  set const : ℝ :=
    2 * c0 * (1 / (8 * c0) + Real.log (8 * c0)) +
    28 * c0 * (2 / 224 + Real.log 224) +
    28 * c0 * Real.log 2 + C'
  refine ⟨Nat.ceil (Real.exp (2 * const / c0)) + 4, ?_⟩
  intro m e j hm_odd hm_gt h3q_lt hge hodd
  have hm_ge5 : 5 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hm_real_pos]
    have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge5
    linarith [exp_one_lt_four]
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := by linarith
  -- Sufficient to prove c0 * log m ≤ s
  suffices hgoal : c0 * Real.log (m : ℝ) ≤
      ((((Finset.range j).filter
        (fun i => T^[i] (2 ^ e * m) % 2 = 0 ∧ T^[i + 1] (2 ^ e * m) % 2 = 1)).card : ℕ) : ℝ) by
    exact (mul_le_mul_of_nonneg_right hc0_gec hlogm_nn).trans hgoal
  by_contra hlt_s
  push Not at hlt_s
  set s : ℕ :=
    ((Finset.range j).filter
      (fun i => T^[i] (2 ^ e * m) % 2 = 0 ∧ T^[i + 1] (2 ^ e * m) % 2 = 1)).card
  set q : ℕ := oddCount T (2 ^ e * m) j
  -- Show e < j and j ≤ 2 * (j - e)
  have he_lt_j : e < j := by
    by_contra hje
    have hje' : j ≤ e := by omega
    have hval := even_run e m j hje'
    rw [hval] at hge
    have hj0 : j = 0 := by
      by_contra hne
      have hlt_pow : 2 ^ (e - j) < 2 ^ e :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      have : 2 ^ (e - j) * m < 2 ^ e * m := Nat.mul_lt_mul_of_pos_right hlt_pow hm_pos
      omega
    subst hj0
    simp at h3q_lt
  set j' : ℕ := j - e
  have hj'_pos : 0 < j' := by omega
  have hTe : T^[e] (2 ^ e * m) = m := by
    have := even_run e m e le_rfl
    simpa using this
  have hTj : T^[j] (2 ^ e * m) = T^[j'] m := by
    rw [show j = j' + e by omega, Function.iterate_add_apply, hTe]
  have he_le_j' : e ≤ j' := by
    have h1 : 2 ^ e * m ≤ 2 ^ j' * m := by
      calc
        2 ^ e * m ≤ T^[j] (2 ^ e * m) := hge
        _ = T^[j'] m := hTj
        _ ≤ 2 ^ j' * m := T_iter_le_pow_two_mul m j'
    have h2 : 2 ^ e ≤ 2 ^ j' := Nat.le_of_mul_le_mul_right h1 hm_pos
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have hj_le_2j' : j ≤ 2 * j' := by omega
  -- Show j ≥ 2
  have hj_ge2 : 2 ≤ j := by
    by_contra hj1
    have hcases : j = 0 ∨ j = 1 := by omega
    rcases hcases with rfl | rfl
    · simp at h3q_lt
    · have hq0 : q = 0 := by
        by_contra hne
        have h3 : 3 ≤ 3 ^ q := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show 1 ≤ q by omega)
          simpa using this
        have h2 : 3 ^ q < 2 := by simpa using h3q_lt
        omega
      have heven : (2 ^ e * m) % 2 = 0 := by
        simp [q, oddCount] at hq0
        omega
      have hT1 : T^[1] (2 ^ e * m) = (2 ^ e * m) / 2 := by
        simp only [Function.iterate_one]
        rw [T, ite_eq_left heven]
      rw [hT1] at hge
      have hpos : 0 < 2 ^ e * m := by positivity
      omega
  -- Apply S0417 + Rhin
  have h417 := h0417 (2 ^ e * m) j m (by positivity) hm_pos hge hodd
  have hq_le_j : q ≤ j := oddCount_le (2 ^ e * m) j
  have hmax : max |(j : ℤ)| |(-(q : ℤ))| = (j : ℤ) := by
    rw [abs_of_nonneg (by positivity), abs_neg, abs_of_nonneg (by positivity)]
    exact max_eq_left (by exact_mod_cast hq_le_j)
  have hmax_ge2 : 2 ≤ max |(j : ℤ)| |(-(q : ℤ))| := by
    rw [hmax]
    exact_mod_cast hj_ge2
  have hrhin := h0035 0 (j : ℤ) (-(q : ℤ)) hmax_ge2
  rw [hmax] at hrhin
  have hdiff_pos : 0 < (j : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 := by
    have hreal_lt : (3 : ℝ) ^ q < (2 : ℝ) ^ j := by exact_mod_cast h3q_lt
    have hlog_lt := Real.log_lt_log (by positivity) hreal_lt
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    linarith
  have habs_eq : |((0 : ℤ) : ℝ) + ((j : ℤ) : ℝ) * Real.log 2 + ((-(q : ℤ) : ℤ) : ℝ) * Real.log 3| =
      (j : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 := by
    have hinner : ((0 : ℤ) : ℝ) + ((j : ℤ) : ℝ) * Real.log 2 + ((-(q : ℤ) : ℤ) : ℝ) * Real.log 3 =
        (j : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 := by
      push_cast
      ring
    rw [hinner]
    exact abs_of_pos hdiff_pos
  rw [habs_eq] at hrhin
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hm_lt : (m : ℝ) < (c0 * Real.log (m : ℝ) + 1) * (2 * ((j' : ℝ) + 1)) ^ (14 : ℕ) := by
    have h1 : (j : ℝ) ^ (-(133 / 10 : ℝ)) < ((s + 1 : ℕ) : ℝ) / (m : ℝ) := by
      have hcast : ((j : ℤ) : ℝ) = (j : ℝ) := by push_cast; rfl
      rw [hcast] at hrhin
      exact hrhin.trans_lt h417
    rw [Real.rpow_neg (le_of_lt hj_pos), inv_eq_one_div,
      div_lt_div_iff₀ (Real.rpow_pos_of_pos hj_pos _) hm_real_pos, one_mul] at h1
    have h133_le : (j : ℝ) ^ ((133 / 10 : ℝ)) ≤ (j : ℝ) ^ (14 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hj_ge1 (by norm_num)
    have hj_le_2j'1 : (j : ℝ) ≤ 2 * ((j' : ℝ) + 1) := by
      have : (j : ℝ) ≤ 2 * (j' : ℝ) := by exact_mod_cast hj_le_2j'
      linarith
    have h14_le : (j : ℝ) ^ (14 : ℕ) ≤ (2 * ((j' : ℝ) + 1)) ^ (14 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt hj_pos) hj_le_2j'1 14
    have hs1_lt : ((s + 1 : ℕ) : ℝ) < c0 * Real.log (m : ℝ) + 1 := by
      push_cast; linarith
    have hpow_pos : 0 < (2 * ((j' : ℝ) + 1)) ^ (14 : ℕ) := by positivity
    calc
      (m : ℝ) < ((s + 1 : ℕ) : ℝ) * (j : ℝ) ^ ((133 / 10 : ℝ)) := h1
      _ ≤ ((s + 1 : ℕ) : ℝ) * (2 * ((j' : ℝ) + 1)) ^ (14 : ℕ) :=
        mul_le_mul_of_nonneg_left (h133_le.trans h14_le) (by positivity)
      _ < (c0 * Real.log (m : ℝ) + 1) * (2 * ((j' : ℝ) + 1)) ^ (14 : ℕ) :=
        mul_lt_mul_of_pos_right hs1_lt hpow_pos
  -- Take log of hm_lt
  have hlogm_lt : Real.log (m : ℝ) <
      Real.log (c0 * Real.log (m : ℝ) + 1) + 14 * Real.log 2 + 14 * Real.log ((j' : ℝ) + 1) := by
    have h := Real.log_lt_log hm_real_pos hm_lt
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by positivity)] at h
    push_cast at h
    linarith
  -- Apply S0474 to (m, j')
  have h474_mj' := hC' m j' hm_pos
  have hsw_tail :
      ((((Finset.range j').filter
        (fun i => T^[i] m % 2 = 0 ∧ T^[i + 1] m % 2 = 1)).card : ℕ) : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast sw_tail_le m e j (le_of_lt he_lt_j)
  have h28j' : (28 * c0) * Real.log ((j' : ℝ) + 1) <
      c0 * Real.log (m : ℝ) + (28 * c0) * Real.log (Real.logb 2 ((m : ℝ) + 1)) + C' := by
    linarith
  -- Bound logb 2 (m + 1) ≤ 2 * log m + 2
  have hlogb_m : Real.logb 2 ((m : ℝ) + 1) ≤ 2 * Real.log (m : ℝ) + 2 := by
    have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      linarith
    have h1 : Real.log ((m : ℝ) + 1) ≤ Real.log (2 * (m : ℝ)) :=
      Real.log_le_log (by positivity) hm1_le
    rw [Real.log_mul (by norm_num) (ne_of_gt hm_real_pos)] at h1
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos two_pos
      linarith
    nlinarith [log_two_gt_half]
  have hm1_gt1 : (1 : ℝ) < (m : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    linarith
  have hlogb_pos : 0 < Real.logb 2 ((m : ℝ) + 1) :=
    Real.logb_pos one_lt_two hm1_gt1
  have hlog_term1 : Real.log (c0 * Real.log (m : ℝ) + 1) ≤
      (c0 * Real.log (m : ℝ) + 1) / (8 * c0) + Real.log (8 * c0) :=
    log_le_div_add_log (by positivity) (by positivity)
  have hlog_term2 : Real.log (Real.logb 2 ((m : ℝ) + 1)) ≤
      (2 * Real.log (m : ℝ) + 2) / 224 + Real.log 224 := by
    have h1 : Real.log (Real.logb 2 ((m : ℝ) + 1)) ≤ Real.log (2 * Real.log (m : ℝ) + 2) :=
      Real.log_le_log hlogb_pos hlogb_m
    exact h1.trans (log_le_div_add_log (by positivity) (by norm_num))
  -- Combine into (1/2) * c0 * log m < const
  have hhalf : (1 / 2 : ℝ) * c0 * Real.log (m : ℝ) < const := by
    have h1 : 2 * c0 * Real.log (m : ℝ) <
        2 * c0 * Real.log (c0 * Real.log (m : ℝ) + 1) +
        28 * c0 * Real.log 2 + 28 * c0 * Real.log ((j' : ℝ) + 1) := by
      nlinarith
    have ht1 : 2 * c0 * ((c0 * Real.log (m : ℝ) + 1) / (8 * c0) + Real.log (8 * c0)) =
        (1 / 4 : ℝ) * c0 * Real.log (m : ℝ) + 2 * c0 * (1 / (8 * c0) + Real.log (8 * c0)) := by
      field_simp
      ring
    have ht2 : 28 * c0 * ((2 * Real.log (m : ℝ) + 2) / 224 + Real.log 224) =
        (1 / 4 : ℝ) * c0 * Real.log (m : ℝ) + 28 * c0 * (2 / 224 + Real.log 224) := by
      ring
    have h2 : 2 * c0 * Real.log (c0 * Real.log (m : ℝ) + 1) ≤
        (1 / 4 : ℝ) * c0 * Real.log (m : ℝ) + 2 * c0 * (1 / (8 * c0) + Real.log (8 * c0)) := by
      have := mul_le_mul_of_nonneg_left hlog_term1 (by positivity : 0 ≤ 2 * c0)
      linarith
    have h3 : 28 * c0 * Real.log (Real.logb 2 ((m : ℝ) + 1)) ≤
        (1 / 4 : ℝ) * c0 * Real.log (m : ℝ) + 28 * c0 * (2 / 224 + Real.log 224) := by
      have := mul_le_mul_of_nonneg_left hlog_term2 (by positivity : 0 ≤ 28 * c0)
      linarith
    dsimp only [const]
    linarith
  -- Contradiction with m > ceil(exp(2 * const / c0)) + 4
  have hm_exp : Real.exp (2 * const / c0) < (m : ℝ) := by
    have hceil : Real.exp (2 * const / c0) ≤ (Nat.ceil (Real.exp (2 * const / c0)) : ℝ) :=
      Nat.le_ceil _
    have hm_gt_real : (Nat.ceil (Real.exp (2 * const / c0)) : ℝ) < (m : ℝ) := by
      exact_mod_cast (show Nat.ceil (Real.exp (2 * const / c0)) < m by omega)
    linarith
  have hlogm_gt : 2 * const / c0 < Real.log (m : ℝ) :=
    (Real.lt_log_iff_exp_lt hm_real_pos).mpr hm_exp
  have hcontra : 2 * const < c0 * Real.log (m : ℝ) := by
    have := (div_lt_iff₀ hc0_pos).mp hlogm_gt
    linarith
  linarith
