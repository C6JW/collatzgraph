import Collatz.S.S0356
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Collatz.P.S0356Aux

private lemma logb_two_three_bounds : (3 : ℝ) / 2 ≤ Real.logb 2 3 ∧ Real.logb 2 3 < 8 / 5 := by
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by norm_num : (0 : ℝ) < 2 ^ 3) (by norm_num : (2 : ℝ) ^ 3 ≤ 3 ^ 2)
  have h2 := Real.logb_lt_logb (b := 2) (by norm_num)
    (by norm_num : (0 : ℝ) < 3 ^ 5) (by norm_num : (3 : ℝ) ^ 5 < 2 ^ 8)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos ((1 : ℝ) / 2)]

private lemma two_log_eight_fifths_lt_one : 2 * Real.log ((8 : ℝ) / 5) < 1 := by
  have h : 2 * Real.log ((8 : ℝ) / 5) = Real.log (((8 : ℝ) / 5) ^ 2) := by
    rw [Real.log_pow]; ring
  rw [h, Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

private lemma log_le_inv_mul_rpow {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ (1 / δ) * x ^ δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  have h2 : δ * Real.log x ≤ x ^ δ := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / δ by positivity)
  rw [← mul_assoc, one_div_mul_cancel hδ.ne', one_mul] at h3
  exact h3

private lemma T_iter_pos (x t : ℕ) (hx : 0 < x) : 0 < T^[t] x := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply', T]
    split <;> omega

private lemma two_pow_mul_iter_le (x t : ℕ) (hx : 0 < x) :
    2 ^ t * T^[t] x ≤ 4 ^ (oddCount T x t) * x := by
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    have hpos := T_iter_pos x t hx
    rw [Function.iterate_succ_apply', oddCount, pow_succ]
    by_cases he : T^[t] x % 2 = 0
    · have hT : T (T^[t] x) = T^[t] x / 2 := by simp [T, he]
      rw [hT, he, add_zero]
      have hdiv : 2 * (T^[t] x / 2) = T^[t] x := by omega
      calc 2 ^ t * 2 * (T^[t] x / 2) = 2 ^ t * (2 * (T^[t] x / 2)) := by ring
        _ = 2 ^ t * T^[t] x := by rw [hdiv]
        _ ≤ 4 ^ oddCount T x t * x := ih
    · have hmod : T^[t] x % 2 = 1 := by omega
      have hT : T (T^[t] x) = (3 * T^[t] x + 1) / 2 := by simp [T, he]
      rw [hT, hmod, pow_succ]
      have hdiv : 2 * ((3 * T^[t] x + 1) / 2) ≤ 4 * T^[t] x := by omega
      calc 2 ^ t * 2 * ((3 * T^[t] x + 1) / 2)
          = 2 ^ t * (2 * ((3 * T^[t] x + 1) / 2)) := by ring
        _ ≤ 2 ^ t * (4 * T^[t] x) := Nat.mul_le_mul_left _ hdiv
        _ = 4 * (2 ^ t * T^[t] x) := by ring
        _ ≤ 4 * (4 ^ oddCount T x t * x) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ oddCount T x t * 4 * x := by ring

private lemma iter_le_two_pow_oddCount (x t : ℕ) (hx : 0 < x) :
    T^[t] x ≤ 2 ^ (oddCount T x t) * x := by
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    have hpos := T_iter_pos x t hx
    rw [Function.iterate_succ_apply', oddCount]
    by_cases he : T^[t] x % 2 = 0
    · have hT : T (T^[t] x) = T^[t] x / 2 := by simp [T, he]
      rw [hT, he, add_zero]
      exact (Nat.div_le_self _ 2).trans ih
    · have hmod : T^[t] x % 2 = 1 := by omega
      have hT : T (T^[t] x) = (3 * T^[t] x + 1) / 2 := by simp [T, he]
      rw [hT, hmod, pow_succ']
      have hstep : (3 * T^[t] x + 1) / 2 ≤ 2 * T^[t] x := by omega
      calc (3 * T^[t] x + 1) / 2 ≤ 2 * T^[t] x := hstep
        _ ≤ 2 * (2 ^ oddCount T x t * x) := Nat.mul_le_mul_left 2 ih
        _ = 2 * 2 ^ oddCount T x t * x := by ring

private lemma switches_suffix_le (n i j : ℕ) (hij : i ≤ j) :
    ((Finset.range (j - i)).filter
        (fun t => T^[t] (T^[i] n) % 2 = 0 ∧ T^[t + 1] (T^[i] n) % 2 = 1)).card ≤
      ((Finset.range j).filter
        (fun r => T^[r] n % 2 = 0 ∧ T^[r + 1] n % 2 = 1)).card := by
  refine Finset.card_le_card_of_injOn (fun t => i + t) ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ⊢
    refine ⟨by omega, ?_, ?_⟩
    · have h1 : T^[t] (T^[i] n) = T^[i + t] n := by
        rw [← Function.iterate_add_apply, add_comm]
      rw [← h1]; exact ht.2.1
    · have h2 : T^[t + 1] (T^[i] n) = T^[i + t + 1] n := by
        rw [← Function.iterate_add_apply, show t + 1 + i = i + t + 1 by omega]
      rw [← h2]; exact ht.2.2
  · intro a _ b _ hab
    dsimp at hab
    omega

theorem main : Collatz.S.S0356 := by
  intro h333 h0070
  obtain ⟨β, C, hβ0, hβlt, h333⟩ := h333
  set η : ℝ := Real.log ((8 : ℝ) / 5)
  have hη_nn : 0 ≤ η := Real.log_nonneg (by norm_num)
  have h2η : 2 * η < 1 := two_log_eight_fifths_lt_one
  set δ : ℝ := (1 - 2 * η) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set Cpos : ℝ := max C 0
  have hCpos : 0 ≤ Cpos := le_max_right C 0
  set M1 : ℝ := 2 * Cpos * (8 / 5) * (30 / δ)
  have hM1 : 0 ≤ M1 := by positivity
  set M2 : ℝ := Cpos * (8 / 5) * (M1 + 30 / δ)
  have hM2 : 0 ≤ M2 := by positivity
  refine ⟨Nat.ceil ((4 * M2) ^ (1 / δ)) + 1, ?_⟩
  intro n j hn h32 hge hsw
  by_cases hj0 : j = 0
  · subst hj0; exact Nat.zero_le _
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hlogb_ge := logb_two_three_bounds.1
  have hlogb_lt := logb_two_three_bounds.2
  have hβ85 : β ≤ 8 / 5 := le_of_lt (hβlt.trans hlogb_lt)
  have hlog2 := half_le_log_two
  have hj2q : j ≤ 2 * oddCount T n j := by
    have h1 := two_pow_mul_iter_le n j hn
    have h2 : 2 ^ j * n ≤ 2 ^ (2 * oddCount T n j) * n := by
      calc 2 ^ j * n ≤ 2 ^ j * T^[j] n := Nat.mul_le_mul_left _ hge
        _ ≤ 4 ^ oddCount T n j * n := h1
        _ = (2 ^ 2) ^ oddCount T n j * n := by norm_num
        _ = 2 ^ (2 * oddCount T n j) * n := by rw [← Nat.pow_mul]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_mul_le_mul_right h2 hn)
  obtain ⟨i, hij, hodd, hxlt⟩ := h0070 n j hn h32 hge
  set x := T^[i] n
  have hxpos : 0 < x := by omega
  set a2 := oddCount T x (j - i)
  set s := ((Finset.range j).filter (fun r => T^[r] n % 2 = 0 ∧ T^[r + 1] n % 2 = 1)).card
  set s2 := ((Finset.range (j - i)).filter
    (fun t => T^[t] x % 2 = 0 ∧ T^[t + 1] x % 2 = 1)).card
  have hs2_le : s2 ≤ s := switches_suffix_le n i j hij.le
  have h85s : ((8 : ℝ) / 5) ^ s ≤ (j : ℝ) ^ η := by
    have h2 : ((8 : ℝ) / 5) ^ s ≤ ((8 : ℝ) / 5) ^ (Real.log (j : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsw.le
    have h3 : ((8 : ℝ) / 5) ^ (Real.log (j : ℝ)) = (j : ℝ) ^ η := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 8 / 5), Real.rpow_def_of_pos hjpos]
      congr 1; simp only [η]; ring
    exact h3 ▸ h2
  have hpow_s : β ^ (s + 1) ≤ (8 / 5 : ℝ) * (j : ℝ) ^ η := by
    calc β ^ (s + 1) ≤ ((8 : ℝ) / 5) ^ (s + 1) := pow_le_pow_left₀ hβ0.le hβ85 (s + 1)
      _ = (8 / 5 : ℝ) * ((8 : ℝ) / 5) ^ s := pow_succ' _ _
      _ ≤ (8 / 5 : ℝ) * (j : ℝ) ^ η := mul_le_mul_of_nonneg_left h85s (by norm_num)
  have hpow_s2 : β ^ (s2 + 1) ≤ (8 / 5 : ℝ) * (j : ℝ) ^ η := by
    calc β ^ (s2 + 1) ≤ ((8 : ℝ) / 5) ^ (s2 + 1) := pow_le_pow_left₀ hβ0.le hβ85 (s2 + 1)
      _ ≤ ((8 : ℝ) / 5) ^ (s + 1) := pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hs2_le 1)
      _ = (8 / 5 : ℝ) * ((8 : ℝ) / 5) ^ s := pow_succ' _ _
      _ ≤ (8 / 5 : ℝ) * (j : ℝ) ^ η := mul_le_mul_of_nonneg_left h85s (by norm_num)
  have h15logj : 15 * Real.logb 2 (j : ℝ) ≤ (30 / δ) * (j : ℝ) ^ δ := by
    have hlogj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg hj1r
    have h1 : Real.logb 2 (j : ℝ) ≤ 2 * Real.log (j : ℝ) := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      nlinarith
    have h2 := log_le_inv_mul_rpow hjpos hδ
    have h3 : 15 * Real.logb 2 (j : ℝ) ≤ 30 * ((1 / δ) * (j : ℝ) ^ δ) := by nlinarith
    linarith [show 30 * ((1 / δ) * (j : ℝ) ^ δ) = (30 / δ) * (j : ℝ) ^ δ by ring]
  have ha2_bound : (a2 : ℝ) ≤ M1 * (j : ℝ) ^ (η + δ) := by
    have hpre1 := h333 x (j - i) hxpos
    have hlogx : Real.logb 2 ((x : ℝ) + 1) ≤ (30 / δ) * (j : ℝ) ^ δ := by
      have hx1 : ((x : ℝ) + 1) ≤ (j : ℝ) ^ 15 := by exact_mod_cast hxlt
      have h1 : Real.logb 2 ((x : ℝ) + 1) ≤ Real.logb 2 ((j : ℝ) ^ 15) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hx1
      rw [Real.logb_pow] at h1
      exact (by exact_mod_cast h1 : Real.logb 2 ((x : ℝ) + 1) ≤ 15 * Real.logb 2 (j : ℝ)).trans h15logj
    have hlogx_nn : 0 ≤ Real.logb 2 ((x : ℝ) + 1) := by
      apply Real.logb_nonneg (by norm_num)
      have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxpos
      linarith
    have hcoeff1 : C * β ^ (s2 + 1) - 1 ≤ Cpos * ((8 / 5 : ℝ) * (j : ℝ) ^ η) := by
      have h1 : C * β ^ (s2 + 1) ≤ Cpos * β ^ (s2 + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hβ0.le _)
      have h2 : Cpos * β ^ (s2 + 1) ≤ Cpos * ((8 / 5 : ℝ) * (j : ℝ) ^ η) :=
        mul_le_mul_of_nonneg_left hpow_s2 hCpos
      linarith
    have hrhs1 : (C * β ^ (s2 + 1) - 1) * Real.logb 2 ((x : ℝ) + 1) ≤
        (Cpos * (8 / 5) * (30 / δ)) * (j : ℝ) ^ (η + δ) := by
      calc (C * β ^ (s2 + 1) - 1) * Real.logb 2 ((x : ℝ) + 1)
          ≤ (Cpos * ((8 / 5 : ℝ) * (j : ℝ) ^ η)) * ((30 / δ) * (j : ℝ) ^ δ) :=
            mul_le_mul hcoeff1 hlogx hlogx_nn (by positivity)
        _ = (Cpos * (8 / 5) * (30 / δ)) * ((j : ℝ) ^ η * (j : ℝ) ^ δ) := by ring
        _ = (Cpos * (8 / 5) * (30 / δ)) * (j : ℝ) ^ (η + δ) := by rw [← Real.rpow_add hjpos]
    have hlhs1 : (1 / 2 : ℝ) * (a2 : ℝ) ≤ (Real.logb 2 3 - 1) * (a2 : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) a2]
    have hfinal1 : (1 / 2 : ℝ) * (a2 : ℝ) ≤ (Cpos * (8 / 5) * (30 / δ)) * (j : ℝ) ^ (η + δ) :=
      hlhs1.trans (hpre1.trans hrhs1)
    simp only [M1]
    linarith
  have hlogn : Real.logb 2 ((n : ℝ) + 1) ≤ (M1 + 30 / δ) * (j : ℝ) ^ (η + δ) := by
    have hiter_eq : T^[j - i] x = T^[j] n := by
      simp only [x]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    have hn_le : n ≤ 2 ^ a2 * x := by
      calc n ≤ T^[j] n := hge
        _ = T^[j - i] x := hiter_eq.symm
        _ ≤ 2 ^ a2 * x := iter_le_two_pow_oddCount x (j - i) hxpos
    have hn1_le : n + 1 ≤ 2 ^ a2 * j ^ 15 := by
      have h1 : 1 ≤ 2 ^ a2 := Nat.one_le_two_pow
      have h2 : x + 1 ≤ j ^ 15 := hxlt
      calc n + 1 ≤ 2 ^ a2 * x + 2 ^ a2 := by omega
        _ = 2 ^ a2 * (x + 1) := by ring
        _ ≤ 2 ^ a2 * j ^ 15 := Nat.mul_le_mul_left _ h2
    have h1 : Real.logb 2 ((n : ℝ) + 1) ≤ Real.logb 2 ((2 : ℝ) ^ a2 * (j : ℝ) ^ 15) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hn1_le)
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at h1
    have hj_mono : (j : ℝ) ^ δ ≤ (j : ℝ) ^ (η + δ) :=
      Real.rpow_le_rpow_of_exponent_le hj1r (by linarith)
    have h2 : Real.logb 2 ((n : ℝ) + 1) ≤ (a2 : ℝ) + (30 / δ) * (j : ℝ) ^ δ := by
      have h1' : Real.logb 2 ((n : ℝ) + 1) ≤ (a2 : ℝ) + 15 * Real.logb 2 (j : ℝ) := by
        exact_mod_cast h1
      linarith
    have h3 : (30 / δ) * (j : ℝ) ^ δ ≤ (30 / δ) * (j : ℝ) ^ (η + δ) :=
      mul_le_mul_of_nonneg_left hj_mono (by positivity)
    linarith [show (M1 + 30 / δ) * (j : ℝ) ^ (η + δ) =
      M1 * (j : ℝ) ^ (η + δ) + (30 / δ) * (j : ℝ) ^ (η + δ) by ring]
  have hpre2 := h333 n j hn
  have hlhs2 : (j : ℝ) / 4 ≤ (Real.logb 2 3 - 1) * (oddCount T n j : ℝ) := by
    have hq : (j : ℝ) / 2 ≤ (oddCount T n j : ℝ) := by
      have : (j : ℝ) ≤ 2 * (oddCount T n j : ℝ) := by exact_mod_cast hj2q
      linarith
    nlinarith
  have hlogn_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 1) := by
    apply Real.logb_nonneg (by norm_num)
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcoeff2 : C * β ^ (s + 1) - 1 ≤ Cpos * ((8 / 5 : ℝ) * (j : ℝ) ^ η) := by
    have h1 : C * β ^ (s + 1) ≤ Cpos * β ^ (s + 1) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hβ0.le _)
    have h2 : Cpos * β ^ (s + 1) ≤ Cpos * ((8 / 5 : ℝ) * (j : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left hpow_s hCpos
    linarith
  have hrhs2 : (C * β ^ (s + 1) - 1) * Real.logb 2 ((n : ℝ) + 1) ≤
      M2 * (j : ℝ) ^ (2 * η + δ) := by
    calc (C * β ^ (s + 1) - 1) * Real.logb 2 ((n : ℝ) + 1)
        ≤ (Cpos * ((8 / 5 : ℝ) * (j : ℝ) ^ η)) * ((M1 + 30 / δ) * (j : ℝ) ^ (η + δ)) :=
          mul_le_mul hcoeff2 hlogn hlogn_nn (by positivity)
      _ = M2 * ((j : ℝ) ^ η * (j : ℝ) ^ (η + δ)) := by simp only [M2]; ring
      _ = M2 * (j : ℝ) ^ (2 * η + δ) := by
          rw [← Real.rpow_add hjpos, show η + (η + δ) = 2 * η + δ by ring]
  have hcomb : (j : ℝ) ≤ 4 * M2 * (j : ℝ) ^ (2 * η + δ) := by linarith
  have hj_split : (j : ℝ) = (j : ℝ) ^ δ * (j : ℝ) ^ (2 * η + δ) := by
    rw [← Real.rpow_add hjpos, show δ + (2 * η + δ) = 1 by simp only [δ]; ring, Real.rpow_one]
  have hjd : (j : ℝ) ^ δ ≤ 4 * M2 := by
    have hcomb' : (j : ℝ) ^ δ * (j : ℝ) ^ (2 * η + δ) ≤ 4 * M2 * (j : ℝ) ^ (2 * η + δ) := by
      linarith
    exact le_of_mul_le_mul_right hcomb' (Real.rpow_pos_of_pos hjpos _)
  have hj_bound : (j : ℝ) ≤ (4 * M2) ^ (1 / δ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hjpos.le δ) hjd (show 0 ≤ 1 / δ by positivity)
    rw [← Real.rpow_mul hjpos.le, mul_one_div_cancel hδ.ne', Real.rpow_one] at h1
    exact h1
  have hceil : (j : ℝ) ≤ ((Nat.ceil ((4 * M2) ^ (1 / δ)) + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil ((4 * M2) ^ (1 / δ))]
  exact_mod_cast hceil

end Collatz.P.S0356Aux

theorem Collatz.P.S0356 : Collatz.S.S0356 := Collatz.P.S0356Aux.main
