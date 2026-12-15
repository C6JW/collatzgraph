import Collatz.S.S0404
import Mathlib.Tactic

namespace Collatz.P.S0404Aux

open Collatz Finset Real

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split <;> omega

private lemma two_T_even {n : ℕ} (he : n % 2 = 0) : 2 * T n = n := by
  unfold T
  simp [he]
  omega

private lemma two_T_odd {n : ℕ} (ho : n % 2 = 1) : 2 * T n = 3 * n + 1 := by
  unfold T
  simp [ho]
  omega

private lemma iter_pos {x : ℕ} (hx : 0 < x) : ∀ j : ℕ, 0 < T^[j] x
  | 0 => hx
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact T_pos (iter_pos hx j)

private lemma oddCount_add (x i k : ℕ) :
    oddCount T x (i + k) = oddCount T x i + oddCount T (T^[i] x) k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih, Nat.add_assoc,
      Nat.add_comm i k, Function.iterate_add_apply]

private lemma oddCount_le (x k : ℕ) : oddCount T x k ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount]
    have : T^[k] x % 2 ≤ 1 := by omega
    omega

private lemma log_collatz_bound {x : ℕ} (hx : 0 < x) : ∀ j : ℕ,
    Real.log ((2 : ℝ) ^ j * (T^[j] x : ℝ)) ≤
      Real.log ((3 : ℝ) ^ oddCount T x j * (x : ℝ)) +
        (1 / 3 : ℝ) * ∑ t ∈ Finset.range j, (1 : ℝ) / (T^[t] x : ℝ)
  | 0 => by simp [oddCount]
  | j + 1 => by
    have ih := log_collatz_bound hx j
    have hy_nat : 0 < T^[j] x := iter_pos hx j
    have hy : (0 : ℝ) < (T^[j] x : ℝ) := by exact_mod_cast hy_nat
    have hTy_nat : 0 < T^[j + 1] x := iter_pos hx (j + 1)
    have hTy : (0 : ℝ) < (T^[j + 1] x : ℝ) := by exact_mod_cast hTy_nat
    have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    rw [Finset.sum_range_succ, mul_add]
    have hstep_lhs : Real.log ((2 : ℝ) ^ (j + 1) * (T^[j + 1] x : ℝ)) =
        Real.log ((2 : ℝ) ^ j * (T^[j] x : ℝ)) +
          (Real.log (2 * (T^[j + 1] x : ℝ)) - Real.log (T^[j] x : ℝ)) := by
      rw [pow_succ, mul_assoc, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      ring
    rw [hstep_lhs]
    rcases Nat.mod_two_eq_zero_or_one (T^[j] x) with he | ho
    · -- Even step
      have hT : 2 * T^[j + 1] x = T^[j] x := by
        rw [Function.iterate_succ_apply']
        exact two_T_even he
      have hTR : 2 * (T^[j + 1] x : ℝ) = (T^[j] x : ℝ) := by exact_mod_cast hT
      have hodd : oddCount T x (j + 1) = oddCount T x j := by
        rw [oddCount, he, Nat.add_zero]
      rw [hTR, sub_self, add_zero, hodd]
      have hterm : (0 : ℝ) ≤ (1 / 3 : ℝ) * ((1 : ℝ) / (T^[j] x : ℝ)) := by positivity
      linarith
    · -- Odd step
      have hT : 2 * T^[j + 1] x = 3 * T^[j] x + 1 := by
        rw [Function.iterate_succ_apply']
        exact two_T_odd ho
      have hTR : 2 * (T^[j + 1] x : ℝ) = 3 * (T^[j] x : ℝ) + 1 := by exact_mod_cast hT
      have hodd : oddCount T x (j + 1) = oddCount T x j + 1 := by
        rw [oddCount, ho]
      have hlog_step : Real.log (2 * (T^[j + 1] x : ℝ)) - Real.log (T^[j] x : ℝ) ≤
          Real.log 3 + (1 / 3 : ℝ) * ((1 : ℝ) / (T^[j] x : ℝ)) := by
        rw [hTR]
        have h1 : 3 * (T^[j] x : ℝ) + 1 = 3 * (T^[j] x : ℝ) * (1 + 1 / (3 * (T^[j] x : ℝ))) := by
          field_simp
        rw [h1, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity)]
        have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (T^[j] x : ℝ)) by positivity)
        have h3 : (1 / 3 : ℝ) * ((1 : ℝ) / (T^[j] x : ℝ)) = 1 / (3 * (T^[j] x : ℝ)) := by ring
        linarith
      have hlog_rhs : Real.log ((3 : ℝ) ^ (oddCount T x j + 1) * (x : ℝ)) =
          Real.log ((3 : ℝ) ^ oddCount T x j * (x : ℝ)) + Real.log 3 := by
        rw [pow_succ, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity)]
        ring
      rw [hodd, hlog_rhs]
      linarith

private lemma quarter_le_log_four_thirds : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (3 / 4 : ℝ) by norm_num)
  have hinv : Real.log (4 / 3 : ℝ) = -Real.log (3 / 4 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  linarith

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 / 2 : ℝ) by norm_num)
  have hinv : Real.log 2 = -Real.log (1 / 2 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ) by norm_num)
  linarith

private lemma rhin_step (h35 : Collatz.S.S0035) {L k a : ℕ}
    (hL : 1 ≤ L) (hkL : k ≤ L) (ha : a ≤ k) (hdrop : 3 ^ a < 2 ^ k) :
    ((L + 1 : ℕ) : ℝ) ^ (-(133 / 10 : ℝ)) ≤ (k : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 := by
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    subst hk'
    have ha' : a = 0 := by omega
    subst ha'
    omega
  rcases eq_or_lt_of_le hk_pos with rfl | hk2
  · -- k = 1, so a = 0
    have ha0 : a = 0 := by
      by_contra ha_ne
      have : a = 1 := by omega
      subst this
      omega
    subst ha0
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, sub_zero]
    have hL2 : (2 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ L + 1 by omega)
    have h1 : ((L + 1 : ℕ) : ℝ) ^ (-(133 / 10 : ℝ)) ≤ (2 : ℝ) ^ (-(133 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hL2 (by norm_num)
    have h2 : (2 : ℝ) ^ (-(133 / 10 : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (2 : ℝ) ^ (-1 : ℝ) = (1 / 2 : ℝ) := by norm_num
    linarith [half_le_log_two]
  · -- k ≥ 2
    have hmax : max |(k : ℤ)| |(-(a : ℤ))| = (k : ℤ) := by
      rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact max_eq_left (by exact_mod_cast ha)
    have hge2 : (2 : ℤ) ≤ max |(k : ℤ)| |(-(a : ℤ))| := by
      rw [hmax]
      exact_mod_cast hk2
    have hr := h35 0 (k : ℤ) (-(a : ℤ)) hge2
    rw [hmax] at hr
    have hpos : 0 < (k : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 := by
      have hlt : ((3 : ℝ) ^ a) < ((2 : ℝ) ^ k) := by exact_mod_cast hdrop
      have hlog := Real.log_lt_log (by positivity) hlt
      rw [Real.log_pow, Real.log_pow] at hlog
      linarith
    have habs : |((0 : ℤ) : ℝ) + ((k : ℤ) : ℝ) * Real.log 2 + ((-(a : ℤ) : ℤ) : ℝ) * Real.log 3| =
        (k : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 := by
      have heq : ((0 : ℤ) : ℝ) + ((k : ℤ) : ℝ) * Real.log 2 + ((-(a : ℤ) : ℤ) : ℝ) * Real.log 3 =
          (k : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 := by push_cast; ring
      rw [heq, abs_of_pos hpos]
    rw [habs] at hr
    have hk_le : (k : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ L + 1 by omega)
    have hmono : ((L + 1 : ℕ) : ℝ) ^ (-(133 / 10 : ℝ)) ≤ (k : ℝ) ^ (-(133 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < k by omega)) hk_le (by norm_num)
    have hcast : (((k : ℤ) : ℝ)) = (k : ℝ) := by push_cast; rfl
    rw [hcast] at hr
    exact hmono.trans hr

end Collatz.P.S0404Aux

theorem Collatz.P.S0404 : Collatz.S.S0404 := by
  intro h223 h35
  refine ⟨32 ^ 121, ?_⟩
  intro X hX x hxX hx3X N L hNL hge hdist
  have hN_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hNL
  -- Handle L = 0 directly with i = 0
  by_cases hL0 : L = 0
  · refine ⟨0, hN_pos, ?_, ?_⟩
    · simp only [Function.iterate_zero_apply]
      omega
    · intro k hk
      have hk0 : k = 0 := by omega
      simp [hk0, oddCount]
  have hL : 1 ≤ L := by omega
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hx_pos : 0 < x := lt_of_lt_of_le hX_pos hxX
  -- Harmonic sum bound from S0223 with m = 121
  have hsum : (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, (1 : ℝ) / (T^[t] x : ℝ) ≤ 1 / 4 := by
    have h := h223 x 121 N hdist (fun t ht => hX.trans (hge t ht))
    have hnum : (1 / 3 : ℝ) * (1440 * (15 / 16 : ℝ) ^ 121) ≤ 1 / 4 := by norm_num
    linarith
  -- Partial sum bound for any j ≤ N
  have hsum_j : ∀ j ≤ N,
      (1 / 3 : ℝ) * ∑ t ∈ Finset.range j, (1 : ℝ) / (T^[t] x : ℝ) ≤ 1 / 4 := by
    intro j hj
    have hsub : ∑ t ∈ Finset.range j, (1 : ℝ) / (T^[t] x : ℝ) ≤
        ∑ t ∈ Finset.range N, (1 : ℝ) / (T^[t] x : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun _ _ _ => by positivity)
    linarith
  -- Any j < N with 3^(oddCount T x j) ≤ 2^j satisfies T^[j] x ≤ 2 * X
  have hle_2X : ∀ j < N, 3 ^ oddCount T x j ≤ 2 ^ j → T^[j] x ≤ 2 * X := by
    intro j hj hcoeff
    have hlog := Collatz.P.S0404Aux.log_collatz_bound hx_pos j
    have hSj := hsum_j j hj.le
    have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
    have hTjR : (0 : ℝ) < (T^[j] x : ℝ) := by
      exact_mod_cast Collatz.P.S0404Aux.iter_pos hx_pos j
    have hcoeffR : (3 : ℝ) ^ oddCount T x j ≤ (2 : ℝ) ^ j := by exact_mod_cast hcoeff
    have hlog_c : Real.log ((3 : ℝ) ^ oddCount T x j) ≤ Real.log ((2 : ℝ) ^ j) :=
      Real.log_le_log (by positivity) hcoeffR
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hlog
    have hlog_Tj : Real.log (T^[j] x : ℝ) ≤ Real.log ((4 / 3 : ℝ) * (x : ℝ)) := by
      rw [Real.log_mul (by norm_num) hxR.ne']
      linarith [Collatz.P.S0404Aux.quarter_le_log_four_thirds]
    have hTj_le : (T^[j] x : ℝ) ≤ (4 / 3 : ℝ) * (x : ℝ) :=
      (Real.log_le_log_iff hTjR (by positivity)).mp hlog_Tj
    have hx3XR : 2 * (x : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hx3X
    have hTj_2X : (T^[j] x : ℝ) ≤ 2 * (X : ℝ) := by linarith
    exact_mod_cast hTj_2X
  -- Every j < N satisfies j * log 2 - oddCount T x j * log 3 ≤ 1
  have hupper : ∀ j < N,
      (j : ℝ) * Real.log 2 - (oddCount T x j : ℝ) * Real.log 3 ≤ 1 := by
    intro j hj
    have hlog := Collatz.P.S0404Aux.log_collatz_bound hx_pos j
    have hSj := hsum_j j hj.le
    have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
    have hTjR : (0 : ℝ) < (T^[j] x : ℝ) := by
      exact_mod_cast Collatz.P.S0404Aux.iter_pos hx_pos j
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
    have hgeR : (X : ℝ) ≤ (T^[j] x : ℝ) := by exact_mod_cast hge j hj
    have hx3XR : 2 * (x : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hx3X
    have h23 : (2 / 3 : ℝ) * (x : ℝ) ≤ (T^[j] x : ℝ) := by linarith
    have hlog23 : Real.log ((2 / 3 : ℝ) * (x : ℝ)) ≤ Real.log (T^[j] x : ℝ) :=
      Real.log_le_log (by positivity) h23
    rw [Real.log_mul (by norm_num) hxR.ne'] at hlog23
    have hlog_prod : Real.log (4 / 3 : ℝ) - Real.log (2 / 3 : ℝ) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    linarith [Collatz.P.S0404Aux.quarter_le_log_four_thirds, Collatz.P.S0404Aux.log_two_le_one]
  -- Proof by contradiction
  by_contra hnone
  push Not at hnone
  -- Greedy chain: for all t with t * L < N, we reach i ≤ t * L with drop ≥ t * (L+1)^(-13.3)
  have hchain : ∀ t : ℕ, t * L < N →
      ∃ i < N, i ≤ t * L ∧ 3 ^ oddCount T x i ≤ 2 ^ i ∧
        (t : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (-(133 / 10 : ℝ)) ≤
          (i : ℝ) * Real.log 2 - (oddCount T x i : ℝ) * Real.log 3 := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨0, hN_pos, Nat.zero_le _, by simp [oddCount], by simp [oddCount]⟩
    | succ t ih =>
      intro htN
      have htN' : t * L < N := by
        have : t * L ≤ (t + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ t)
        omega
      obtain ⟨i, hiN, hiL, hcoeff, hdrop_i⟩ := ih htN'
      have hi2X : T^[i] x ≤ 2 * X := hle_2X i hiN hcoeff
      obtain ⟨k, hkL, hkdrop⟩ := hnone i hiN hi2X
      have hikL : i + k ≤ (t + 1) * L := by
        calc i + k ≤ t * L + L := Nat.add_le_add hiL hkL
          _ = (t + 1) * L := by ring
      have hikN : i + k < N := lt_of_le_of_lt hikL htN
      have hodd_add := Collatz.P.S0404Aux.oddCount_add x i k
      have hcoeff' : 3 ^ oddCount T x (i + k) ≤ 2 ^ (i + k) := by
        rw [hodd_add, pow_add, pow_add]
        exact Nat.mul_le_mul hcoeff hkdrop.le
      have hstep := Collatz.P.S0404Aux.rhin_step h35 hL hkL
        (Collatz.P.S0404Aux.oddCount_le (T^[i] x) k) hkdrop
      refine ⟨i + k, hikN, hikL, hcoeff', ?_⟩
      rw [hodd_add]
      push_cast at hdrop_i hstep ⊢
      linarith
  -- Apply hchain at t = (L + 1) ^ 14
  have htN : (L + 1) ^ 14 * L < N := by
    have h1 : (L + 1) ^ 14 * L < (L + 1) ^ 14 * (L + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self L) (by positivity)
    have h2 : (L + 1) ^ 14 * (L + 1) = (L + 1) ^ 15 := by ring
    omega
  obtain ⟨i, hiN, _, _, hlower⟩ := hchain ((L + 1) ^ 14) htN
  have hup := hupper i hiN
  -- Show ((L+1)^14 : ℝ) * (L+1)^(-133/10) > 1
  have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
  have hL1_gt1 : (1 : ℝ) < ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < L + 1 by omega)
  have hcomb : (((L + 1) ^ 14 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (-(133 / 10 : ℝ)) =
      ((L + 1 : ℕ) : ℝ) ^ (7 / 10 : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_add hL1_pos]
    norm_num
  have hgt1 : (1 : ℝ) < ((L + 1 : ℕ) : ℝ) ^ (7 / 10 : ℝ) :=
    Real.one_lt_rpow hL1_gt1 (by norm_num)
  linarith
