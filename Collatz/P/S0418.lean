import Collatz.S.S0418

namespace Collatz.P.S0418Aux

open Collatz Real

private noncomputable def δ : ℝ := Real.logb 2 3
private noncomputable def H (x : ℕ) : ℝ := Real.logb 2 ((x : ℝ) + 1)

private def sw (n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card

private lemma sw_zero (n : ℕ) : sw n 0 = 0 := by
  unfold sw
  rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty]

private lemma sw_step (n k : ℕ) :
    sw n (k + 1) = sw n k + if T^[k] n % 2 = 0 ∧ T^[k + 1] n % 2 = 1 then 1 else 0 := by
  unfold sw
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem]
    exact fun h => (Nat.lt_irrefl k) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  · simp

private lemma step_add (n i j : ℕ) : T^[i + j] n = T^[j] (T^[i] n) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

private lemma sw_add (n i j : ℕ) : sw n (i + j) = sw n i + sw (T^[i] n) j := by
  induction j with
  | zero => simp [sw_zero]
  | succ j ih =>
    rw [← Nat.add_assoc, sw_step, sw_step (T^[i] n), ih, Nat.add_assoc,
      step_add n i j, Nat.add_assoc, step_add n i (j + 1)]

private lemma oddCount_add (n i j : ℕ) :
    oddCount T n (i + j) = oddCount T n i + oddCount T (T^[i] n) j := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih, Nat.add_assoc, step_add n i j]

private def OddBlock (x r : ℕ) := ∀ j, j < r → T^[j] x % 2 = 1

private lemma OddBlock.totals {x r : ℕ} (o : OddBlock x r) :
    oddCount T x r = r ∧ sw x r = 0 ∧ 2 ^ r * (T^[r] x + 1) = 3 ^ r * (x + 1) := by
  induction r with
  | zero => simp [oddCount, sw_zero]
  | succ r ih =>
    obtain ⟨a, b, c⟩ := ih (fun i hi => o i (by omega))
    have odd := o r (by omega)
    have step : 2 * (T^[r + 1] x + 1) = 3 * (T^[r] x + 1) := by
      rw [Function.iterate_succ_apply']
      simp [T, odd]
      omega
    refine ⟨by rw [oddCount, a, odd], by rw [sw_step, b]; simp [odd], ?_⟩
    rw [pow_succ, Nat.mul_assoc, step, Nat.mul_left_comm, c, pow_succ', Nat.mul_assoc]

private lemma OddBlock.powers {x r : ℕ} (o : OddBlock x r) :
    2 ^ r ∣ x + 1 ∧ 3 ^ r ∣ T^[r] x + 1 := by
  have co : Nat.Coprime (2 ^ r) (3 ^ r) := Nat.Coprime.pow _ _ (by decide)
  have eq := o.totals.2.2
  exact ⟨co.dvd_of_dvd_mul_left ⟨_, eq.symm⟩, co.symm.dvd_of_dvd_mul_left ⟨_, eq⟩⟩

private lemma flat {n j : ℕ} (hn : n % 2 = 1) (hj : T^[j] n % 2 = 0) (few : sw n j = 0) :
    ∃ r d, 0 < r ∧ j = r + d ∧ OddBlock n r ∧
      T^[r] n = 2 ^ d * T^[j] n ∧ oddCount T n j = r := by
  induction j with
  | zero => rw [Function.iterate_zero_apply] at hj; omega
  | succ j ih =>
    have old : sw n j = 0 := by rw [sw_step] at few; omega
    rcases Nat.mod_two_eq_zero_or_one (T^[j] n) with a | a
    · obtain ⟨r, d, p, b, o, eq, ct⟩ := ih a old
      have ev : 2 * T^[j + 1] n = T^[j] n := by
        rw [Function.iterate_succ_apply']
        simp [T, a]; omega
      refine ⟨r, d + 1, p, by omega, o, ?_, by rw [oddCount, a, ct, Nat.add_zero]⟩
      rw [pow_succ, Nat.mul_assoc, ev, eq]
    · have all : OddBlock n (j + 1) := by
        intro i hi
        by_contra! bad
        have z : T^[i] n % 2 = 0 := by omega
        have propagate (t : ℕ) (it : i ≤ t) (tj : t ≤ j) : T^[t] n % 2 = 0 := by
          induction t, it using Nat.le_induction with
          | base => exact z
          | succ t it ih =>
            have e := ih (by omega)
            have v : sw n (t + 1) = 0 := by
              have w := sw_add n (t + 1) (j - (t + 1))
              rw [Nat.add_sub_of_le tj, old] at w
              omega
            rw [sw_step, e] at v
            split at v <;> omega
        have := propagate j (by omega) le_rfl
        omega
      exact ⟨j + 1, 0, by omega, rfl, all, by simp, all.totals.1⟩

private lemma flat_div {n k : ℕ} (odd : n % 2 = 1) (no : sw n k = 0) :
    2 ^ oddCount T n k ∣ n + 1 := by
  rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with a | a
  · obtain ⟨r, _, _, _, run, _, eq⟩ := flat odd a no
    rw [eq]
    exact run.powers.1
  · have run : OddBlock n k := by
      intro i hi
      by_contra! bad
      have z : T^[i] n % 2 = 0 := by omega
      have propagate (t : ℕ) (it : i ≤ t) (tj : t ≤ k) : T^[t] n % 2 = 0 := by
        induction t, it using Nat.le_induction with
        | base => exact z
        | succ t it ih =>
          have e := ih (by omega)
          have v : sw n (t + 1) = 0 := by
            have w := sw_add n (t + 1) (k - (t + 1))
            rw [Nat.add_sub_of_le tj, no] at w
            omega
          rw [sw_step, e] at v
          split at v <;> omega
      have := propagate k (by omega) le_rfl
      omega
    rw [run.totals.1]
    exact run.powers.1

private lemma cut {n k b : ℕ} (p : 0 < b) (enough : b ≤ sw n k) :
    ∃ i, i < k ∧ sw n i + 1 = b ∧ T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1 ∧ sw n (i + 1) = b := by
  induction k with
  | zero => rw [sw_zero] at enough; omega
  | succ k ih =>
    by_cases le : b ≤ sw n k
    · obtain ⟨i, h, a⟩ := ih le
      exact ⟨i, by omega, a⟩
    rw [sw_step] at enough
    split at enough
    · rename_i e
      exact ⟨k, by omega, by omega, e.1, e.2, by rw [sw_step, ite_eq_left e]; omega⟩
    · omega

private lemma peel {n k : ℕ} (hn : n % 2 = 1) (pos : 0 < sw n k) :
    ∃ i r e u, i ≤ k ∧ 0 < r ∧ 0 < e ∧ 0 < u ∧ u % 2 = 1 ∧
      n + 1 = 2 ^ r * u ∧ 3 ^ r * u + (2 ^ e - 1) = 2 ^ e * (T^[i] n + 1) ∧ T^[i] n % 2 = 1 ∧
      oddCount T n k = r + oddCount T (T^[i] n) (k - i) ∧
      sw n k = 1 + sw (T^[i] n) (k - i) := by
  obtain ⟨j, lt, z, hj, next, ct⟩ := cut (by decide : 0 < 1) pos
  have few : sw n j = 0 := by omega
  obtain ⟨r, d, rp, rj, first, route, oc⟩ := flat hn hj few
  obtain ⟨u, hu⟩ := first.powers.1
  have up : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h, Nat.mul_zero] at hu; omega)
  have peak : T^[r] n + 1 = 3 ^ r * u := by
    have f := first.totals.2.2
    rw [hu, Nat.mul_left_comm (3 ^ r)] at f
    exact Nat.eq_of_mul_eq_mul_left (by positivity) f
  have ev : 2 * T^[j + 1] n = T^[j] n := by
    rw [Function.iterate_succ_apply']
    simp [T, hj]; omega
  have route' : T^[r] n = 2 ^ (d + 1) * T^[j + 1] n := by rw [pow_succ, Nat.mul_assoc, ev, route]
  have odd : u % 2 = 1 := by
    have ep : T^[r] n % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (by rw [route', pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have three : 3 ^ r % 2 = 1 := by rw [Nat.pow_mod]; simp
    have eq := congrArg (fun t => t % 2) peak
    rw [Nat.mul_mod, three] at eq
    omega
  refine ⟨j + 1, r, d + 1, u, lt, rp, by omega, up, odd, hu, ?_, next, ?_, ?_⟩
  · rw [← peak, route', Nat.mul_succ]
    have : 0 < 2 ^ (d + 1) := by positivity
    omega
  · have a := oddCount_add n (j + 1) (k - (j + 1))
    rwa [Nat.add_sub_of_le lt, oddCount, oc, hj, Nat.add_zero] at a
  · have a := sw_add n (j + 1) (k - (j + 1))
    rwa [Nat.add_sub_of_le lt, ct] at a

private lemma δ_gt_one : 1 < δ := by
  unfold δ
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 3)
  rwa [Real.logb_self_eq_one (by norm_num)] at h

private lemma H_nonneg (x : ℕ) : 0 ≤ H x := by
  unfold H
  exact Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) x])

private lemma H_mono {x y : ℕ} (h : x ≤ y) : H x ≤ H y :=
  Real.logb_le_logb_of_le (by norm_num) (by positivity) (by gcongr)

private lemma oddCount_zero_start (k : ℕ) : oddCount T 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 : ∀ j : ℕ, T^[j] 0 = 0 := by
      intro j; induction j with
      | zero => rfl
      | succ j ihj => rw [Function.iterate_succ_apply', ihj]; decide
    rw [oddCount, ih, h0 k]

private lemma main_bound :
    ∀ k n : ℕ,
      (δ - 1) * (oddCount T n k : ℝ) ≤ (δ ^ (sw n k + 1) - 1) * H n := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n
    have hδ1 : 0 < δ - 1 := sub_pos.mpr δ_gt_one
    have hδ0 : 0 ≤ δ := by linarith [δ_gt_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [oddCount_zero_start]
      simp only [Nat.cast_zero, mul_zero]
      have hpow : (1 : ℝ) ≤ δ ^ (sw 0 k + 1) := one_le_pow₀ δ_gt_one.le
      exact mul_nonneg (sub_nonneg.mpr hpow) (H_nonneg 0)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [oddCount, Nat.cast_zero, mul_zero, sw_zero, zero_add, pow_one]
      exact mul_nonneg hδ1.le (H_nonneg n)
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · have hTn_le : T n ≤ n := by unfold T; rw [ite_eq_left heven]; omega
      have hoc : oddCount T n k = oddCount T (T n) (k - 1) := by
        have hk : k = 1 + (k - 1) := by omega
        conv_lhs => rw [hk, oddCount_add]
        simp [oddCount, heven]
      have hsw : sw (T n) (k - 1) ≤ sw n k := by
        have hk : k = 1 + (k - 1) := by omega
        conv_rhs => rw [hk, sw_add, Function.iterate_one]
        omega
      have hstep := ih (k - 1) (by omega) (T n)
      rw [hoc]
      have hpow_le : δ ^ (sw (T n) (k - 1) + 1) - 1 ≤ δ ^ (sw n k + 1) - 1 := by
        have := pow_le_pow_right₀ δ_gt_one.le (Nat.add_le_add_right hsw 1)
        linarith
      have hpow_nn : 0 ≤ δ ^ (sw (T n) (k - 1) + 1) - 1 :=
        sub_nonneg.mpr (one_le_pow₀ δ_gt_one.le)
      calc
        (δ - 1) * (oddCount T (T n) (k - 1) : ℝ)
            ≤ (δ ^ (sw (T n) (k - 1) + 1) - 1) * H (T n) := hstep
        _ ≤ (δ ^ (sw (T n) (k - 1) + 1) - 1) * H n :=
            mul_le_mul_of_nonneg_left (H_mono hTn_le) hpow_nn
        _ ≤ (δ ^ (sw n k + 1) - 1) * H n :=
            mul_le_mul_of_nonneg_right hpow_le (H_nonneg n)
    · rcases Nat.eq_zero_or_pos (sw n k) with hsw0 | hsw_pos
      · rw [hsw0, zero_add, pow_one]
        have hdvd := flat_div hodd hsw0
        have hle : 2 ^ oddCount T n k ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
        have hlog : (oddCount T n k : ℝ) ≤ H n := by
          have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
            (by positivity : (0 : ℝ) < (2 : ℝ) ^ oddCount T n k)
            (by exact_mod_cast hle : (2 : ℝ) ^ oddCount T n k ≤ (n : ℝ) + 1)
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
          exact h1
        exact mul_le_mul_of_nonneg_left hlog hδ1.le
      · obtain ⟨i, r, e, u, hi_le, hr_pos, he_pos, hu_pos, _, hn_eq, hpeak, _, hoc_eq, hsw_eq⟩ :=
          peel hodd hsw_pos
        have hi_pos : 0 < i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          rw [hi0, Function.iterate_zero_apply, Nat.sub_zero] at hsw_eq
          omega
        have hih := ih (k - i) (by omega) (T^[i] n)
        have hHn : H n = (r : ℝ) + Real.logb 2 (u : ℝ) := by
          have hcast : (n : ℝ) + 1 = (2 : ℝ) ^ r * (u : ℝ) := by exact_mod_cast hn_eq
          unfold H
          rw [hcast, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
            Real.logb_self_eq_one (by norm_num), mul_one]
        have hr_le_Hn : (r : ℝ) ≤ H n := by
          rw [hHn]
          have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
          linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hu1]
        have hTi_le : T^[i] n + 1 ≤ 3 ^ r * u := by
          have h2e : 2 ≤ 2 ^ e := Nat.one_lt_two_pow he_pos.ne'
          have h3u : 1 ≤ 3 ^ r * u := Nat.mul_pos (by positivity) hu_pos
          have hmul : 2 ^ e * (T^[i] n + 1) ≤ 2 ^ e * (3 ^ r * u) := by
            rw [← hpeak]
            have : 2 ^ e - 1 ≤ (2 ^ e - 1) * (3 ^ r * u) :=
              Nat.le_mul_of_pos_right _ h3u
            have : 3 ^ r * u + (2 ^ e - 1) * (3 ^ r * u) = 2 ^ e * (3 ^ r * u) := by
              have : 1 + (2 ^ e - 1) = 2 ^ e := by omega
              calc
                3 ^ r * u + (2 ^ e - 1) * (3 ^ r * u)
                    = (1 + (2 ^ e - 1)) * (3 ^ r * u) := by ring
                _ = 2 ^ e * (3 ^ r * u) := by rw [this]
            omega
          exact Nat.le_of_mul_le_mul_left hmul (by positivity)
        have hHTi : H (T^[i] n) ≤ H n + (δ - 1) * (r : ℝ) := by
          have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
            (by positivity : (0 : ℝ) < (T^[i] n : ℝ) + 1)
            (by exact_mod_cast hTi_le : (T^[i] n : ℝ) + 1 ≤ (3 : ℝ) ^ r * (u : ℝ))
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at h1
          rw [hHn]
          unfold H δ at *
          linarith
        set m' := sw (T^[i] n) (k - i)
        have hsw_eq' : sw n k = m' + 1 := by omega
        have hpow_nn : 0 ≤ δ ^ (m' + 1) - 1 := sub_nonneg.mpr (one_le_pow₀ δ_gt_one.le)
        have hpow_pos : 0 ≤ δ ^ (m' + 1) := pow_nonneg hδ0 _
        rw [hoc_eq, hsw_eq', Nat.cast_add, mul_add]
        have h1 : (δ - 1) * (oddCount T (T^[i] n) (k - i) : ℝ) ≤
            (δ ^ (m' + 1) - 1) * (H n + (δ - 1) * (r : ℝ)) :=
          hih.trans (mul_le_mul_of_nonneg_left hHTi hpow_nn)
        have h2 : δ ^ (m' + 1) * ((δ - 1) * (r : ℝ)) ≤ δ ^ (m' + 1) * ((δ - 1) * H n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_le_Hn hδ1.le) hpow_pos
        have h3 : (δ ^ (m' + 1) - 1) * H n + δ ^ (m' + 1) * ((δ - 1) * H n) =
            (δ ^ (m' + 1 + 1) - 1) * H n := by
          rw [pow_succ]
          ring
        linarith

end Collatz.P.S0418Aux

theorem Collatz.P.S0418 : Collatz.S.S0418 := by
  intro n k
  exact Collatz.P.S0418Aux.main_bound k n
