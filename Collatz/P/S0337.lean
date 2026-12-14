import Collatz.S.S0337

namespace Collatz.P.S0337Aux

open Real

private def sw (x k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card

private lemma T_iter_add (x a b : ℕ) : T^[a + b] x = T^[b] (T^[a] x) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

private lemma T_iter_mul_period {x p : ℕ} (hper : T^[p] x = x) (q : ℕ) :
    T^[q * p] x = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, T_iter_add, ih, hper]

private lemma T_iter_mod {x p : ℕ} (hper : T^[p] x = x) (j : ℕ) :
    T^[j] x = T^[j % p] x := by
  conv_lhs => rw [← Nat.div_add_mod j p, Nat.mul_comm, T_iter_add, T_iter_mul_period hper]

private lemma oddCount_eq_sum (x k : ℕ) :
    oddCount T x k = ∑ i ∈ Finset.range k, T^[i] x % 2 := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount, Finset.sum_range_succ, ih]

private lemma mod_add_inj {p i0 a b : ℕ} (ha : a < p) (hb : b < p)
    (hab : (a + i0) % p = (b + i0) % p) : a = b := by
  have h : a % p = b % p := Nat.ModEq.add_right_cancel' i0 hab
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

private lemma mod_add_surj {p i0 t : ℕ} (hp : 0 < p) (ht : t < p) :
    ((t + p - i0 % p) % p + i0) % p = t := by
  have hlt : i0 % p < p := Nat.mod_lt _ hp
  calc ((t + p - i0 % p) % p + i0) % p
      = ((t + p - i0 % p) % p % p + i0 % p) % p := Nat.add_mod _ _ _
    _ = ((t + p - i0 % p) % p + i0 % p) % p := by rw [Nat.mod_mod]
    _ = (t + p - i0 % p + i0 % p) % p := by rw [Nat.add_mod (t + p - i0 % p), Nat.mod_mod]
    _ = (t + p) % p := by rw [Nat.sub_add_cancel (by omega)]
    _ = t := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private lemma rot_oddCount {x p i0 : ℕ} (hp : 0 < p) (hper : T^[p] x = x) :
    oddCount T (T^[i0] x) p = oddCount T x p := by
  rw [oddCount_eq_sum, oddCount_eq_sum]
  refine Finset.sum_nbij (fun j => (j + i0) % p) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    exact mod_add_inj ha hb hab
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_range] at ht
    exact ⟨(t + p - i0 % p) % p,
      Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hp)),
      mod_add_surj hp ht⟩
  · intro j _
    rw [← Function.iterate_add_apply, T_iter_mod hper]

private lemma rot_sw {x p i0 : ℕ} (hp : 0 < p) (hper : T^[p] x = x) :
    sw (T^[i0] x) p = sw x p := by
  unfold sw
  refine Finset.card_bij (fun j _ => (j + i0) % p) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    refine ⟨Nat.mod_lt _ hp, ?_, ?_⟩
    · have h0 : T^[j] (T^[i0] x) = T^[(j + i0) % p] x := by
        rw [← Function.iterate_add_apply, T_iter_mod hper]
      rw [← h0]; exact hj.2.1
    · have h1 : T^[j + 1] (T^[i0] x) = T^[(j + i0) % p + 1] x := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            ← Function.iterate_add_apply, T_iter_mod hper]
      rw [← h1]; exact hj.2.2
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    exact mod_add_inj ha.1 hb.1 hab
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    let j := (t + p - i0 % p) % p
    have hj_mod : (j + i0) % p = t := mod_add_surj hp ht.1
    refine ⟨j, ?_, hj_mod⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hp, ?_, ?_⟩
    · have h0 : T^[j] (T^[i0] x) = T^[t] x := by
        rw [← Function.iterate_add_apply, T_iter_mod hper, hj_mod]
      rw [h0]; exact ht.2.1
    · have h1 : T^[j + 1] (T^[i0] x) = T^[t + 1] x := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            ← Function.iterate_add_apply, T_iter_mod hper, hj_mod]
      rw [h1]; exact ht.2.2

private lemma T_zero_iter (k : ℕ) : T^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [T]

private lemma T_one_two_iter {y : ℕ} (hy : y = 1 ∨ y = 2) (k : ℕ) :
    T^[k] y = 1 ∨ T^[k] y = 2 := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> simp [T]

private lemma T_le_two_mul (z : ℕ) : T z ≤ 2 * z := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_le_pow_mul (y j : ℕ) : T^[j] y ≤ 2 ^ j * y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc T (T^[j] y) ≤ 2 * T^[j] y := T_le_two_mul _
      _ ≤ 2 * (2 ^ j * y) := Nat.mul_le_mul_left 2 ih
      _ = 2 * 2 ^ j * y := by ring

private lemma two_mul_T_even {z : ℕ} (h : z % 2 = 0) : 2 * T z = z := by
  simp [T, h]; omega

private lemma two_mul_T_odd {z : ℕ} (h : z % 2 = 1) : 2 * T z = 3 * z + 1 := by
  simp [T, h]; omega

private lemma cycle_lower_aux (y k : ℕ) :
    3 ^ oddCount T y k * y ≤ 2 ^ k * T^[k] y ∧
      (0 < oddCount T y k → 3 ^ oddCount T y k * y < 2 ^ k * T^[k] y) := by
  induction k with
  | zero =>
    simp [oddCount]
  | succ k ih =>
    rw [oddCount, Function.iterate_succ_apply', pow_succ]
    by_cases h : T^[k] y % 2 = 0
    · rw [h, Nat.add_zero]
      have hs := two_mul_T_even h
      have heq : 2 ^ k * 2 * T (T^[k] y) = 2 ^ k * T^[k] y := by
        calc 2 ^ k * 2 * T (T^[k] y) = 2 ^ k * (2 * T (T^[k] y)) := by ring
          _ = 2 ^ k * T^[k] y := by rw [hs]
      rw [heq]
      exact ih
    · have ho : T^[k] y % 2 = 1 := by omega
      rw [ho, pow_succ]
      have hs := two_mul_T_odd ho
      have heq : 2 ^ k * 2 * T (T^[k] y) = 2 ^ k * (3 * T^[k] y + 1) := by
        calc 2 ^ k * 2 * T (T^[k] y) = 2 ^ k * (2 * T (T^[k] y)) := by ring
          _ = 2 ^ k * (3 * T^[k] y + 1) := by rw [hs]
      rw [heq]
      have hpos : 0 < 2 ^ k := by positivity
      have hlt : 3 ^ oddCount T y k * 3 * y < 2 ^ k * (3 * T^[k] y + 1) := by
        nlinarith [ih.1]
      exact ⟨hlt.le, fun _ => hlt⟩

private lemma cycle_upper_aux {y : ℕ} (hmin : ∀ j, y ≤ T^[j] y) (k : ℕ) :
    2 ^ k * T^[k] y * y ^ oddCount T y k ≤ (3 * y + 1) ^ oddCount T y k * y := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount, Function.iterate_succ_apply', pow_succ]
    by_cases h : T^[k] y % 2 = 0
    · rw [h, Nat.add_zero]
      have hs := two_mul_T_even h
      have heq : 2 ^ k * 2 * T (T^[k] y) = 2 ^ k * T^[k] y := by
        calc 2 ^ k * 2 * T (T^[k] y) = 2 ^ k * (2 * T (T^[k] y)) := by ring
          _ = 2 ^ k * T^[k] y := by rw [hs]
      rw [heq]
      exact ih
    · have ho : T^[k] y % 2 = 1 := by omega
      rw [ho, pow_succ, pow_succ]
      have hs := two_mul_T_odd ho
      have hle : y ≤ T^[k] y := hmin k
      have hstep : (3 * T^[k] y + 1) * y ≤ (3 * y + 1) * T^[k] y := by nlinarith
      calc 2 ^ k * 2 * T (T^[k] y) * (y ^ oddCount T y k * y)
          = 2 ^ k * ((2 * T (T^[k] y)) * y) * y ^ oddCount T y k := by ring
        _ = 2 ^ k * ((3 * T^[k] y + 1) * y) * y ^ oddCount T y k := by rw [hs]
        _ ≤ 2 ^ k * ((3 * y + 1) * T^[k] y) * y ^ oddCount T y k := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep)
        _ = (3 * y + 1) * (2 ^ k * T^[k] y * y ^ oddCount T y k) := by ring
        _ ≤ (3 * y + 1) * ((3 * y + 1) ^ oddCount T y k * y) :=
            Nat.mul_le_mul_left _ ih
        _ = (3 * y + 1) ^ oddCount T y k * (3 * y + 1) * y := by ring

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

private lemma log_le_four_rpow_quarter {K : ℝ} (hK : 1 ≤ K) :
    Real.log K ≤ 4 * K ^ (1 / 4 : ℝ) := by
  have hKpos : 0 < K := by linarith
  have hqpos : 0 < K ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hKpos _
  have h1 : Real.log (K ^ (1 / 4 : ℝ)) ≤ K ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hqpos
  rw [Real.log_rpow hKpos] at h1
  linarith

theorem main (hsub : Collatz.S.S0334) (hrhin : Collatz.S.S0035) (hdens : Collatz.S.S0004) :
    Collatz.S.S0335 := by
  intro c
  let c' : ℝ := max c 1
  have hc'1 : 1 ≤ c' := le_max_right c 1
  have hc'pos : 0 < c' := by linarith
  have hcc' : c ≤ c' := le_max_left c 1
  let β : ℝ := Real.exp (1 / (2 * c'))
  have hβ1 : 1 < β := by
    dsimp [β]
    rw [Real.one_lt_exp_iff]
    positivity
  obtain ⟨C, hC⟩ := hsub β hβ1
  let C' : ℝ := max C 1
  have hC'1 : 1 ≤ C' := le_max_right C 1
  have hCC' : C ≤ C' := le_max_left C 1
  let Kmax : ℕ := Nat.ceil ((240 * C') ^ 4)
  refine ⟨2 ^ (2 * Kmax) * (2 * Kmax) ^ 15, ?_⟩
  intro x p hx3 hp hper hm_lt
  -- Find minimum y on the cycle
  let S : Finset ℕ := (Finset.range p).image (fun i => T^[i] x)
  have hS : S.Nonempty := ⟨T^[0] x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩⟩
  let y : ℕ := S.min' hS
  have hy_mem : y ∈ S := Finset.min'_mem S hS
  obtain ⟨i0, hi0_lt, hi0_eq⟩ := Finset.mem_image.mp hy_mem
  rw [Finset.mem_range] at hi0_lt
  have hy_per : T^[p] y = y := by
    rw [← hi0_eq, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
  have hy_min : ∀ j, y ≤ T^[j] y := by
    intro j
    apply Finset.min'_le S
    rw [← hi0_eq, ← Function.iterate_add_apply, T_iter_mod hper]
    exact Finset.mem_image.mpr ⟨(j + i0) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), rfl⟩
  have hy_x : x = T^[p - i0] y := by
    rw [← hi0_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel hi0_lt.le, hper]
  have hy3 : 3 ≤ y := by
    by_contra hlt
    have hy_le : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases hy_le with hy0 | h12
    · rw [hy0, T_zero_iter] at hy_x; omega
    · have := T_one_two_iter h12 (p - i0)
      rw [← hy_x] at this; omega
  have hy_pos : 0 < y := by omega
  have hK_eq : oddCount T y p = oddCount T x p := by
    rw [← hi0_eq]; exact rot_oddCount hp hper
  have hm_eq : sw y p = sw x p := by
    rw [← hi0_eq]; exact rot_sw hp hper
  set K : ℕ := oddCount T x p
  set m : ℕ := sw x p
  -- Odd density from S0004
  have h5p : 5 * p < 8 * K := by
    by_contra hle
    have h12 := hdens x p (by omega) hp hper (by omega)
    omega
  have hK_pos : 0 < K := by omega
  have hp_le_2K : p ≤ 2 * K := by omega
  -- Lower bound 3^K < 2^p
  have h3K_lt_2p : 3 ^ K < 2 ^ p := by
    have hlow := (cycle_lower_aux y p).2 (by rw [hK_eq]; exact hK_pos)
    rw [hK_eq, hy_per] at hlow
    exact Nat.lt_of_mul_lt_mul_right hlow
  have hK_lt_p : K < p := by
    by_contra hle
    have h1 : 2 ^ p ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  have hp2 : 2 ≤ p := by omega
  -- Upper bound 2^p * y^K ≤ (3*y + 1)^K
  have hup : 2 ^ p * y ^ K ≤ (3 * y + 1) ^ K := by
    have h := cycle_upper_aux hy_min p
    rw [hK_eq, hy_per] at h
    have h' : (2 ^ p * y ^ K) * y ≤ (3 * y + 1) ^ K * y := by
      calc (2 ^ p * y ^ K) * y = 2 ^ p * y * y ^ K := by ring
        _ ≤ (3 * y + 1) ^ K * y := h
    exact Nat.le_of_mul_le_mul_right h' hy_pos
  -- Apply Rhin (S0035) to get y + 1 ≤ (2 * K)^15
  have hrhin_bound : (p : ℝ) ^ (-(133 / 10 : ℝ)) ≤ (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have hmax : max |(p : ℤ)| |(-(K : ℤ))| = (p : ℤ) := by
      rw [abs_of_nonneg (Int.natCast_nonneg p), abs_neg, abs_of_nonneg (Int.natCast_nonneg K)]
      exact max_eq_left (by exact_mod_cast hK_lt_p.le)
    have hmax2 : (2 : ℤ) ≤ max |(p : ℤ)| |(-(K : ℤ))| := by rw [hmax]; exact_mod_cast hp2
    have hr := hrhin 0 (p : ℤ) (-(K : ℤ)) hmax2
    rw [hmax] at hr
    push_cast at hr
    have hpos_diff : 0 < (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      have h1 : ((3 : ℝ) ^ K) < (2 : ℝ) ^ p := by exact_mod_cast h3K_lt_2p
      have h2 := Real.log_lt_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2
      linarith
    have habs : |(0 : ℝ) + (p : ℝ) * Real.log 2 + -(K : ℝ) * Real.log 3| =
        (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      rw [zero_add, neg_mul, ← sub_eq_add_neg, abs_of_pos hpos_diff]
    rw [habs] at hr
    exact hr
  have hdiff_upper : (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≤ (K : ℝ) / (3 * (y : ℝ)) := by
    have h1 : ((2 : ℝ) ^ p * (y : ℝ) ^ K) ≤ ((3 * (y : ℝ) + 1) ^ K) := by exact_mod_cast hup
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h2
    have h3 : Real.log (3 * (y : ℝ) + 1) - Real.log (y : ℝ) - Real.log 3 =
        Real.log (1 + 1 / (3 * (y : ℝ))) := by
      have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
      have hne : (3 * (y : ℝ)) ≠ 0 := by positivity
      rw [show (1 : ℝ) + 1 / (3 * (y : ℝ)) = (3 * (y : ℝ) + 1) / (3 * (y : ℝ)) by field_simp]
      rw [Real.log_div (by positivity) hne, Real.log_mul (by norm_num) (by positivity)]
      ring
    have h4 : Real.log (1 + 1 / (3 * (y : ℝ))) ≤ 1 / (3 * (y : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (y : ℝ)) by positivity)
      linarith
    have h5 : (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≤
        (K : ℝ) * (Real.log (3 * (y : ℝ) + 1) - Real.log (y : ℝ) - Real.log 3) := by linarith
    rw [h3] at h5
    have h6 : (K : ℝ) * Real.log (1 + 1 / (3 * (y : ℝ))) ≤ (K : ℝ) * (1 / (3 * (y : ℝ))) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith [show (K : ℝ) * (1 / (3 * (y : ℝ))) = (K : ℝ) / (3 * (y : ℝ)) by ring]
  have hy_bound : y + 1 ≤ (2 * K) ^ 15 := by
    have h1 : (p : ℝ) ^ (-(133 / 10 : ℝ)) ≤ (K : ℝ) / (3 * (y : ℝ)) :=
      hrhin_bound.trans hdiff_upper
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
    have h2 : 3 * (y : ℝ) ≤ (K : ℝ) * (p : ℝ) ^ (133 / 10 : ℝ) := by
      rw [Real.rpow_neg hppos.le] at h1
      have hpowpos : 0 < (p : ℝ) ^ (133 / 10 : ℝ) := Real.rpow_pos_of_pos hppos _
      have h1' := mul_le_mul_of_nonneg_right h1
        (by positivity : (0 : ℝ) ≤ 3 * (y : ℝ) * (p : ℝ) ^ (133 / 10 : ℝ))
      field_simp at h1'
      linarith
    have h3 : (p : ℝ) ^ (133 / 10 : ℝ) ≤ (p : ℝ) ^ (14 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hpR (by norm_num)
    have h4 : (p : ℝ) ^ (14 : ℕ) ≤ ((2 * K : ℕ) : ℝ) ^ (14 : ℕ) := by
      gcongr
    have h5 : 3 * (y : ℝ) ≤ (K : ℝ) * ((2 * K : ℕ) : ℝ) ^ (14 : ℕ) := by
      calc 3 * (y : ℝ) ≤ (K : ℝ) * (p : ℝ) ^ (133 / 10 : ℝ) := h2
        _ ≤ (K : ℝ) * (p : ℝ) ^ (14 : ℕ) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (K : ℝ) * ((2 * K : ℕ) : ℝ) ^ (14 : ℕ) := mul_le_mul_of_nonneg_left h4 (by positivity)
    have h5_nat : 3 * y ≤ K * (2 * K) ^ 14 := by exact_mod_cast h5
    calc y + 1 ≤ 3 * y := by omega
      _ ≤ K * (2 * K) ^ 14 := h5_nat
      _ ≤ (2 * K) * (2 * K) ^ 14 := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * K) ^ 15 := by ring
  -- Show K ≥ 2 so log K > 0
  have hK2 : 2 ≤ K := by
    by_contra hlt
    have hK1 : K = 1 := by omega
    have hm_lt' : (m : ℝ) < c * Real.log (K : ℝ) := hm_lt
    rw [hK1, Nat.cast_one, Real.log_one, mul_zero] at hm_lt'
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hlogK_pos : 0 < Real.log (K : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hm_lt' : (m : ℝ) < c' * Real.log (K : ℝ) := by
    have h1 : (m : ℝ) < c * Real.log (K : ℝ) := hm_lt
    have h2 : c * Real.log (K : ℝ) ≤ c' * Real.log (K : ℝ) :=
      mul_le_mul_of_nonneg_right hcc' hlogK_pos.le
    linarith
  -- Apply S0334 at (y, p)
  have hsub_y : (K : ℝ) ≤ C' * β ^ m * Real.logb 2 ((y : ℝ) + 1) := by
    have h0 := hC y p hy_pos
    rw [hK_eq] at h0
    have hsw_eq : ((Finset.range p).filter
        (fun i => T^[i] y % 2 = 0 ∧ T^[i + 1] y % 2 = 1)).card = m := hm_eq
    rw [hsw_eq] at h0
    have hβpow_pos : 0 ≤ β ^ m := by positivity
    have hlogb_nonneg : 0 ≤ Real.logb 2 ((y : ℝ) + 1) := by
      unfold Real.logb
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ y + 1 by omega)))
        (Real.log_nonneg (by norm_num))
    calc (K : ℝ) ≤ C * β ^ m * Real.logb 2 ((y : ℝ) + 1) := h0
      _ ≤ C' * β ^ m * Real.logb 2 ((y : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' hβpow_pos) hlogb_nonneg
  have hβm : β ^ m ≤ (K : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [β]
    rw [← Real.exp_nat_mul]
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    rw [Real.rpow_def_of_pos hKpos]
    apply Real.exp_le_exp.mpr
    have h1 : (m : ℝ) * (1 / (2 * c')) ≤ (c' * Real.log (K : ℝ)) * (1 / (2 * c')) :=
      mul_le_mul_of_nonneg_right hm_lt'.le (by positivity)
    have h2 : (c' * Real.log (K : ℝ)) * (1 / (2 * c')) = Real.log (K : ℝ) * (1 / 2) := by
      field_simp
    linarith
  have hlogb_ub : Real.logb 2 ((y : ℝ) + 1) ≤ 60 * Real.log (K : ℝ) := by
    unfold Real.logb
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.log ((y : ℝ) + 1) ≤ Real.log (((2 * K : ℕ) : ℝ) ^ (15 : ℕ)) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hy_bound
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2K_le : ((2 * K : ℕ) : ℝ) ≤ (K : ℝ) ^ (2 : ℕ) := by
      have : 2 * K ≤ K ^ 2 := by nlinarith
      exact_mod_cast this
    have h2 : Real.log ((2 * K : ℕ) : ℝ) ≤ 2 * Real.log (K : ℝ) := by
      calc Real.log ((2 * K : ℕ) : ℝ) ≤ Real.log ((K : ℝ) ^ (2 : ℕ)) :=
            Real.log_le_log (by positivity) h2K_le
        _ = 2 * Real.log (K : ℝ) := by rw [Real.log_pow]; norm_num
    have h3 : Real.log ((y : ℝ) + 1) ≤ 30 * Real.log (K : ℝ) := by
      push_cast at h2
      linarith
    rw [div_le_iff₀ hlog2_pos]
    nlinarith [half_le_log_two]
  have hK_le_Kmax : K ≤ Kmax := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
    have hlog_q := log_le_four_rpow_quarter hK1
    have hcomb : (K : ℝ) ≤ (240 * C') * ((K : ℝ) ^ (1 / 2 : ℝ) * (K : ℝ) ^ (1 / 4 : ℝ)) := by
      calc (K : ℝ) ≤ C' * β ^ m * Real.logb 2 ((y : ℝ) + 1) := hsub_y
        _ ≤ C' * (K : ℝ) ^ (1 / 2 : ℝ) * (60 * Real.log (K : ℝ)) := by
            have hC'pos : 0 ≤ C' := by linarith
            have hlogb_nn : 0 ≤ Real.logb 2 ((y : ℝ) + 1) := by
              unfold Real.logb
              exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ y + 1 by omega)))
                (Real.log_nonneg (by norm_num))
            calc C' * β ^ m * Real.logb 2 ((y : ℝ) + 1)
                ≤ C' * (K : ℝ) ^ (1 / 2 : ℝ) * Real.logb 2 ((y : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβm hC'pos) hlogb_nn
              _ ≤ C' * (K : ℝ) ^ (1 / 2 : ℝ) * (60 * Real.log (K : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlogb_ub (by positivity)
        _ ≤ C' * (K : ℝ) ^ (1 / 2 : ℝ) * (60 * (4 * (K : ℝ) ^ (1 / 4 : ℝ))) := by
            gcongr
        _ = (240 * C') * ((K : ℝ) ^ (1 / 2 : ℝ) * (K : ℝ) ^ (1 / 4 : ℝ)) := by ring
    rw [← Real.rpow_add hKpos] at hcomb
    have hsplit : (K : ℝ) = (K : ℝ) ^ (1 / 4 : ℝ) * (K : ℝ) ^ (1 / 2 + 1 / 4 : ℝ) := by
      rw [← Real.rpow_add hKpos]
      norm_num
    have hq_le : (K : ℝ) ^ (1 / 4 : ℝ) ≤ 240 * C' := by
      have hpos34 : 0 < (K : ℝ) ^ (1 / 2 + 1 / 4 : ℝ) := Real.rpow_pos_of_pos hKpos _
      conv_lhs at hcomb => rw [hsplit]
      exact le_of_mul_le_mul_right hcomb hpos34
    have hK_real : (K : ℝ) ≤ (240 * C') ^ (4 : ℕ) := by
      have h4 := pow_le_pow_left₀ (by positivity) hq_le 4
      rw [← Real.rpow_natCast, ← Real.rpow_mul hKpos.le] at h4
      norm_num at h4
      exact h4
    have hK_le_R : (K : ℝ) ≤ (Kmax : ℝ) := hK_real.trans (Nat.le_ceil _)
    exact_mod_cast hK_le_R
  -- Finally bound x
  calc x = T^[p - i0] y := hy_x
    _ ≤ 2 ^ (p - i0) * y := T_iter_le_pow_mul y (p - i0)
    _ ≤ 2 ^ (2 * Kmax) * (2 * Kmax) ^ 15 := by
        apply Nat.mul_le_mul
        · exact Nat.pow_le_pow_right (by omega) (by omega)
        · calc y ≤ y + 1 := Nat.le_succ y
            _ ≤ (2 * K) ^ 15 := hy_bound
            _ ≤ (2 * Kmax) ^ 15 := Nat.pow_le_pow_left (by omega) 15

end Collatz.P.S0337Aux

theorem Collatz.P.S0337 : Collatz.S.S0337 := Collatz.P.S0337Aux.main
