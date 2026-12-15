import Collatz.S.S0380
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Collatz.P.S0380Aux

private lemma pow_three_ne_pow_two {q j : ℕ} (hq : 1 ≤ q) : (3 : ℕ) ^ q ≠ 2 ^ j := by
  intro h
  rcases j with _ | j
  · have h3 : 3 ≤ 3 ^ q := by
      calc (3 : ℕ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ q := Nat.pow_le_pow_right (by omega) hq
    simp at h
    omega
  · have hodd : Odd ((3 : ℕ) ^ q) := Odd.pow (by decide)
    have heven : Even ((2 : ℕ) ^ (j + 1)) := by
      rw [pow_succ']
      exact even_two_mul _
    rw [h] at hodd
    exact Nat.not_even_iff_odd.mpr hodd heven

private lemma pow_three_ne_pow_two_real {q j : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) * Real.log 3 ≠ (j : ℝ) * Real.log 2 := by
  intro h
  have hlog : Real.log ((3 : ℝ) ^ q) = Real.log ((2 : ℝ) ^ j) := by
    rw [Real.log_pow, Real.log_pow, h]
  have hreal : (3 : ℝ) ^ q = (2 : ℝ) ^ j :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlog
  have hnat : (3 : ℕ) ^ q = 2 ^ j := by exact_mod_cast hreal
  exact pow_three_ne_pow_two hq hnat

private lemma exists_close_pow_two_three (N : ℕ) (hN : 1 ≤ N) :
    ∃ q j : ℕ, 1 ≤ q ∧ q < j ∧ (3 : ℝ) ^ q < 2 ^ j ∧
      (j : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 < Real.log 2 / N := by
  set α : ℝ := Real.log 3 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hα_gt : 1 < α := (one_lt_div hlog2).mpr hlog3
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let f : Fin (N + 1) → Fin N := fun k =>
    ⟨Int.toNat ⌊(N : ℝ) * Int.fract ((k.val : ℝ) * α)⌋, by
      have h0 : 0 ≤ (N : ℝ) * Int.fract ((k.val : ℝ) * α) :=
        mul_nonneg hN_pos.le (Int.fract_nonneg _)
      have h1 : (N : ℝ) * Int.fract ((k.val : ℝ) * α) < N := by
        calc (N : ℝ) * Int.fract ((k.val : ℝ) * α) < (N : ℝ) * 1 :=
              mul_lt_mul_of_pos_left (Int.fract_lt_one _) hN_pos
          _ = N := mul_one _
      have hfl_nn : 0 ≤ ⌊(N : ℝ) * Int.fract ((k.val : ℝ) * α)⌋ := Int.floor_nonneg.mpr h0
      have hfl_lt : ⌊(N : ℝ) * Int.fract ((k.val : ℝ) * α)⌋ < (N : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast h1)
      omega⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hpair : ∃ u v : ℕ, u < v ∧
      ⌊(N : ℝ) * Int.fract ((u : ℝ) * α)⌋ = ⌊(N : ℝ) * Int.fract ((v : ℝ) * α)⌋ := by
    have hval : Int.toNat ⌊(N : ℝ) * Int.fract ((a.val : ℝ) * α)⌋ =
        Int.toNat ⌊(N : ℝ) * Int.fract ((b.val : ℝ) * α)⌋ := congrArg Fin.val hfab
    have ha_nn : 0 ≤ ⌊(N : ℝ) * Int.fract ((a.val : ℝ) * α)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hN_pos.le (Int.fract_nonneg _))
    have hb_nn : 0 ≤ ⌊(N : ℝ) * Int.fract ((b.val : ℝ) * α)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hN_pos.le (Int.fract_nonneg _))
    have heq : ⌊(N : ℝ) * Int.fract ((a.val : ℝ) * α)⌋ =
        ⌊(N : ℝ) * Int.fract ((b.val : ℝ) * α)⌋ := by omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a.val, b.val, hlt, heq⟩
    · exact ⟨b.val, a.val, hgt, heq.symm⟩
  obtain ⟨u, v, huv, hfl_eq⟩ := hpair
  set c : ℤ := ⌊(N : ℝ) * Int.fract ((u : ℝ) * α)⌋
  have hu1 : (c : ℝ) ≤ (N : ℝ) * Int.fract ((u : ℝ) * α) := Int.floor_le _
  have hu2 : (N : ℝ) * Int.fract ((u : ℝ) * α) < (c : ℝ) + 1 := Int.lt_floor_add_one _
  have hv1 : (c : ℝ) ≤ (N : ℝ) * Int.fract ((v : ℝ) * α) := by rw [hfl_eq]; exact Int.floor_le _
  have hv2 : (N : ℝ) * Int.fract ((v : ℝ) * α) < (c : ℝ) + 1 := by
    rw [hfl_eq]; exact Int.lt_floor_add_one _
  have hdiff_hi : Int.fract ((v : ℝ) * α) - Int.fract ((u : ℝ) * α) < 1 / (N : ℝ) := by
    rw [lt_div_iff₀ hN_pos]; linarith
  have hdiff_lo : -(1 / (N : ℝ)) < Int.fract ((v : ℝ) * α) - Int.fract ((u : ℝ) * α) := by
    rw [neg_lt, lt_div_iff₀ hN_pos]; linarith
  let q1 : ℕ := v - u
  have hq1 : 1 ≤ q1 := by omega
  let m1_int : ℤ := ⌊(v : ℝ) * α⌋ - ⌊(u : ℝ) * α⌋
  have hrel : (q1 : ℝ) * α - (m1_int : ℝ) =
      Int.fract ((v : ℝ) * α) - Int.fract ((u : ℝ) * α) := by
    have hq1R : (q1 : ℝ) = (v : ℝ) - (u : ℝ) := by
      rw [Nat.cast_sub huv.le]
    simp only [m1_int, Int.cast_sub, Int.fract]
    rw [hq1R]
    ring
  have h1N_le : (1 : ℝ) / N ≤ 1 := by
    rw [div_le_one hN_pos]
    exact_mod_cast hN
  have hm1_pos : (0 : ℝ) < (m1_int : ℝ) := by
    have hq1R : (1 : ℝ) ≤ q1 := by exact_mod_cast hq1
    nlinarith
  have hm1_int_pos : 0 < m1_int := by exact_mod_cast hm1_pos
  let m1 : ℕ := m1_int.toNat
  have hm1_cast : (m1 : ℝ) = (m1_int : ℝ) := by
    have : (m1 : ℤ) = m1_int := Int.toNat_of_nonneg hm1_int_pos.le
    exact_mod_cast this
  have hne1 : (q1 : ℝ) * α - (m1 : ℝ) ≠ 0 := by
    intro h0
    have h1 : (q1 : ℝ) * α = (m1 : ℝ) := sub_eq_zero.mp h0
    have h2 : (q1 : ℝ) * Real.log 3 = (m1 : ℝ) * Real.log 2 := by
      have := congrArg (· * Real.log 2) h1
      dsimp [α] at this
      field_simp [hlog2.ne'] at this
      linarith
    exact pow_three_ne_pow_two_real hq1 h2
  have finish : ∀ q j : ℕ, 1 ≤ q → 0 < (j : ℝ) - (q : ℝ) * α →
      (j : ℝ) - (q : ℝ) * α < 1 / (N : ℝ) →
      1 ≤ q ∧ q < j ∧ (3 : ℝ) ^ q < 2 ^ j ∧
      (j : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 < Real.log 2 / N := by
    intro q j hq hpos hlt
    have hmul_pos : 0 < (j : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 := by
      have := mul_pos hpos hlog2
      dsimp [α] at this
      field_simp [hlog2.ne'] at this
      linarith
    have hmul_lt : (j : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 < Real.log 2 / N := by
      have := mul_lt_mul_of_pos_right hlt hlog2
      dsimp [α] at this
      have h1 : ((j : ℝ) - (q : ℝ) * (Real.log 3 / Real.log 2)) * Real.log 2 =
          (j : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 := by
        field_simp [hlog2.ne']
      rw [h1, one_div_mul_eq_div] at this
      exact this
    have hpow : (3 : ℝ) ^ q < 2 ^ j := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_pow]
      linarith
    have hqj : q < j := by
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq
      have : (q : ℝ) < (j : ℝ) := by nlinarith
      exact_mod_cast this
    exact ⟨hq, hqj, hpow, hmul_lt⟩
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · refine ⟨q1, m1, finish q1 m1 hq1 ?_ ?_⟩
    · linarith
    · rw [hm1_cast]; linarith
  · set δ : ℝ := (q1 : ℝ) * α - (m1 : ℝ)
    have hδ_pos : 0 < δ := hgt
    have hδ_lt : δ < 1 / (N : ℝ) := by
      dsimp [δ]; rw [hm1_cast]; linarith
    have h1δ_gt : 1 < 1 / δ := by
      rw [lt_div_iff₀ hδ_pos]
      linarith
    let t : ℕ := Nat.floor (1 / δ)
    have ht_pos : 1 ≤ t := Nat.le_floor (by exact_mod_cast h1δ_gt.le)
    have ht_le : (t : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
    have ht_lt : 1 / δ < (t : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ)
    have htδ_le : (t : ℝ) * δ ≤ 1 := (le_div_iff₀ hδ_pos).mp ht_le
    have htδ_gt : 1 < ((t : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp ht_lt
    let q : ℕ := t * q1
    let j : ℕ := t * m1 + 1
    have hq_pos : 1 ≤ q := Nat.mul_pos ht_pos hq1
    have hgap : (j : ℝ) - (q : ℝ) * α = 1 - (t : ℝ) * δ := by
      simp only [j, q, δ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring
    have hgap_ne : (j : ℝ) - (q : ℝ) * α ≠ 0 := by
      intro h0
      have h1 : (q : ℝ) * α = (j : ℝ) := by linarith
      have h2 : (q : ℝ) * Real.log 3 = (j : ℝ) * Real.log 2 := by
        have := congrArg (· * Real.log 2) h1
        dsimp [α] at this
        field_simp [hlog2.ne'] at this
        linarith
      exact pow_three_ne_pow_two_real hq_pos h2
    have hgap_pos : 0 < (j : ℝ) - (q : ℝ) * α := by
      have : 0 ≤ (j : ℝ) - (q : ℝ) * α := by rw [hgap]; linarith
      exact lt_of_le_of_ne this (Ne.symm hgap_ne)
    have hgap_lt : (j : ℝ) - (q : ℝ) * α < 1 / (N : ℝ) := by
      rw [hgap]; linarith
    exact ⟨q, j, finish q j hq_pos hgap_pos hgap_lt⟩

private lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u)
    linarith
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have h2 : (1 - u) * Real.exp u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at this
    exact this
  have h3 : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have h1u : 0 < 1 - u := by linarith
  have h4 : Real.exp u ≤ 1 + 2 * u := by nlinarith
  linarith

end Collatz.P.S0380Aux

theorem Collatz.P.S0380 : Collatz.S.S0380 := by
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (6 * B))
  have hN2 : (2 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN6B : 6 * B < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hN_ge2 : 2 ≤ N := by
    have : (2 : ℕ) < N := by exact_mod_cast hN2
    omega
  obtain ⟨q, j, hq, hqj, h3lt2, hgap⟩ :=
    Collatz.P.S0380Aux.exists_close_pow_two_three N (by omega)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  set u : ℝ := (j : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3
  have hu_pos : 0 < u := by
    have := (Real.log_lt_log_iff (by positivity) (by positivity)).mpr h3lt2
    rw [Real.log_pow, Real.log_pow] at this
    dsimp [u]; linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hu_lt : u < 1 / (N : ℝ) := by
    have : Real.log 2 / N < 1 / (N : ℝ) := div_lt_div_of_pos_right hlog2_lt1 hN_pos
    exact lt_trans hgap this
  have hu_half : u ≤ 1 / 2 := by
    have : (1 : ℝ) / N ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hN_ge2
    linarith
  have hexp_u : Real.exp u = (2 : ℝ) ^ j / (3 : ℝ) ^ q := by
    dsimp [u]
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  have hratio_le : (2 : ℝ) ^ j / (3 : ℝ) ^ q - 1 < 2 / (N : ℝ) := by
    rw [← hexp_u]
    have h1 := Collatz.P.S0380Aux.exp_sub_one_le_two_mul hu_pos.le hu_half
    have h2 : (2 : ℝ) / N = 2 * (1 / N) := by ring
    linarith
  have hdenom_pos : 0 < (2 : ℝ) ^ j - (3 : ℝ) ^ q := sub_pos.mpr h3lt2
  have hdenom_lt : (2 : ℝ) ^ j - (3 : ℝ) ^ q < (2 / (N : ℝ)) * (3 : ℝ) ^ q := by
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ q := by positivity
    have := mul_lt_mul_of_pos_right hratio_le h3pos
    rw [sub_mul, div_mul_cancel₀ _ h3pos.ne', one_mul] at this
    exact this
  have hnum_ge : (1 / 3 : ℝ) * (3 : ℝ) ^ q ≤ (3 : ℝ) ^ q - (2 : ℝ) ^ q := by
    have h23 : (2 / 3 : ℝ) ^ q ≤ 2 / 3 := by
      calc (2 / 3 : ℝ) ^ q ≤ (2 / 3 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
        _ = 2 / 3 := pow_one _
    rw [div_pow] at h23
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ q := by positivity
    have h2le : (2 : ℝ) ^ q ≤ (2 / 3 : ℝ) * (3 : ℝ) ^ q := by
      rwa [div_le_iff₀ h3pos] at h23
    linarith
  let x : ℝ := ((3 : ℝ) ^ q - (2 : ℝ) ^ q) / ((2 : ℝ) ^ j - (3 : ℝ) ^ q)
  have hx_ge_B : B ≤ x := by
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ q := by positivity
    have h1 : (N : ℝ) / 6 ≤ x := by
      dsimp [x]
      rw [le_div_iff₀ hdenom_pos]
      have hmul : (N : ℝ) / 6 * ((2 : ℝ) ^ j - (3 : ℝ) ^ q) <
          (N : ℝ) / 6 * ((2 / (N : ℝ)) * (3 : ℝ) ^ q) :=
        mul_lt_mul_of_pos_left hdenom_lt (by positivity)
      have hsimp : (N : ℝ) / 6 * ((2 / (N : ℝ)) * (3 : ℝ) ^ q) = (1 / 3 : ℝ) * (3 : ℝ) ^ q := by
        field_simp [hN_pos.ne']
        ring
      linarith
    linarith
  have hx_pos : 0 < x := by
    dsimp [x]
    apply div_pos _ hdenom_pos
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ q := by positivity
    linarith
  let yq : ℝ := (3 / 2 : ℝ) ^ q * (x + 1) - 1
  have hyq_eq : yq = (2 : ℝ) ^ (j - q) * x := by
    dsimp [yq, x]
    have h2q_ne : (2 : ℝ) ^ q ≠ 0 := by positivity
    have hpow_j : (2 : ℝ) ^ q * (2 : ℝ) ^ (j - q) = (2 : ℝ) ^ j := by
      rw [← pow_add, Nat.add_sub_of_le hqj.le]
    rw [div_pow]
    field_simp [h2q_ne, hdenom_pos.ne']
    calc (3 : ℝ) ^ q * ((3 : ℝ) ^ q - (2 : ℝ) ^ q + ((2 : ℝ) ^ j - (3 : ℝ) ^ q)) -
          (2 : ℝ) ^ q * ((2 : ℝ) ^ j - (3 : ℝ) ^ q)
        = (2 : ℝ) ^ j * ((3 : ℝ) ^ q - (2 : ℝ) ^ q) := by ring
      _ = (2 : ℝ) ^ q * (2 : ℝ) ^ (j - q) * ((3 : ℝ) ^ q - (2 : ℝ) ^ q) := by rw [hpow_j]
      _ = (2 : ℝ) ^ q * ((3 : ℝ) ^ q - (2 : ℝ) ^ q) * (2 : ℝ) ^ (j - q) := by ring
  let y : ℕ → ℝ := fun i =>
    if i % j < q then (3 / 2 : ℝ) ^ (i % j) * (x + 1) - 1
    else yq / (2 : ℝ) ^ (i % j - q)
  refine ⟨y, j, by omega, ?_, ?_, ?_⟩
  · intro i
    set r := i % j
    have hr_lt : r < j := Nat.mod_lt i (by omega)
    by_cases h1 : r + 1 < q
    · right
      have hr_lt_q : r < q := by omega
      have hmod : (i + 1) % j = r + 1 := by
        have hlt : r + 1 < j := by omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < j by omega)]
        exact Nat.mod_eq_of_lt hlt
      dsimp [y]
      rw [hmod, if_pos h1, if_pos hr_lt_q, pow_succ]
      ring
    · by_cases h2 : r + 1 = q
      · right
        have hr_lt_q : r < q := by omega
        have hmod : (i + 1) % j = q := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < j by omega)]
          rw [show r + 1 = q from h2]
          exact Nat.mod_eq_of_lt hqj
        dsimp [y]
        rw [hmod, if_neg (by omega), if_pos hr_lt_q]
        simp only [Nat.sub_self, pow_zero, div_one, yq]
        rw [← h2, pow_succ]
        ring
      · have hr_ge_q : q ≤ r := by omega
        by_cases h3 : r + 1 < j
        · left
          have hmod : (i + 1) % j = r + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < j by omega)]
            exact Nat.mod_eq_of_lt h3
          dsimp [y]
          rw [hmod, if_neg (by omega), if_neg (by omega)]
          have hsub : r + 1 - q = (r - q) + 1 := by omega
          rw [hsub, pow_succ, div_mul_eq_div_div]
        · left
          have hr_eq : r + 1 = j := by omega
          have hmod : (i + 1) % j = 0 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < j by omega), hr_eq, Nat.mod_self]
          dsimp [y]
          rw [hmod, if_pos (by omega : 0 < q), if_neg (by omega : ¬ r < q)]
          simp only [pow_zero, one_mul, add_sub_cancel_right]
          rw [hyq_eq]
          have hsub : j - q = (r - q) + 1 := by omega
          rw [hsub, pow_succ]
          have h2ne : (2 : ℝ) ^ (r - q) ≠ 0 := by positivity
          change x = (2 : ℝ) ^ (r - q) * 2 * x / (2 : ℝ) ^ (r - q) / 2
          field_simp [h2ne]
  · intro i
    dsimp [y]
    rw [Nat.add_mod_right]
  · intro i
    dsimp [y]
    split_ifs with h
    · have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (i % j) := one_le_pow₀ (by norm_num)
      have hx1 : (0 : ℝ) < x + 1 := by linarith
      nlinarith
    · rw [hyq_eq]
      have hmod_lt : i % j < j := Nat.mod_lt i (by omega)
      have hle : i % j - q ≤ j - q := by omega
      have hpow : (2 : ℝ) ^ (i % j - q) ≤ (2 : ℝ) ^ (j - q) :=
        pow_le_pow_right₀ (by norm_num) hle
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - q) / (2 : ℝ) ^ (i % j - q) :=
        (one_le_div (by positivity)).mpr hpow
      have h2 : x ≤ (2 : ℝ) ^ (j - q) * x / (2 : ℝ) ^ (i % j - q) := by
        rw [mul_div_right_comm]
        nlinarith
      linarith
