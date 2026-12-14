import Collatz.S.S0338
import Collatz.P.S0223

namespace Collatz.P

open Real Finset

private lemma s0338_p_ge : (147 : ℝ) / 233 ≤ Collatz.P.S0223Aux.Critical.p := by
  have hpow : (3 : ℝ) ^ (147 : ℕ) ≤ (2 : ℝ) ^ (233 : ℕ) := by norm_num
  have hlog : logb 2 ((3 : ℝ) ^ (147 : ℕ)) ≤ logb 2 ((2 : ℝ) ^ (233 : ℕ)) :=
    logb_le_logb_of_le (by norm_num) (by positivity) hpow
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  have hdelta : Collatz.P.S0223Aux.Critical.delta ≤ (233 : ℝ) / 147 := by
    unfold Collatz.P.S0223Aux.Critical.delta
    linarith
  have hdpos : 0 < Collatz.P.S0223Aux.Critical.delta := by
    linarith [Collatz.P.S0223Aux.Critical.dd.1]
  unfold Collatz.P.S0223Aux.Critical.p
  rw [show (147 : ℝ) / 233 = ((233 : ℝ) / 147)⁻¹ by norm_num]
  exact inv_anti₀ hdpos hdelta

private lemma s0338_logb_68_25_le : logb 2 ((68 : ℝ) / 25) ≤ (192 : ℝ) / 133 := by
  have hpow : ((68 : ℝ) / 25) ^ (133 : ℕ) ≤ (2 : ℝ) ^ (192 : ℕ) := by norm_num
  have hlog : logb 2 (((68 : ℝ) / 25) ^ (133 : ℕ)) ≤ logb 2 ((2 : ℝ) ^ (192 : ℕ)) :=
    logb_le_logb_of_le (by norm_num) (by positivity) hpow
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  linarith

private lemma s0338_logb_43_25_ge : (169 : ℝ) / 216 ≤ logb 2 ((43 : ℝ) / 25) := by
  have hpow : (2 : ℝ) ^ (169 : ℕ) ≤ ((43 : ℝ) / 25) ^ (216 : ℕ) := by norm_num
  have hlog : logb 2 ((2 : ℝ) ^ (169 : ℕ)) ≤ logb 2 (((43 : ℝ) / 25) ^ (216 : ℕ)) :=
    logb_le_logb_of_le (by norm_num) (by positivity) hpow
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  linarith

private lemma s0338_entropy_le : Collatz.P.S0223Aux.Critical.entropy ≤ (19 : ℝ) / 20 := by
  set p := Collatz.P.S0223Aux.Critical.p
  set q := Collatz.P.S0223Aux.Critical.q
  have hp : 0 < p := Collatz.P.S0223Aux.Critical.pp
  have hq : 0 < q := Collatz.P.S0223Aux.Critical.qp
  have hpq : p + q = 1 := Collatz.P.S0223Aux.Critical.pq
  set a : ℝ := 43 / 68
  set b : ℝ := 25 / 68
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hab : a + b = 1 := by norm_num [a, b]
  have h1 : p * Real.log (a / p) ≤ a - p := by
    have t := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hp)) hp.le
    rwa [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at t
  have h2 : q * Real.log (b / q) ≤ b - q := by
    have t := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb hq)) hq.le
    rwa [mul_sub, mul_div_cancel₀ _ hq.ne', mul_one] at t
  rw [Real.log_div ha.ne' hp.ne'] at h1
  rw [Real.log_div hb.ne' hq.ne'] at h2
  have hgibbs_log : -(p * Real.log p + q * Real.log q) ≤ -(p * Real.log a + q * Real.log b) := by
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgibbs : Collatz.P.S0223Aux.Critical.entropy ≤ -(p * logb 2 a + q * logb 2 b) := by
    unfold Collatz.P.S0223Aux.Critical.entropy logb
    change -(p * (Real.log p / Real.log 2) + q * (Real.log q / Real.log 2)) ≤
      -(p * (Real.log a / Real.log 2) + q * (Real.log b / Real.log 2))
    have hlhs : -(p * (Real.log p / Real.log 2) + q * (Real.log q / Real.log 2)) =
        -(p * Real.log p + q * Real.log q) / Real.log 2 := by ring
    have hrhs : -(p * (Real.log a / Real.log 2) + q * (Real.log b / Real.log 2)) =
        -(p * Real.log a + q * Real.log b) / Real.log 2 := by ring
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hgibbs_log hlog2.le
  have hrewrite : -(p * logb 2 a + q * logb 2 b) =
      logb 2 ((68 : ℝ) / 25) - p * logb 2 ((43 : ℝ) / 25) := by
    have hq_eq : q = 1 - p := by linarith
    have ha_div : a / b = (43 : ℝ) / 25 := by norm_num [a, b]
    have hb_inv : b⁻¹ = (68 : ℝ) / 25 := by norm_num [b]
    have hlog_div : logb 2 ((43 : ℝ) / 25) = logb 2 a - logb 2 b := by
      rw [← ha_div, logb_div ha.ne' hb.ne']
    have hlog_inv : logb 2 ((68 : ℝ) / 25) = -logb 2 b := by
      rw [← hb_inv, logb_inv]
    rw [hq_eq, hlog_div, hlog_inv]
    ring
  have hp_ge : (147 : ℝ) / 233 ≤ p := s0338_p_ge
  have h68 : logb 2 ((68 : ℝ) / 25) ≤ (192 : ℝ) / 133 := s0338_logb_68_25_le
  have h43 : (169 : ℝ) / 216 ≤ logb 2 ((43 : ℝ) / 25) := s0338_logb_43_25_ge
  have hmul : (147 : ℝ) / 233 * ((169 : ℝ) / 216) ≤ p * logb 2 ((43 : ℝ) / 25) :=
    mul_le_mul hp_ge h43 (by norm_num) hp.le
  linarith

private lemma s0338_zero_last {n N t : ℕ}
    (hSimple : ∀ i j : ℕ, i < j → j < N → T^[i] n ≠ T^[j] n)
    (ht : t < N) (hz : T^[t] n = 0) : t + 1 = N := by
  by_contra hne
  have hlt : t + 1 < N := by omega
  have hnext : T^[t + 1] n = 0 := by
    rw [Function.iterate_succ_apply', hz]
    simp [T]
  exact hSimple t (t + 1) (Nat.lt_succ_self t) hlt (hz.trans hnext.symm)

theorem S0338 : Collatz.S.S0338 := by
  obtain ⟨C₀, hC₀⟩ := Collatz.P.S0223Aux.Critical.critical 0 (by norm_num)
  refine ⟨max C₀ 0 + 1, ?_⟩
  intro n N X hSimple
  by_cases hX0 : X = 0
  · subst hX0
    simp
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr hX0
  have hXr_one : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hXr_pos : (0 : ℝ) < (X : ℝ) := by linarith
  set S := (Finset.range N).filter (fun t => T^[t] n < X)
  set S₀ := S.filter (fun t => T^[t] n = 0)
  set S₁ := S.filter (fun t => 0 < T^[t] n)
  have hcard_split : S.card = S₀.card + S₁.card := by
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_filter]
      intro t _ h0 hpos
      omega
    have hunion : S₀ ∪ S₁ = S := by
      ext t
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hz : T^[t] n = 0
        · exact Or.inl ⟨h, hz⟩
        · exact Or.inr ⟨h, Nat.pos_of_ne_zero hz⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hS₀_le : S₀.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [S₀, S, Finset.mem_filter, Finset.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hSimple i j hlt hj.1.1 (hi.2.trans hj.2.symm)
    · exact hSimple j i hgt hi.1.1 (hj.2.trans hi.2.symm)
  have hS₁_le : (S₁.card : ℝ) ≤ max C₀ 0 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
    let M : ℕ := if ∃ t < N, T^[t] n = 0 then N - 1 else N
    have hMN : M ≤ N := by
      dsimp [M]
      split_ifs <;> omega
    have hSimpleM : Collatz.P.S0223Aux.SimplePath n M := by
      intro i j hij hjM
      exact hSimple i j hij (lt_of_lt_of_le hjM hMN)
    have hPosM : ∀ i, i < M → 0 < T^[i] n := by
      intro i hiM
      dsimp [M] at hiM
      split_ifs at hiM with hex
      · by_contra hle
        have hz : T^[i] n = 0 := by omega
        have heq := s0338_zero_last hSimple (by omega) hz
        omega
      · by_contra hle
        exact hex ⟨i, hiM, by omega⟩
    have hS₁_sub : S₁ ⊆ Finset.range M := by
      intro i hi
      simp only [S₁, S, Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_range]
      dsimp [M]
      split_ifs with hex
      · obtain ⟨t, htN, htz⟩ := hex
        have ht_eq := s0338_zero_last hSimple htN htz
        have hi_ne : i ≠ t := by
          intro heq
          subst heq
          omega
        omega
      · exact hi.1.1
    have hcrit := hC₀ n M hSimpleM hPosM
    have hsum_le : ∑ i ∈ Finset.range M, (T^[i] n : ℝ) ^ (-Collatz.P.S0223Aux.Critical.entropy) ≤ C₀ := by
      simpa only [rpow_zero, one_mul] using hcrit
    have hsum_sub : ∑ i ∈ S₁, (T^[i] n : ℝ) ^ (-Collatz.P.S0223Aux.Critical.entropy) ≤ C₀ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hS₁_sub
        (fun i _ _ => rpow_nonneg (Nat.cast_nonneg _) _)).trans hsum_le
    have hterm : ∑ i ∈ S₁, (X : ℝ) ^ (-Collatz.P.S0223Aux.Critical.entropy) ≤
        ∑ i ∈ S₁, (T^[i] n : ℝ) ^ (-Collatz.P.S0223Aux.Critical.entropy) := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [S₁, S, Finset.mem_filter, Finset.mem_range] at hi
      have hpos_i : (0 : ℝ) < (T^[i] n : ℝ) := by exact_mod_cast hi.2
      have hle_i : (T^[i] n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hi.1.2.le
      exact rpow_le_rpow_of_nonpos hpos_i hle_i
        (neg_nonpos.mpr Collatz.P.S0223Aux.Critical.entropy_pos.le)
    rw [Finset.sum_const, nsmul_eq_mul] at hterm
    have hmul_le : (S₁.card : ℝ) * (X : ℝ) ^ (-Collatz.P.S0223Aux.Critical.entropy) ≤ C₀ :=
      hterm.trans hsum_sub
    have hX_ent_pos : 0 < (X : ℝ) ^ Collatz.P.S0223Aux.Critical.entropy :=
      rpow_pos_of_pos hXr_pos _
    have hcard_ent : (S₁.card : ℝ) ≤ C₀ * (X : ℝ) ^ Collatz.P.S0223Aux.Critical.entropy := by
      have h1 := mul_le_mul_of_nonneg_right hmul_le hX_ent_pos.le
      rw [mul_assoc, ← rpow_add hXr_pos, neg_add_cancel, rpow_zero, mul_one] at h1
      exact h1
    have hpow_le : (X : ℝ) ^ Collatz.P.S0223Aux.Critical.entropy ≤ (X : ℝ) ^ ((19 : ℝ) / 20) :=
      rpow_le_rpow_of_exponent_le hXr_one s0338_entropy_le
    calc
      (S₁.card : ℝ) ≤ C₀ * (X : ℝ) ^ Collatz.P.S0223Aux.Critical.entropy := hcard_ent
      _ ≤ max C₀ 0 * (X : ℝ) ^ Collatz.P.S0223Aux.Critical.entropy :=
        mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hX_ent_pos.le
      _ ≤ max C₀ 0 * (X : ℝ) ^ ((19 : ℝ) / 20) :=
        mul_le_mul_of_nonneg_left hpow_le (le_max_right C₀ 0)
  have hX_1920_ge : (1 : ℝ) ≤ (X : ℝ) ^ ((19 : ℝ) / 20) :=
    one_le_rpow hXr_one (by norm_num)
  have hS₀_r : (S₀.card : ℝ) ≤ 1 := by exact_mod_cast hS₀_le
  have hsplit_r : (S.card : ℝ) = (S₀.card : ℝ) + (S₁.card : ℝ) := by exact_mod_cast hcard_split
  rw [hsplit_r]
  linarith

end Collatz.P
