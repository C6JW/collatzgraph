import Collatz.S.S0417
import Collatz.P.S0296

namespace Collatz.P.S0417Aux

open Collatz Real Finset Collatz.P.S0296Aux

private lemma T_pos {x : ℕ} (hx : 0 < x) : 0 < T x := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < T^[i] n := by
  induction i with
  | zero => exact hn
  | succ i ih => rw [Function.iterate_succ_apply']; exact T_pos ih

private lemma jump_lt_inv {x : ℕ} (hx : 0 < x) : jump x < 1 / (x : ℝ) := by
  have px : 0 < (x : ℝ) := Nat.cast_pos.mpr hx
  unfold jump
  rw [← log_div (by positivity) px.ne', add_div, div_self px.ne']
  have hne : 1 + 1 / (x : ℝ) ≠ 1 := by
    have : (0 : ℝ) < 1 / (x : ℝ) := by positivity
    linarith
  have hlt := Real.log_lt_sub_one_of_pos (by positivity) hne
  linarith

end Collatz.P.S0417Aux

open Collatz Real Finset Collatz.P.S0296Aux Collatz.P.S0417Aux in
theorem Collatz.P.S0417 : Collatz.S.S0417 := by
  intro n j X hn hX hle hodd
  have hpos : ∀ i, 0 < T^[i] n := fun i => T_iter_pos hn i
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp only [Nat.cast_zero, zero_mul, oddCount, sub_self, range_zero, filter_empty,
      card_empty, zero_add, Nat.cast_one]
    positivity
  have hpid := path_identity n j (fun i _ => hpos i)
  have hpeaks : 0 ≤ ∑ i ∈ peaks n j, jump (T^[i + 1] n) :=
    sum_nonneg (fun i _ => (jump_bounds (hpos (i + 1))).1.le)
  have hlog_le : log (n : ℝ) ≤ log (T^[j] n : ℝ) :=
    log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hle)
  let V := valleys n j
  let V_inner := V.filter (fun i => i + 1 < j)
  have hinner_le : ∑ i ∈ V_inner, jump (T^[i + 1] n) ≤ (V_inner.card : ℝ) / (X : ℝ) := by
    calc
      ∑ i ∈ V_inner, jump (T^[i + 1] n)
          ≤ ∑ _i ∈ V_inner, (1 / (X : ℝ)) := by
            apply sum_le_sum
            intro i hi
            have hiV : i ∈ V := (mem_filter.mp hi).1
            have hilt : i + 1 < j := (mem_filter.mp hi).2
            have hi_odd : T^[i + 1] n % 2 = 1 := (mem_filter.mp hiV).2.2
            have hgeX : X ≤ T^[i + 1] n := hodd (i + 1) hilt hi_odd
            exact (jump_bounds (hpos (i + 1))).2.trans
              (div_le_div_of_nonneg_left (by norm_num) hX_pos (Nat.cast_le.mpr hgeX))
      _ = (V_inner.card : ℝ) / (X : ℝ) := by
            rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  have hV_split :
      (∑ i ∈ V, jump (T^[i + 1] n)) - (height (T^[j] n) - height n) ≤
        (∑ i ∈ V_inner, jump (T^[i + 1] n)) + (if n % 2 = 1 then jump n else 0) := by
    have hheight_n : height n = log (n : ℝ) + if n % 2 = 1 then jump n else 0 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [height, jump, h]
    have hheight_j : height (T^[j] n) = log (T^[j] n : ℝ) + if T^[j] n % 2 = 1 then jump (T^[j] n) else 0 := by
      rcases Nat.mod_two_eq_zero_or_one (T^[j] n) with h | h <;> simp [height, jump, h]
    by_cases hlast : j - 1 ∈ V
    · have hsub : V = insert (j - 1) V_inner := by
        ext i
        simp only [V_inner, mem_insert, mem_filter]
        constructor
        · intro hi
          have hilt : i < j := mem_range.mp (mem_filter.mp hi).1
          by_cases heq : i = j - 1
          · exact Or.inl heq
          · exact Or.inr ⟨hi, by omega⟩
        · rintro (rfl | ⟨hi, _⟩)
          · exact hlast
          · exact hi
      have hnotmem : j - 1 ∉ V_inner := by
        simp only [V_inner, mem_filter, not_and]
        intro _; omega
      have hodd_j : T^[j] n % 2 = 1 := by
        have := (mem_filter.mp hlast).2.2
        rwa [Nat.sub_add_cancel hj_pos] at this
      have hsum : ∑ i ∈ V, jump (T^[i + 1] n) =
          jump (T^[j] n) + ∑ i ∈ V_inner, jump (T^[i + 1] n) := by
        rw [hsub, sum_insert hnotmem, Nat.sub_add_cancel hj_pos]
      rw [hsum, hheight_n, hheight_j, ite_eq_left hodd_j]
      linarith
    · have hsub : V_inner = V := by
        ext i
        simp only [V_inner, mem_filter, and_iff_left_iff_imp]
        intro hi
        have hilt : i < j := mem_range.mp (mem_filter.mp hi).1
        by_contra hge
        have : i = j - 1 := by omega
        subst this
        exact hlast hi
      rw [hsub, hheight_n, hheight_j]
      have hnonneg : 0 ≤ (if T^[j] n % 2 = 1 then jump (T^[j] n) else 0) := by
        split_ifs
        · exact (jump_bounds (hpos j)).1.le
        · exact le_rfl
      linarith
  have hcard_le : (V_inner.card : ℝ) ≤ (V.card : ℝ) :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hhead_lt : (if n % 2 = 1 then jump n else 0) < 1 / (X : ℝ) := by
    split_ifs with h1
    · have hgeX : X ≤ n := hodd 0 hj_pos (by simpa using h1)
      exact (jump_lt_inv hn).trans_le
        (div_le_div_of_nonneg_left (by norm_num) hX_pos (Nat.cast_le.mpr hgeX))
    · positivity
  have hcomb : (j : ℝ) * log 2 - (oddCount T n j : ℝ) * log 3 ≤
      (∑ i ∈ V, jump (T^[i + 1] n)) - (height (T^[j] n) - height n) := by
    linarith
  have hmain : (j : ℝ) * log 2 - (oddCount T n j : ℝ) * log 3 <
      (V_inner.card : ℝ) / (X : ℝ) + 1 / (X : ℝ) := by
    linarith
  have hdiv_le : (V_inner.card : ℝ) / (X : ℝ) ≤ (V.card : ℝ) / (X : ℝ) :=
    div_le_div_of_nonneg_right hcard_le hX_pos.le
  have hrhs : (((V.card + 1 : ℕ) : ℝ)) / (X : ℝ) = (V.card : ℝ) / (X : ℝ) + 1 / (X : ℝ) := by
    push_cast; rw [add_div]
  change (j : ℝ) * log 2 - (oddCount T n j : ℝ) * log 3 < (((V.card + 1 : ℕ) : ℝ)) / (X : ℝ)
  rw [hrhs]
  linarith
