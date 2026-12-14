import Collatz.S.S0369
import Collatz.P.S0253

namespace Collatz.P.S0369Aux

open BigOperators Collatz

private lemma T_zero : T 0 = 0 := by simp [T]

private lemma T_iter_zero (k : ℕ) : T^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, T_zero]

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs with h <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos ih

private lemma two_mul_T_even {n : ℕ} (h : n % 2 = 0) : (2 : ℝ) * (T n : ℝ) = (n : ℝ) := by
  have hnat : 2 * T n = n := by unfold T; simp [h]; omega
  exact_mod_cast hnat

private lemma two_mul_T_odd {n : ℕ} (h : n % 2 = 1) : (2 : ℝ) * (T n : ℝ) = 3 * (n : ℝ) + 1 := by
  have hnat : 2 * T n = 3 * n + 1 := by
    unfold T
    have hne : n % 2 ≠ 0 := by omega
    simp [hne]
    omega
  exact_mod_cast hnat

private lemma prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hle_a : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    have hprod_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih hfs (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hga : 0 ≤ g a := le_trans hfa hle_a
    exact mul_le_mul hle_a hprod_le hprod_nonneg hga

private lemma orbit_prod_eq {n : ℕ} (hn : 0 < n) :
    ∀ N : ℕ, (2 : ℝ) ^ N * (T^[N] n : ℝ) =
      (n : ℝ) * (3 : ℝ) ^ (oddCount T n N) *
        ∏ t ∈ (Finset.range N).filter (fun t => T^[t] n % 2 = 1),
          (1 + 1 / (3 * (T^[t] n : ℝ)))
  | 0 => by simp [oddCount]
  | N + 1 => by
    have ih := orbit_prod_eq hn N
    have hy_pos : 0 < T^[N] n := T_iter_pos hn N
    have hy_ne : (T^[N] n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hy_pos)
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, mul_comm (2 : ℝ), ← mul_assoc,
      mul_assoc ((2 : ℝ) ^ N)]
    by_cases hmod : T^[N] n % 2 = 0
    · have hstep := two_mul_T_even hmod
      rw [mul_comm (T (T^[N] n) : ℝ) 2, hstep, ih]
      have hodd : oddCount T n (N + 1) = oddCount T n N := by
        simp [oddCount, hmod]
      have hfilt : (Finset.range (N + 1)).filter (fun t => T^[t] n % 2 = 1) =
          (Finset.range N).filter (fun t => T^[t] n % 2 = 1) := by
        rw [Finset.range_add_one, Finset.filter_insert]
        have hne1 : T^[N] n % 2 ≠ 1 := by omega
        simp [hne1]
      rw [hodd, hfilt]
    · have hmod1 : T^[N] n % 2 = 1 := by omega
      have hstep := two_mul_T_odd hmod1
      rw [mul_comm (T (T^[N] n) : ℝ) 2, hstep]
      have hodd : oddCount T n (N + 1) = oddCount T n N + 1 := by
        simp [oddCount, hmod1]
      have hfilt : (Finset.range (N + 1)).filter (fun t => T^[t] n % 2 = 1) =
          insert N ((Finset.range N).filter (fun t => T^[t] n % 2 = 1)) := by
        rw [Finset.range_add_one, Finset.filter_insert]
        simp [hmod1]
      have hnotmem : N ∉ (Finset.range N).filter (fun t => T^[t] n % 2 = 1) := by
        simp
      rw [hodd, hfilt, Finset.prod_insert hnotmem, pow_succ]
      have hfac : 3 * (T^[N] n : ℝ) + 1 =
          3 * (T^[N] n : ℝ) * (1 + 1 / (3 * (T^[N] n : ℝ))) := by
        field_simp
      rw [hfac]
      calc
        (2 : ℝ) ^ N * (3 * (T^[N] n : ℝ) * (1 + 1 / (3 * (T^[N] n : ℝ))))
            = ((2 : ℝ) ^ N * (T^[N] n : ℝ)) * (3 * (1 + 1 / (3 * (T^[N] n : ℝ)))) := by ring
        _ = ((n : ℝ) * (3 : ℝ) ^ (oddCount T n N) *
              ∏ t ∈ (Finset.range N).filter (fun t => T^[t] n % 2 = 1),
                (1 + 1 / (3 * (T^[t] n : ℝ)))) *
              (3 * (1 + 1 / (3 * (T^[N] n : ℝ)))) := by rw [ih]
        _ = (n : ℝ) * ((3 : ℝ) ^ (oddCount T n N) * 3) *
              ((1 + 1 / (3 * (T^[N] n : ℝ))) *
                ∏ t ∈ (Finset.range N).filter (fun t => T^[t] n % 2 = 1),
                  (1 + 1 / (3 * (T^[t] n : ℝ)))) := by ring

end Collatz.P.S0369Aux

open BigOperators Collatz Collatz.P.S0369Aux

theorem Collatz.P.S0369 : Collatz.S.S0369 := by
  intro n m N hdist
  by_cases hn0 : n = 0
  · subst hn0
    simp [T_iter_zero]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  rw [orbit_prod_eq hn N]
  set S := (Finset.range N).filter (fun t => T^[t] n % 2 = 1)
  have hsplit : ∏ t ∈ S, (1 + 1 / (3 * (T^[t] n : ℝ))) =
      (∏ t ∈ S.filter (fun t => T^[t] n < 32 ^ m), (1 + 1 / (3 * (T^[t] n : ℝ)))) *
      (∏ t ∈ S.filter (fun t => ¬ T^[t] n < 32 ^ m), (1 + 1 / (3 * (T^[t] n : ℝ)))) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun t => T^[t] n < 32 ^ m) _).symm
  have hlow_eq : S.filter (fun t => T^[t] n < 32 ^ m) =
      (Finset.range N).filter (fun t => T^[t] n % 2 = 1 ∧ T^[t] n < 32 ^ m) := by
    simp [S, Finset.filter_filter]
  have hhigh_sub : S.filter (fun t => ¬ T^[t] n < 32 ^ m) ⊆
      (Finset.range N).filter (fun t => 32 ^ m ≤ T^[t] n) := by
    intro t ht
    simp only [S, Finset.mem_filter, not_lt] at ht ⊢
    exact ⟨ht.1.1, ht.2⟩
  have hhigh_le_exp :
      ∏ t ∈ S.filter (fun t => ¬ T^[t] n < 32 ^ m), (1 + 1 / (3 * (T^[t] n : ℝ))) ≤
        Real.exp (480 * (15 / 16 : ℝ) ^ m) := by
    calc
      ∏ t ∈ S.filter (fun t => ¬ T^[t] n < 32 ^ m), (1 + 1 / (3 * (T^[t] n : ℝ)))
          ≤ ∏ t ∈ S.filter (fun t => ¬ T^[t] n < 32 ^ m),
              Real.exp (1 / (3 * (T^[t] n : ℝ))) := by
            apply prod_le_prod_real
            · intro t _
              positivity
            · intro t _
              linarith [Real.add_one_le_exp (1 / (3 * (T^[t] n : ℝ)))]
      _ = Real.exp (∑ t ∈ S.filter (fun t => ¬ T^[t] n < 32 ^ m),
            1 / (3 * (T^[t] n : ℝ))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (480 * (15 / 16 : ℝ) ^ m) := by
            apply Real.exp_le_exp.mpr
            have hsum_eq :
                ∑ t ∈ S.filter (fun t => ¬ T^[t] n < 32 ^ m), 1 / (3 * (T^[t] n : ℝ)) =
                  (1 / 3 : ℝ) * ∑ t ∈ S.filter (fun t => ¬ T^[t] n < 32 ^ m),
                    (1 : ℝ) / (T^[t] n : ℝ) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro t _
              ring
            rw [hsum_eq]
            have hsub_le :
                ∑ t ∈ S.filter (fun t => ¬ T^[t] n < 32 ^ m), (1 : ℝ) / (T^[t] n : ℝ) ≤
                  ∑ t ∈ (Finset.range N).filter (fun t => 32 ^ m ≤ T^[t] n),
                    (1 : ℝ) / (T^[t] n : ℝ) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg hhigh_sub
              intro t _ _
              positivity
            have hbound := Collatz.P.S0253 n m N hdist
            linarith
  have hpref_nonneg :
      0 ≤ (n : ℝ) * (3 : ℝ) ^ (oddCount T n N) *
        ∏ t ∈ (Finset.range N).filter (fun t => T^[t] n % 2 = 1 ∧ T^[t] n < 32 ^ m),
          (1 + 1 / (3 * (T^[t] n : ℝ))) := by
    apply mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
    apply Finset.prod_nonneg
    intro t _
    positivity
  rw [hsplit, hlow_eq]
  calc
    (n : ℝ) * (3 : ℝ) ^ (oddCount T n N) *
        ((∏ t ∈ (Finset.range N).filter (fun t => T^[t] n % 2 = 1 ∧ T^[t] n < 32 ^ m),
            (1 + 1 / (3 * (T^[t] n : ℝ)))) *
          ∏ t ∈ S.filter (fun t => ¬ T^[t] n < 32 ^ m), (1 + 1 / (3 * (T^[t] n : ℝ))))
        = ((n : ℝ) * (3 : ℝ) ^ (oddCount T n N) *
            ∏ t ∈ (Finset.range N).filter (fun t => T^[t] n % 2 = 1 ∧ T^[t] n < 32 ^ m),
              (1 + 1 / (3 * (T^[t] n : ℝ)))) *
            ∏ t ∈ S.filter (fun t => ¬ T^[t] n < 32 ^ m), (1 + 1 / (3 * (T^[t] n : ℝ))) := by
          ring
    _ ≤ ((n : ℝ) * (3 : ℝ) ^ (oddCount T n N) *
          ∏ t ∈ (Finset.range N).filter (fun t => T^[t] n % 2 = 1 ∧ T^[t] n < 32 ^ m),
            (1 + 1 / (3 * (T^[t] n : ℝ)))) *
          Real.exp (480 * (15 / 16 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hhigh_le_exp hpref_nonneg
    _ = Real.exp (480 * (15 / 16 : ℝ) ^ m) * (n : ℝ) * (3 : ℝ) ^ (oddCount T n N) *
          ∏ t ∈ (Finset.range N).filter (fun t => T^[t] n % 2 = 1 ∧ T^[t] n < 32 ^ m),
            (1 + 1 / (3 * (T^[t] n : ℝ))) := by ring
