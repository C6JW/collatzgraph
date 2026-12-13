import Collatz.S.S0252
import Collatz.P.S0223
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.P

open BigOperators

private lemma iter_pos_s252 {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : T^[k] n % 2 = 0
    · simp only [T, h, ↓reduceIte]; omega
    · simp only [T, h, ↓reduceIte]; omega

private lemma exp_lin_odd_s252 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (2 : ℝ) ^ k * (T^[k] n : ℝ) ≤
      (n : ℝ) * (3 : ℝ) ^ (oddCount T n k) *
        Real.exp ((1 / 3 : ℝ) *
          ∑ i ∈ (Finset.range k).filter (fun i => T^[i] n % 2 = 1), (1 : ℝ) / (T^[i] n : ℝ)) := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    set x := T^[k] n with hx_def
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast iter_pos_s252 hn k
    have hodd : oddCount T n (k + 1) = oddCount T n k + x % 2 := by
      simp only [oddCount, hx_def]
    rw [Function.iterate_succ_apply', hodd, Finset.range_add_one, Finset.filter_insert]
    by_cases hpar : x % 2 = 0
    · have hnot1 : ¬(T^[k] n % 2 = 1) := by rw [← hx_def]; omega
      simp only [hnot1, ↓reduceIte, hpar, add_zero]
      have hT : (2 : ℝ) * (T x : ℝ) = (x : ℝ) := by
        have : 2 * T x = x := by simp only [T, hpar, ↓reduceIte]; omega
        exact_mod_cast this
      calc
        (2 : ℝ) ^ (k + 1) * (T x : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ) * (T x : ℝ)) := by ring
        _ = (2 : ℝ) ^ k * (x : ℝ) := by rw [hT]
        _ ≤ _ := ih
    · have h1 : T^[k] n % 2 = 1 := by rw [← hx_def]; omega
      have h1x : x % 2 = 1 := by omega
      simp only [h1, ↓reduceIte, h1x]
      rw [Finset.sum_insert (by simp), mul_add, Real.exp_add]
      have hT : (2 : ℝ) * (T x : ℝ) = 3 * (x : ℝ) + 1 := by
        have : 2 * T x = 3 * x + 1 := by simp only [T, hpar, ↓reduceIte]; omega
        exact_mod_cast this
      have hfactor : 3 * (x : ℝ) + 1 ≤
          3 * (x : ℝ) * Real.exp ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ))) := by
        have hadd := Real.add_one_le_exp ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ)))
        have hmul := mul_le_mul_of_nonneg_left hadd (show (0 : ℝ) ≤ 3 * (x : ℝ) by positivity)
        have hsimp : 3 * (x : ℝ) * ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ)) + 1) = 3 * (x : ℝ) + 1 := by
          field_simp; ring
        linarith
      calc
        (2 : ℝ) ^ (k + 1) * (T x : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ) * (T x : ℝ)) := by ring
        _ = (2 : ℝ) ^ k * (3 * (x : ℝ) + 1) := by rw [hT]
        _ ≤ (2 : ℝ) ^ k * (3 * (x : ℝ) * Real.exp ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ)))) :=
            mul_le_mul_of_nonneg_left hfactor (by positivity)
        _ = 3 * ((2 : ℝ) ^ k * (x : ℝ)) * Real.exp ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ))) := by ring
        _ ≤ 3 * ((n : ℝ) * (3 : ℝ) ^ (oddCount T n k) *
              Real.exp ((1 / 3 : ℝ) * ∑ i ∈ (Finset.range k).filter (fun i => T^[i] n % 2 = 1),
                (1 : ℝ) / (T^[i] n : ℝ))) *
              Real.exp ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
            exact mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (n : ℝ) * (3 : ℝ) ^ (oddCount T n k + 1) *
              (Real.exp ((1 / 3 : ℝ) * ((1 : ℝ) / (T^[k] n : ℝ))) *
                Real.exp ((1 / 3 : ℝ) * ∑ i ∈ (Finset.range k).filter (fun i => T^[i] n % 2 = 1),
                  (1 : ℝ) / (T^[i] n : ℝ))) := by
            rw [pow_succ, ← hx_def]; ring

private lemma even_chain_ge_s252 {x M N : ℕ} (hodd : ∀ i < N, T^[i] x % 2 = 1 → M ≤ T^[i] x)
    (hlast : 0 < N → T^[N - 1] x % 2 = 1) :
    ∀ t < N, M ≤ T^[t] x := by
  intro t ht
  have hdesc : ∀ d, t + d < N → (∀ s < d, T^[t + s] x % 2 = 0) → M ≤ T^[t + d] x → M ≤ T^[t] x := by
    intro d
    induction d with
    | zero => intro _ _ h; simpa using h
    | succ d ih =>
      intro htd hev hM
      have hlast_ev : T^[t + d] x % 2 = 0 := hev d (by omega)
      have hstep : T^[t + d + 1] x = T^[t + d] x / 2 := by
        rw [Function.iterate_succ_apply']
        simp only [T, hlast_ev, ↓reduceIte]
      have hMd : M ≤ T^[t + d] x := by
        have : T^[t + (d + 1)] x = T^[t + d + 1] x := rfl
        rw [this, hstep] at hM
        omega
      exact ih (by omega) (fun s hs => hev s (by omega)) hMd
  have hex_odd : ∃ k, t ≤ k ∧ k < N ∧ T^[k] x % 2 = 1 :=
    ⟨N - 1, by omega, by omega, hlast (by omega)⟩
  classical
  let k0 := Nat.find hex_odd
  have hk0 : t ≤ k0 ∧ k0 < N ∧ T^[k0] x % 2 = 1 := Nat.find_spec hex_odd
  have hmin : ∀ s < k0 - t, T^[t + s] x % 2 = 0 := by
    intro s hs
    have hnot := Nat.find_min hex_odd (show t + s < k0 by omega)
    by_contra hne
    exact hnot ⟨by omega, by omega, by omega⟩
  have hMk0 : M ≤ T^[t + (k0 - t)] x := by
    rw [show t + (k0 - t) = k0 by omega]
    exact hodd k0 hk0.2.1 hk0.2.2
  exact hdesc (k0 - t) (by omega) hmin hMk0

theorem S0252 : Collatz.S.S0252 := by
  intro r hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlog_pos : (0 : ℝ) < Real.log (((r : ℝ) + 1) / (r : ℝ)) := by
    apply Real.log_pos
    rw [one_lt_div hr_pos]
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (480 : ℝ) * (15 / 16 : ℝ) ^ m < Real.log (((r : ℝ) + 1) / (r : ℝ)) := by
    have hlt : (15 / 16 : ℝ) < 1 := by norm_num
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < Real.log (((r : ℝ) + 1) / (r : ℝ)) / 480 by positivity) hlt
    exact ⟨m, by linarith⟩
  refine ⟨32 ^ m, ?_⟩
  intro x j hdist hrise hcoef
  by_contra hno
  have hall_odd : ∀ i < j, T^[i] x % 2 = 1 → 32 ^ m ≤ T^[i] x := by
    intro i hij hodd
    by_contra hlt
    exact hno ⟨i, hij, hodd, by omega⟩
  have hx_pos : 0 < x := by
    by_contra hx0
    have hx_eq : x = 0 := by omega
    have hT0 : ∀ k, T^[k] 0 = 0 := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; decide
    have hj0 : j = 0 := by
      by_contra hne
      exact hdist 0 1 (by omega) (by omega) (by rw [hx_eq, hT0, hT0])
    rw [hj0] at hcoef
    simp [oddCount] at hcoef
  have hsum_le : ∑ i ∈ (Finset.range j).filter (fun i => T^[i] x % 2 = 1), (1 : ℝ) / (T^[i] x : ℝ)
      ≤ 1440 * (15 / 16 : ℝ) ^ m := by
    by_cases hempty : ((Finset.range j).filter (fun i => T^[i] x % 2 = 1)).Nonempty
    · let kmax := ((Finset.range j).filter (fun i => T^[i] x % 2 = 1)).max' hempty
      have hkmax_mem := Finset.max'_mem _ hempty
      simp only [Finset.mem_filter, Finset.mem_range] at hkmax_mem
      have hsub : (Finset.range j).filter (fun i => T^[i] x % 2 = 1) ⊆ Finset.range (kmax + 1) := by
        intro i hi
        have hle := Finset.le_max' _ i hi
        exact Finset.mem_range.mpr (by omega)
      have hfloor : ∀ t < kmax + 1, 32 ^ m ≤ T^[t] x :=
        even_chain_ge_s252 (fun i hi ho => hall_odd i (by omega) ho) (fun _ => by simpa using hkmax_mem.2)
      have h223_app := Collatz.P.S0223 x m (kmax + 1)
        (fun i1 i2 h12 h2 => hdist i1 i2 h12 (by omega)) hfloor
      calc
        ∑ i ∈ (Finset.range j).filter (fun i => T^[i] x % 2 = 1), (1 : ℝ) / (T^[i] x : ℝ)
            ≤ ∑ i ∈ Finset.range (kmax + 1), (1 : ℝ) / (T^[i] x : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
        _ ≤ 1440 * (15 / 16 : ℝ) ^ m := h223_app
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty]
      positivity
  have hlin := exp_lin_odd_s252 hx_pos j
  have hexp_lt : Real.exp ((1 / 3 : ℝ) *
      ∑ i ∈ (Finset.range j).filter (fun i => T^[i] x % 2 = 1), (1 : ℝ) / (T^[i] x : ℝ)) <
      ((r : ℝ) + 1) / (r : ℝ) := by
    calc
      Real.exp ((1 / 3 : ℝ) * ∑ i ∈ (Finset.range j).filter (fun i => T^[i] x % 2 = 1), (1 : ℝ) / (T^[i] x : ℝ))
          ≤ Real.exp (480 * (15 / 16 : ℝ) ^ m) := Real.exp_le_exp.mpr (by linarith)
      _ < Real.exp (Real.log (((r : ℝ) + 1) / (r : ℝ))) := Real.exp_lt_exp.mpr hm
      _ = ((r : ℝ) + 1) / (r : ℝ) := Real.exp_log (by positivity)
  have hx_rpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
  have hrise_r : (x : ℝ) ≤ (T^[j] x : ℝ) := by exact_mod_cast hrise
  have h2j_lt : (2 : ℝ) ^ j * (x : ℝ) < (x : ℝ) * (3 : ℝ) ^ oddCount T x j * (((r : ℝ) + 1) / (r : ℝ)) := by
    calc
      (2 : ℝ) ^ j * (x : ℝ) ≤ (2 : ℝ) ^ j * (T^[j] x : ℝ) :=
        mul_le_mul_of_nonneg_left hrise_r (by positivity)
      _ ≤ (x : ℝ) * (3 : ℝ) ^ oddCount T x j *
          Real.exp ((1 / 3 : ℝ) * ∑ i ∈ (Finset.range j).filter (fun i => T^[i] x % 2 = 1),
            (1 : ℝ) / (T^[i] x : ℝ)) := hlin
      _ < (x : ℝ) * (3 : ℝ) ^ oddCount T x j * (((r : ℝ) + 1) / (r : ℝ)) :=
          mul_lt_mul_of_pos_left hexp_lt (by positivity)
  have hcoef_r : ((r : ℝ) + 1) * (3 : ℝ) ^ oddCount T x j < (r : ℝ) * (2 : ℝ) ^ j := by
    exact_mod_cast hcoef
  have hcontra : (r : ℝ) * ((2 : ℝ) ^ j * (x : ℝ)) < (r : ℝ) * ((x : ℝ) * (3 : ℝ) ^ oddCount T x j * (((r : ℝ) + 1) / (r : ℝ))) :=
    mul_lt_mul_of_pos_left h2j_lt hr_pos
  have hsimp : (r : ℝ) * ((x : ℝ) * (3 : ℝ) ^ oddCount T x j * (((r : ℝ) + 1) / (r : ℝ))) =
      (x : ℝ) * (((r : ℝ) + 1) * (3 : ℝ) ^ oddCount T x j) := by
    field_simp [hr_pos.ne']
  rw [hsimp] at hcontra
  have hcontra2 : (x : ℝ) * (((r : ℝ) + 1) * (3 : ℝ) ^ oddCount T x j) < (x : ℝ) * ((r : ℝ) * (2 : ℝ) ^ j) :=
    mul_lt_mul_of_pos_left hcoef_r hx_rpos
  linarith

end Collatz.P
