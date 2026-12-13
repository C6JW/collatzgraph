import Collatz.S.S0227
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Collatz.P

private lemma iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : T^[k] n % 2 = 0
    · simp only [T, h, ↓reduceIte]; omega
    · simp only [T, h, ↓reduceIte]; omega

private lemma exp_linearization {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (2 : ℝ) ^ k * (T^[k] n : ℝ) ≤
      (n : ℝ) * (3 : ℝ) ^ (oddCount T n k) *
        Real.exp ((1 / 3 : ℝ) * ∑ i ∈ Finset.range k, (1 : ℝ) / (T^[i] n : ℝ)) := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    set x := T^[k] n with hx_def
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast iter_pos hn k
    rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    have hodd_succ : oddCount T n (k + 1) = oddCount T n k + x % 2 := by
      simp only [oddCount, hx_def]
    rw [hodd_succ, Function.iterate_succ_apply']
    by_cases hpar : x % 2 = 0
    · rw [hpar, add_zero]
      have hT : (2 : ℝ) * (T x : ℝ) = (x : ℝ) := by
        have hnat : 2 * T x = x := by
          simp only [T, hpar, ↓reduceIte]; omega
        exact_mod_cast hnat
      have hexp : (1 : ℝ) ≤ Real.exp ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ))) :=
        Real.one_le_exp (by positivity)
      calc
        (2 : ℝ) ^ (k + 1) * (T x : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ) * (T x : ℝ)) := by ring
        _ = (2 : ℝ) ^ k * (x : ℝ) := by rw [hT]
        _ ≤ (n : ℝ) * (3 : ℝ) ^ (oddCount T n k) *
              Real.exp ((1 / 3 : ℝ) * ∑ i ∈ Finset.range k, (1 : ℝ) / (T^[i] n : ℝ)) := ih
        _ = (n : ℝ) * (3 : ℝ) ^ (oddCount T n k) *
              Real.exp ((1 / 3 : ℝ) * ∑ i ∈ Finset.range k, (1 : ℝ) / (T^[i] n : ℝ)) * 1 := by ring
        _ ≤ (n : ℝ) * (3 : ℝ) ^ (oddCount T n k) *
              Real.exp ((1 / 3 : ℝ) * ∑ i ∈ Finset.range k, (1 : ℝ) / (T^[i] n : ℝ)) *
              Real.exp ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ))) := by
            apply mul_le_mul_of_nonneg_left hexp
            positivity
        _ = _ := by ring
    · have h1 : x % 2 = 1 := by omega
      rw [h1]
      have hT : (2 : ℝ) * (T x : ℝ) = 3 * (x : ℝ) + 1 := by
        have hnat : 2 * T x = 3 * x + 1 := by
          simp only [T, hpar, ↓reduceIte]; omega
        exact_mod_cast hnat
      have hfactor : 3 * (x : ℝ) + 1 ≤
          3 * (x : ℝ) * Real.exp ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ))) := by
        have hadd := Real.add_one_le_exp ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ)))
        have hmul := mul_le_mul_of_nonneg_left hadd (show (0 : ℝ) ≤ 3 * (x : ℝ) by positivity)
        have hsimp : 3 * (x : ℝ) * ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ)) + 1) = 3 * (x : ℝ) + 1 := by
          field_simp
          ring
        linarith
      calc
        (2 : ℝ) ^ (k + 1) * (T x : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ) * (T x : ℝ)) := by ring
        _ = (2 : ℝ) ^ k * (3 * (x : ℝ) + 1) := by rw [hT]
        _ ≤ (2 : ℝ) ^ k * (3 * (x : ℝ) * Real.exp ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ)))) := by
            apply mul_le_mul_of_nonneg_left hfactor
            positivity
        _ = 3 * ((2 : ℝ) ^ k * (x : ℝ)) * Real.exp ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ))) := by ring
        _ ≤ 3 * ((n : ℝ) * (3 : ℝ) ^ (oddCount T n k) *
              Real.exp ((1 / 3 : ℝ) * ∑ i ∈ Finset.range k, (1 : ℝ) / (T^[i] n : ℝ))) *
              Real.exp ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
            exact mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (n : ℝ) * (3 : ℝ) ^ (oddCount T n k + 1) *
              (Real.exp ((1 / 3 : ℝ) * ∑ i ∈ Finset.range k, (1 : ℝ) / (T^[i] n : ℝ)) *
                Real.exp ((1 / 3 : ℝ) * ((1 : ℝ) / (x : ℝ)))) := by
            rw [pow_succ]
            ring

private lemma s0227_aux (E : ℕ) (hE : (480 : ℝ) < (E : ℝ) * Real.log 2)
    (h223 : Collatz.S.S0223) (n t : ℕ) (hn : 0 < n)
    (hlt : 2 ^ E * n * 3 ^ (oddCount T n t) < 2 ^ t) :
    ∃ i j : ℕ, i < j ∧ j ≤ t ∧ T^[i] n = T^[j] n := by
  by_contra hno
  have hdist : ∀ i j : ℕ, i < j → j < t → T^[i] n ≠ T^[j] n := by
    intro i j hij hjt heq
    exact hno ⟨i, j, hij, by omega, heq⟩
  have hfloor : ∀ k : ℕ, k < t → 32 ^ 0 ≤ T^[k] n := fun k _ => iter_pos hn k
  have hsum := h223 n 0 t hdist hfloor
  simp only [pow_zero, mul_one] at hsum
  have hlin := exp_linearization hn t
  have hTt : (1 : ℝ) ≤ (T^[t] n : ℝ) := by exact_mod_cast iter_pos hn t
  have hexp_le : Real.exp ((1 / 3 : ℝ) * ∑ i ∈ Finset.range t, (1 : ℝ) / (T^[i] n : ℝ))
      ≤ Real.exp 480 := by
    apply Real.exp_le_exp.mpr
    linarith
  have hexp_lt : Real.exp 480 < (2 : ℝ) ^ E := by
    have hlog : (480 : ℝ) < Real.log ((2 : ℝ) ^ E) := by
      rw [Real.log_pow]
      exact hE
    calc
      Real.exp 480 < Real.exp (Real.log ((2 : ℝ) ^ E)) := Real.exp_lt_exp.mpr hlog
      _ = (2 : ℝ) ^ E := Real.exp_log (by positivity)
  have hna_pos : (0 : ℝ) < (n : ℝ) * (3 : ℝ) ^ (oddCount T n t) := by positivity
  have h2t_lt : (2 : ℝ) ^ t < (2 : ℝ) ^ E * (n : ℝ) * (3 : ℝ) ^ (oddCount T n t) := by
    calc
      (2 : ℝ) ^ t = (2 : ℝ) ^ t * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ t * (T^[t] n : ℝ) := mul_le_mul_of_nonneg_left hTt (by positivity)
      _ ≤ (n : ℝ) * (3 : ℝ) ^ (oddCount T n t) *
            Real.exp ((1 / 3 : ℝ) * ∑ i ∈ Finset.range t, (1 : ℝ) / (T^[i] n : ℝ)) := hlin
      _ ≤ (n : ℝ) * (3 : ℝ) ^ (oddCount T n t) * Real.exp 480 :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ < (n : ℝ) * (3 : ℝ) ^ (oddCount T n t) * (2 : ℝ) ^ E :=
          mul_lt_mul_of_pos_left hexp_lt hna_pos
      _ = (2 : ℝ) ^ E * (n : ℝ) * (3 : ℝ) ^ (oddCount T n t) := by ring
  have hlt_real : (2 : ℝ) ^ E * (n : ℝ) * (3 : ℝ) ^ (oddCount T n t) < (2 : ℝ) ^ t := by
    exact_mod_cast hlt
  exact lt_asymm h2t_lt hlt_real

theorem S0227 : Collatz.S.S0227 := by
  intro h223 n t hn hlt
  refine s0227_aux 693 ?_ h223 n t hn hlt
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  norm_num
  linarith

end Collatz.P
