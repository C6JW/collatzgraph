import Collatz.S.S0085
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.P.S0085Aux

private noncomputable def gap (k a : ℕ) : ℝ := k * Real.log 2 - a * Real.log 3

private theorem gap_pos {k a : ℕ} (h : 3 ^ a < 2 ^ k) : 0 < gap k a := by
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ a)
    (show (3 : ℝ) ^ a < 2 ^ k by exact_mod_cast h)
  simpa [gap, Real.log_pow] using sub_pos.mpr hlog

private theorem gap_nonpos {k a : ℕ} (h : 2 ^ k ≤ 3 ^ a) : gap k a ≤ 0 := by
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k)
    (show (2 : ℝ) ^ k ≤ 3 ^ a by exact_mod_cast h)
  simpa [gap, Real.log_pow] using sub_nonpos.mpr hlog

end Collatz.P.S0085Aux

open Collatz.P.S0085Aux in
theorem Collatz.P.S0085 : Collatz.S.S0085 := by
  intro k₁ a₁ k₂ a₂ k a hl hu hdet hg hk
  -- Integer coordinates in the basis formed by the upper and lower endpoints.
  let m : ℤ := (a₁ : ℤ) * k - (k₁ : ℤ) * a
  let t : ℤ := (k₂ : ℤ) * a - (a₂ : ℤ) * k
  have hd : (k₂ : ℤ) * a₁ = (k₁ : ℤ) * a₂ + 1 := by exact_mod_cast hdet
  have ek : (k₂ : ℤ) * m + (k₁ : ℤ) * t = k := by
    dsimp [m, t]
    linear_combination (k : ℤ) * hd
  have ea : (a₂ : ℤ) * m + (a₁ : ℤ) * t = a := by
    dsimp [m, t]
    linear_combination (a : ℤ) * hd
  have ek' : (k₂ : ℝ) * m + (k₁ : ℝ) * t = k := by exact_mod_cast ek
  have ea' : (a₂ : ℝ) * m + (a₁ : ℝ) * t = a := by exact_mod_cast ea
  have es : (m : ℝ) * gap k₂ a₂ + (t : ℝ) * gap k₁ a₁ = gap k a := by
    unfold gap
    linear_combination Real.log 2 * ek' - Real.log 3 * ea'
  have hlo := gap_nonpos hl
  have hup := gap_pos hu
  have hneg : gap k a < 0 := by
    have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < 2 ^ k)
      (show (2 : ℝ) ^ k < 3 ^ a by exact_mod_cast hg)
    simpa [gap, Real.log_pow] using sub_neg.mpr hlog
  have ht : 1 ≤ t := by
    by_contra! ht
    have htn : t ≤ 0 := by omega
    have hk₂ : 0 < k₂ := by
      by_contra! hz
      have : k₂ = 0 := by omega
      simp [this] at hu
    have hm : 0 ≤ m := by
      by_contra! hm
      have h₁ := mul_neg_of_pos_of_neg (show (0 : ℤ) < k₂ by exact_mod_cast hk₂) hm
      have h₂ := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ k₁ by positivity) htn
      omega
    have h₁ := mul_nonneg (show (0 : ℝ) ≤ m by exact_mod_cast hm) hup.le
    have h₂ := mul_nonneg_of_nonpos_of_nonpos (show (t : ℝ) ≤ 0 by exact_mod_cast htn) hlo
    linarith
  have hm : m ≤ 0 := by
    by_contra! hm
    have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (show 0 ≤ (k₂ : ℤ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left ht (show 0 ≤ (k₁ : ℤ) by positivity)
    have hk' : (k : ℤ) < (k₁ : ℤ) + k₂ := by exact_mod_cast hk
    linarith
  have hresult : gap k a ≤ gap k₁ a₁ := by
    have h₁ := mul_nonpos_of_nonpos_of_nonneg (show (m : ℝ) ≤ 0 by exact_mod_cast hm) hup.le
    have h₂ := mul_le_mul_of_nonpos_right (show (1 : ℝ) ≤ t by exact_mod_cast ht) hlo
    linarith
  suffices h : (3 : ℝ) ^ a₁ * 2 ^ k ≤ 3 ^ a * 2 ^ k₁ by exact_mod_cast h
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  unfold gap at hresult
  linarith
