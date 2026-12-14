import Collatz.S.S0333
import Collatz.P.S0219

namespace Collatz.P.S0333Aux

open Collatz.P.S0219Aux

theorem main : Collatz.S.S0333 := by
  obtain ⟨W, hW, hpre⟩ := prefix_bound
  have hWpos : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hr0 : 0 < ratio := by unfold ratio; norm_num
  have hr1 : ratio < 1 := by unfold ratio; norm_num
  refine ⟨ratio ^ ((1 : ℝ) / W) * delta, ratio⁻¹, ?_, ?_, ?_⟩
  · exact mul_pos (Real.rpow_pos_of_pos hr0 _) dpos
  · exact mul_lt_of_lt_one_left dpos (Real.rpow_lt_one hr0.le hr1 (by positivity))
  · intro x k hx
    have h1 := hpre x hx k
    set N := switches x k + 1
    have hH : 0 ≤ H x := by linarith [hmin hx]
    have hdiv : (N : ℝ) / W ≤ ((N / W + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hWpos]
      have hnat : N ≤ (N / W + 1) * W := by
        have := Nat.div_add_mod N W
        have := Nat.mod_lt N (show 0 < W by omega)
        nlinarith
      exact_mod_cast hnat
    have hpow : ratio ^ (N / W + 1) ≤ (ratio ^ ((1 : ℝ) / W)) ^ N := by
      rw [← Real.rpow_natCast ratio (N / W + 1), ← Real.rpow_natCast _ N,
        ← Real.rpow_mul hr0.le, show (1 : ℝ) / W * N = (N : ℝ) / W by ring]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le hdiv
    have hcoeff : ratio ^ (N / W) * delta ^ N ≤
        ratio⁻¹ * (ratio ^ ((1 : ℝ) / W) * delta) ^ N := by
      rw [mul_pow, ← mul_assoc]
      have hle : ratio ^ (N / W) ≤ ratio⁻¹ * (ratio ^ ((1 : ℝ) / W)) ^ N := by
        rw [le_inv_mul_iff₀ hr0, ← pow_succ']
        exact hpow
      exact mul_le_mul_of_nonneg_right hle (pow_nonneg dpos.le N)
    have h2 : (ratio ^ (N / W) * delta ^ N - 1) * H x ≤
        (ratio⁻¹ * (ratio ^ ((1 : ℝ) / W) * delta) ^ N - 1) * H x :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hcoeff 1) hH
    exact h1.trans h2

end Collatz.P.S0333Aux

theorem Collatz.P.S0333 : Collatz.S.S0333 := Collatz.P.S0333Aux.main
