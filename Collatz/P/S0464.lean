import Collatz.S.S0464

namespace Collatz.P

open Collatz Collatz.D.CarryLessFamily

theorem S0464 : Collatz.S.S0464 := by
  rintro ⟨C, hC⟩ β hβ
  set α : ℝ := min 1 (β - 1)
  have hα_pos : 0 < α := lt_min zero_lt_one (sub_pos.mpr hβ)
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hα_leβ : α ≤ β - 1 := min_le_right _ _
  refine ⟨(C : ℝ) / α, ?_⟩
  intro x k hx
  set m : ℕ :=
    ((Finset.range k).filter
      (fun i => CL5^[i] x % 2 = 0 ∧ CL5^[i + 1] x % 2 = 1)).card
  have hnat : 2 ^ oddCount CL5 x k ≤ (x + 1) ^ (C * (m + 1)) := hC x k
  have hreal : ((2 : ℝ) ^ oddCount CL5 x k) ≤ ((x : ℝ) + 1) ^ (C * (m + 1)) := by
    exact_mod_cast hnat
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ oddCount CL5 x k := by positivity
  have hlog :
      Real.logb 2 ((2 : ℝ) ^ oddCount CL5 x k) ≤
        Real.logb 2 (((x : ℝ) + 1) ^ (C * (m + 1))) :=
    Real.logb_le_logb_of_le one_lt_two h2pos hreal
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  have hbern : 1 + (m : ℝ) * (β - 1) ≤ β ^ m := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ β - 1 by linarith) m
    simpa [add_sub_cancel] using h
  have hlin : ((m : ℝ) + 1) * α ≤ β ^ m := by
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hmul : (m : ℝ) * α ≤ (m : ℝ) * (β - 1) := mul_le_mul_of_nonneg_left hα_leβ hm_nn
    linarith
  have hm_bound : ((C * (m + 1) : ℕ) : ℝ) ≤ ((C : ℝ) / α) * β ^ m := by
    push_cast
    have h1 : ((m : ℝ) + 1) ≤ β ^ m / α := (le_div_iff₀ hα_pos).mpr hlin
    have h2 : (C : ℝ) * ((m : ℝ) + 1) ≤ (C : ℝ) * (β ^ m / α) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg C)
    linarith [show (C : ℝ) * (β ^ m / α) = (C : ℝ) / α * β ^ m by ring]
  have hx2 : (1 : ℝ) ≤ (x : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    linarith
  have hlog_nn : 0 ≤ Real.logb 2 ((x : ℝ) + 1) :=
    Real.logb_nonneg one_lt_two hx2
  exact hlog.trans (mul_le_mul_of_nonneg_right hm_bound hlog_nn)

end Collatz.P
