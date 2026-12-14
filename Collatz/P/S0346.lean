import Collatz.S.S0346
import Collatz.P.S0225

namespace Collatz.P

theorem S0346 : Collatz.S.S0346 := by
  intro n hn hunb Y hY
  have hu : ¬Loop.BoundedOrbit n := by
    rintro ⟨B, hB⟩
    obtain ⟨j, hj⟩ := hunb B
    exact absurd (hB j) (not_le.mpr hj)
  by_contra hno
  let s := Finset.Ico (Y + 1) (2 * Y + 1)
  have hmiss : ∀ X ∈ s, n < X ∧ Collatz.P.S0225Aux.Scales.miss n X := by
    intro X hX
    have hmem := Finset.mem_Ico.mp hX
    refine ⟨by omega, ?_⟩
    intro i hXi h3X hgood
    apply hno
    exact ⟨i, by omega, by omega, hgood⟩
  have hle : ∑ X ∈ s, Collatz.P.S0225Aux.Scales.toll X ≤ 1879 / 3000 :=
    Collatz.P.S0225Aux.Scales.logarithmic hn hu hmiss
  have hsum : ∑ X ∈ s, Collatz.P.S0225Aux.Scales.toll X = Real.log ((2 * Y : ℕ) : ℝ) - Real.log (Y : ℝ) :=
    Collatz.P.S0225Aux.Scales.toll_sum (by omega : Y ≤ 2 * Y)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (lt_of_lt_of_le hn hY)
  have hlog2 : Real.log ((2 * Y : ℕ) : ℝ) - Real.log (Y : ℝ) = Real.log 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hYpos.ne', add_sub_cancel_right]
  linarith [Real.log_two_gt_d9]

end Collatz.P
