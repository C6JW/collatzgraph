import Collatz.S.S0309

namespace Collatz.P.S0309Aux

open Collatz

private def val (x : ℕ) : ℕ := if x % 2 = 1 then x + 1 else x

private def sw (n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card

private lemma sw_zero (n : ℕ) : sw n 0 = 0 := rfl

private lemma sw_succ (n k : ℕ) :
    sw n (k + 1) = sw n k + if (T^[k] n % 2 = 0 ∧ T^[k + 1] n % 2 = 1) then 1 else 0 := by
  unfold sw
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => by have := (Finset.mem_filter.mp hm).1; simp at this)]
  · simp

private lemma T_iter_succ (n k : ℕ) : T^[k + 1] n = T (T^[k] n) :=
  Function.iterate_succ_apply' T k n

private lemma step_inv (n k : ℕ) (hn : 1 ≤ n) (hstay : ∀ j, j ≤ k → n ≤ T^[j] n) :
    2 ^ k * val (T^[k] n) * n ^ (sw n k + 1) ≤
      3 ^ (oddCount T n k) * (n + 1) ^ (sw n k + 1) * n := by
  induction k with
  | zero =>
    rw [sw_zero]
    dsimp [oddCount, val]
    split_ifs <;> nlinarith
  | succ k ih =>
    have hstay_k : ∀ j, j ≤ k → n ≤ T^[j] n := fun j hj => hstay j (by omega)
    have ih' := ih hstay_k
    have hy_ge : n ≤ T^[k + 1] n := hstay (k + 1) (le_refl _)
    have hsucc : T^[k + 1] n = T (T^[k] n) := T_iter_succ n k
    set x := T^[k] n
    set y := T^[k + 1] n
    have hodd_step : oddCount T n (k + 1) = oddCount T n k + x % 2 := rfl
    have hsw_step : sw n (k + 1) = sw n k + if (x % 2 = 0 ∧ y % 2 = 1) then 1 else 0 :=
      sw_succ n k
    by_cases hx : x % 2 = 0
    · have hy_eq : y = x / 2 := by
        rw [hsucc]; simp [T, hx]
      have h2y : 2 * y = x := by omega
      have hval_x : val x = x := by unfold val; simp [hx]
      have ha : oddCount T n (k + 1) = oddCount T n k := by rw [hodd_step, hx, add_zero]
      by_cases hy : y % 2 = 1
      · have hval_y : val y = y + 1 := by unfold val; simp [hy]
        have hm : sw n (k + 1) = sw n k + 1 := by
          rw [hsw_step, ite_eq_left_iff.mpr (fun h => absurd ⟨hx, hy⟩ h)]
        have hstep : 2 * val y * n ≤ val x * (n + 1) := by
          rw [hval_y, hval_x]
          nlinarith
        rw [ha, hm]
        calc 2 ^ (k + 1) * val y * n ^ (sw n k + 1 + 1)
            = 2 ^ k * (2 * val y * n) * n ^ (sw n k + 1) := by ring
          _ ≤ 2 ^ k * (val x * (n + 1)) * n ^ (sw n k + 1) := by gcongr
          _ = (2 ^ k * val x * n ^ (sw n k + 1)) * (n + 1) := by ring
          _ ≤ (3 ^ oddCount T n k * (n + 1) ^ (sw n k + 1) * n) * (n + 1) := by gcongr
          _ = 3 ^ oddCount T n k * (n + 1) ^ (sw n k + 1 + 1) * n := by ring
      · have hval_y : val y = y := by unfold val; simp [hy]
        have hm : sw n (k + 1) = sw n k := by
          rw [hsw_step, ite_eq_right_iff.mpr (fun h => absurd h.2 hy), add_zero]
        rw [ha, hm, hval_y]
        have hval_x' : 2 * y = val x := by rw [hval_x, h2y]
        calc 2 ^ (k + 1) * y * n ^ (sw n k + 1)
            = 2 ^ k * (2 * y) * n ^ (sw n k + 1) := by ring
          _ = 2 ^ k * val x * n ^ (sw n k + 1) := by rw [hval_x']
          _ ≤ 3 ^ oddCount T n k * (n + 1) ^ (sw n k + 1) * n := ih'
    · have hx1 : x % 2 = 1 := by omega
      have hy_eq : y = (3 * x + 1) / 2 := by
        rw [hsucc]; simp [T, hx]
      have h2y1 : 2 * (y + 1) = 3 * (x + 1) := by omega
      have hval_x : val x = x + 1 := by unfold val; simp [hx1]
      have hval_y_le : val y ≤ y + 1 := by
        unfold val; split_ifs <;> omega
      have ha : oddCount T n (k + 1) = oddCount T n k + 1 := by rw [hodd_step, hx1]
      have hm : sw n (k + 1) = sw n k := by
        rw [hsw_step, ite_eq_right_iff.mpr (fun h => absurd h.1 hx), add_zero]
      rw [ha, hm]
      calc 2 ^ (k + 1) * val y * n ^ (sw n k + 1)
          = 2 ^ k * (2 * val y) * n ^ (sw n k + 1) := by ring
        _ ≤ 2 ^ k * (2 * (y + 1)) * n ^ (sw n k + 1) := by gcongr
        _ = 2 ^ k * (3 * val x) * n ^ (sw n k + 1) := by rw [h2y1, hval_x]
        _ = 3 * (2 ^ k * val x * n ^ (sw n k + 1)) := by ring
        _ ≤ 3 * (3 ^ oddCount T n k * (n + 1) ^ (sw n k + 1) * n) := by gcongr
        _ = 3 ^ (oddCount T n k + 1) * (n + 1) ^ (sw n k + 1) * n := by ring

end Collatz.P.S0309Aux

theorem Collatz.P.S0309 : Collatz.S.S0309 := by
  intro n k hn hstay
  have hinv := Collatz.P.S0309Aux.step_inv n k hn hstay
  have hge : n ≤ Collatz.P.S0309Aux.val (Collatz.T^[k] n) := by
    have hk := hstay k (le_refl _)
    unfold Collatz.P.S0309Aux.val
    split_ifs <;> omega
  have hmul : (2 ^ k * n ^ (Collatz.P.S0309Aux.sw n k + 1)) * n ≤
      (3 ^ Collatz.oddCount Collatz.T n k * (n + 1) ^ (Collatz.P.S0309Aux.sw n k + 1)) * n := by
    calc (2 ^ k * n ^ (Collatz.P.S0309Aux.sw n k + 1)) * n
        = 2 ^ k * n * n ^ (Collatz.P.S0309Aux.sw n k + 1) := by ring
      _ ≤ 2 ^ k * Collatz.P.S0309Aux.val (Collatz.T^[k] n) *
          n ^ (Collatz.P.S0309Aux.sw n k + 1) := by gcongr
      _ ≤ 3 ^ Collatz.oddCount Collatz.T n k *
          (n + 1) ^ (Collatz.P.S0309Aux.sw n k + 1) * n := hinv
  exact Nat.le_of_mul_le_mul_right hmul (by omega)
