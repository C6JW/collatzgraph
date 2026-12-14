import Collatz.S.S0360
import Collatz.P.S0246

namespace Collatz.P.S0360Aux

private lemma step_mul_le {y x : ℕ} (hy : y ≤ x) :
    2 * y ^ (x % 2) * T x ≤ (3 * y + 1) ^ (x % 2) * x := by
  unfold T
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · simp only [h, ite_true, pow_zero, mul_one, one_mul]
    omega
  · simp only [h, one_ne_zero, ite_false, pow_one]
    have h2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
    nlinarith

private lemma iter_mul_le {y : ℕ} : ∀ {k : ℕ}, (∀ i, i < k → y ≤ T^[i] y) →
    2 ^ k * y ^ (oddCount T y k) * T^[k] y ≤ (3 * y + 1) ^ (oddCount T y k) * y
  | 0, _ => by simp [oddCount]
  | k + 1, h => by
    have ih := iter_mul_le (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hk : y ≤ T^[k] y := h k (Nat.lt_succ_self k)
    have hstep := step_mul_le hk
    rw [Function.iterate_succ_apply', oddCount, pow_succ, pow_add, pow_add]
    set a := oddCount T y k
    set b := T^[k] y % 2
    calc
      2 ^ k * 2 * (y ^ a * y ^ b) * T (T^[k] y)
          = (2 ^ k * y ^ a) * (2 * y ^ b * T (T^[k] y)) := by ring
      _ ≤ (2 ^ k * y ^ a) * ((3 * y + 1) ^ b * T^[k] y) :=
          Nat.mul_le_mul_left _ hstep
      _ = (3 * y + 1) ^ b * (2 ^ k * y ^ a * T^[k] y) := by ring
      _ ≤ (3 * y + 1) ^ b * ((3 * y + 1) ^ a * y) :=
          Nat.mul_le_mul_left _ ih
      _ = (3 * y + 1) ^ a * (3 * y + 1) ^ b * y := by ring

end Collatz.P.S0360Aux

open Collatz.P.S0360Aux in
theorem Collatz.P.S0360 : Collatz.S.S0360 := by
  intro y j hy hj hdrop hstay
  have h3lt : 3 ^ oddCount T y j < 2 ^ j := by
    have hlow := pow_oddCount_mul_le y j
    have hmul : 2 ^ j * T^[j] y < 2 ^ j * y :=
      Nat.mul_lt_mul_of_pos_left hdrop (by positivity)
    exact Nat.lt_of_mul_lt_mul_right (hlow.trans_lt hmul)
  have hfirst : Collatz.P.S0246Aux.First y j := by
    refine ⟨h3lt, ?_⟩
    by_contra! hex
    classical
    have hEx : ∃ m, 3 ^ oddCount T y m < 2 ^ m := ⟨j, h3lt⟩
    let k := Nat.find hEx
    have hk_spec : 3 ^ oddCount T y k < 2 ^ k := Nat.find_spec hEx
    have hk_min : ∀ i, i < k → 2 ^ i ≤ 3 ^ oddCount T y i := fun i hi =>
      Nat.le_of_not_lt (Nat.find_min hEx hi)
    obtain ⟨i₀, hi₀j, hi₀lt⟩ := hex
    have hk_le_i₀ : k ≤ i₀ := Nat.find_min' hEx hi₀lt
    have hk_lt_j : k < j := lt_of_le_of_lt hk_le_i₀ hi₀j
    have hS0246 := Collatz.P.S0246 y k hy (by omega) hk_spec hk_min
    have hprod := iter_mul_le (k := k) (fun i hi => hstay i (lt_trans hi hk_lt_j))
    have hlt : 2 ^ k * y ^ oddCount T y k * T^[k] y < 2 ^ k * y ^ oddCount T y k * y :=
      calc
        2 ^ k * y ^ oddCount T y k * T^[k] y
            ≤ (3 * y + 1) ^ oddCount T y k * y := hprod
        _ < 2 ^ k * y ^ oddCount T y k * y :=
            Nat.mul_lt_mul_of_pos_right hS0246 (by omega)
    have hTk_lt : T^[k] y < y := Nat.lt_of_mul_lt_mul_left hlt
    exact (hstay k hk_lt_j).not_gt hTk_lt
  have hmargin := Collatz.P.S0246Aux.main hy (by omega) hfirst
  unfold Collatz.P.S0246Aux.Margin at hmargin
  have hprod := iter_mul_le (k := j) hstay
  set a := oddCount T y j
  have hlt : (2 ^ j * y ^ a) * (3000000 * T^[j] y) < (2 ^ j * y ^ a) * (2999999 * y) :=
    calc
      (2 ^ j * y ^ a) * (3000000 * T^[j] y)
          = 3000000 * (2 ^ j * y ^ a * T^[j] y) := by ring
      _ ≤ 3000000 * ((3 * y + 1) ^ a * y) := Nat.mul_le_mul_left _ hprod
      _ = 3000000 * (3 * y + 1) ^ a * y := by ring
      _ < 2999999 * 2 ^ j * y ^ a * y := Nat.mul_lt_mul_of_pos_right hmargin (by omega)
      _ = (2 ^ j * y ^ a) * (2999999 * y) := by ring
  exact Nat.lt_of_mul_lt_mul_left hlt
