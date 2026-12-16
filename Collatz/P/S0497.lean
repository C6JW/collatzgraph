import Collatz.S.S0497

namespace Collatz.P.S0497Aux

open Collatz

lemma oddCount_add (m i d : ℕ) :
    oddCount T m (i + d) = oddCount T m i + oddCount T (T^[i] m) d := by
  induction d with
  | zero => simp [oddCount]
  | succ d ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih]
    have hiter : T^[i + d] m = T^[d] (T^[i] m) := by
      rw [Nat.add_comm i d, Function.iterate_add_apply]
    rw [hiter]
    omega

end Collatz.P.S0497Aux

open Collatz Collatz.P.S0497Aux in
theorem Collatz.P.S0497 : Collatz.S.S0497 := by
  classical
  intro h424 h360 h022 m i j hm hmin hij hji hi_rec hj_rec
  set y : ℕ := T^[i] m
  set d : ℕ := j - i
  have hy_ge : 64 ≤ y := hm.trans (hmin i)
  have hd_le : d ≤ 100000 := by omega
  have hj_eq : j = i + d := by omega
  have h3lt : 3 ^ oddCount T y d < 2 ^ d := by
    have hrec := hj_rec i hij
    rw [hj_eq, oddCount_add, pow_add, pow_add] at hrec
    have hmul : (2 ^ i * 3 ^ oddCount T m i) * 3 ^ oddCount T y d <
        (2 ^ i * 3 ^ oddCount T m i) * 2 ^ d := by
      linarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨k, hk_le, hk_lt⟩ := h022 y d (by omega) hd_le h3lt
  have hex : ∃ k', T^[k'] y < y := ⟨k, hk_lt⟩
  let k0 : ℕ := Nat.find hex
  have hk0_lt : T^[k0] y < y := Nat.find_spec hex
  have hk0_le_k : k0 ≤ k := Nat.find_min' hex hk_lt
  have hk0_stay : ∀ r, r < k0 → y ≤ T^[r] y := fun r hr => not_lt.mp (Nat.find_min hex hr)
  have hdrop : 3000000 * T^[k0] y < 2999999 * y :=
    h360 y k0 hy_ge (hk0_le_k.trans (hk_le.trans hd_le)) hk0_lt hk0_stay
  have hm_le_Tk0 : m ≤ T^[k0] y := by
    have : T^[k0] y = T^[k0 + i] m := (Function.iterate_add_apply T k0 i m).symm
    rw [this]
    exact hmin (k0 + i)
  by_cases hi0 : i = 0
  · subst hi0
    simp only [y, Function.iterate_zero, id_eq] at hdrop hm_le_Tk0
    omega
  · have hnear : 4 * y < 4 * m + i := h424 m i (by omega) hi_rec
    omega
