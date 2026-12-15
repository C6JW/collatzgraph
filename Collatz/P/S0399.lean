import Collatz.S.S0399
import Collatz.P.S0287

open Collatz

theorem Collatz.P.S0399 : Collatz.S.S0399 := by
  intro h397 p k hp hk hper _hnot1
  obtain ⟨m, hm3, hpm⟩ := Collatz.P.S0287Aux.unit_ahead p hp
  have hm_pos : 0 < m := by omega
  have hm_ndvd : ¬ 3 ∣ m := by omega
  obtain ⟨C0, hC0_pos, hC0⟩ := h397 m hm_pos hm_ndvd
  have hmp : Reaches T m p := by
    obtain ⟨j, hj⟩ := hpm
    have hkj : j ≤ k * j := Nat.le_mul_of_pos_left j hk
    refine ⟨k * j - j, ?_⟩
    rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hkj, Function.iterate_mul]
    exact Function.iterate_fixed hper j
  refine ⟨C0 + m, by omega, fun x hpx => ?_⟩
  let D := {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n p}
  have hD_fin : D.Finite := (Set.finite_Iic x).subset (fun _ hn => hn.2.1)
  by_cases hmx : m ≤ x
  · have hsub : {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n m} ⊆ D := by
      intro n ⟨hn0, hnx, hnm⟩
      exact ⟨hn0, hnx, Collatz.Loop.reaches_trans hnm hmp⟩
    have hcard : Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n m} ≤ D.ncard :=
      Set.ncard_le_ncard hsub hD_fin
    have h1 := hC0 x hmx
    calc
      x ≤ C0 * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n m}) ^ 3 := h1
      _ ≤ (C0 + m) * D.ncard ^ 3 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hcard 3)
  · have hD_pos : 0 < D.ncard :=
      (Set.ncard_pos hD_fin).mpr ⟨p, hp, hpx, ⟨0, rfl⟩⟩
    have hpow : 1 ≤ D.ncard ^ 3 := Nat.one_le_pow 3 _ hD_pos
    calc
      x ≤ m := by omega
      _ ≤ C0 + m := by omega
      _ = (C0 + m) * 1 := (Nat.mul_one _).symm
      _ ≤ (C0 + m) * D.ncard ^ 3 := Nat.mul_le_mul_left _ hpow
