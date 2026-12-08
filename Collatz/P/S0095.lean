import Collatz.S.S0095
import Collatz.Known.Sol.T003

namespace Collatz.P.S0095Aux

open Collatz

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T; split_ifs <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos ih

private lemma T_iter_one (k : ℕ) : T^[k] 1 = 1 ∨ T^[k] 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · rw [h]; right; rfl
    · rw [h]; left; rfl

private lemma T_iter_mul_period {x p : ℕ} (hper : T^[p] x = x) (r : ℕ) : T^[r * p] x = x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hper]

end Collatz.P.S0095Aux

open Classical in
theorem Collatz.P.S0095 : Collatz.S.S0095 := by
  intro h01 x p hx hp hper
  have hex : ∃ y, ∃ t, Collatz.T^[t] x = y := ⟨x, 0, rfl⟩
  set m := Nat.find hex
  have hspec : ∃ t, Collatz.T^[t] x = m := Nat.find_spec hex
  obtain ⟨t0, ht0⟩ := hspec
  have hmin : ∀ t, m ≤ Collatz.T^[t] x := fun t => Nat.find_min' hex ⟨t, rfl⟩
  have hm_pos : 0 < m := ht0 ▸ Collatz.P.S0095Aux.T_iter_pos hx t0
  have hper_m : Collatz.T^[p] m = m := by
    rw [← ht0, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
  have hmin_m : ∀ j, m ≤ Collatz.T^[j] m := fun j => by
    (conv_rhs => rw [← ht0, ← Function.iterate_add_apply]); exact hmin (j + t0)
  by_cases hm1 : m = 1
  · have hmul : Collatz.T^[t0 * p] x = x := Collatz.P.S0095Aux.T_iter_mul_period hper t0
    have hle : t0 ≤ t0 * p := Nat.le_mul_of_pos_right t0 hp
    have hx_eq : x = Collatz.T^[t0 * p - t0] 1 := by
      rw [← hm1, ← ht0, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hmul]
    rw [hx_eq]
    exact Collatz.P.S0095Aux.T_iter_one _
  · have h3lt : 3 ^ Collatz.oddCount Collatz.T m p < 2 ^ p :=
      ((Collatz.Loop.T003_proved.2 m p hm_pos hp).mp hper_m).1
    obtain ⟨j, _, hj⟩ := h01 m p (by omega) h3lt
    exact absurd hj (Nat.not_lt.mpr (hmin_m j))
