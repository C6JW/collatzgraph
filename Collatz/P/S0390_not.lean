import Collatz.S.S0390
import Mathlib.Tactic

namespace Collatz.P

open Collatz.D.CarryLessGeneral

private lemma clg9_1 : CLG 9 1 = 4 := by decide
private lemma clg9_4 : CLG 9 4 = 2 := by decide
private lemma clg9_2 : CLG 9 2 = 1 := by decide

private lemma clg9_iter_three : (CLG 9)^[3] 1 = 1 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, clg9_1, clg9_4, clg9_2]

private lemma clg9_iter_mul_three (k : ℕ) : (CLG 9)^[3 * k] 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 + 3 * k by ring, Function.iterate_add_apply, ih, clg9_iter_three]

private lemma clg9_iter_mod (i : ℕ) : (CLG 9)^[i] 1 = (CLG 9)^[i % 3] 1 := by
  have h : i = i % 3 + 3 * (i / 3) := by omega
  conv_lhs => rw [h]
  rw [Function.iterate_add_apply, clg9_iter_mul_three]

private lemma clg9_odd_iff (i : ℕ) : (CLG 9)^[i] 1 % 2 = 1 ↔ i % 3 = 0 := by
  rw [clg9_iter_mod]
  have hlt : i % 3 < 3 := Nat.mod_lt i (by decide)
  interval_cases (i % 3) <;> decide

private lemma card_filter_mod3_aux (u : ℕ) :
    ((Finset.range (3 * u)).filter (fun i => i % 3 = 0)).card = u := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h1 : 3 * (u + 1) = 3 * u + 3 := by ring
    rw [h1, Finset.range_add_one, Finset.range_add_one, Finset.range_add_one]
    simp only [Finset.filter_insert]
    have h0 : (3 * u) % 3 = 0 := by omega
    have h1' : ¬ ((3 * u + 1) % 3 = 0) := by omega
    have h2' : ¬ ((3 * u + 2) % 3 = 0) := by omega
    simp only [h0, h1', h2', ↓reduceIte]
    rw [Finset.card_insert_of_notMem]
    · omega
    · simp only [Finset.mem_filter, Finset.mem_range]
      omega

private lemma card_filter_mod3 (u : ℕ) :
    ((Finset.range (3 * u)).filter (fun i => (CLG 9)^[i] 1 % 2 = 1)).card = u := by
  have hcongr : (Finset.range (3 * u)).filter (fun i => (CLG 9)^[i] 1 % 2 = 1) =
      (Finset.range (3 * u)).filter (fun i => i % 3 = 0) :=
    Finset.filter_congr (fun i _ => clg9_odd_iff i)
  rw [hcongr]
  exact card_filter_mod3_aux u

theorem S0390_not : ¬ Collatz.S.S0390 := by
  intro h
  obtain ⟨U, hU⟩ := h 9 (by decide) (by decide)
  let u := 2 * U + 1
  have hle := hU 1 (3 * u) 0 u (by decide) (by omega)
    (clg9_iter_mul_three u)
    (by simp [card_filter_mod3 u])
    (by omega)
  omega

end Collatz.P
