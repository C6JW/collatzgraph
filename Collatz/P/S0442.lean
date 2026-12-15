import Collatz.S.S0442

namespace Collatz.P

open Collatz

theorem S0442 : Collatz.S.S0442 := by
  classical
  intro h313 h312
  obtain ⟨m, hm, c, hc, X0, hX0⟩ := h312
  let C : ℕ → Prop := fun n => ∃ i j : ℕ, T^[i] n = T^[j] m
  have hC_inv : ∀ n : ℕ, 0 < n → (C n ↔ C (T n)) := by
    intro n _
    constructor
    · rintro ⟨i, j, hij⟩
      cases i with
      | zero =>
        refine ⟨0, j + 1, ?_⟩
        simp only [Function.iterate_zero_apply] at hij ⊢
        rw [Function.iterate_succ_apply', ← hij]
      | succ i =>
        refine ⟨i, j, ?_⟩
        rw [Function.iterate_succ_apply] at hij
        exact hij
    · rintro ⟨i, j, hij⟩
      refine ⟨i + 1, j, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hij
  rcases h313 C hC_inv with hzero | hone
  · exfalso
    obtain ⟨X1, hX1⟩ := hzero (c / 2) (by linarith)
    let x := max X0 (max X1 1)
    have hx0 : X0 ≤ x := le_max_left _ _
    have hx1 : X1 ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
    have hx_ge1 : 1 ≤ x := le_trans (le_max_right _ _) (le_max_right _ _)
    have hlo := hX0 x hx0
    have hhi := hX1 x hx1
    have hH_pos : (0 : ℝ) < ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n := by
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 x := Finset.mem_Icc.mpr ⟨le_rfl, hx_ge1⟩
      have hle : (1 : ℝ) / (1 : ℕ) ≤ ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n :=
        Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / n) (fun n _ => by positivity) h1_mem
      simp only [Nat.cast_one, div_one] at hle
      linarith
    nlinarith
  · refine ⟨m, hm, fun ε hε => ?_⟩
    obtain ⟨X, hX⟩ := hone ε hε
    refine ⟨X, fun x hx => ?_⟩
    have hsum :
        (∑ n ∈ Finset.Icc 1 x, if C n then (0 : ℝ) else (1 : ℝ) / n) =
        (∑ n ∈ Finset.Icc 1 x, if ¬ C n then (1 : ℝ) / n else 0) := by
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> tauto
    rw [hsum]
    exact hX x hx

end Collatz.P
