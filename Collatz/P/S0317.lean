import Collatz.S.S0317

namespace Collatz.P.S0317Aux

open Collatz

private lemma reaches_one_inv (n : ℕ) (_hn : 0 < n) :
    Reaches T n 1 ↔ Reaches T (T n) 1 := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp at hk
      subst hk
      refine ⟨1, ?_⟩
      decide
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

private lemma H_pos {x : ℕ} (hx : 1 ≤ x) : 0 < ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 x := Finset.mem_Icc.mpr ⟨le_refl 1, hx⟩
  have hle : (1 : ℝ) / (1 : ℕ) ≤ ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n :=
    Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / n) (fun _ _ => by positivity) h1
  linarith

end Collatz.P.S0317Aux

open Classical in
theorem Collatz.P.S0317 : Collatz.S.S0317 := by
  intro h314 h313
  rcases h313 (fun n => Collatz.Reaches Collatz.T n 1) Collatz.P.S0317Aux.reaches_one_inv with
    hzero | hone
  · exfalso
    obtain ⟨c, hc, X1, hX1⟩ := h314
    obtain ⟨X2, hX2⟩ := hzero (c / 2) (by linarith)
    let x := max X1 (max X2 1)
    have hx1 : X1 ≤ x := le_max_left _ _
    have hx2 : X2 ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
    have hx_pos : 1 ≤ x := le_trans (le_max_right _ _) (le_max_right _ _)
    have hlo := hX1 x hx1
    have hhi := hX2 x hx2
    have hH : 0 < ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n := Collatz.P.S0317Aux.H_pos hx_pos
    nlinarith
  · exact hone
