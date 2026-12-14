import Collatz.S.S0318

namespace Collatz.P.S0318Aux

open Collatz

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos ih

private lemma inv_iter {A : ℕ → Prop} (hA : ∀ n, 0 < n → (A n ↔ A (T n)))
    {n : ℕ} (hn : 0 < n) (k : ℕ) : A n ↔ A (T^[k] n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hA (T^[k] n) (T_iter_pos hn k))

private lemma H_nonneg (x : ℕ) : 0 ≤ ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n :=
  Finset.sum_nonneg (fun _ _ => by positivity)

end Collatz.P.S0318Aux

open Classical in
theorem Collatz.P.S0318 : Collatz.S.S0318 := by
  intro hG A hA
  have hiff : ∀ n, 0 < n → (A n ↔ A 1) := by
    intro n hn
    obtain ⟨k, hk⟩ := hG n hn
    rw [Collatz.P.S0318Aux.inv_iter hA hn k, hk]
  by_cases h1 : A 1
  · right
    intro ε hε
    refine ⟨1, fun x _ => ?_⟩
    have hzero : ∑ n ∈ Finset.Icc 1 x, (if ¬ A n then (1 : ℝ) / n else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hn1 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hAn : A n := (hiff n hn1).mpr h1
      simp [hAn]
    rw [hzero]
    exact mul_nonneg (le_of_lt hε) (Collatz.P.S0318Aux.H_nonneg x)
  · left
    intro ε hε
    refine ⟨1, fun x _ => ?_⟩
    have hzero : ∑ n ∈ Finset.Icc 1 x, (if A n then (1 : ℝ) / n else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hn1 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hAn : ¬ A n := fun h => h1 ((hiff n hn1).mp h)
      simp [hAn]
    rw [hzero]
    exact mul_nonneg (le_of_lt hε) (Collatz.P.S0318Aux.H_nonneg x)
