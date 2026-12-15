import Collatz.S.S0441

namespace Collatz.P

open Collatz

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 0 < n) : ∀ k : ℕ, 0 < T^[k] n
  | 0 => hn
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact T_pos (T_iter_pos hn k)

private lemma invariant_iter {A : ℕ → Prop} (hA : ∀ n, 0 < n → (A n ↔ A (T n)))
    {n : ℕ} (hn : 0 < n) : ∀ k : ℕ, A n ↔ A (T^[k] n)
  | 0 => Iff.rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (invariant_iter hA hn k).trans (hA _ (T_iter_pos hn k))

theorem S0441 : Collatz.S.S0441 := by
  classical
  intro h438 A hA
  obtain ⟨m, hm, hcomp⟩ := h438
  have hmerge : ∀ n : ℕ, 0 < n → (∃ i j : ℕ, T^[i] n = T^[j] m) → (A n ↔ A m) := by
    intro n hn ⟨i, j, hij⟩
    have h1 := invariant_iter hA hn i
    have h2 := invariant_iter hA hm j
    rw [hij] at h1
    exact h1.trans h2.symm
  by_cases hAm : A m
  · right
    intro ε hε
    obtain ⟨X, hX⟩ := hcomp ε hε
    refine ⟨X, fun x hx => ?_⟩
    refine le_trans ?_ (hX x hx)
    apply Finset.sum_le_sum
    intro n hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    by_cases hAn : A n
    · simp only [hAn, not_true_eq_false, ↓reduceIte]
      split_ifs <;> positivity
    · by_cases hCn : ∃ i j : ℕ, T^[i] n = T^[j] m
      · exfalso; exact hAn ((hmerge n hn_pos hCn).mpr hAm)
      · simp [hAn, hCn]
  · left
    intro ε hε
    obtain ⟨X, hX⟩ := hcomp ε hε
    refine ⟨X, fun x hx => ?_⟩
    refine le_trans ?_ (hX x hx)
    apply Finset.sum_le_sum
    intro n hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    split_ifs with h1 h2
    · exfalso; exact hAm ((hmerge n hn_pos h2).mp h1)
    · exact le_rfl
    · exact le_rfl
    · positivity

end Collatz.P
