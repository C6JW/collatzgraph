import Collatz.S.S0437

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

theorem S0437 : Collatz.S.S0437 := by
  classical
  intro hG A hA
  have hconst : ∀ n : ℕ, 0 < n → (A n ↔ A 1) := by
    intro n hn
    obtain ⟨k, hk⟩ := hG n hn
    rw [← hk]
    exact invariant_iter hA hn k
  by_cases h1 : A 1
  · refine ⟨1, fun ε hε => ⟨1, fun x _ => ?_⟩⟩
    have hfilt : (Finset.Icc 1 x).filter (fun n => A n) = Finset.Icc 1 x := by
      rw [Finset.filter_eq_self]
      intro n hn
      exact (hconst n (Finset.mem_Icc.mp hn).1).mpr h1
    rw [hfilt, Nat.card_Icc]
    have hsub : x + 1 - 1 = x := by omega
    rw [hsub, one_mul, sub_self, abs_zero]
    positivity
  · refine ⟨0, fun ε hε => ⟨1, fun x _ => ?_⟩⟩
    have hfilt : (Finset.Icc 1 x).filter (fun n => A n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn h
      exact h1 ((hconst n (Finset.mem_Icc.mp hn).1).mp h)
    rw [hfilt]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, abs_zero]
    positivity

end Collatz.P
