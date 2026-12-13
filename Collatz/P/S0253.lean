import Collatz.S.S0253
import Collatz.P.S0223

namespace Collatz.P

open Finset Collatz.P.S0223Aux

theorem S0253 : Collatz.S.S0253 := by
  intro n m N hsimple
  let M : ℕ := 5 * m
  have h32 : 32 ^ m = 2 ^ M := by
    simp only [M, show (32 : ℕ) = 2 ^ 5 by decide, ← pow_mul]
  let f : ℕ → ℝ := fun i => if 2 ^ M ≤ T^[i] n then (1 : ℝ) / (T^[i] n : ℝ) else 0
  let F : ℕ → ℝ := fun k => ((visits n N k).card : ℝ) / (2 : ℝ) ^ k
  have hFle : ∀ k : ℕ, F k ≤ 3 * b ^ k := by
    intro k
    simp only [F, b, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (count hsimple k) (by positivity)
  have hw : ∀ k : ℕ, M ≤ k → ∑ i ∈ visits n N k, f i ≤ F k + 86 * (b ^ M - b ^ k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hsum0 : ∑ i ∈ visits n N M, f i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hlt : T^[i] n < 2 ^ M := (Collatz.P.S0223Aux.mem.mp hi).2
        simp [f, not_le.mpr hlt]
      have hFM : 0 ≤ F M := by simp only [F]; positivity
      linarith
    | succ k hk ih =>
      have hshell := split_shell (n := n) (N := N) (k := k) (f := f) (c := 1 / (2 : ℝ) ^ k)
        (fun i _ hi => by
          have hgeM : 2 ^ M ≤ T^[i] n :=
            (Nat.pow_le_pow_right (by decide) hk).trans hi
          simp only [f, ite_eq_left hgeM]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hi))
      refine hshell.trans ?_
      have he : (((visits n N (k + 1)).card : ℝ) - (visits n N k).card) * (1 / (2 : ℝ) ^ k) =
          2 * F (k + 1) - F k := by
        simp only [F, pow_succ]
        field_simp
      have hz := hFle (k + 1)
      rw [he, pow_succ b]
      rw [pow_succ b] at hz
      have ht : 0 ≤ b ^ k := by unfold b A; positivity
      generalize b ^ k = u at *
      unfold b A at *
      linarith
  obtain ⟨K, hK, hfull⟩ := full n N M
  have hsum_eq :
      ∑ t ∈ (Finset.range N).filter (fun t => 32 ^ m ≤ T^[t] n), (1 : ℝ) / (T^[t] n : ℝ) =
      ∑ i ∈ visits n N K, f i := by
    rw [hfull, h32, Finset.sum_filter]
  rw [hsum_eq]
  have hbound : ∑ i ∈ visits n N K, f i ≤ 86 * b ^ M := by
    have h1 := hw K hK
    have h2 := hFle K
    have hu : 0 ≤ b ^ K := by unfold b A; positivity
    linarith
  have hb5 : b ^ 5 ≤ (15 / 16 : ℝ) := by unfold b A; norm_num
  have hb5_nonneg : 0 ≤ b ^ 5 := by unfold b A; positivity
  calc
    ∑ i ∈ visits n N K, f i ≤ 86 * b ^ M := hbound
    _ = 86 * (b ^ 5) ^ m := by simp only [M, pow_mul]
    _ ≤ 86 * (15 / 16 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb5_nonneg hb5 m) (by norm_num)
    _ ≤ 1440 * (15 / 16 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Collatz.P
