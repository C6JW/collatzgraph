import Collatz.S.S0243

namespace Collatz.P

open BigOperators

private lemma iter_pos' {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : T^[k] n % 2 = 0
    · simp only [T, h, ↓reduceIte]; omega
    · simp only [T, h, ↓reduceIte]; omega

theorem S0243 : Collatz.S.S0243 := by
  intro h240 h088 n hn
  rw [h088 n hn]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨5 * (C : ℝ), ?_⟩
    intro N
    have hid := h240 n N
    have h1 : (1 : ℝ) ≤ (T^[N] n : ℝ) := by exact_mod_cast iter_pos' hn N
    have hCN : (2 : ℝ) ^ N * (T^[N] n : ℝ) ≤ (C : ℝ) * (3 : ℝ) ^ oddCount T n N := by
      exact_mod_cast hC N
    have h2N : (2 : ℝ) ^ N ≤ (C : ℝ) * (3 : ℝ) ^ oddCount T n N := by
      calc (2 : ℝ) ^ N = (2 : ℝ) ^ N * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ N * (T^[N] n : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (C : ℝ) * (3 : ℝ) ^ oddCount T n N := hCN
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ oddCount T n N := by positivity
    have hdiv : (2 : ℝ) ^ N * (4 * (T^[N] n : ℝ) + 1) / (3 : ℝ) ^ oddCount T n N ≤ 5 * (C : ℝ) := by
      rw [div_le_iff₀ h3pos]
      linarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  · rintro ⟨C, hC⟩
    obtain ⟨K, hK⟩ := exists_nat_ge (max C 0 + 4 * (n : ℝ) + 1)
    refine ⟨K, ?_⟩
    intro t
    have hid := h240 n t
    have hsum := hC t
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ oddCount T n t := by positivity
    have hle1 : (2 : ℝ) ^ t * (4 * (T^[t] n : ℝ) + 1) / (3 : ℝ) ^ oddCount T n t ≤ (K : ℝ) := by
      have : C ≤ max C 0 := le_max_left C 0
      linarith
    have hle2 : (2 : ℝ) ^ t * (4 * (T^[t] n : ℝ) + 1) ≤ (K : ℝ) * (3 : ℝ) ^ oddCount T n t :=
      (div_le_iff₀ h3pos).mp hle1
    have hle3 : (2 : ℝ) ^ t * (T^[t] n : ℝ) ≤ (K : ℝ) * (3 : ℝ) ^ oddCount T n t := by
      have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ t * (3 * (T^[t] n : ℝ) + 1) := by positivity
      linarith
    exact_mod_cast hle3

end Collatz.P
