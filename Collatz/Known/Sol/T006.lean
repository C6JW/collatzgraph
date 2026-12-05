import Collatz.Known.Tasks.T006
import Collatz.Known.Sol.T002
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Collatz.Loop

/-- `oddCount` after `k` steps depends only on the first `k` parities. -/
theorem oddCount_congr {n m : ℕ} : ∀ k, (∀ i, i < k → T^[i] n % 2 = T^[i] m % 2) →
    oddCount T n k = oddCount T m k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    show oddCount T n k + T^[k] n % 2 = oddCount T m k + T^[k] m % 2
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

/-- Adding `2^k b` changes only the parity at step `k`. -/
theorem oddCount_top (r k b : ℕ) :
    oddCount T (r + 2 ^ k * b) (k + 1) = oddCount T r k + (T^[k] r % 2 + b % 2) % 2 := by
  show oddCount T (r + 2 ^ k * b) k + T^[k] (r + 2 ^ k * b) % 2 = _
  rw [parity_shift, oddCount_congr k ((T002_part1 k (r + 2 ^ k * b) r).mpr (by simp))]

/-- `Σ_{r < 2^k} w^(odd steps of r in k steps) = (1 + w)^k`. -/
theorem weighted_sum (w : ℝ) : ∀ k,
    ∑ r ∈ Finset.range (2 ^ k), w ^ (oddCount T r k) = (1 + w) ^ k := by
  intro k
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib, pow_succ, ← ih,
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have h0 : oddCount T r (k + 1) = oddCount T r k + T^[k] r % 2 := rfl
    have h1 : oddCount T (2 ^ k + r) (k + 1) = oddCount T r k + (T^[k] r % 2 + 1) % 2 := by
      have := oddCount_top r k 1
      rwa [Nat.mul_one, Nat.add_comm r] at this
    rw [h0, h1]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] r) with h | h <;> rw [h] <;> simp <;> ring

theorem T006_proved : T006_statement := by
  intro k
  set s := Real.sqrt 3 with hs
  set u := Real.sqrt 2 with hu
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu2 : u ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : ∀ r ∈ coeffBad k, u ^ k ≤ s ^ (oddCount T r k) := by
    intro r hr
    simp only [coeffBad, Finset.mem_filter, Finset.mem_range] at hr
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, ← pow_mul,
      ← pow_mul, mul_comm k 2, mul_comm _ 2, pow_mul, pow_mul, hu2, hs2]
    exact_mod_cast hr.2
  have h1 : ((coeffBad k).card : ℝ) * u ^ k ≤ (1 + s) ^ k := by
    calc ((coeffBad k).card : ℝ) * u ^ k = ∑ r ∈ coeffBad k, u ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ coeffBad k, s ^ (oddCount T r k) := Finset.sum_le_sum key
      _ ≤ ∑ r ∈ Finset.range (2 ^ k), s ^ (oddCount T r k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = (1 + s) ^ k := weighted_sum s k
  have h2 : ((coeffBad k).card : ℝ) ^ 2 * 2 ^ k ≤ (4 + 2 * s) ^ k := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    calc ((coeffBad k).card : ℝ) ^ 2 * 2 ^ k = (((coeffBad k).card : ℝ) * u ^ k) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hu2]
      _ ≤ ((1 + s) ^ k) ^ 2 := this
      _ = (4 + 2 * s) ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]
          congr 1
          nlinarith [hs2]
  have hs74 : s ≤ 7 / 4 := by nlinarith [hs2, hs0]
  have h3 : (4 : ℝ) ^ k * ((coeffBad k).card : ℝ) ^ 2 ≤ 15 ^ k := by
    calc (4 : ℝ) ^ k * ((coeffBad k).card : ℝ) ^ 2
        = 2 ^ k * (((coeffBad k).card : ℝ) ^ 2 * 2 ^ k) := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
      _ ≤ 2 ^ k * (4 + 2 * s) ^ k := by gcongr
      _ = (8 + 4 * s) ^ k := by rw [← mul_pow]; ring_nf
      _ ≤ 15 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
  exact_mod_cast h3

end Collatz.Loop
