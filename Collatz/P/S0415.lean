import Collatz.S.S0415
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

namespace Collatz.P.S0415Aux

open Collatz
open Classical

/-! ### Part 1: Basic Collatz properties and exact parity-code representation -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) := by
      have : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

private lemma T_iter_one_le_two (k : ℕ) : T^[k] 1 ≤ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : T^[k] 1 = 0 ∨ T^[k] 1 = 1 ∨ T^[k] 1 = 2 := by omega
    rcases h1 with h | h | h <;> simp [h, T]

private lemma oddCount_succ (n k : ℕ) :
    oddCount T n (k + 1) = n % 2 + oddCount T (T n) k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    have h1 : oddCount T n (k + 2) = oddCount T n (k + 1) + (T^[k + 1] n) % 2 := rfl
    have h2 : oddCount T (T n) (k + 1) = oddCount T (T n) k + (T^[k] (T n)) % 2 := rfl
    rw [h1, h2, ih, Function.iterate_succ_apply]
    omega

private def parityCode (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => n % 2 + 2 * parityCode (T n) L

private def popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, c => c % 2 + popcount L (c / 2)

private def Ccode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, c =>
    if c % 2 = 0 then 2 * Ccode L (c / 2)
    else 3 ^ popcount L (c / 2) + 2 * Ccode L (c / 2)

private lemma parityCode_lt (n L : ℕ) : parityCode n L < 2 ^ L := by
  induction L generalizing n with
  | zero => simp [parityCode]
  | succ L ih =>
    simp only [parityCode, pow_succ]
    have h1 := ih (T n)
    omega

private lemma popcount_parityCode (n L : ℕ) :
    popcount L (parityCode n L) = oddCount T n L := by
  induction L generalizing n with
  | zero => simp [popcount, oddCount]
  | succ L ih =>
    rw [parityCode, popcount, oddCount_succ]
    have hmod : (n % 2 + 2 * parityCode (T n) L) % 2 = n % 2 := by omega
    have hdiv : (n % 2 + 2 * parityCode (T n) L) / 2 = parityCode (T n) L := by omega
    rw [hmod, hdiv, ih (T n)]

private lemma collatz_linear_eq (n L : ℕ) :
    2 ^ L * T^[L] n = 3 ^ oddCount T n L * n + Ccode L (parityCode n L) := by
  induction L generalizing n with
  | zero => simp [oddCount, Ccode]
  | succ L ih =>
    rw [Function.iterate_succ_apply, oddCount_succ, parityCode, Ccode]
    have hmod : (n % 2 + 2 * parityCode (T n) L) % 2 = n % 2 := by omega
    have hdiv : (n % 2 + 2 * parityCode (T n) L) / 2 = parityCode (T n) L := by omega
    rw [hmod, hdiv, popcount_parityCode]
    have hstep := ih (T n)
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte, zero_add]
      have hT : T n = n / 2 := by simp [T, he]
      have h2n : 2 * (n / 2) = n := by omega
      calc 2 ^ (L + 1) * T^[L] (T n)
          = 2 * (2 ^ L * T^[L] (T n)) := by ring
        _ = 2 * (3 ^ oddCount T (T n) L * T n + Ccode L (parityCode (T n) L)) := by rw [hstep]
        _ = 3 ^ oddCount T (T n) L * (2 * (n / 2)) + 2 * Ccode L (parityCode (T n) L) := by
            rw [hT]; ring
        _ = 3 ^ oddCount T (T n) L * n + 2 * Ccode L (parityCode (T n) L) := by rw [h2n]
    · have ho : n % 2 = 1 := by omega
      simp only [ho, one_ne_zero, ↓reduceIte]
      have hT : T n = (3 * n + 1) / 2 := by simp [T, he]
      have h2T : 2 * T n = 3 * n + 1 := by rw [hT]; omega
      calc 2 ^ (L + 1) * T^[L] (T n)
          = 2 * (2 ^ L * T^[L] (T n)) := by ring
        _ = 2 * (3 ^ oddCount T (T n) L * T n + Ccode L (parityCode (T n) L)) := by rw [hstep]
        _ = 3 ^ oddCount T (T n) L * (2 * T n) + 2 * Ccode L (parityCode (T n) L) := by ring
        _ = 3 ^ oddCount T (T n) L * (3 * n + 1) + 2 * Ccode L (parityCode (T n) L) := by rw [h2T]
        _ = 3 ^ (1 + oddCount T (T n) L) * n +
              (3 ^ oddCount T (T n) L + 2 * Ccode L (parityCode (T n) L)) := by
            rw [pow_add, pow_one]; ring

private lemma parityCode_add_mul_pow (n m L : ℕ) :
    parityCode (n + m * 2 ^ L) L = parityCode n L := by
  induction L generalizing n m with
  | zero => simp [parityCode]
  | succ L ih =>
    simp only [parityCode]
    have hmod : (n + m * 2 ^ (L + 1)) % 2 = n % 2 := by
      rw [pow_succ, ← mul_assoc, Nat.add_mul_mod_self_right]
    rw [hmod]
    congr 2
    by_cases he : n % 2 = 0
    · have hT1 : T (n + m * 2 ^ (L + 1)) = T n + m * 2 ^ L := by
        simp only [T, hmod, he, ↓reduceIte]
        rw [pow_succ, ← mul_assoc, Nat.add_mul_div_right _ _ (by norm_num)]
      rw [hT1, ih (T n) m]
    · have hT1 : T (n + m * 2 ^ (L + 1)) = T n + (3 * m) * 2 ^ L := by
        simp only [T, hmod, he, ↓reduceIte]
        have hrew : 3 * (n + m * 2 ^ (L + 1)) + 1 = (3 * n + 1) + (3 * m * 2 ^ L) * 2 := by
          rw [pow_succ]; ring
        rw [hrew, Nat.add_mul_div_right _ _ (by norm_num)]
      rw [hT1, ih (T n) (3 * m)]

private lemma parityCode_mod (n L : ℕ) : parityCode (n % 2 ^ L) L = parityCode n L := by
  have h := parityCode_add_mul_pow (n % 2 ^ L) (n / 2 ^ L) L
  have hdiv : n % 2 ^ L + n / 2 ^ L * 2 ^ L = n := by
    rw [mul_comm]; exact Nat.mod_add_div n (2 ^ L)
  rw [hdiv] at h
  exact h.symm

private lemma parityCode_injOn (L : ℕ) :
    Set.InjOn (fun n => parityCode n L) (Finset.range (2 ^ L) : Set ℕ) := by
  induction L with
  | zero =>
    intro a ha b hb _
    simp only [Finset.coe_range, Set.mem_Iio, pow_zero] at ha hb
    omega
  | succ L ih =>
    intro a ha b hb heq
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [parityCode] at heq
    have hpar : a % 2 = b % 2 := by omega
    have htail : parityCode (T a) L = parityCode (T b) L := by omega
    have hta : T a % 2 ^ L ∈ (Finset.range (2 ^ L) : Set ℕ) := by
      simp [Nat.mod_lt _ (Nat.two_pow_pos L)]
    have htb : T b % 2 ^ L ∈ (Finset.range (2 ^ L) : Set ℕ) := by
      simp [Nat.mod_lt _ (Nat.two_pow_pos L)]
    have hmod_eq : T a % 2 ^ L = T b % 2 ^ L := by
      apply ih hta htb
      dsimp only
      rw [parityCode_mod, parityCode_mod, htail]
    by_cases he : a % 2 = 0
    · have hb_e : b % 2 = 0 := by omega
      have hTa : T a = a / 2 := by simp [T, he]
      have hTb : T b = b / 2 := by simp [T, hb_e]
      rw [hTa, hTb] at hmod_eq
      have ha2 : a / 2 < 2 ^ L := by rw [pow_succ] at ha; omega
      have hb2 : b / 2 < 2 ^ L := by rw [pow_succ] at hb; omega
      rw [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at hmod_eq
      omega
    · have hb_o : b % 2 ≠ 0 := by omega
      have hTa : T a = (3 * a + 1) / 2 := by simp [T, he]
      have hTb : T b = (3 * b + 1) / 2 := by simp [T, hb_o]
      rw [hTa, hTb] at hmod_eq
      set u := a / 2
      set v := b / 2
      have ha_eq : a = 2 * u + 1 := by omega
      have hb_eq : b = 2 * v + 1 := by omega
      have hu : u < 2 ^ L := by rw [pow_succ] at ha; omega
      have hv : v < 2 ^ L := by rw [pow_succ] at hb; omega
      have hTa' : (3 * a + 1) / 2 = 3 * u + 2 := by omega
      have hTb' : (3 * b + 1) / 2 = 3 * v + 2 := by omega
      rw [hTa', hTb'] at hmod_eq
      have hsub : (2 ^ L : ℤ) ∣ ((3 * u + 2 : ℕ) : ℤ) - ((3 * v + 2 : ℕ) : ℤ) := by
        rw [← Int.modEq_iff_dvd]
        exact_mod_cast hmod_eq.symm
      have hsub' : (2 ^ L : ℤ) ∣ 3 * ((u : ℤ) - (v : ℤ)) := by
        have : ((3 * u + 2 : ℕ) : ℤ) - ((3 * v + 2 : ℕ) : ℤ) = 3 * ((u : ℤ) - (v : ℤ)) := by
          push_cast; ring
        rwa [← this]
      have hcop : IsCoprime (2 ^ L : ℤ) 3 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
      have hdvd : (2 ^ L : ℤ) ∣ (u : ℤ) - (v : ℤ) := hcop.dvd_of_dvd_mul_left hsub'
      obtain ⟨k, hk⟩ := hdvd
      have hu_z : (u : ℤ) < (2 ^ L : ℤ) := by exact_mod_cast hu
      have hv_z : (v : ℤ) < (2 ^ L : ℤ) := by exact_mod_cast hv
      have hlt : -(2 ^ L : ℤ) < (u : ℤ) - (v : ℤ) ∧ (u : ℤ) - (v : ℤ) < (2 ^ L : ℤ) := by
        constructor <;> omega
      have h2pos : (0 : ℤ) < (2 ^ L : ℤ) := by positivity
      have hk0 : k = 0 := by nlinarith
      have huv_z : (u : ℤ) = (v : ℤ) := by nlinarith
      have huv : u = v := by exact_mod_cast huv_z
      omega

private lemma card_filter_Ico_eq_card_filter_code (L : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => P (parityCode n L))).card =
    ((Finset.range (2 ^ L)).filter P).card := by
  have h1 : ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => P (parityCode n L))).card =
      ((Finset.range (2 ^ L)).filter (fun r => P (parityCode r L))).card := by
    refine Finset.card_bij (fun n _ => n - 2 ^ L) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
      refine ⟨by rw [pow_succ] at hn; omega, ?_⟩
      have heq : n = (n - 2 ^ L) + 1 * 2 ^ L := by omega
      have hpc := parityCode_add_mul_pow (n - 2 ^ L) 1 L
      rw [← heq] at hpc
      rw [← hpc]
      exact hn.2
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨r + 2 ^ L, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by rw [pow_succ]; omega⟩, ?_⟩
      have hpc := parityCode_add_mul_pow r 1 L
      rw [one_mul] at hpc
      rw [hpc]
      exact hr.2
  rw [h1]
  have hbij : Set.BijOn (fun r => parityCode r L)
      (Finset.range (2 ^ L) : Set ℕ) (Finset.range (2 ^ L) : Set ℕ) := by
    refine ⟨fun r _ => by simp [parityCode_lt], parityCode_injOn L, ?_⟩
    have hcard : ((Finset.range (2 ^ L)).image (fun r => parityCode r L)).card =
        (Finset.range (2 ^ L)).card := Finset.card_image_of_injOn (parityCode_injOn L)
    have hsub : (Finset.range (2 ^ L)).image (fun r => parityCode r L) ⊆ Finset.range (2 ^ L) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      exact Finset.mem_range.mpr (parityCode_lt r L)
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro y hy
    have hy' : y ∈ (Finset.range (2 ^ L)).image (fun r => parityCode r L) := by
      rw [heq]; exact hy
    rcases Finset.mem_image.mp hy' with ⟨r, hr, rfl⟩
    exact ⟨r, hr, rfl⟩
  refine Finset.card_bij (fun r _ => parityCode r L) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact ⟨parityCode_lt r L, hr.2⟩
  · intro a ha b hb hab
    exact parityCode_injOn L (by simpa using (Finset.mem_filter.mp ha).1)
      (by simpa using (Finset.mem_filter.mp hb).1) hab
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨r, hr, hry⟩ := hbij.2.2 (by simpa using hy.1)
    refine ⟨r, ?_, hry⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by simpa using hr, by dsimp only at hry; rw [hry]; exact hy.2⟩

/-! ### Part 2: Exact combinatorial sums for Chernoff and Markov bounds -/

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ c ∈ Finset.range (2 * m), f c =
      ∑ q ∈ Finset.range m, (f (2 * q) + f (2 * q + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private lemma sum_range_pow_two_succ {α : Type*} [AddCommMonoid α] (L : ℕ) (f : ℕ → α) :
    ∑ c ∈ Finset.range (2 ^ (L + 1)), f c =
      ∑ q ∈ Finset.range (2 ^ L), (f (2 * q) + f (2 * q + 1)) := by
  rw [pow_succ, mul_comm]
  exact sum_range_two_mul (2 ^ L) f

private lemma sum_real_pow_popcount (L : ℕ) (t : ℝ) :
    ∑ c ∈ Finset.range (2 ^ L), t ^ popcount L c = (1 + t) ^ L := by
  induction L with
  | zero => simp [popcount]
  | succ L ih =>
    rw [sum_range_pow_two_succ]
    have hstep : ∀ q : ℕ,
        t ^ popcount (L + 1) (2 * q) + t ^ popcount (L + 1) (2 * q + 1) =
        (1 + t) * t ^ popcount L q := by
      intro q
      simp only [popcount]
      have h1 : (2 * q) % 2 = 0 := by omega
      have h2 : (2 * q) / 2 = q := by omega
      have h3 : (2 * q + 1) % 2 = 1 := by omega
      have h4 : (2 * q + 1) / 2 = q := by omega
      rw [h1, h2, h3, h4, zero_add, pow_add, pow_one]
      ring
    simp_rw [hstep, ← Finset.mul_sum, ih, pow_succ']

private lemma sum_three_pow_popcount (L : ℕ) :
    ∑ c ∈ Finset.range (2 ^ L), 3 ^ popcount L c = 4 ^ L := by
  have h := sum_real_pow_popcount L 3
  have h4 : (1 + (3 : ℝ)) ^ L = (4 ^ L : ℕ) := by norm_num
  rw [h4] at h
  exact_mod_cast h

private lemma sum_Ccode (L : ℕ) :
    4 * ∑ c ∈ Finset.range (2 ^ L), Ccode L c = L * 4 ^ L := by
  induction L with
  | zero => simp [Ccode]
  | succ L ih =>
    rw [sum_range_pow_two_succ]
    have hstep : ∀ q : ℕ,
        Ccode (L + 1) (2 * q) + Ccode (L + 1) (2 * q + 1) =
        3 ^ popcount L q + 4 * Ccode L q := by
      intro q
      simp only [Ccode]
      have h1 : (2 * q) % 2 = 0 := by omega
      have h2 : (2 * q) / 2 = q := by omega
      have h3 : (2 * q + 1) % 2 = 1 := by omega
      have h4 : (2 * q + 1) / 2 = q := by omega
      rw [h1, h2, h3, h4]
      simp only [↓reduceIte, one_ne_zero]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, sum_three_pow_popcount]
    have h4 : 4 * (4 ^ L + 4 * ∑ c ∈ Finset.range (2 ^ L), Ccode L c) =
        4 * 4 ^ L + 4 * (4 * ∑ c ∈ Finset.range (2 ^ L), Ccode L c) := by ring
    rw [h4, ih, pow_succ]
    ring

private lemma chernoff_cosh_bound (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    (1 + Real.exp (-η)) / 2 * Real.exp (η * (1 / 2 - η)) ≤ Real.exp (-(η ^ 2 / 2)) := by
  set u := η / 2 with hu_def
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 / 2 := by linarith
  have h1 : Real.exp u ≤ 1 / (1 - u) := by
    have hpos : 0 < 1 - u := by linarith
    rw [le_div_iff₀ hpos]
    have hex := Real.add_one_le_exp (-u)
    have hmul : (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u := by
      have : 1 - u ≤ Real.exp (-u) := by linarith
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have h2 : Real.exp (-u) ≤ 1 / (1 + u) := by
    have hpos : 0 < 1 + u := by linarith
    rw [le_div_iff₀ hpos]
    have hex := Real.add_one_le_exp u
    have hmul : (1 + u) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) := by
      have : 1 + u ≤ Real.exp u := by linarith
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos (-u)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have havg : (Real.exp u + Real.exp (-u)) / 2 ≤ 1 / (1 - u ^ 2) := by
    have hsum : 1 / (1 - u) + 1 / (1 + u) = 2 / (1 - u ^ 2) := by
      have h1' : 1 - u ≠ 0 := by linarith
      have h2' : 1 + u ≠ 0 := by linarith
      have h3' : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp
      ring
    calc (Real.exp u + Real.exp (-u)) / 2
        ≤ (1 / (1 - u) + 1 / (1 + u)) / 2 := by linarith
      _ = (2 / (1 - u ^ 2)) / 2 := by rw [hsum]
      _ = 1 / (1 - u ^ 2) := by ring
  have hquad : 1 / (1 - u ^ 2) ≤ 1 + 2 * u ^ 2 := by
    have hpos : 0 < 1 - u ^ 2 := by nlinarith
    rw [div_le_iff₀ hpos]
    have hsq : 0 ≤ u ^ 2 * (1 - 2 * u ^ 2) := mul_nonneg (sq_nonneg u) (by nlinarith)
    nlinarith
  have hexp : 1 + 2 * u ^ 2 ≤ Real.exp (2 * u ^ 2) := by
    have := Real.add_one_le_exp (2 * u ^ 2); linarith
  have hrewrite : (1 + Real.exp (-η)) / 2 * Real.exp (η * (1 / 2 - η)) =
      (Real.exp u + Real.exp (-u)) / 2 * Real.exp (-(η ^ 2)) := by
    have he1 : Real.exp (η * (1 / 2 - η)) = Real.exp u * Real.exp (-(η ^ 2)) := by
      rw [← Real.exp_add]; congr 1; simp only [u]; ring
    have he2 : Real.exp (-η) * Real.exp u = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; simp only [u]; ring
    rw [he1]
    calc (1 + Real.exp (-η)) / 2 * (Real.exp u * Real.exp (-(η ^ 2)))
        = (Real.exp u + Real.exp (-η) * Real.exp u) / 2 * Real.exp (-(η ^ 2)) := by ring
      _ = (Real.exp u + Real.exp (-u)) / 2 * Real.exp (-(η ^ 2)) := by rw [he2]
  rw [hrewrite]
  calc (Real.exp u + Real.exp (-u)) / 2 * Real.exp (-(η ^ 2))
      ≤ Real.exp (2 * u ^ 2) * Real.exp (-(η ^ 2)) := by
        exact mul_le_mul_of_nonneg_right (havg.trans (hquad.trans hexp)) (Real.exp_pos _).le
    _ = Real.exp (-(η ^ 2 / 2)) := by
        rw [← Real.exp_add]; congr 1; simp only [u]; ring

private lemma chernoff_lower_tail (L : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    (((Finset.range (2 ^ L)).filter (fun c => (popcount L c : ℝ) ≤ (1 / 2 - η) * L)).card : ℝ) ≤
      (2 ^ L : ℝ) * Real.exp (-(η ^ 2 / 2) * L) := by
  set S := (Finset.range (2 ^ L)).filter (fun c => (popcount L c : ℝ) ≤ (1 / 2 - η) * L)
  have hsum : (S.card : ℝ) * Real.exp (-η * ((1 / 2 - η) * L)) ≤ (1 + Real.exp (-η)) ^ L := by
    rw [← sum_real_pow_popcount L (Real.exp (-η))]
    calc (S.card : ℝ) * Real.exp (-η * ((1 / 2 - η) * L))
        = ∑ _c ∈ S, Real.exp (-η * ((1 / 2 - η) * L)) := by simp
      _ ≤ ∑ c ∈ S, (Real.exp (-η)) ^ popcount L c := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hle : (popcount L c : ℝ) ≤ (1 / 2 - η) * L := (Finset.mem_filter.mp hc).2
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          nlinarith
      _ ≤ ∑ c ∈ Finset.range (2 ^ L), (Real.exp (-η)) ^ popcount L c := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ?_
          positivity
  have hdiv : (S.card : ℝ) ≤ (1 + Real.exp (-η)) ^ L * Real.exp (η * ((1 / 2 - η) * L)) := by
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (η * ((1 / 2 - η) * L))).le
    have hcancel : Real.exp (-η * ((1 / 2 - η) * L)) * Real.exp (η * ((1 / 2 - η) * L)) = 1 := by
      rw [← Real.exp_add]; simp
    calc (S.card : ℝ) = (S.card : ℝ) * 1 := by ring
      _ = (S.card : ℝ) * Real.exp (-η * ((1 / 2 - η) * L)) * Real.exp (η * ((1 / 2 - η) * L)) := by
          rw [mul_assoc, hcancel]
      _ ≤ (1 + Real.exp (-η)) ^ L * Real.exp (η * ((1 / 2 - η) * L)) := hmul
  calc (S.card : ℝ)
      ≤ (1 + Real.exp (-η)) ^ L * Real.exp (η * ((1 / 2 - η) * L)) := hdiv
    _ = (2 ^ L : ℝ) * ((1 + Real.exp (-η)) / 2 * Real.exp (η * (1 / 2 - η))) ^ L := by
        rw [mul_pow, ← Real.exp_nat_mul, div_pow]
        have h2 : (2 ^ L : ℝ) * ((1 + Real.exp (-η)) ^ L / 2 ^ L *
            Real.exp (↑L * (η * (1 / 2 - η)))) =
            (1 + Real.exp (-η)) ^ L * Real.exp (↑L * (η * (1 / 2 - η))) := by
          field_simp
        rw [h2]
        congr 2; ring
    _ ≤ (2 ^ L : ℝ) * (Real.exp (-(η ^ 2 / 2))) ^ L := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (chernoff_cosh_bound η hη0 hη1) L
    _ = (2 ^ L : ℝ) * Real.exp (-(η ^ 2 / 2) * L) := by
        rw [← Real.exp_nat_mul]; congr 2; ring

private lemma chernoff_upper_tail (L : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    (((Finset.range (2 ^ L)).filter (fun c => (1 / 2 + η) * L ≤ (popcount L c : ℝ))).card : ℝ) ≤
      (2 ^ L : ℝ) * Real.exp (-(η ^ 2 / 2) * L) := by
  set S := (Finset.range (2 ^ L)).filter (fun c => (1 / 2 + η) * L ≤ (popcount L c : ℝ))
  have hsum : (S.card : ℝ) * Real.exp (η * ((1 / 2 + η) * L)) ≤ (1 + Real.exp η) ^ L := by
    rw [← sum_real_pow_popcount L (Real.exp η)]
    calc (S.card : ℝ) * Real.exp (η * ((1 / 2 + η) * L))
        = ∑ _c ∈ S, Real.exp (η * ((1 / 2 + η) * L)) := by simp
      _ ≤ ∑ c ∈ S, (Real.exp η) ^ popcount L c := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hge : (1 / 2 + η) * L ≤ (popcount L c : ℝ) := (Finset.mem_filter.mp hc).2
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          nlinarith
      _ ≤ ∑ c ∈ Finset.range (2 ^ L), (Real.exp η) ^ popcount L c := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ?_
          positivity
  have hdiv : (S.card : ℝ) ≤ (1 + Real.exp η) ^ L * Real.exp (-η * ((1 / 2 + η) * L)) := by
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (-η * ((1 / 2 + η) * L))).le
    have hcancel : Real.exp (η * ((1 / 2 + η) * L)) * Real.exp (-η * ((1 / 2 + η) * L)) = 1 := by
      rw [← Real.exp_add]; simp
    calc (S.card : ℝ) = (S.card : ℝ) * 1 := by ring
      _ = (S.card : ℝ) * Real.exp (η * ((1 / 2 + η) * L)) * Real.exp (-η * ((1 / 2 + η) * L)) := by
          rw [mul_assoc, hcancel]
      _ ≤ (1 + Real.exp η) ^ L * Real.exp (-η * ((1 / 2 + η) * L)) := hmul
  have hsym : (1 + Real.exp η) / 2 * Real.exp (-η * (1 / 2 + η)) =
      (1 + Real.exp (-η)) / 2 * Real.exp (η * (1 / 2 - η)) := by
    have h1 : Real.exp (-η * (1 / 2 + η)) = Real.exp (-η) * Real.exp (η * (1 / 2 - η)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    rw [h1]
    calc (1 + Real.exp η) / 2 * (Real.exp (-η) * Real.exp (η * (1 / 2 - η)))
        = (Real.exp (-η) + Real.exp η * Real.exp (-η)) / 2 * Real.exp (η * (1 / 2 - η)) := by ring
      _ = (1 + Real.exp (-η)) / 2 * Real.exp (η * (1 / 2 - η)) := by rw [h2]; ring
  calc (S.card : ℝ)
      ≤ (1 + Real.exp η) ^ L * Real.exp (-η * ((1 / 2 + η) * L)) := hdiv
    _ = (2 ^ L : ℝ) * ((1 + Real.exp η) / 2 * Real.exp (-η * (1 / 2 + η))) ^ L := by
        rw [mul_pow, ← Real.exp_nat_mul, div_pow]
        have h2 : (2 ^ L : ℝ) * ((1 + Real.exp η) ^ L / 2 ^ L *
            Real.exp (↑L * (-η * (1 / 2 + η)))) =
            (1 + Real.exp η) ^ L * Real.exp (↑L * (-η * (1 / 2 + η))) := by
          field_simp
        rw [h2]
        congr 2; ring
    _ = (2 ^ L : ℝ) * ((1 + Real.exp (-η)) / 2 * Real.exp (η * (1 / 2 - η))) ^ L := by rw [hsym]
    _ ≤ (2 ^ L : ℝ) * (Real.exp (-(η ^ 2 / 2))) ^ L := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (chernoff_cosh_bound η hη0 hη1) L
    _ = (2 ^ L : ℝ) * Real.exp (-(η ^ 2 / 2) * L) := by
        rw [← Real.exp_nat_mul]; congr 2; ring

private lemma markov_Ccode (L B : ℕ) :
    (((Finset.range (2 ^ L)).filter (fun c => 2 ^ L * 3 ^ B ≤ Ccode L c)).card : ℝ) *
      (2 ^ L * 3 ^ B : ℝ) ≤ (L : ℝ) * (4 ^ L : ℝ) := by
  set S := (Finset.range (2 ^ L)).filter (fun c => 2 ^ L * 3 ^ B ≤ Ccode L c)
  have hnat : S.card * (2 ^ L * 3 ^ B) ≤ ∑ c ∈ Finset.range (2 ^ L), Ccode L c := by
    calc S.card * (2 ^ L * 3 ^ B)
        = ∑ _c ∈ S, (2 ^ L * 3 ^ B) := by simp
      _ ≤ ∑ c ∈ S, Ccode L c := Finset.sum_le_sum fun c hc => (Finset.mem_filter.mp hc).2
      _ ≤ ∑ c ∈ Finset.range (2 ^ L), Ccode L c :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h4 := sum_Ccode L
  have hle : S.card * (2 ^ L * 3 ^ B) ≤ L * 4 ^ L := by omega
  exact_mod_cast hle

/-! ### Part 3: Star-dense sets and their closure properties (Inselmann 2024) -/

private def StarDense (S : Set ℕ) : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ D < 1 ∧ ∀ N : ℕ, 1 ≤ N →
    (((Finset.Icc 1 N).filter (fun n => n ∉ S)).card : ℝ) ≤ C * (N : ℝ) ^ (1 - D)

private lemma StarDense.univ : StarDense Set.univ := by
  refine ⟨1, 1 / 2, by norm_num, by norm_num, by norm_num, fun N _ => ?_⟩
  simp only [Set.mem_univ, not_true_eq_false, Finset.filter_false, Finset.card_empty,
    Nat.cast_zero, one_mul]
  positivity

private lemma StarDense.inter {S₁ S₂ : Set ℕ} (h₁ : StarDense S₁) (h₂ : StarDense S₂) :
    StarDense (S₁ ∩ S₂) := by
  rcases h₁ with ⟨C₁, D₁, hC₁, hD₁, hD₁', h₁⟩
  rcases h₂ with ⟨C₂, D₂, hC₂, hD₂, hD₂', h₂⟩
  refine ⟨C₁ + C₂, min D₁ D₂, by linarith, lt_min hD₁ hD₂, lt_of_le_of_lt (min_le_left _ _) hD₁', ?_⟩
  intro N hN
  have hsub : (Finset.Icc 1 N).filter (fun n => n ∉ S₁ ∩ S₂) ⊆
      (Finset.Icc 1 N).filter (fun n => n ∉ S₁) ∪ (Finset.Icc 1 N).filter (fun n => n ∉ S₂) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_inter_iff, not_and_or] at hn ⊢
    rcases hn.2 with h | h
    · exact Or.inl ⟨hn.1, h⟩
    · exact Or.inr ⟨hn.1, h⟩
  have hcard : (((Finset.Icc 1 N).filter (fun n => n ∉ S₁ ∩ S₂)).card : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun n => n ∉ S₁)).card : ℝ) +
      (((Finset.Icc 1 N).filter (fun n => n ∉ S₂)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp1 : (N : ℝ) ^ (1 - D₁) ≤ (N : ℝ) ^ (1 - min D₁ D₂) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left D₁ D₂])
  have hp2 : (N : ℝ) ^ (1 - D₂) ≤ (N : ℝ) ^ (1 - min D₁ D₂) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_right D₁ D₂])
  have hdec : (((Finset.Icc 1 N).filter (fun n => n ∉ S₁ ∩ S₂)).card : ℝ) ≤
      (C₁ + C₂) * (N : ℝ) ^ (1 - min D₁ D₂) := by
    calc (((Finset.Icc 1 N).filter (fun n => n ∉ S₁ ∩ S₂)).card : ℝ)
        ≤ C₁ * (N : ℝ) ^ (1 - D₁) + C₂ * (N : ℝ) ^ (1 - D₂) := by linarith [h₁ N hN, h₂ N hN]
    _ ≤ C₁ * (N : ℝ) ^ (1 - min D₁ D₂) + C₂ * (N : ℝ) ^ (1 - min D₁ D₂) := by gcongr
    _ = (C₁ + C₂) * (N : ℝ) ^ (1 - min D₁ D₂) := by ring
  convert hdec

private lemma StarDense.of_dyadic {S : Set ℕ} (C D : ℝ) (hC : 0 < C) (hD0 : 0 < D) (hD1 : D < 1)
    (hdy : ∀ L : ℕ, (((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => n ∉ S)).card : ℝ) ≤
      C * ((2 ^ L : ℕ) : ℝ) ^ (1 - D)) : StarDense S := by
  set r : ℝ := (2 : ℝ) ^ (1 - D)
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
  refine ⟨C * r / (r - 1), D, by positivity, hD0, hD1, ?_⟩
  intro N hN
  set K := Nat.log 2 N
  have hKN : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hsub : (Finset.Icc 1 N).filter (fun n => n ∉ S) ⊆
      (Finset.range (K + 1)).biUnion
        (fun L => (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => n ∉ S)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_Ico] at hn ⊢
    refine ⟨Nat.log 2 n, ?_, ⟨Nat.pow_log_le_self 2 (by omega),
      Nat.lt_pow_succ_log_self (by norm_num) n⟩, hn.2⟩
    have : Nat.log 2 n ≤ K := Nat.log_mono_right hn.1.2
    omega
  have hcard : (((Finset.Icc 1 N).filter (fun n => n ∉ S)).card : ℝ) ≤
      ∑ L ∈ Finset.range (K + 1),
        (((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => n ∉ S)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum : ∑ L ∈ Finset.range (K + 1), C * ((2 ^ L : ℕ) : ℝ) ^ (1 - D) =
      C * ∑ L ∈ Finset.range (K + 1), r ^ L := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    congr 1
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hgeom : ∑ L ∈ Finset.range (K + 1), r ^ L ≤ r ^ (K + 1) / (r - 1) := by
    rw [geom_sum_eq (ne_of_gt hr1)]
    have hpos : 0 < r - 1 := by linarith
    rw [div_le_div_iff_of_pos_right hpos]
    linarith
  have hrK : r ^ K ≤ (N : ℝ) ^ (1 - D) := by
    have : r ^ K = ((2 ^ K : ℕ) : ℝ) ^ (1 - D) := by
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [this]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hKN) (by linarith)
  calc (((Finset.Icc 1 N).filter (fun n => n ∉ S)).card : ℝ)
      ≤ ∑ L ∈ Finset.range (K + 1), C * ((2 ^ L : ℕ) : ℝ) ^ (1 - D) :=
        hcard.trans (Finset.sum_le_sum fun L _ => hdy L)
    _ = C * ∑ L ∈ Finset.range (K + 1), r ^ L := hsum
    _ ≤ C * (r ^ (K + 1) / (r - 1)) := by gcongr
    _ = (C * r / (r - 1)) * r ^ K := by rw [pow_succ]; ring
    _ ≤ (C * r / (r - 1)) * (N : ℝ) ^ (1 - D) := by gcongr

private lemma StarDense.of_log_ge (L₀ : ℕ) : StarDense {n : ℕ | L₀ ≤ Nat.log 2 n} := by
  refine StarDense.of_dyadic ((2 : ℝ) ^ L₀) (1 / 2) (by positivity) (by norm_num) (by norm_num)
    fun L => ?_
  by_cases hL : L₀ ≤ L
  · have hemp : (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter
        (fun n => n ∉ {n : ℕ | L₀ ≤ Nat.log 2 n}) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn
      simp only [Finset.mem_Ico] at hn
      have hlog : Nat.log 2 n = L :=
        (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr hn
      simp only [Set.mem_ofPred_eq, not_not]
      omega
    have hzero : (((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter
        (fun n => n ∉ {n : ℕ | L₀ ≤ Nat.log 2 n})).card : ℝ) ≤
        (2 : ℝ) ^ L₀ * ((2 ^ L : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
      rw [hemp]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    convert hzero
  · have hcard : ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter
        (fun n => n ∉ {n : ℕ | L₀ ≤ Nat.log 2 n})).card ≤ 2 ^ L := by
      calc ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter
              (fun n => n ∉ {n : ℕ | L₀ ≤ Nat.log 2 n})).card
          ≤ (Finset.Ico (2 ^ L) (2 ^ (L + 1))).card := Finset.card_filter_le _ _
        _ = 2 ^ (L + 1) - 2 ^ L := Nat.card_Ico _ _
        _ = 2 ^ L := by rw [pow_succ]; omega
    have hpow : ((2 ^ L : ℕ) : ℝ) ≤ (2 : ℝ) ^ L₀ := by
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hge1 : (1 : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow L 2 (by norm_num)) (by norm_num)
    have hbound : (((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter
            (fun n => n ∉ {n : ℕ | L₀ ≤ Nat.log 2 n})).card : ℝ) ≤
        (2 : ℝ) ^ L₀ * ((2 ^ L : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
      calc (((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter
              (fun n => n ∉ {n : ℕ | L₀ ≤ Nat.log 2 n})).card : ℝ)
          ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hcard
        _ ≤ (2 : ℝ) ^ L₀ := hpow
        _ ≤ (2 : ℝ) ^ L₀ * ((2 ^ L : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) L₀]
    convert hbound

private lemma StarDense.density_zero {S : Set ℕ} (hS : StarDense S) :
    ∀ m : ℕ, 0 < m → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
      m * Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ n ∉ S} ≤ x := by
  rcases hS with ⟨C, D, hC, hD0, hD1, hS⟩
  intro m hm
  obtain ⟨X, hX⟩ := exists_nat_gt ((max 1 ((m : ℝ) * C)) ^ (1 / D))
  refine ⟨max 1 X, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxX : X ≤ x := le_trans (le_max_right _ _) hx
  have hsub : {n : ℕ | 0 < n ∧ n ≤ x ∧ n ∉ S} ⊆
      (((Finset.Icc 1 x).filter (fun n => n ∉ S)) : Set ℕ) := by
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hn.1, hn.2.1⟩, hn.2.2⟩
  have hnc : Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ n ∉ S} ≤
      ((Finset.Icc 1 x).filter (fun n => n ∉ S)).card := by
    calc Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ n ∉ S}
        ≤ Set.ncard (((Finset.Icc 1 x).filter (fun n => n ∉ S)) : Set ℕ) :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((Finset.Icc 1 x).filter (fun n => n ∉ S)).card := Set.ncard_coe_finset _
  have hreal : (m : ℝ) * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ n ∉ S} : ℝ) ≤ (x : ℝ) := by
    have h1 : (Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ n ∉ S} : ℝ) ≤ C * (x : ℝ) ^ (1 - D) :=
      (by exact_mod_cast hnc : (_ : ℝ) ≤ _).trans (hS x hx1)
    have hx_gt : (max 1 ((m : ℝ) * C)) ^ (1 / D) < (x : ℝ) :=
      lt_of_lt_of_le hX (by exact_mod_cast hxX)
    have hxD : (m : ℝ) * C ≤ (x : ℝ) ^ D := by
      have hle : max 1 ((m : ℝ) * C) ≤ ((x : ℝ) ^ D) := by
        have hp := Real.rpow_le_rpow (by positivity) hx_gt.le hD0.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hD0), Real.rpow_one] at hp
        exact hp
      exact le_trans (le_max_right _ _) hle
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    calc (m : ℝ) * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ n ∉ S} : ℝ)
        ≤ (m : ℝ) * (C * (x : ℝ) ^ (1 - D)) := by gcongr
      _ = ((m : ℝ) * C) * (x : ℝ) ^ (1 - D) := by ring
      _ ≤ (x : ℝ) ^ D * (x : ℝ) ^ (1 - D) := by gcongr
      _ = (x : ℝ) := by
          rw [← Real.rpow_add hxpos, add_sub_cancel, Real.rpow_one]
  exact_mod_cast hreal

/-! ### Part 4: The key pullback lemma `StarDense S → StarDense {n | T^[log₂ n] n ∈ S}` -/

private lemma card_preimage_floor_scale (L A : ℕ) (B : Finset ℕ) :
    ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => (3 ^ A * n) / 2 ^ L ∈ B)).card ≤
      B.card * (2 ^ L / 3 ^ A + 2) := by
  have hsub : (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => (3 ^ A * n) / 2 ^ L ∈ B) ⊆
      B.biUnion (fun q =>
        (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => (3 ^ A * n) / 2 ^ L = q)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hn ⊢
    exact ⟨(3 ^ A * n) / 2 ^ L, hn.2, hn.1, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hfib : ∀ q ∈ B,
      ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => (3 ^ A * n) / 2 ^ L = q)).card ≤
      2 ^ L / 3 ^ A + 2 := by
    intro q _
    set F := (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => (3 ^ A * n) / 2 ^ L = q)
    by_cases hne : F.Nonempty
    · set n₀ := F.min' hne
      have hn₀ : n₀ ∈ F := Finset.min'_mem F hne
      have hsubF : F ⊆ Finset.Ico n₀ (n₀ + (2 ^ L / 3 ^ A + 2)) := by
        intro n hn
        simp only [Finset.mem_Ico]
        refine ⟨Finset.min'_le F n hn, ?_⟩
        have hq0 : (3 ^ A * n₀) / 2 ^ L = q := (Finset.mem_filter.mp hn₀).2
        have hqn : (3 ^ A * n) / 2 ^ L = q := (Finset.mem_filter.mp hn).2
        have h1 : q * 2 ^ L ≤ 3 ^ A * n₀ := by
          rw [← hq0]; exact Nat.div_mul_le_self _ _
        have h2 : 3 ^ A * n < (q + 1) * 2 ^ L := by
          rw [← hqn, add_mul, one_mul]
          have := Nat.lt_div_mul_add (a := 3 ^ A * n) (b := 2 ^ L) (by positivity)
          omega
        have hdiff : 3 ^ A * (n - n₀) < 2 ^ L := by
          have hge : n₀ ≤ n := Finset.min'_le F n hn
          have hmul_le : 3 ^ A * n₀ ≤ 3 ^ A * n := Nat.mul_le_mul_left _ hge
          have h2' : 3 ^ A * n < q * 2 ^ L + 2 ^ L := by
            rw [add_mul, one_mul] at h2; exact h2
          rw [Nat.mul_sub_left_distrib]
          omega
        have hdiv : n - n₀ ≤ 2 ^ L / 3 ^ A :=
          (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; omega)
        omega
      calc F.card ≤ (Finset.Ico n₀ (n₀ + (2 ^ L / 3 ^ A + 2))).card := Finset.card_le_card hsubF
        _ = 2 ^ L / 3 ^ A + 2 := by simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  calc ∑ q ∈ B,
        ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => (3 ^ A * n) / 2 ^ L = q)).card
      ≤ ∑ _q ∈ B, (2 ^ L / 3 ^ A + 2) := Finset.sum_le_sum hfib
    _ = B.card * (2 ^ L / 3 ^ A + 2) := by simp

set_option maxHeartbeats 800000 in
private lemma StarDense.pullback_step {S : Set ℕ} (hS : StarDense S) :
    StarDense {n : ℕ | T^[Nat.log 2 n] n ∈ S} := by
  rcases hS with ⟨C, D, hC, hD0, hD1, hS⟩
  set η : ℝ := D / 32 with hη_def
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 4 := by linarith
  set D_out : ℝ := min (η ^ 2 / (4 * Real.log 2)) (D / 8)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2_lt_log3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hDout0 : 0 < D_out := lt_min (by positivity) (by positivity)
  have hDout1 : D_out < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hlin_bound : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ,
      (L : ℝ) + 2 ≤ K * (3 : ℝ) ^ (ε * L) := by
    intro ε hε
    refine ⟨2 + 1 / (ε * Real.log 3), by positivity, fun L => ?_⟩
    have hexp : 1 + ε * Real.log 3 * (L : ℝ) ≤ (3 : ℝ) ^ (ε * L) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
      have := Real.add_one_le_exp (Real.log 3 * (ε * L))
      linarith
    have hpos : 0 < ε * Real.log 3 := by positivity
    have h1 : (L : ℝ) ≤ (1 / (ε * Real.log 3)) * (3 : ℝ) ^ (ε * L) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hpos]
      nlinarith
    have h2 : (2 : ℝ) ≤ 2 * (3 : ℝ) ^ (ε * L) := by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ (ε * L) := Real.one_le_rpow (by norm_num) (by positivity)
      linarith
    linarith
  obtain ⟨K₁, hK₁, hlin₁⟩ := hlin_bound (η / 2) (by positivity)
  obtain ⟨K₂, hK₂, hlin₂⟩ := hlin_bound (D / 8) (by positivity)
  set C_tot : ℝ := 2 + 3 * K₁ + 11664 * C * K₂
  have hCtot : 0 < C_tot := by positivity
  refine StarDense.of_dyadic C_tot D_out hCtot hDout0 hDout1 fun L => ?_
  have hlog_eq : ∀ n ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), Nat.log 2 n = L := by
    intro n hn
    simp only [Finset.mem_Ico] at hn
    exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr hn
  have hfilt_eq : ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter
        (fun n => n ∉ {n : ℕ | T^[Nat.log 2 n] n ∈ S})).card =
      ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => T^[L] n ∉ S)).card := by
    congr 1
    ext n
    simp only [Finset.mem_filter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hn, h⟩
      refine ⟨hn, ?_⟩
      rwa [hlog_eq n hn] at h
    · rintro ⟨hn, h⟩
      refine ⟨hn, ?_⟩
      rw [hlog_eq n hn]
      exact h
  suffices hgoal : (((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter
      (fun n => T^[L] n ∉ S)).card : ℝ) ≤ C_tot * ((2 ^ L : ℕ) : ℝ) ^ (1 - D_out) by
    have hcard_r : (((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter
        (fun n => n ∉ {n : ℕ | T^[Nat.log 2 n] n ∈ S})).card : ℝ) =
        (((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => T^[L] n ∉ S)).card : ℝ) := by
      exact_mod_cast hfilt_eq
    refine le_trans (le_of_eq ?_) hgoal
    convert hcard_r
  set A : ℕ := ⌊(1 / 2 - 2 * η) * L⌋₊
  set B : ℕ := ⌊η * L⌋₊
  set R : ℕ := ⌊3 * η * L⌋₊ + 2
  set E1 := (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter
    (fun n => (popcount L (parityCode n L) : ℝ) ≤ (1 / 2 - η) * L)
  set E2 := (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter
    (fun n => (1 / 2 + η) * L ≤ (popcount L (parityCode n L) : ℝ))
  set E3 := (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter
    (fun n => 2 ^ L * 3 ^ B ≤ Ccode L (parityCode n L))
  set BadQ := (Finset.Icc 1 (2 * 3 ^ A)).filter
    (fun q => ∃ r ∈ Finset.range (R + 1), ∃ i ∈ Finset.range (2 * 3 ^ r), 3 ^ r * q + i ∉ S)
  set E4 := (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => (3 ^ A * n) / 2 ^ L ∈ BadQ)
  have hcover : (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => T^[L] n ∉ S) ⊆
      E1 ∪ E2 ∪ E3 ∪ E4 := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    by_cases h1 : (popcount L (parityCode n L) : ℝ) ≤ (1 / 2 - η) * L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hn.1, h1⟩)))
    by_cases h2 : (1 / 2 + η) * L ≤ (popcount L (parityCode n L) : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hn.1, h2⟩)))
    by_cases h3 : 2 ^ L * 3 ^ B ≤ Ccode L (parityCode n L)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hn.1, h3⟩))
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn.1, ?_⟩)
    push Not at h1 h2 h3
    set a := oddCount T n L
    have ha_eq : popcount L (parityCode n L) = a := popcount_parityCode n L
    rw [ha_eq] at h1 h2
    have hA_le : (A : ℝ) ≤ (1 / 2 - 2 * η) * L := Nat.floor_le (by nlinarith)
    have hA_gt : (1 / 2 - 2 * η) * L - 1 < (A : ℝ) := Nat.sub_one_lt_floor _
    have hB_le : (B : ℝ) ≤ η * L := Nat.floor_le (by positivity)
    have hA_le_a : A ≤ a := by
      have : (A : ℝ) < (a : ℝ) := by linarith
      exact_mod_cast this.le
    set r := a - A
    have hB_le_r : B ≤ r := by
      have : (B : ℝ) < (r : ℝ) := by rw [Nat.cast_sub hA_le_a]; linarith
      exact_mod_cast this.le
    have hr_le_R : r < R + 1 := by
      have hr_real : (r : ℝ) < 3 * η * L + 1 := by rw [Nat.cast_sub hA_le_a]; linarith
      have hR_ge : 3 * η * L - 1 < (⌊3 * η * L⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have : (r : ℝ) < (R : ℝ) + 1 := by simp only [R]; push_cast; linarith
      exact_mod_cast this
    set q := (3 ^ A * n) / 2 ^ L
    have hq_ge : 1 ≤ q := by
      have hn_ge : 2 ^ L ≤ n := (Finset.mem_Ico.mp hn.1).1
      have : 2 ^ L ≤ 3 ^ A * n := by
        calc 2 ^ L ≤ 1 * n := by omega
          _ ≤ 3 ^ A * n := Nat.mul_le_mul_right n (Nat.one_le_pow A 3 (by norm_num))
      exact Nat.div_pos this (by positivity)
    have hq_le : q ≤ 2 * 3 ^ A := by
      have hn_lt : n < 2 ^ (L + 1) := (Finset.mem_Ico.mp hn.1).2
      have : 3 ^ A * n < (2 * 3 ^ A) * 2 ^ L := by
        calc 3 ^ A * n < 3 ^ A * 2 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left hn_lt (by positivity)
          _ = (2 * 3 ^ A) * 2 ^ L := by rw [pow_succ]; ring
      exact ((Nat.div_lt_iff_lt_mul (by positivity)).mpr this).le
    have hlin := collatz_linear_eq n L
    have h3a : 3 ^ a = 3 ^ r * 3 ^ A := by rw [← pow_add, Nat.sub_add_cancel hA_le_a]
    have h3q_le : 3 ^ r * q ≤ T^[L] n := by
      have h1' : 2 ^ L * q ≤ 3 ^ A * n := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
      have h2' : 2 ^ L * (3 ^ r * q) ≤ 2 ^ L * T^[L] n := by
        rw [hlin, h3a]
        calc 2 ^ L * (3 ^ r * q) = 3 ^ r * (2 ^ L * q) := by ring
          _ ≤ 3 ^ r * (3 ^ A * n) := Nat.mul_le_mul_left _ h1'
          _ ≤ 3 ^ r * 3 ^ A * n + Ccode L (parityCode n L) := by nlinarith
      exact Nat.le_of_mul_le_mul_left h2' (by positivity)
    have h3q_lt : T^[L] n < 3 ^ r * q + 2 * 3 ^ r := by
      have hrem : 3 ^ A * n < (q + 1) * 2 ^ L := by
        rw [add_mul, one_mul]
        exact Nat.lt_div_mul_add (a := 3 ^ A * n) (b := 2 ^ L) (by positivity)
      have hC_lt : Ccode L (parityCode n L) < 2 ^ L * 3 ^ r := by
        calc Ccode L (parityCode n L) < 2 ^ L * 3 ^ B := h3
          _ ≤ 2 ^ L * 3 ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hB_le_r)
      have h2' : 2 ^ L * T^[L] n < 2 ^ L * (3 ^ r * q + 2 * 3 ^ r) := by
        rw [hlin, h3a]
        calc 3 ^ r * 3 ^ A * n + Ccode L (parityCode n L)
            = 3 ^ r * (3 ^ A * n) + Ccode L (parityCode n L) := by ring
          _ < 3 ^ r * ((q + 1) * 2 ^ L) + 2 ^ L * 3 ^ r := by
              have := Nat.mul_lt_mul_of_pos_left hrem (by positivity : 0 < 3 ^ r)
              omega
          _ = 2 ^ L * (3 ^ r * q + 2 * 3 ^ r) := by ring
      exact Nat.lt_of_mul_lt_mul_left h2'
    simp only [BadQ, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hq_ge, hq_le⟩, r, Finset.mem_range.mpr hr_le_R, T^[L] n - 3 ^ r * q,
      Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_sub_of_le h3q_le]
    exact hn.2
  have h2L_rpow : ((2 ^ L : ℕ) : ℝ) ^ (1 - D_out) = (2 ^ L : ℝ) * ((2 : ℝ) ^ (-D_out * L)) := by
    push_cast
    rw [Real.rpow_sub (by positivity), Real.rpow_one, div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), ← Real.rpow_natCast (2 : ℝ) L,
      ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  have hE1 : (E1.card : ℝ) ≤ (2 ^ L : ℝ) * ((2 : ℝ) ^ (-D_out * L)) := by
    have h1 := card_filter_Ico_eq_card_filter_code L (fun c => (popcount L c : ℝ) ≤ (1 / 2 - η) * L)
    rw [show E1.card = _ from h1]
    refine (chernoff_lower_tail L η hη0 hη1).trans ?_
    gcongr
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hD_le : D_out ≤ η ^ 2 / (4 * Real.log 2) := min_le_left _ _
    have hmul : D_out * Real.log 2 ≤ η ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right hD_le hlog2_pos.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hlog2_pos)] at this
    nlinarith
  have hE2 : (E2.card : ℝ) ≤ (2 ^ L : ℝ) * ((2 : ℝ) ^ (-D_out * L)) := by
    have h2 := card_filter_Ico_eq_card_filter_code L (fun c => (1 / 2 + η) * L ≤ (popcount L c : ℝ))
    rw [show E2.card = _ from h2]
    refine (chernoff_upper_tail L η hη0 hη1).trans ?_
    gcongr
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hD_le : D_out ≤ η ^ 2 / (4 * Real.log 2) := min_le_left _ _
    have hmul : D_out * Real.log 2 ≤ η ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right hD_le hlog2_pos.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hlog2_pos)] at this
    nlinarith
  have hE3 : (E3.card : ℝ) ≤ (3 * K₁) * ((2 ^ L : ℝ) * ((2 : ℝ) ^ (-D_out * L))) := by
    have h3 := card_filter_Ico_eq_card_filter_code L (fun c => 2 ^ L * 3 ^ B ≤ Ccode L c)
    rw [show E3.card = _ from h3]
    have hmk := markov_Ccode L B
    have hdiv : ((((Finset.range (2 ^ L)).filter (fun c => 2 ^ L * 3 ^ B ≤ Ccode L c)).card : ℝ)) ≤
        (L : ℝ) * (2 ^ L : ℝ) / (3 ^ B : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have h4L : (4 ^ L : ℝ) = (2 ^ L : ℝ) * (2 ^ L : ℝ) := by rw [← mul_pow]; norm_num
      have h2pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
      have hmul : ((((Finset.range (2 ^ L)).filter (fun c => 2 ^ L * 3 ^ B ≤ Ccode L c)).card : ℝ) *
          (3 ^ B : ℝ)) * (2 ^ L : ℝ) ≤ ((L : ℝ) * (2 ^ L : ℝ)) * (2 ^ L : ℝ) := by
        calc ((((Finset.range (2 ^ L)).filter (fun c => 2 ^ L * 3 ^ B ≤ Ccode L c)).card : ℝ) *
              (3 ^ B : ℝ)) * (2 ^ L : ℝ)
            = (((Finset.range (2 ^ L)).filter (fun c => 2 ^ L * 3 ^ B ≤ Ccode L c)).card : ℝ) *
                ((2 ^ L : ℝ) * (3 ^ B : ℝ)) := by ring
          _ ≤ (L : ℝ) * (4 ^ L : ℝ) := hmk
          _ = ((L : ℝ) * (2 ^ L : ℝ)) * (2 ^ L : ℝ) := by rw [h4L]; ring
      exact le_of_mul_le_mul_right hmul h2pos
    have hB_gt : η * L - 1 < (B : ℝ) := Nat.sub_one_lt_floor _
    have h3B_ge : (3 : ℝ) ^ (η * L) / 3 ≤ (3 ^ B : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
      calc (3 : ℝ) ^ (η * L)
          = (3 : ℝ) ^ ((η * L - 1) + 1) := by ring_nf
        _ ≤ (3 : ℝ) ^ ((B : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (3 : ℝ) ^ (B : ℝ) * 3 := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
        _ = (3 ^ B : ℝ) * 3 := by rw [Real.rpow_natCast]
    have hL_le : (L : ℝ) ≤ K₁ * (3 : ℝ) ^ ((η / 2) * L) := by linarith [hlin₁ L]
    have h3_decay : (3 : ℝ) ^ (-(η / 2) * L) ≤ (2 : ℝ) ^ (-D_out * L) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hD_le : D_out ≤ η ^ 2 / (4 * Real.log 2) := min_le_left _ _
      have hmul : D_out * Real.log 2 ≤ η ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_right hD_le hlog2_pos.le
        rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hlog2_pos)] at this
      have hη_le : η ^ 2 / 4 ≤ (η / 2) * Real.log 3 := by
        have := half_le_log_two
        nlinarith
      nlinarith
    calc ((((Finset.range (2 ^ L)).filter (fun c => 2 ^ L * 3 ^ B ≤ Ccode L c)).card : ℝ))
        ≤ (L : ℝ) * (2 ^ L : ℝ) / (3 ^ B : ℝ) := hdiv
      _ ≤ (K₁ * (3 : ℝ) ^ ((η / 2) * L)) * (2 ^ L : ℝ) / ((3 : ℝ) ^ (η * L) / 3) := by gcongr
      _ = (3 * K₁) * (2 ^ L : ℝ) * ((3 : ℝ) ^ ((η / 2) * L) / (3 : ℝ) ^ (η * L)) := by ring
      _ = (3 * K₁) * (2 ^ L : ℝ) * (3 : ℝ) ^ (-(η / 2) * L) := by
          rw [← Real.rpow_sub (by norm_num)]; congr 2; ring
      _ ≤ (3 * K₁) * (2 ^ L : ℝ) * (2 : ℝ) ^ (-D_out * L) :=
          mul_le_mul_of_nonneg_left h3_decay (by positivity)
      _ = (3 * K₁) * ((2 ^ L : ℝ) * ((2 : ℝ) ^ (-D_out * L))) := by ring
  have hE4 : (E4.card : ℝ) ≤ (11664 * C * K₂) * ((2 ^ L : ℝ) * ((2 : ℝ) ^ (-D_out * L))) := by
    have hpre := card_preimage_floor_scale L A BadQ
    have hBadQ_sub : BadQ ⊆
        (Finset.range (R + 1)).biUnion (fun r =>
          (Finset.range (2 * 3 ^ r)).biUnion (fun i =>
            (Finset.Icc 1 (2 * 3 ^ A)).filter (fun q => 3 ^ r * q + i ∉ S))) := by
      intro q hq
      simp only [BadQ, Finset.mem_filter, Finset.mem_biUnion] at hq ⊢
      rcases hq.2 with ⟨r, hr, i, hi, hnot⟩
      exact ⟨r, hr, i, hi, hq.1, hnot⟩
    have hBadQ_card : (BadQ.card : ℝ) ≤
        ((R + 1 : ℕ) : ℝ) * ((2 * 3 ^ R : ℕ) : ℝ) * (C * ((4 * 3 ^ (A + R) : ℕ) : ℝ) ^ (1 - D)) := by
      have hstep1 : BadQ.card ≤ ∑ r ∈ Finset.range (R + 1),
          ∑ i ∈ Finset.range (2 * 3 ^ r),
            ((Finset.Icc 1 (2 * 3 ^ A)).filter (fun q => 3 ^ r * q + i ∉ S)).card := by
        refine (Finset.card_le_card hBadQ_sub).trans (Finset.card_biUnion_le.trans ?_)
        exact Finset.sum_le_sum fun r _ => Finset.card_biUnion_le
      have hinner : ∀ r ∈ Finset.range (R + 1), ∀ i ∈ Finset.range (2 * 3 ^ r),
          (((Finset.Icc 1 (2 * 3 ^ A)).filter (fun q => 3 ^ r * q + i ∉ S)).card : ℝ) ≤
            C * ((4 * 3 ^ (A + R) : ℕ) : ℝ) ^ (1 - D) := by
        intro r hr i hi
        have hr_le : r ≤ R := by have := Finset.mem_range.mp hr; omega
        have hi_lt : i < 2 * 3 ^ r := Finset.mem_range.mp hi
        have hinj : ((Finset.Icc 1 (2 * 3 ^ A)).filter (fun q => 3 ^ r * q + i ∉ S)).card ≤
            ((Finset.Icc 1 (4 * 3 ^ (A + R))).filter (fun m => m ∉ S)).card := by
          refine Finset.card_le_card_of_injOn (fun q => 3 ^ r * q + i) ?_ ?_
          · intro q hq
            simp only [Finset.coe_filter, Finset.mem_Icc] at hq ⊢
            refine ⟨⟨?_, ?_⟩, hq.2⟩
            · have : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
              nlinarith [hq.1.1]
            · have h3r : 3 ^ r ≤ 3 ^ R := Nat.pow_le_pow_right (by norm_num) hr_le
              have h3A : 1 ≤ 3 ^ A := Nat.one_le_pow A 3 (by norm_num)
              calc 3 ^ r * q + i
                  ≤ 3 ^ r * (2 * 3 ^ A) + 2 * 3 ^ r := by nlinarith [hq.1.2]
                _ ≤ 3 ^ R * (2 * 3 ^ A) + 2 * 3 ^ R * 3 ^ A := by nlinarith
                _ = 4 * (3 ^ A * 3 ^ R) := by ring
                _ = 4 * 3 ^ (A + R) := by rw [← pow_add]
          · intro a _ b _ hab
            dsimp only at hab
            have h3pos : 0 < 3 ^ r := by positivity
            have : 3 ^ r * a = 3 ^ r * b := by omega
            exact Nat.eq_of_mul_eq_mul_left h3pos this
        calc (((Finset.Icc 1 (2 * 3 ^ A)).filter (fun q => 3 ^ r * q + i ∉ S)).card : ℝ)
            ≤ (((Finset.Icc 1 (4 * 3 ^ (A + R))).filter (fun m => m ∉ S)).card : ℝ) := by
              exact_mod_cast hinj
          _ ≤ C * ((4 * 3 ^ (A + R) : ℕ) : ℝ) ^ (1 - D) :=
              hS _ (by have := Nat.one_le_pow (A + R) 3 (by norm_num); omega)
      calc (BadQ.card : ℝ)
          ≤ ∑ r ∈ Finset.range (R + 1), ∑ i ∈ Finset.range (2 * 3 ^ r),
              (((Finset.Icc 1 (2 * 3 ^ A)).filter (fun q => 3 ^ r * q + i ∉ S)).card : ℝ) := by
            exact_mod_cast hstep1
        _ ≤ ∑ r ∈ Finset.range (R + 1), ∑ _i ∈ Finset.range (2 * 3 ^ r),
              (C * ((4 * 3 ^ (A + R) : ℕ) : ℝ) ^ (1 - D)) :=
            Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun i hi => hinner r hr i hi
        _ = ∑ r ∈ Finset.range (R + 1),
              ((2 * 3 ^ r : ℕ) : ℝ) * (C * ((4 * 3 ^ (A + R) : ℕ) : ℝ) ^ (1 - D)) := by simp
        _ ≤ ∑ _r ∈ Finset.range (R + 1),
              ((2 * 3 ^ R : ℕ) : ℝ) * (C * ((4 * 3 ^ (A + R) : ℕ) : ℝ) ^ (1 - D)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr_le : r ≤ R := by have := Finset.mem_range.mp hr; omega
            gcongr
        _ = ((R + 1 : ℕ) : ℝ) * ((2 * 3 ^ R : ℕ) : ℝ) * (C * ((4 * 3 ^ (A + R) : ℕ) : ℝ) ^ (1 - D)) := by
            simp [mul_assoc]
    have h3A_le_2L : (3 ^ A : ℝ) ≤ (2 ^ L : ℝ) := by
      have hA_le : (A : ℝ) ≤ (1 / 2) * L := by
        have hnn : (0 : ℝ) ≤ (1 / 2 - 2 * η) * L :=
          mul_nonneg (by linarith) (Nat.cast_nonneg L)
        have hfl : (A : ℝ) ≤ (1 / 2 - 2 * η) * L := Nat.floor_le hnn
        have hηL : (0 : ℝ) ≤ 2 * η * L := mul_nonneg (by linarith) (Nat.cast_nonneg L)
        linarith
      calc (3 ^ A : ℝ) = (3 : ℝ) ^ (A : ℝ) := (Real.rpow_natCast 3 A).symm
        _ ≤ (3 : ℝ) ^ ((1 / 2 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hA_le
        _ = ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ L := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ L := by
            refine pow_le_pow_left₀ (by positivity) ?_ L
            rw [← Real.sqrt_eq_rpow]
            have : Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
            norm_num at this; exact this
    have hmul_le : ((2 ^ L / 3 ^ A + 2 : ℕ) : ℝ) ≤ 3 * ((2 ^ L : ℝ) / (3 ^ A : ℝ)) := by
      have hdiv_le : ((2 ^ L / 3 ^ A : ℕ) : ℝ) ≤ (2 ^ L : ℝ) / (3 ^ A : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (2 ^ L) (3 ^ A)
      have h1_le : (1 : ℝ) ≤ (2 ^ L : ℝ) / (3 ^ A : ℝ) := by
        rw [one_le_div (by positivity)]; exact h3A_le_2L
      push_cast; linarith
    have h4pow : ((4 * 3 ^ (A + R) : ℕ) : ℝ) ^ (1 - D) ≤ 4 * (3 : ℝ) ^ ((A + R : ℝ) * (1 - D)) := by
      push_cast
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have h4le : (4 : ℝ) ^ (1 - D) ≤ 4 := by
        calc (4 : ℝ) ^ (1 - D) ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := Real.rpow_one 4
      have h3eq : ((3 : ℝ) ^ (A + R)) ^ (1 - D) = (3 : ℝ) ^ ((A + R : ℝ) * (1 - D)) := by
        rw [← Real.rpow_natCast (3 : ℝ) (A + R), ← Real.rpow_mul (by norm_num)]
        push_cast; rfl
      rw [h3eq]; gcongr
    have hR_le : (R : ℝ) ≤ 3 * η * L + 2 := by
      have := Nat.floor_le (a := 3 * η * L) (by positivity)
      simp only [R]; push_cast; linarith
    have hR1_le : ((R + 1 : ℕ) : ℝ) ≤ 2 * (K₂ * (3 : ℝ) ^ ((D / 8) * L)) := by
      have h3ηL : 3 * η * (L : ℝ) ≤ (L : ℝ) := by
        have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        nlinarith
      have h1 : ((R + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) + 2) := by push_cast; linarith
      linarith [hlin₂ L]
    have hE4_raw : (E4.card : ℝ) ≤ (BadQ.card : ℝ) * ((2 ^ L / 3 ^ A + 2 : ℕ) : ℝ) := by
      exact_mod_cast hpre
    have hexp_3 : (3 ^ R : ℝ) * (3 : ℝ) ^ ((A + R : ℝ) * (1 - D)) / (3 ^ A : ℝ) =
        (3 : ℝ) ^ ((R : ℝ) * (2 - D) - D * (A : ℝ)) := by
      rw [← Real.rpow_natCast (3 : ℝ) R, ← Real.rpow_natCast (3 : ℝ) A,
        ← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num)]
      congr 1; ring
    have hA_gt : (1 / 2 - 2 * η) * L - 1 < (A : ℝ) := Nat.sub_one_lt_floor _
    have hexp_le : (R : ℝ) * (2 - D) - D * (A : ℝ) ≤ -(D / 4) * L + 5 := by
      have h1 : (R : ℝ) * (2 - D) ≤ (3 * η * L + 2) * 2 := by nlinarith
      have h2 : D * (A : ℝ) ≥ D * ((1 / 2 - 2 * η) * L - 1) := by nlinarith
      have h3 : 2 * η * D ≤ D / 16 := by nlinarith
      nlinarith
    have h3_comb : (3 : ℝ) ^ ((D / 8) * L) * (3 : ℝ) ^ (-(D / 4) * L + 5) ≤
        243 * (2 : ℝ) ^ (-D_out * L) := by
      have h1 : (3 : ℝ) ^ ((D / 8) * L) * (3 : ℝ) ^ (-(D / 4) * L + 5) =
          (3 : ℝ) ^ (5 : ℝ) * (3 : ℝ) ^ (-(D / 8) * L) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      rw [h1]
      have h35 : (3 : ℝ) ^ (5 : ℝ) = 243 := by norm_num
      rw [h35]
      gcongr
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hD_le : D_out ≤ D / 8 := min_le_right _ _
      have h1' : D_out * Real.log 2 ≤ (D / 8) * Real.log 3 :=
        mul_le_mul hD_le hlog2_lt_log3.le hlog2_pos.le (by positivity)
      have h2' : (D_out * Real.log 2) * (L : ℝ) ≤ ((D / 8) * Real.log 3) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right h1' (Nat.cast_nonneg L)
      linarith
    calc (E4.card : ℝ)
        ≤ (BadQ.card : ℝ) * ((2 ^ L / 3 ^ A + 2 : ℕ) : ℝ) := hE4_raw
      _ ≤ (((R + 1 : ℕ) : ℝ) * ((2 * 3 ^ R : ℕ) : ℝ) *
            (C * ((4 * 3 ^ (A + R) : ℕ) : ℝ) ^ (1 - D))) * (3 * ((2 ^ L : ℝ) / (3 ^ A : ℝ))) := by
          gcongr
      _ ≤ (2 * (K₂ * (3 : ℝ) ^ ((D / 8) * L)) * (2 * (3 ^ R : ℝ)) *
            (C * (4 * (3 : ℝ) ^ ((A + R : ℝ) * (1 - D))))) * (3 * ((2 ^ L : ℝ) / (3 ^ A : ℝ))) := by
          have h23R : ((2 * 3 ^ R : ℕ) : ℝ) = 2 * (3 ^ R : ℝ) := by push_cast; rfl
          rw [h23R]
          gcongr
      _ = 48 * C * K₂ * (2 ^ L : ℝ) * (3 : ℝ) ^ ((D / 8) * L) *
            ((3 ^ R : ℝ) * (3 : ℝ) ^ ((A + R : ℝ) * (1 - D)) / (3 ^ A : ℝ)) := by ring
      _ = 48 * C * K₂ * (2 ^ L : ℝ) *
            ((3 : ℝ) ^ ((D / 8) * L) * (3 : ℝ) ^ ((R : ℝ) * (2 - D) - D * (A : ℝ))) := by
          rw [hexp_3]; ring
      _ ≤ 48 * C * K₂ * (2 ^ L : ℝ) *
            ((3 : ℝ) ^ ((D / 8) * L) * (3 : ℝ) ^ (-(D / 4) * L + 5)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hexp_le)
              (by positivity))
            (by positivity)
      _ ≤ 48 * C * K₂ * (2 ^ L : ℝ) * (243 * (2 : ℝ) ^ (-D_out * L)) := by gcongr
      _ = (11664 * C * K₂) * ((2 ^ L : ℝ) * ((2 : ℝ) ^ (-D_out * L))) := by ring
  have hcard_tot :
      (((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => T^[L] n ∉ S)).card : ℝ) ≤
      (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) + (E4.card : ℝ) := by
    have hnat : ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => T^[L] n ∉ S)).card ≤
        E1.card + E2.card + E3.card + E4.card := by
      calc ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => T^[L] n ∉ S)).card
          ≤ (E1 ∪ E2 ∪ E3 ∪ E4).card := Finset.card_le_card hcover
        _ ≤ (E1 ∪ E2 ∪ E3).card + E4.card := Finset.card_union_le _ _
        _ ≤ (E1 ∪ E2).card + E3.card + E4.card := by linarith [Finset.card_union_le (E1 ∪ E2) E3]
        _ ≤ E1.card + E2.card + E3.card + E4.card := by linarith [Finset.card_union_le E1 E2]
    exact_mod_cast hnat
  rw [h2L_rpow]
  calc (((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => T^[L] n ∉ S)).card : ℝ)
      ≤ (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) + (E4.card : ℝ) := hcard_tot
    _ ≤ (2 ^ L : ℝ) * ((2 : ℝ) ^ (-D_out * L)) + (2 ^ L : ℝ) * ((2 : ℝ) ^ (-D_out * L)) +
        (3 * K₁) * ((2 ^ L : ℝ) * ((2 : ℝ) ^ (-D_out * L))) +
        (11664 * C * K₂) * ((2 ^ L : ℝ) * ((2 : ℝ) ^ (-D_out * L))) := by linarith
    _ = C_tot * ((2 ^ L : ℝ) * ((2 : ℝ) ^ (-D_out * L))) := by simp only [C_tot]; ring

/-! ### Part 5: Iterating 11 times to prove S0415 -/

private def blockStep (n : ℕ) : ℕ := T^[Nat.log 2 n] n

private def stepSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => Nat.log 2 n + stepSum k (blockStep n)

private lemma T_iter_stepSum (k n : ℕ) : T^[stepSum k n] n = blockStep^[k] n := by
  induction k generalizing n with
  | zero => simp [stepSum]
  | succ k ih =>
    rw [stepSum, Nat.add_comm, Function.iterate_add_apply, Function.iterate_succ_apply]
    exact ih (blockStep n)

private def GoodBlock : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (99 : ℝ) * (Nat.log 2 n : ℝ) ≤ 200 * (oddCount T n (Nat.log 2 n) : ℝ)}

private lemma starDense_goodBlock : StarDense GoodBlock := by
  set η : ℝ := 1 / 200 with hη_def
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D₀ : ℝ := η ^ 2 / (4 * Real.log 2) with hD₀_def
  have hD₀0 : 0 < D₀ := by positivity
  have hD₀1 : D₀ < 1 := by
    have := half_le_log_two
    dsimp only [D₀, η]
    rw [div_lt_one (by positivity)]
    nlinarith
  refine StarDense.of_dyadic 1 D₀ (by norm_num) hD₀0 hD₀1 fun L => ?_
  have hlog_eq : ∀ n ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), Nat.log 2 n = L := by
    intro n hn
    simp only [Finset.mem_Ico] at hn
    exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr hn
  have hsub : (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => n ∉ GoodBlock) ⊆
      (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter
        (fun n => (popcount L (parityCode n L) : ℝ) ≤ (1 / 2 - η) * L) := by
    intro n hn
    simp only [Finset.mem_filter, GoodBlock, Set.mem_ofPred_eq, not_and_or, not_le] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have hL := hlog_eq n hn.1
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Ico.mp hn.1).1
      have : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
      omega
    rcases hn.2 with h | h
    · omega
    · rw [hL] at h
      rw [popcount_parityCode]
      simp only [η]; linarith
  have hcard : (((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => n ∉ GoodBlock)).card : ℝ) ≤
      (((Finset.range (2 ^ L)).filter (fun c => (popcount L c : ℝ) ≤ (1 / 2 - η) * L)).card : ℝ) := by
    rw [← card_filter_Ico_eq_card_filter_code L (fun c => (popcount L c : ℝ) ≤ (1 / 2 - η) * L)]
    exact_mod_cast Finset.card_le_card hsub
  have h2L_rpow : ((2 ^ L : ℕ) : ℝ) ^ (1 - D₀) = (2 ^ L : ℝ) * ((2 : ℝ) ^ (-D₀ * L)) := by
    push_cast
    rw [Real.rpow_sub (by positivity), Real.rpow_one, div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), ← Real.rpow_natCast (2 : ℝ) L,
      ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  rw [one_mul, h2L_rpow]
  refine hcard.trans ((chernoff_lower_tail L η (by norm_num) (by norm_num)).trans ?_)
  gcongr
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hmul : D₀ * Real.log 2 = η ^ 2 / 4 := by
    simp only [D₀]; field_simp
  nlinarith

private lemma starDense_iter_goodBlock (M : ℕ) :
    StarDense {n : ℕ | ∀ i < M, blockStep^[i] n ∈ GoodBlock} := by
  induction M with
  | zero =>
    have heq0 : {n : ℕ | ∀ i < 0, blockStep^[i] n ∈ GoodBlock} = Set.univ := by
      ext n; simp
    rw [heq0]
    exact StarDense.univ
  | succ M ih =>
    have heq : {n : ℕ | ∀ i < M + 1, blockStep^[i] n ∈ GoodBlock} =
        GoodBlock ∩ {n : ℕ | blockStep n ∈ {m : ℕ | ∀ i < M, blockStep^[i] m ∈ GoodBlock}} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
        rw [← Function.iterate_succ_apply]
        exact h (i + 1) (by omega)
      · rintro ⟨h0, htail⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ i =>
          rw [Function.iterate_succ_apply]
          exact htail i (by omega)
    rw [heq]
    exact StarDense.inter starDense_goodBlock (StarDense.pullback_step ih)

private lemma log_blockStep_ge {n : ℕ} (hn : n ∈ GoodBlock) :
    (627 / 800 : ℝ) * (Nat.log 2 n : ℝ) - 1 ≤ (Nat.log 2 (blockStep n) : ℝ) := by
  rcases hn with ⟨hn1, ha⟩
  set L := Nat.log 2 n
  set a := oddCount T n L
  have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlin := collatz_linear_eq n L
  have h3a_le : 3 ^ a ≤ blockStep n := by
    have hmul : 2 ^ L * 3 ^ a ≤ 2 ^ L * blockStep n := by
      change 2 ^ L * 3 ^ a ≤ 2 ^ L * T^[L] n
      rw [hlin]
      calc 2 ^ L * 3 ^ a = 3 ^ a * 2 ^ L := by ring
        _ ≤ 3 ^ a * n := Nat.mul_le_mul_left _ h2L
        _ ≤ 3 ^ a * n + Ccode L (parityCode n L) := Nat.le_add_right _ _
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hfn_lt : blockStep n < 2 ^ (Nat.log 2 (blockStep n) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (blockStep n)
  have h3_lt : 3 ^ a < 2 ^ (Nat.log 2 (blockStep n) + 1) := lt_of_le_of_lt h3a_le hfn_lt
  have hpow12 : (3 ^ a) ^ 12 < (2 ^ (Nat.log 2 (blockStep n) + 1)) ^ 12 :=
    Nat.pow_lt_pow_left h3_lt (by norm_num)
  have h2_19 : 2 ^ 19 < 3 ^ 12 := by norm_num
  have h2_lt : 2 ^ (19 * a) < 2 ^ (12 * (Nat.log 2 (blockStep n) + 1)) := by
    calc 2 ^ (19 * a) = (2 ^ 19) ^ a := by rw [pow_mul]
      _ ≤ (3 ^ 12) ^ a := Nat.pow_le_pow_left h2_19.le a
      _ = (3 ^ a) ^ 12 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ (Nat.log 2 (blockStep n) + 1)) ^ 12 := hpow12
      _ = 2 ^ (12 * (Nat.log 2 (blockStep n) + 1)) := by rw [← pow_mul, mul_comm]
  have h19a : 19 * a < 12 * (Nat.log 2 (blockStep n) + 1) :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2_lt
  have h19a_r : (19 : ℝ) * (a : ℝ) < 12 * ((Nat.log 2 (blockStep n) : ℝ) + 1) := by
    exact_mod_cast h19a
  linarith

private lemma fast_k_bound {n k : ℕ} (hfast : 2 ^ (29 * k) < n ^ 29 * 3 ^ (14 * k)) :
    197 * k < 841 * (Nat.log 2 n + 1) := by
  have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h3_29 : 3 ^ 29 < 2 ^ 46 := by norm_num
  have h1 : (2 ^ (29 * k)) ^ 29 < (n ^ 29 * 3 ^ (14 * k)) ^ 29 :=
    Nat.pow_lt_pow_left hfast (by norm_num)
  have h2 : 2 ^ (841 * k) < 2 ^ (841 * (Nat.log 2 n + 1) + 644 * k) := by
    calc 2 ^ (841 * k) = (2 ^ (29 * k)) ^ 29 := by rw [← pow_mul]; ring_nf
      _ < (n ^ 29 * 3 ^ (14 * k)) ^ 29 := h1
      _ = (n ^ 29) ^ 29 * (3 ^ 29) ^ (14 * k) := by
          rw [mul_pow, ← pow_mul 3 (14 * k) 29, mul_comm (14 * k) 29, pow_mul 3 29 (14 * k)]
      _ ≤ ((2 ^ (Nat.log 2 n + 1)) ^ 29) ^ 29 * (2 ^ 46) ^ (14 * k) := by
          refine Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left hn_lt.le 29) 29)
            (Nat.pow_le_pow_left h3_29.le (14 * k))
      _ = 2 ^ (841 * (Nat.log 2 n + 1) + 644 * k) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
          congr 1; ring
  have h3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
  omega

private lemma not_fast_of_good11 {n : ℕ} (hL0 : 2000 ≤ Nat.log 2 n)
    (hgood : ∀ i < 11, blockStep^[i] n ∈ GoodBlock) :
    ¬ ∃ k, T^[k] n = 1 ∧ 2 ^ (29 * k) < n ^ 29 * 3 ^ (14 * k) := by
  rintro ⟨k, hk1, hfast⟩
  have hstep : ∀ i < 11,
      (627 / 800 : ℝ) * (Nat.log 2 (blockStep^[i] n) : ℝ) - 1 ≤
      (Nat.log 2 (blockStep^[i + 1] n) : ℝ) := by
    intro i hi
    rw [Function.iterate_succ_apply']
    exact log_blockStep_ge (hgood i hi)
  have h0 := hstep 0 (by omega)
  have h1 := hstep 1 (by omega)
  have h2 := hstep 2 (by omega)
  have h3 := hstep 3 (by omega)
  have h4 := hstep 4 (by omega)
  have h5 := hstep 5 (by omega)
  have h6 := hstep 6 (by omega)
  have h7 := hstep 7 (by omega)
  have h8 := hstep 8 (by omega)
  have h9 := hstep 9 (by omega)
  have h10 := hstep 10 (by omega)
  simp only [Function.iterate_zero, id_eq] at h0
  have hL0_r : (2000 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hL0
  have hL11_r : (2 : ℝ) ≤ (Nat.log 2 (blockStep^[11] n) : ℝ) := by linarith
  have hL11 : 2 ≤ Nat.log 2 (blockStep^[11] n) := by exact_mod_cast hL11_r
  have hsum_eq : stepSum 11 n =
      Nat.log 2 n + Nat.log 2 (blockStep^[1] n) + Nat.log 2 (blockStep^[2] n) +
      Nat.log 2 (blockStep^[3] n) + Nat.log 2 (blockStep^[4] n) + Nat.log 2 (blockStep^[5] n) +
      Nat.log 2 (blockStep^[6] n) + Nat.log 2 (blockStep^[7] n) + Nat.log 2 (blockStep^[8] n) +
      Nat.log 2 (blockStep^[9] n) + Nat.log 2 (blockStep^[10] n) := by
    simp only [stepSum, Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    omega
  have hfk := fast_k_bound hfast
  have hfk_r : (197 : ℝ) * (k : ℝ) < 841 * ((Nat.log 2 n : ℝ) + 1) := by exact_mod_cast hfk
  have hsum_r : (stepSum 11 n : ℝ) =
      (Nat.log 2 n : ℝ) + (Nat.log 2 (blockStep^[1] n) : ℝ) + (Nat.log 2 (blockStep^[2] n) : ℝ) +
      (Nat.log 2 (blockStep^[3] n) : ℝ) + (Nat.log 2 (blockStep^[4] n) : ℝ) +
      (Nat.log 2 (blockStep^[5] n) : ℝ) + (Nat.log 2 (blockStep^[6] n) : ℝ) +
      (Nat.log 2 (blockStep^[7] n) : ℝ) + (Nat.log 2 (blockStep^[8] n) : ℝ) +
      (Nat.log 2 (blockStep^[9] n) : ℝ) + (Nat.log 2 (blockStep^[10] n) : ℝ) := by
    exact_mod_cast hsum_eq
  have hk_lt_r : (k : ℝ) < (stepSum 11 n : ℝ) := by linarith
  have hk_le : k ≤ stepSum 11 n := by
    have : (k : ℝ) ≤ (stepSum 11 n : ℝ) := hk_lt_r.le
    exact_mod_cast this
  have hiter_le : blockStep^[11] n ≤ 2 := by
    rw [← T_iter_stepSum 11 n]
    have hsplit : stepSum 11 n = (stepSum 11 n - k) + k := (Nat.sub_add_cancel hk_le).symm
    rw [hsplit, Function.iterate_add_apply, hk1]
    exact T_iter_one_le_two _
  have hge4 : 4 ≤ blockStep^[11] n := by
    have hpos : blockStep^[11] n ≠ 0 := by
      intro hz; rw [hz] at hL11; simp at hL11
    have := Nat.pow_log_le_self 2 hpos
    have : 2 ^ 2 ≤ 2 ^ Nat.log 2 (blockStep^[11] n) := Nat.pow_le_pow_right (by norm_num) hL11
    omega
  omega

end Collatz.P.S0415Aux

theorem Collatz.P.S0415 : Collatz.S.S0415 := by
  have hS : Collatz.P.S0415Aux.StarDense
      ({n : ℕ | 2000 ≤ Nat.log 2 n} ∩
        {n : ℕ | ∀ i < 11, Collatz.P.S0415Aux.blockStep^[i] n ∈ Collatz.P.S0415Aux.GoodBlock}) :=
    Collatz.P.S0415Aux.StarDense.inter
      (Collatz.P.S0415Aux.StarDense.of_log_ge 2000)
      (Collatz.P.S0415Aux.starDense_iter_goodBlock 11)
  intro m hm
  obtain ⟨X, hX⟩ := hS.density_zero m hm
  refine ⟨X, fun x hx => ?_⟩
  have hsub : {n : ℕ | 0 < n ∧ n ≤ x ∧
        ∃ k, Collatz.T^[k] n = 1 ∧ 2 ^ (29 * k) < n ^ 29 * 3 ^ (14 * k)} ⊆
      {n : ℕ | 0 < n ∧ n ≤ x ∧
        n ∉ ({n : ℕ | 2000 ≤ Nat.log 2 n} ∩
          {n : ℕ | ∀ i < 11, Collatz.P.S0415Aux.blockStep^[i] n ∈ Collatz.P.S0415Aux.GoodBlock})} := by
    intro n hn
    refine ⟨hn.1, hn.2.1, ?_⟩
    rintro ⟨hbig, hgood⟩
    exact Collatz.P.S0415Aux.not_fast_of_good11 hbig hgood hn.2.2
  have hfin : {n : ℕ | 0 < n ∧ n ≤ x ∧
      n ∉ ({n : ℕ | 2000 ≤ Nat.log 2 n} ∩
        {n : ℕ | ∀ i < 11, Collatz.P.S0415Aux.blockStep^[i] n ∈ Collatz.P.S0415Aux.GoodBlock})}.Finite := by
    refine (Set.finite_Icc 1 x).subset fun n hn => ⟨hn.1, hn.2.1⟩
  have hnc := Set.ncard_le_ncard hsub hfin
  exact (Nat.mul_le_mul_left m hnc).trans (hX x hx)
