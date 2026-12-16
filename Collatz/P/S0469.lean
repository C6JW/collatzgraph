import Collatz.S.S0469
import Mathlib.Data.Rat.Floor

namespace Collatz.P.S0469Aux

open Collatz Collatz.D

lemma Um3_pos {k : ℕ} (hk : 0 < k) : 0 < Um3 k := by
  unfold Um3
  split_ifs <;> omega

lemma Um3_iter_pos {m : ℕ} (hm : 0 < m) (j : ℕ) : 0 < Um3^[j] m := by
  induction j with
  | zero => exact hm
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact Um3_pos ih

lemma neg_nat_num (k : ℕ) : (-(k : ℚ)).num = -(k : ℤ) := by
  rw [← Rat.intCast_natCast, ← Int.cast_neg, Rat.num_intCast]

lemma TQ_neg_nat (k : ℕ) : TQ (-(k : ℚ)) = -((Um3 k : ℕ) : ℚ) := by
  unfold TQ Um3
  rw [neg_nat_num]
  by_cases h : k % 2 = 0
  · have hneg : (-(k : ℤ)) % 2 = 0 := by omega
    rw [ite_eq_left hneg, ite_eq_left h]
    have hk : (k : ℚ) = 2 * ((k / 2 : ℕ) : ℚ) := by
      have : k = 2 * (k / 2) := by omega
      exact_mod_cast this
    rw [hk]
    ring
  · have hneg : ¬ (-(k : ℤ)) % 2 = 0 := by omega
    rw [ite_eq_right hneg, ite_eq_right h]
    have hk1 : 1 ≤ 3 * k := by omega
    have hdiv : 3 * k - 1 = 2 * ((3 * k - 1) / 2) := by omega
    have hq : (3 * (k : ℚ) - 1) = 2 * (((3 * k - 1) / 2 : ℕ) : ℚ) := by
      have hnat : ((3 * k - 1 : ℕ) : ℚ) = 2 * (((3 * k - 1) / 2 : ℕ) : ℚ) := by
        exact_mod_cast hdiv
      rw [Nat.cast_sub hk1] at hnat
      push_cast at hnat
      linarith
    linarith

lemma TQ_iter_neg_nat (m j : ℕ) : TQ^[j] (-(m : ℚ)) = -((Um3^[j] m : ℕ) : ℚ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, TQ_neg_nat]

lemma oddCountQ_neg_nat (m t : ℕ) : oddCountQ (-(m : ℚ)) t = oddCount Um3 m t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold oddCountQ
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [oddCount]
    have hnum : (TQ^[t] (-(m : ℚ))).num = -((Um3^[t] m : ℕ) : ℤ) := by
      rw [TQ_iter_neg_nat, neg_nat_num]
    have hnotmem : t ∉ (Finset.range t).filter (fun j => (TQ^[j] (-(m : ℚ))).num % 2 ≠ 0) := by
      intro hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      omega
    by_cases hp : Um3^[t] m % 2 = 0
    · have hne : ¬ (TQ^[t] (-(m : ℚ))).num % 2 ≠ 0 := by rw [hnum]; omega
      rw [ite_eq_right hne, hp]
      exact ih
    · have hne : (TQ^[t] (-(m : ℚ))).num % 2 ≠ 0 := by rw [hnum]; omega
      have hmod1 : Um3^[t] m % 2 = 1 := by omega
      rw [ite_eq_left hne, Finset.card_insert_of_notMem hnotmem, hmod1]
      exact congrArg (· + 1) ih

end Collatz.P.S0469Aux

open Collatz Collatz.D Collatz.P.S0469Aux BigOperators in
theorem Collatz.P.S0469 : Collatz.S.S0469 := by
  intro h468 m hm
  have hden : (-(m : ℚ)).den % 2 = 1 := by
    rw [← Rat.intCast_natCast, ← Int.cast_neg, Rat.den_intCast]
  have hiff := h468 (-(m : ℚ)) hden
  have hval : ((-(4 * (-(m : ℚ)) + 1) : ℚ) : ℝ) = 4 * (m : ℝ) - 1 := by
    push_cast
    ring
  have hsum : ∀ N : ℕ,
      (∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCountQ (-(m : ℚ)) t)) =
      (∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount Um3 m t)) := by
    intro N
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [oddCountQ_neg_nat]
  have hneg_all : ∀ j : ℕ, TQ^[j] (-(m : ℚ)) < 0 := by
    intro j
    rw [TQ_iter_neg_nat]
    have hpos : (0 : ℚ) < ((Um3^[j] m : ℕ) : ℚ) := by
      exact_mod_cast Um3_iter_pos hm j
    linarith
  have hbdd : (∃ B : ℕ, ∀ j : ℕ, Um3^[j] m ≤ B) ↔
      (∃ B : ℚ, ∀ j : ℕ, |TQ^[j] (-(m : ℚ))| ≤ B) := by
    constructor
    · rintro ⟨B, hB⟩
      refine ⟨(B : ℚ), fun j => ?_⟩
      rw [TQ_iter_neg_nat, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hB j
    · rintro ⟨B, hB⟩
      refine ⟨Nat.ceil B, fun j => ?_⟩
      have hj := hB j
      rw [TQ_iter_neg_nat, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hj
      have hceil : B ≤ (Nat.ceil B : ℚ) := Nat.le_ceil B
      exact_mod_cast hj.trans hceil
  constructor
  · intro h
    have hrhs : (∃ B : ℚ, ∀ j : ℕ, |TQ^[j] (-(m : ℚ))| ≤ B) ∧
        ∀ j : ℕ, TQ^[j] (-(m : ℚ)) < 0 := ⟨hbdd.mp h, hneg_all⟩
    have hlhs := hiff.mpr hrhs
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hlhs ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    have := hN₀ N hN
    rwa [hsum N, hval] at this
  · intro h
    have hlhs : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |(∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCountQ (-(m : ℚ)) t)) -
          ((-(4 * (-(m : ℚ)) + 1) : ℚ) : ℝ)| < ε := by
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := h ε hε
      refine ⟨N₀, fun N hN => ?_⟩
      rw [hsum N, hval]
      exact hN₀ N hN
    exact hbdd.mpr (hiff.mp hlhs).1
