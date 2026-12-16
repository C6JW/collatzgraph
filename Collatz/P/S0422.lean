import Collatz.S.S0422
import Collatz.P.S0292

namespace Collatz.P.S0422Aux

open Collatz Real

private lemma exp_le_of_bound {x y : ℝ} {n : ℕ} (hx : |x| ≤ 1) (hn : 0 < n)
    (h : (∑ k ∈ Finset.range n, x ^ k / k.factorial) + |x| ^ n * ((n.succ : ℝ) / (n.factorial * n)) ≤ y) :
    Real.exp x ≤ y := by
  have hb := Real.exp_bound hx hn
  rw [abs_le] at hb
  linarith

private lemma log_4_3_bounds :
    (2876820724517809 : ℝ) / 10 ^ 16 ≤ log ((4 : ℝ) / 3) ∧
    log ((4 : ℝ) / 3) ≤ (2876820724517810 : ℝ) / 10 ^ 16 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    apply exp_le_of_bound (n := 13) (by norm_num) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 13)
    norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma log_9_8_bounds :
    (1177830356563834 : ℝ) / 10 ^ 16 ≤ log ((9 : ℝ) / 8) ∧
    log ((9 : ℝ) / 8) ≤ (1177830356563835 : ℝ) / 10 ^ 16 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    apply exp_le_of_bound (n := 11) (by norm_num) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 11)
    norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma log_2_3_gaps :
    (96 : ℝ) / 1500000000 ≤ (301994 : ℝ) * log 2 - (190537 : ℝ) * log 3 ∧
    (16785921 : ℝ) * log 2 - (10590737 : ℝ) * log 3 < 0 := by
  obtain ⟨hl1, hu1⟩ := log_4_3_bounds
  obtain ⟨hl2, hu2⟩ := log_9_8_bounds
  have h1 : log ((4 : ℝ) / 3) = 2 * log 2 - log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2 : log ((9 : ℝ) / 8) = 2 * log 3 - 3 * log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Real.log_pow]
    norm_num
  constructor <;> linarith only [hl1, hu1, hl2, hu2, h1, h2]

private lemma lattice {k a : ℕ} (p q r t : ℕ)
    (det : p * t = r * q + 1) (tp : 0 < t)
    (pos : 0 < (k : ℝ) * log 2 - a * log 3)
    (left : (k : ℝ) * log 2 - a * log 3 < (p : ℝ) * log 2 - q * log 3)
    (right : (r : ℝ) * log 2 - t * log 3 < 0) : q + t ≤ a := by
  let u : ℤ := (t : ℤ) * k - (r : ℤ) * a
  let v : ℤ := (p : ℤ) * a - (q : ℤ) * k
  have di : (p : ℤ) * t = (r : ℤ) * q + 1 := by exact_mod_cast det
  have ek : (k : ℤ) = u * p + v * r := by
    dsimp [u, v]
    linear_combination -(k : ℤ) * di
  have ea : (a : ℤ) = u * q + v * t := by
    dsimp [u, v]
    linear_combination -(a : ℤ) * di
  have kre : (k : ℝ) = (u : ℝ) * p + (v : ℝ) * r := by exact_mod_cast ek
  have are : (a : ℝ) = (u : ℝ) * q + (v : ℝ) * t := by exact_mod_cast ea
  let E := (p : ℝ) * log 2 - q * log 3
  let F := (r : ℝ) * log 2 - t * log 3
  have id : (k : ℝ) * log 2 - a * log 3 = u * E + v * F := by rw [kre, are]; dsimp [E, F]; ring
  have ep : 0 < E := pos.trans left
  have hu : 1 ≤ u := by
    have h : 0 < (u : ℝ) * log 2 := by
      dsimp [u]; push_cast
      linarith only [mul_pos (show (0 : ℝ) < t by positivity) pos,
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg a) right.le]
    have ht := pos_of_mul_pos_left h (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have : (0 : ℤ) < u := by exact_mod_cast ht
    omega
  have hv : 1 ≤ v := by
    by_contra! h
    have hn : (v : ℝ) ≤ 0 := by exact_mod_cast (show v ≤ 0 by omega)
    have hp : (1 : ℝ) ≤ u := by exact_mod_cast hu
    change (k : ℝ) * log 2 - a * log 3 < E at left
    change F < 0 at right
    linarith only [id, left, mul_le_mul_of_nonneg_right hp ep.le,
      mul_nonneg_of_nonpos_of_nonpos hn right.le]
  have hq := mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg q)
  have ht := mul_le_mul_of_nonneg_right hv (Int.natCast_nonneg t)
  simp only [one_mul] at hq ht
  omega

end Collatz.P.S0422Aux

open Collatz Real in
theorem Collatz.P.S0422 : Collatz.S.S0422 := by
  intro x p hx hp hcy ha
  obtain ⟨hpos, hlt⟩ := Collatz.P.S0292 x p hx hp hcy
  obtain ⟨hg1, hg2⟩ := Collatz.P.S0422Aux.log_2_3_gaps
  by_contra! hm
  have hm96 : (((Finset.range p).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card : ℝ) ≤ 96 := by
    exact_mod_cast (show _ ≤ 96 by omega)
  have hsmall : (p : ℝ) * log 2 - (oddCount T x p : ℝ) * log 3 <
      (301994 : ℝ) * log 2 - (190537 : ℝ) * log 3 := by
    linarith only [hlt, hm96, hg1]
  have hge := Collatz.P.S0422Aux.lattice 301994 190537 16785921 10590737
    (by decide) (by decide) hpos (by simpa using hsmall) (by simpa using hg2)
  omega
