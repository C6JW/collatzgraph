import Collatz.S.S0070
import Collatz.P.S0051
import Collatz.P.S0008
import Collatz.P.S0020
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Collatz.P.S0070Aux

open Collatz Real Collatz.P.S0008Aux Collatz.P.S0020Aux.CollatzMCycles.Diophantine

private theorem log_upper {n k a : ℕ} (hn : 0 < n)
    (h : 2 ^ k * n ^ a ≤ (3 * n + 1) ^ a) :
    k * Real.log 2 - a * Real.log 3 ≤ (a : ℝ) / (3 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k * (n : ℝ) ^ a)
    (show (2 : ℝ) ^ k * (n : ℝ) ^ a ≤ (3 * n + 1 : ℝ) ^ a by exact_mod_cast h)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hl
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < (3 * (n : ℝ) + 1) / (3 * n))
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hn'.ne'] at he
  calc
    _ ≤ (a : ℝ) * (Real.log (3 * n + 1) - Real.log n - Real.log 3) := by linarith
    _ ≤ a * ((3 * (n : ℝ) + 1) / (3 * n) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp; ring

private theorem half_lcm (n : ℕ) (hn : 2 ≤ n) :
    D n ∣ D ((n + 1) / 2) * n.choose (n / 2) := by
  let m := (n + 1) / 2
  have hchoose := (Nat.choose_pos (show n / 2 ≤ n by omega)).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (D_ne_zero _) (mul_ne_zero (D_ne_zero _) hchoose)]
  intro p hp
  rw [Nat.factorization_lcmUpto n hp, Nat.factorization_mul (D_ne_zero _) hchoose,
    Finsupp.add_apply, Nat.factorization_lcmUpto _ hp]
  change Nat.log p n ≤ Nat.log p m + _
  by_cases he : Nat.log p n ≤ Nat.log p m
  · omega
  have hpn : p ≤ n := by by_contra! h; rw [Nat.log_of_lt h] at he; omega
  have hhalf := log_le_half n p hp hpn
  have hmono := Nat.log_mono_right (b := p) (show n / 2 ≤ m by dsimp [m]; omega)
  let e := Nat.log p n
  have hpowe : p ^ e ≤ n := Nat.pow_log_le_self p (by omega)
  have hmp : m < p ^ e := by
    by_contra! h
    exact he (Nat.le_log_of_pow_le hp.one_lt h)
  have hcarry : 1 ≤ (n.choose (n / 2)).factorization p := by
    rw [Nat.factorization_choose hp (by omega) (Nat.lt_succ_self (Nat.log p n))]
    apply Finset.card_pos.mpr
    refine ⟨e, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by dsimp [e]; omega, Nat.lt_succ_self _⟩, ?_⟩⟩
    have hl : n / 2 < p ^ e := by dsimp [m] at hmp; omega
    have hr : n - n / 2 < p ^ e := by dsimp [m] at hmp; omega
    rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr]
    omega
  omega

private theorem lcm_four (n : ℕ) : D n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 2
    · interval_cases n <;> decide
    have h := Nat.le_of_dvd (Nat.mul_pos (D_pos _) (Nat.choose_pos (by omega : n / 2 ≤ n)))
      (half_lcm n (by omega))
    have hc : n.choose (n / 2) ≤ 4 ^ (n / 2) := by
      have hb : n = (2 * (n / 2)) ∨ n = 2 * (n / 2) + 1 := by omega
      rcases hb with he | ho
      · calc
          _ ≤ 2 ^ n := Nat.choose_le_two_pow _ _
          _ = 4 ^ (n / 2) := by nth_rw 1 [he]; rw [pow_mul]; rfl
      · calc
          _ = (2 * (n / 2) + 1).choose (n / 2) := by congr 1
          _ ≤ _ := Nat.choose_middle_le_pow _
    calc
      _ ≤ _ := h
      _ ≤ 4 ^ ((n + 1) / 2) * 4 ^ (n / 2) := Nat.mul_le_mul (ih _ (by omega)) hc
      _ = 4 ^ n := by rw [← pow_add, show (n + 1) / 2 + n / 2 = n by omega]

private theorem kernel_ratio (x : ℝ) (hl : 35 ≤ x) (hu : x ≤ 42) :
    |N1_real x| ≤ (1 / 240 : ℝ) * (x * (70 - x)) ^ 2 := by
  rw [N1_real_eq_y, denom_eq_y]
  let y := (x - 35) ^ 2
  change |y * (y - 25) * (y - 49)| ≤ (1 / 240 : ℝ) * (1225 - y) ^ 2
  have hy : 0 ≤ y := sq_nonneg _
  have h49 : y ≤ 49 := by dsimp [y]; nlinarith
  have hd : (1225 - y) ^ 2 ≤ 1500625 := by nlinarith [mul_nonneg hy (show 0 ≤ 2450 - y by linarith)]
  have hA := mul_nonneg (show 0 ≤ 10529 - 200 * y by linarith) (sq_nonneg (3 * y - 32))
  have hB := mul_nonneg (show 0 ≤ 200 * y + 801 by linarith) (sq_nonneg (y - 39))
  rw [abs_le]
  constructor
  · nlinarith only [hd, hB, hy]
  · nlinarith only [hd, hA, sq_nonneg (y - 8), hy]

private theorem F_abs (s : ℕ) {x : ℝ} (hl : 35 ≤ x) (hu : x ≤ 42) :
    |F s x| ≤ (1 / 240 : ℝ) ^ s / 1176 := by
  have hd : 1176 ≤ x * (70 - x) := by rw [denom_eq_y]; nlinarith
  have hdpos : 0 < x * (70 - x) := by linarith
  have hr : |N1_real x| / (x * (70 - x)) ^ 2 ≤ (1 / 240 : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (kernel_ratio x hl hu)
  have h := pow_le_pow_left₀ (by positivity) hr s
  unfold F
  rw [abs_div, abs_pow, abs_pow, abs_of_pos hdpos, pow_succ, ← div_div, pow_mul, ← div_pow]
  exact div_le_div₀ (by positivity) h (by norm_num) hd

private theorem error_pair (s : ℕ) :
    |e1 s| + |e2 s| ≤ (4 / 15 : ℝ) ^ s := by
  have bound (b : ℝ) (hl : 35 ≤ b) (hu : b ≤ 42) :
      |∫ x in (35 : ℝ)..b, F s x| ≤ ((1 / 240 : ℝ) ^ s / 1176) * (b - 35) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (35 : ℝ)) (b := b)
      (f := F s) (C := (1 / 240 : ℝ) ^ s / 1176) (by
        intro x hx
        rw [Set.uIoc_of_le hl] at hx
        simpa only [Real.norm_eq_abs] using F_abs s hx.1.le (hx.2.trans hu))
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl), mul_comm] using h
  have hJ : |J1 s| + |J2 s| ≤ (1 / 70 : ℝ) * (1 / 240 : ℝ) ^ s := by
    have h₁ := bound 40 (by norm_num) (by norm_num)
    have h₂ := bound 42 (by norm_num) (by norm_num)
    unfold J1 J2
    linarith [show 0 ≤ (1 / 240 : ℝ) ^ s by positivity]
  have hD : (D (2 * s) : ℝ) ≤ 16 ^ s := by
    exact_mod_cast (show D (2 * s) ≤ 16 ^ s by simpa [pow_mul] using lcm_four (2 * s))
  rw [e1_eq, e2_eq, abs_mul, abs_mul, abs_of_pos (D_scale_pos s), ← mul_add]
  calc
    _ ≤ D_scale s * ((1 / 70 : ℝ) * (1 / 240 : ℝ) ^ s) :=
      mul_le_mul_of_nonneg_left hJ (D_scale_pos s).le
    _ ≤ (70 * 4 ^ s * 16 ^ s) * ((1 / 70 : ℝ) * (1 / 240 : ℝ) ^ s) := by unfold D_scale; gcongr
    _ = (4 / 15 : ℝ) ^ s := by
      have he : (4 : ℝ) ^ s * 16 ^ s * (1 / 240 : ℝ) ^ s = (4 / 15 : ℝ) ^ s := by
        rw [← mul_pow, ← mul_pow]; norm_num
      linarith only [he]

private theorem error_budget {b s : ℕ} (h : 10 * (b + 2) ≤ 19 * s) :
    (2 : ℕ) ^ (b + 2) * 4 ^ s ≤ 15 ^ s := by
  have swap (v : ℕ) : (v ^ s) ^ 10 = (v ^ 10) ^ s := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm s 10]
  apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
  calc
    _ = 2 ^ (10 * (b + 2)) * (4 ^ 10) ^ s := by
      rw [mul_pow, swap, ← pow_mul, Nat.mul_comm (b + 2) 10]
    _ ≤ 2 ^ (19 * s) * (4 ^ 10) ^ s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
    _ = (2 ^ 19 * 4 ^ 10) ^ s := by rw [pow_mul, mul_pow]
    _ ≤ (15 ^ 10) ^ s := Nat.pow_le_pow_left (by decide) _
    _ = _ := (swap 15).symm

private theorem impossible {n k a : ℕ} (h : Obstruction n k a) : False := by
  have ha : 0 < a := by
    by_contra! ha0
    obtain rfl : a = 0 := by omega
    have hp := h.product
    have hg := h.gap
    simp only [pow_zero, mul_one] at hp hg
    omega
  have hak : a < k := by
    by_contra! ha1
    exact h.gap.not_ge ((Nat.pow_le_pow_right (by decide) ha1).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) a))
  have hlarge := (large_exponents h).1
  let b := Nat.log 2 k
  have hb : 62 ≤ b := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 62 ≤ k)
  let m := (10 * (b + 2) + 18) / 38
  let s := 2 * m + 1
  have hwidth : 10 * (b + 2) ≤ 19 * s := by dsimp [s, m]; omega
  have hdegree : 24 * s + 7 ≤ 14 * b := by dsimp [s, m]; omega
  have hcap := error_budget hwidth
  have hkp : k < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hscale : 2 * a ≤ 2 ^ (b + 2) := by
    rw [show b + 2 = (b + 1) + 1 by omega, pow_succ]; omega
  have hnat : (2 * a) * 4 ^ s ≤ 15 ^ s := (Nat.mul_le_mul_right _ hscale).trans hcap
  have hreal : (2 * (a : ℝ)) * 4 ^ s ≤ 15 ^ s := by exact_mod_cast hnat
  have hsmall : (a : ℝ) * (|e1 s| + |e2 s|) ≤ 1 / 2 := by
    apply (mul_le_mul_of_nonneg_left (error_pair s) (Nat.cast_nonneg a)).trans
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hreal]
  let L := k - a
  have hsum : (a : ℝ) + (L : ℝ) = k := by dsimp [L]; rw [Nat.cast_sub hak.le]; ring
  have hpos : 0 < k * log 2 - a * log 3 := by
    have hh : (3 : ℝ) ^ a < 2 ^ k := by exact_mod_cast h.gap
    have := Real.log_lt_log (by positivity) hh
    rw [Real.log_pow, Real.log_pow] at this
    linarith
  have hu := log_upper h.positive h.product
  have hn2 : 2 ≤ n := by
    have := Nat.pow_le_pow_left (show 2 ≤ k by omega) 15
    have := h.size
    omega
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have h₀ : 0 < ((a : ℝ) + L) * log 2 - a * log 3 := by rwa [hsum]
  have h₁ : ((a : ℝ) + L) * log 2 - a * log 3 < a / 4 := by
    rw [hsum]
    exact hu.trans_lt (div_lt_div_of_pos_left haR (by norm_num) (by linarith))
  obtain ⟨hL1, hLK⟩ := L_pos_and_lt_K h₀ h₁
  rw [lambda_eq] at h₀
  have hbridge := bad_case_bound hL1 hLK (D_scale_pos s) (J1_pos s)
    (by linarith [(J1_sub_J2_bounds (show Odd s from ⟨m, rfl⟩)).1])
    (e1_eq s) (e2_eq s) h₀ hsmall
  have hmeasure := (measure_step_bound m).trans hbridge
  rw [← lambda_eq, hsum] at hmeasure
  have hpow : (2 : ℝ) ^ (24 * s + 7) ≤ (k : ℝ) ^ 14 := by
    have h₁ : (2 : ℕ) ^ (24 * s + 7) ≤ 2 ^ (14 * b) := Nat.pow_le_pow_right (by decide) hdegree
    have h₂ : (2 : ℕ) ^ (14 * b) ≤ k ^ 14 := by
      rw [Nat.mul_comm 14 b, pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 14
    exact_mod_cast h₁.trans h₂
  have hlow : 1 / (k : ℝ) ^ 14 ≤ (k : ℝ) * log 2 - a * log 3 := by
    apply le_trans _ hmeasure
    change 1 / (k : ℝ) ^ 14 ≤ (1 / 2 : ℝ) ^ (24 * s + 7)
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hkn : 0 < (k : ℝ) := by exact_mod_cast h.length
  have hbound := (div_le_div_iff₀ (by positivity) (by positivity)).mp (hlow.trans hu)
  have hsize : (k : ℝ) ^ 15 ≤ n := by exact_mod_cast h.size
  have ha' : (a : ℝ) ≤ k := by exact_mod_cast hak.le
  have hmul := mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ (k : ℝ) ^ 14)
  nlinarith only [hbound, hsize, hmul, hnR]

end Collatz.P.S0070Aux

open Collatz Collatz.P.S0008Aux Collatz.P.S0070Aux in
theorem Collatz.P.S0070 : Collatz.S.S0070 := by
  intro n j hn hgap hrise
  by_contra! hlarge
  have hj : 0 < j := by
    by_contra hj0
    obtain rfl : j = 0 := by omega
    simp [oddCount] at hgap
  have hm : 0 < j ^ 15 := by positivity
  have hprod := Collatz.P.S0051 n j (j ^ 15) hn hm hrise hlarge
  exact impossible (Obstruction.mk hm hj le_rfl hgap hprod)
