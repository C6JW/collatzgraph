import Collatz.S.S0463
import Collatz.P.S0125

namespace Collatz.P.S0463Aux

open Collatz Collatz.D.CarryLessFamily Collatz.D.CarryLessGeneral
open Collatz.P.S0125Aux Polynomial

lemma clMulG_five (n : ℕ) : clMulG 5 n = n ^^^ (4 * n) := by
  apply poly_inj
  have h5 : poly 5 = 1 + X ^ 2 := by
    rw [expand 5, expand 2, expand 1]
    have h5z : (5 : ZMod 2) = 1 := rfl
    have h2z : (2 : ZMod 2) = 0 := rfl
    simp [h5z, h2z, pow_two]
  have h4 : poly (4 * n) = X ^ 2 * poly n := by
    rw [show 4 * n = 2 * (2 * n) by ring, poly_double, poly_double, pow_two]
    ring
  rw [poly_mul, h5, poly_xor, h4]
  ring

lemma CL5_eq_CLG5 (n : ℕ) : CL5 n = CLG 5 n := by
  unfold CL5 CLG
  rw [clMulG_five]

abbrev D (n : ℕ) : ℕ := doubleState 5 n

lemma D_eq (n : ℕ) : D n = clMulG 7 (clMulG n n) := rfl

lemma D_parity (n : ℕ) : D n % 2 = n % 2 :=
  double_parity (by decide : 5 % 2 = 1) n

lemma D_step_parity (n : ℕ) : CL5 (D n) % 2 = n % 2 := by
  rw [CL5_eq_CLG5]
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · exact (double_even_steps (by decide : 5 % 2 = 1) he).1.trans he.symm
  · exact (double_odd_steps (by decide : 5 % 2 = 1) ho).1.trans ho.symm

lemma D_two_steps (n : ℕ) : CL5 (CL5 (D n)) = D (CL5 n) := by
  rw [CL5_eq_CLG5, CL5_eq_CLG5, CL5_eq_CLG5]
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · exact (double_even_steps (by decide : 5 % 2 = 1) he).2
  · exact (double_odd_steps (by decide : 5 % 2 = 1) ho).2

lemma CL5_iter_two_mul_D (n t : ℕ) : CL5^[2 * t] (D n) = D (CL5^[t] n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 + 2 * t by omega, Function.iterate_add_apply, ih]
    change CL5 (CL5 (D (CL5^[t] n))) = D (CL5^[t + 1] n)
    rw [D_two_steps, Function.iterate_succ_apply']

lemma CL5_iter_two_mul_D_mod (n t : ℕ) : CL5^[2 * t] (D n) % 2 = CL5^[t] n % 2 := by
  rw [CL5_iter_two_mul_D, D_parity]

lemma CL5_iter_two_mul_succ_D_mod (n t : ℕ) :
    CL5^[2 * t + 1] (D n) % 2 = CL5^[t] n % 2 := by
  rw [Function.iterate_succ_apply', CL5_iter_two_mul_D, D_step_parity]

lemma oddCount_D (n t : ℕ) : oddCount CL5 (D n) (2 * t) = 2 * oddCount CL5 n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega]
    simp only [oddCount]
    rw [ih, CL5_iter_two_mul_D_mod, CL5_iter_two_mul_succ_D_mod]
    omega

lemma oddCount_add (x a b : ℕ) :
    oddCount CL5 x (a + b) = oddCount CL5 x a + oddCount CL5 (CL5^[a] x) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [oddCount]
    rw [ih, add_comm a b, Function.iterate_add_apply]
    omega

def sw (x L : ℕ) : ℕ :=
  ((Finset.range L).filter
    (fun i => CL5^[i] x % 2 = 0 ∧ CL5^[i + 1] x % 2 = 1)).card

lemma sw_zero (x : ℕ) : sw x 0 = 0 := rfl

lemma sw_succ (x L : ℕ) :
    sw x (L + 1) = sw x L +
      if CL5^[L] x % 2 = 0 ∧ CL5^[L + 1] x % 2 = 1 then 1 else 0 := by
  unfold sw
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by
      intro hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      omega)]
  · simp

lemma sw_add (x a b : ℕ) : sw x (a + b) = sw x a + sw (CL5^[a] x) b := by
  induction b with
  | zero => rw [add_zero, sw_zero, add_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, sw_succ, sw_succ, ih]
    have h1 : CL5^[a + b] x = CL5^[b] (CL5^[a] x) := by
      rw [add_comm, Function.iterate_add_apply]
    have h2 : CL5^[a + b + 1] x = CL5^[b + 1] (CL5^[a] x) := by
      rw [show a + b + 1 = (b + 1) + a by omega, Function.iterate_add_apply]
    rw [h1, h2]
    omega

lemma sw_D (n t : ℕ) : sw (D n) (2 * t) = sw n t := by
  induction t with
  | zero => rw [mul_zero, sw_zero, sw_zero]
  | succ t ih =>
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, sw_succ, sw_succ, sw_succ, ih]
    have hsame : ¬ (CL5^[2 * t] (D n) % 2 = 0 ∧ CL5^[2 * t + 1] (D n) % 2 = 1) := by
      rw [CL5_iter_two_mul_D_mod, CL5_iter_two_mul_succ_D_mod]
      omega
    have h1 : CL5^[2 * t + 1] (D n) % 2 = CL5^[t] n % 2 :=
      CL5_iter_two_mul_succ_D_mod n t
    have h2 : CL5^[2 * t + 1 + 1] (D n) % 2 = CL5^[t + 1] n % 2 := by
      rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega]
      exact CL5_iter_two_mul_D_mod n (t + 1)
    rw [ite_eq_right hsame, h1, h2]
    omega

lemma poly_ne_zero {n : ℕ} (hn : n ≠ 0) : poly n ≠ 0 := by
  intro h
  exact hn (poly_inj (h.trans poly_zero.symm))

lemma poly_natDegree_bounds (n : ℕ) (hn : n ≠ 0) :
    2 ^ (poly n).natDegree ≤ n ∧ n < 2 ^ ((poly n).natDegree + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h2 : n / 2 = 0
    · have hn1 : n = 1 := by omega
      subst hn1
      simp
    · obtain ⟨hlo, hhi⟩ := ih (n / 2) (by omega) h2
      have hpne : poly (n / 2) ≠ 0 := poly_ne_zero h2
      have hXdeg : (X * poly (n / 2)).natDegree = (poly (n / 2)).natDegree + 1 := by
        rw [Polynomial.natDegree_X_mul hpne]
      have hdeg : (poly n).natDegree = (poly (n / 2)).natDegree + 1 := by
        rw [expand n, add_comm]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact hXdeg
        · rw [hXdeg, Polynomial.natDegree_C]
          omega
      rw [hdeg]
      constructor
      · rw [pow_succ']
        omega
      · rw [pow_succ']
        omega

lemma lt_D {y : ℕ} (hy : 2 ≤ y) : y < D y := by
  have hy0 : y ≠ 0 := by omega
  have hp7_ne : poly 7 ≠ 0 := poly_ne_zero (by decide)
  have hp7_deg : (poly 7).natDegree = 2 := by
    have h7 := poly_natDegree_bounds 7 (by decide)
    have h1 : 2 ^ (poly 7).natDegree ≤ 7 := h7.1
    have h2 : 7 < 2 ^ ((poly 7).natDegree + 1) := h7.2
    have hlt3 : (poly 7).natDegree < 3 := by
      by_contra hge
      have : 2 ^ 3 ≤ 2 ^ (poly 7).natDegree := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hge2 : 2 ≤ (poly 7).natDegree := by
      by_contra hlt
      have : 2 ^ ((poly 7).natDegree + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  have hpy_ne : poly y ≠ 0 := poly_ne_zero hy0
  have hpD : poly (D y) = poly 7 * (poly y * poly y) := by
    rw [D_eq, poly_mul, poly_mul]
  have hpD_ne : poly (D y) ≠ 0 := by
    rw [hpD]
    exact mul_ne_zero hp7_ne (mul_ne_zero hpy_ne hpy_ne)
  have hD_ne : D y ≠ 0 := by
    intro h
    rw [h, poly_zero] at hpD_ne
    exact hpD_ne rfl
  have hdegD : (poly (D y)).natDegree = 2 + 2 * (poly y).natDegree := by
    rw [hpD, Polynomial.natDegree_mul hp7_ne (mul_ne_zero hpy_ne hpy_ne),
      Polynomial.natDegree_mul hpy_ne hpy_ne, hp7_deg]
    omega
  have hy_hi := (poly_natDegree_bounds y hy0).2
  have hD_lo := (poly_natDegree_bounds (D y) hD_ne).1
  rw [hdegD] at hD_lo
  have hpow : 2 ^ ((poly y).natDegree + 1) ≤ 2 ^ (2 + 2 * (poly y).natDegree) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma CL5_le_of_oddCount_zero (y k : ℕ) (h0 : oddCount CL5 y k = 0) : CL5^[k] y ≤ y := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [oddCount] at h0
    have hk0 : oddCount CL5 y k = 0 := by omega
    have heven : CL5^[k] y % 2 = 0 := by
      by_contra hne
      have : CL5^[k] y % 2 = 1 := by omega
      simp [this] at h0
    have hstep : CL5 (CL5^[k] y) = CL5^[k] y / 2 := by
      rw [CL5, ite_eq_left heven]
    rw [Function.iterate_succ_apply', hstep]
    exact (Nat.div_le_self _ 2).trans (ih hk0)

lemma iter_D_step (y k : ℕ) (h : CL5^[k] y = D y) (m : ℕ) :
    CL5^[2 ^ m * k] (D^[m] y) = D^[m + 1] y := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply',
      CL5_iter_two_mul_D, ih, ← Function.iterate_succ_apply' D (m + 1) y]

lemma oddCount_iter_D (y k : ℕ) (m : ℕ) :
    oddCount CL5 (D^[m] y) (2 ^ m * k) = 2 ^ m * oddCount CL5 y k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply', oddCount_D, ih, mul_assoc]

lemma sw_iter_D (y k : ℕ) (m : ℕ) :
    sw (D^[m] y) (2 ^ m * k) = sw y k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply', sw_D, ih]

def blockLen (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | N + 1 => blockLen k N + 2 ^ N * k

lemma block_state (y k : ℕ) (h : CL5^[k] y = D y) (N : ℕ) :
    CL5^[blockLen k N] y = D^[N] y := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [blockLen, add_comm, Function.iterate_add_apply, ih]
    exact iter_D_step y k h N

lemma block_oddCount (y k : ℕ) (h : CL5^[k] y = D y) (N : ℕ) :
    oddCount CL5 y (blockLen k N) = (2 ^ N - 1) * oddCount CL5 y k := by
  induction N with
  | zero => simp [blockLen, oddCount]
  | succ N ih =>
    rw [blockLen, oddCount_add, ih, block_state y k h N, oddCount_iter_D]
    have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by decide)
    have h2 : (2 ^ N - 1) + 2 ^ N = 2 ^ (N + 1) - 1 := by
      rw [pow_succ']
      omega
    rw [← Nat.add_mul, h2]

lemma block_sw (y k : ℕ) (h : CL5^[k] y = D y) (N : ℕ) :
    sw y (blockLen k N) = N * sw y k := by
  induction N with
  | zero => rw [blockLen, sw_zero, zero_mul]
  | succ N ih =>
    rw [blockLen, sw_add, ih, block_state y k h N, sw_iter_D]
    ring

end Collatz.P.S0463Aux

open Collatz Collatz.D.CarryLessFamily Collatz.P.S0463Aux in
theorem Collatz.P.S0463 : Collatz.S.S0463 := by
  rintro ⟨y, k, hy2, hk, hself⟩ h459
  have hD : CL5^[k] y = D y := hself
  have ha_pos : 1 ≤ oddCount CL5 y k := by
    by_contra ha0
    have h0 : oddCount CL5 y k = 0 := by omega
    have hle : CL5^[k] y ≤ y := CL5_le_of_oddCount_zero y k h0
    have hlt : y < D y := lt_D hy2
    omega
  set s : ℕ := sw y k
  set β : ℝ := (2 : ℝ) ^ (1 / ((s + 1 : ℕ) : ℝ))
  have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hβ_gt1 : 1 < β := Real.one_lt_rpow one_lt_two (by positivity)
  set r : ℝ := β ^ s
  have hr_ge1 : 1 ≤ r := one_le_pow₀ (le_of_lt hβ_gt1)
  have hr_pos : 0 < r := by linarith
  have hr_lt2 : r < 2 := by
    have hpow : r = (2 : ℝ) ^ ((s : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
      dsimp only [r, β]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [hpow]
    have hexp : (s : ℝ) / ((s + 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hs1_pos]
      push_cast
      linarith
    calc
      (2 : ℝ) ^ ((s : ℝ) / ((s + 1 : ℕ) : ℝ)) < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
      _ = 2 := Real.rpow_one 2
  obtain ⟨C, hC⟩ := h459 β hβ_gt1
  set M : ℝ := C * Real.logb 2 ((y : ℝ) + 1)
  have hratio_gt1 : 1 < 2 / r := (one_lt_div hr_pos).mpr hr_lt2
  set δ : ℝ := 2 / r - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hratio_gt1
  obtain ⟨N, hN⟩ := exists_nat_gt (M / δ)
  have hspec := hC y (blockLen k N) (by omega)
  have hsw_eq :
      ((Finset.range (blockLen k N)).filter
        (fun i => CL5^[i] y % 2 = 0 ∧ CL5^[i + 1] y % 2 = 1)).card = N * s :=
    block_sw y k hD N
  rw [hsw_eq] at hspec
  have hodd_ge : 2 ^ N - 1 ≤ oddCount CL5 y (blockLen k N) := by
    rw [block_oddCount y k hD N]
    exact Nat.le_mul_of_pos_right _ ha_pos
  have h1le : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by decide)
  have hodd_real : (2 : ℝ) ^ N - 1 ≤ (oddCount CL5 y (blockLen k N) : ℝ) := by
    have hnat : 2 ^ N ≤ oddCount CL5 y (blockLen k N) + 1 := by omega
    have hr : ((2 : ℝ) ^ N) ≤ (oddCount CL5 y (blockLen k N) : ℝ) + 1 := by
      exact_mod_cast hnat
    linarith
  have hpow_eq : β ^ (N * s) = r ^ N := by
    rw [mul_comm, pow_mul]
  rw [hpow_eq] at hspec
  have hcomb : (2 : ℝ) ^ N - 1 ≤ M * r ^ N := by
    have : C * r ^ N * Real.logb 2 ((y : ℝ) + 1) = M * r ^ N := by
      dsimp only [M]
      ring
    linarith
  have hrN_ge1 : 1 ≤ r ^ N := one_le_pow₀ hr_ge1
  have hrN_pos : 0 < r ^ N := by linarith
  have hdiv : (2 / r) ^ N ≤ M + 1 := by
    rw [div_pow]
    rw [div_le_iff₀ hrN_pos]
    linarith
  have hbern : 1 + (N : ℝ) * δ ≤ (2 / r) ^ N := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ δ by linarith) N
    simpa [δ, add_sub_cancel] using h
  have hMN : M < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
  linarith
