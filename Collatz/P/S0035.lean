import Collatz.S.S0035
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Draft Proof of Collatz.S.S0035 (Rhin 1987: Effective Linear Independence Measure for 1, log 2, log 3)

Goal:
  `∀ u0 u1 u2 : ℤ, 2 ≤ max |u1| |u2| →`
    `((max |u1| |u2| : ℤ) : ℝ) ^ (-(133/10 : ℝ)) ≤ |u0 + u1 * log 2 + u2 * log 3|`

Architecture (100% elementary, zero PNT, zero complex analysis, zero Baker/Padé machinery):
  1. **Certified 355-digit log bounds** (`Section 1`):
     120 integer squarings (`sqUpper`, `sqLower`) on a 12-term Taylor polynomial of `exp(y)`
     at `y ≈ 10^(-36)` certify `L2_int / 10^355 < log 2 < (L2_int + 1) / 10^355` and
     `L3_int / 10^355 < log 3 < (L3_int + 1) / 10^355`, plus 5-digit bounds on `log 5, log 7`
     and 6-digit bounds on `log (33/32)`.
  2. **Finite range `2 ≤ H ≤ 10^106`** (`Section 2`):
     Five explicit 3×3 unimodular LLL integer matrices (`det = ±1`) cover the overlapping
     ranges `[2, 7]`, `[7, 10^4]`, `[10^4, 10^16]`, `[10^16, 10^54]`, `[10^54, 10^106]`.
     All checks reduce to pure `ℕ`/`ℤ` inequalities verified by `decide +kernel`.
  3. **Elementary Sylvester-210 Chebyshev bound** (`Section 3`):
     Proves `0.935 * x - 3 ≤ ψ x ≤ 1.066 * x` for all `x ≥ 0` using the 8-term period-210
     identity `S(x) = T(x) + T(x/6) + T(x/70) - T(x/2) - T(x/3) - T(x/5) - T(x/7) - T(x/210)`
     with elementary trapezoidal/midpoint Stirling bounds, a `primorial97` + `2^j * (33/32)^k`
     bucket verification for `n ≤ 10000`, and one-step strong induction for `x ≥ 10000`.
     Yields `lcmUpto n ≤ exp(1.066 * n)` for every `n : ℕ`.
  4. **Elementary 1D rational integral** (`Section 4`):
     `J1(a,b,c,D) = ∫ u in 3..4, (3-u)^a (2-u)^b (4-u)^c / u^(D+1) = γ_D log(4/3) - r1`
     `J2(a,b,c,D) = ∫ u in 2..3, (3-u)^a (2-u)^b (4-u)^c / u^(D+1) = γ_D log(3/2) - r2`
     with `(a, b, c, D) = (25m + j, 21m, 14m, 25m)` for `j ∈ {0, 1, 2}`.
     - Polynomial coefficient induction proves `Δ_m = 2^m * lcmUpto(35m + 2)` clears all
       denominators for all three shifts `j ∈ {0, 1, 2}`.
     - Evaluating `P(-2)` gives `|γ_D| ≤ 25 * (5^25 * 2^31 * 3^14)^m`.
     - Monotone logarithmic derivative brackets give `|J1|, |J2| ≤ (1/2) * (335 / 10^23)^m`.
  5. **Elementary 6-line proof of 3×3 determinant non-vanishing** (`Section 5`):
     Sign-definiteness on `(2, 3)` and `(3, 4)` + IVT + positivity of all coefficients of
     `(u1 + v)(u2 + v)(3 + v)^a (2 + v)^b (4 + v)^c`.
  6. **Large-`H` assembly (`H ≥ 10^106`)** (`Section 6`):
     Basis change to `(log(4/3), log(3/2))`, choosing minimal `m ≥ 28`, yielding
     `|u0 + u1 log 2 + u2 log 3| ≥ H^(-133/10)` for all `H ≥ 10^106`.

NOTE: Draft prepared offline without running `lean` / `lake build`; minor API/tactic
adjustments may be needed upon compilation.
-/

namespace Collatz.P.S0035Aux

open Real Finset Polynomial

/-! ============================================================================
    SECTION 1: Certified Rational Bounds via Repeated-Squaring `exp` Engine
    ============================================================================ -/

def sqUpper (W : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | k + 1, z => sqUpper W k ((z * z + W - 1) / W)

def sqLower (W : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | k + 1, z => sqLower W k ((z * z) / W)

lemma sqUpper_spec {W : ℕ} (hW : 0 < W) :
    ∀ (k z : ℕ) (x : ℝ), 0 ≤ x → x ≤ (z : ℝ) / W →
      x ^ (2 ^ k) ≤ (sqUpper W k z : ℝ) / W := by
  intro k
  induction k with
  | zero =>
    intro z x _ hx
    simpa [sqUpper] using hx
  | succ k ih =>
    intro z x hx0 hx
    rw [pow_succ', pow_mul]
    apply ih ((z * z + W - 1) / W) (x ^ 2) (sq_nonneg x)
    have hsq : x ^ 2 ≤ ((z : ℝ) / W) ^ 2 := sq_le_sq' (by linarith) hx
    have hnat : z * z ≤ ((z * z + W - 1) / W) * W := by
      have := Nat.lt_div_mul_add hW (a := z * z + W - 1)
      omega
    have hdiv : ((z : ℝ) / W) ^ 2 ≤ (((z * z + W - 1) / W : ℕ) : ℝ) / W := by
      have hW_pos : (0 : ℝ) < W := by exact_mod_cast hW
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hW_pos) hW_pos]
      have hcast : (z : ℝ) * z ≤ (((z * z + W - 1) / W : ℕ) : ℝ) * W := by exact_mod_cast hnat
      nlinarith
    exact hsq.trans hdiv

lemma sqLower_spec {W : ℕ} (hW : 0 < W) :
    ∀ (k z : ℕ) (x : ℝ), (z : ℝ) / W ≤ x →
      (sqLower W k z : ℝ) / W ≤ x ^ (2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro z x hx
    simpa [sqLower] using hx
  | succ k ih =>
    intro z x hx
    rw [pow_succ', pow_mul]
    apply ih ((z * z) / W) (x ^ 2)
    have hnonneg : (0 : ℝ) ≤ (z : ℝ) / W := by positivity
    have hsq : ((z : ℝ) / W) ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) hx
    have hnat : ((z * z) / W) * W ≤ z * z := Nat.div_mul_le_self (z * z) W
    have hdiv : (((z * z) / W : ℕ) : ℝ) / W ≤ ((z : ℝ) / W) ^ 2 := by
      have hW_pos : (0 : ℝ) < W := by exact_mod_cast hW
      rw [div_pow, div_le_div_iff₀ hW_pos (sq_pos_of_pos hW_pos)]
      have hcast : (((z * z) / W : ℕ) : ℝ) * W ≤ (z : ℝ) * z := by exact_mod_cast hnat
      nlinarith
    exact hdiv.trans hsq

/-- Integer floor sum of `W * ∑_{m < n} (num / den)^m / m!`. -/
def taylorLo (W num den : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => taylorLo W num den n + (W * num ^ n) / (den ^ n * Nat.factorial n)

/-- Integer ceiling sum of `W * ∑_{m < n} (num / den)^m / m!`. -/
def taylorHi (W num den : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let d := den ^ n * Nat.factorial n
    taylorHi W num den n + (W * num ^ n + d - 1) / d

lemma taylorLo_le_sum {W num den : ℕ} (hW : 0 < W) (hden : 0 < den) (n : ℕ) :
    (taylorLo W num den n : ℝ) / W ≤
      ∑ m ∈ range n, ((num : ℝ) / den) ^ m / (m.factorial : ℝ) := by
  induction n with
  | zero => simp [taylorLo]
  | succ n ih =>
    rw [Finset.sum_range_succ, taylorLo, Nat.cast_add, add_div]
    apply add_le_add ih
    have hd : (0 : ℝ) < (den : ℝ) ^ n * (n.factorial : ℝ) := by positivity
    have hW_pos : (0 : ℝ) < W := by exact_mod_cast hW
    have hnat : ((W * num ^ n) / (den ^ n * n.factorial)) * (den ^ n * n.factorial) ≤ W * num ^ n :=
      Nat.div_mul_le_self _ _
    have hcast :
        (((W * num ^ n) / (den ^ n * n.factorial) : ℕ) : ℝ) * ((den : ℝ) ^ n * (n.factorial : ℝ)) ≤
          (W : ℝ) * (num : ℝ) ^ n := by
      exact_mod_cast hnat
    rw [div_pow, div_div, div_le_div_iff₀ hW_pos hd]
    linarith

lemma sum_le_taylorHi {W num den : ℕ} (hW : 0 < W) (hden : 0 < den) (n : ℕ) :
    ∑ m ∈ range n, ((num : ℝ) / den) ^ m / (m.factorial : ℝ) ≤
      (taylorHi W num den n : ℝ) / W := by
  induction n with
  | zero => simp [taylorHi]
  | succ n ih =>
    rw [Finset.sum_range_succ, taylorHi, Nat.cast_add, add_div]
    apply add_le_add ih
    have hd_nat : 0 < den ^ n * n.factorial := Nat.mul_pos (Nat.pow_pos hden) (Nat.factorial_pos n)
    have hd : (0 : ℝ) < (den : ℝ) ^ n * (n.factorial : ℝ) := by positivity
    have hW_pos : (0 : ℝ) < W := by exact_mod_cast hW
    have hnat : W * num ^ n ≤ ((W * num ^ n + (den ^ n * n.factorial) - 1) / (den ^ n * n.factorial)) *
        (den ^ n * n.factorial) := by
      have := Nat.lt_div_mul_add hd_nat (a := W * num ^ n + (den ^ n * n.factorial) - 1)
      omega
    have hcast :
        (W : ℝ) * (num : ℝ) ^ n ≤
          (((W * num ^ n + (den ^ n * n.factorial) - 1) / (den ^ n * n.factorial) : ℕ) : ℝ) *
            ((den : ℝ) ^ n * (n.factorial : ℝ)) := by
      exact_mod_cast hnat
    rw [div_pow, div_div, div_le_div_iff₀ hd hW_pos]
    linarith

/-- Master certification lemma: `r_num / r_den < log (target_num / target_den)` from integer squaring. -/
lemma log_gt_of_sqUpper {W K n r_num r_den t_num t_den : ℕ}
    (hW : 0 < W) (hrden : 0 < r_den) (htnum : 0 < t_num) (htden : 0 < t_den) (hn : 0 < n)
    (hy1 : r_num ≤ r_den * 2 ^ K)
    (htail : (n + 1) * r_num ^ n * W ≤ (r_den * 2 ^ K) ^ n * n.factorial * n)
    (hsq : sqUpper W K (taylorHi W r_num (r_den * 2 ^ K) n + 1) * t_den < t_num * W) :
    (r_num : ℝ) / r_den < Real.log ((t_num : ℝ) / t_den) := by
  have hW_pos : (0 : ℝ) < W := by exact_mod_cast hW
  have hrden_pos : (0 : ℝ) < r_den := by exact_mod_cast hrden
  have ht_pos : (0 : ℝ) < (t_num : ℝ) / t_den := by positivity
  rw [← Real.exp_lt_exp, Real.exp_log ht_pos]
  set y : ℝ := (r_num : ℝ) / ((r_den * 2 ^ K : ℕ) : ℝ)
  have hy0 : 0 ≤ y := by positivity
  have hy_le1 : y ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hy1
  have hexp_y : Real.exp y ≤ ((taylorHi W r_num (r_den * 2 ^ K) n + 1 : ℕ) : ℝ) / W := by
    have hb := Real.exp_bound' hy0 hy_le1 hn
    have hsum := sum_le_taylorHi (W := W) (num := r_num) (den := r_den * 2 ^ K)
      hW (Nat.mul_pos hrden (Nat.pow_pos (by decide : 0 < 2))) n
    have ht_bound : y ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)) ≤ 1 / (W : ℝ) := by
      have hd_pos : (0 : ℝ) < ((r_den * 2 ^ K : ℕ) : ℝ) ^ n * (n.factorial : ℝ) * (n : ℝ) := by positivity
      rw [show y = (r_num : ℝ) / ((r_den * 2 ^ K : ℕ) : ℝ) from rfl, div_pow]
      rw [show (r_num : ℝ) ^ n / ((r_den * 2 ^ K : ℕ) : ℝ) ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)) =
            ((n + 1 : ℕ) : ℝ) * (r_num : ℝ) ^ n / (((r_den * 2 ^ K : ℕ) : ℝ) ^ n * (n.factorial : ℝ) * (n : ℝ)) by
            push_cast; ring]
      rw [div_le_div_iff₀ hd_pos hW_pos, one_mul]
      exact_mod_cast htail
    rw [Nat.cast_add, Nat.cast_one, add_div]
    linarith
  have hpow_eq : Real.exp ((r_num : ℝ) / r_den) = (Real.exp y) ^ (2 ^ K) := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [y, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rw [hpow_eq]
  have hup := sqUpper_spec hW K (taylorHi W r_num (r_den * 2 ^ K) n + 1) (Real.exp y)
    (Real.exp_pos y).le hexp_y
  have hfin : (sqUpper W K (taylorHi W r_num (r_den * 2 ^ K) n + 1) : ℝ) / W < (t_num : ℝ) / t_den := by
    rw [div_lt_div_iff₀ hW_pos (by positivity)]
    exact_mod_cast hsq
  exact lt_of_le_of_lt hup hfin

/-- Master certification lemma: `Real.log (target_num / target_den) < r_num / r_den` from integer squaring. -/
lemma log_lt_of_sqLower {W K n r_num r_den t_num t_den : ℕ}
    (hW : 0 < W) (hrden : 0 < r_den) (htnum : 0 < t_num) (htden : 0 < t_den)
    (hsq : t_num * W < sqLower W K (taylorLo W r_num (r_den * 2 ^ K) n) * t_den) :
    Real.log ((t_num : ℝ) / t_den) < (r_num : ℝ) / r_den := by
  have hW_pos : (0 : ℝ) < W := by exact_mod_cast hW
  have ht_pos : (0 : ℝ) < (t_num : ℝ) / t_den := by positivity
  rw [← Real.exp_lt_exp, Real.exp_log ht_pos]
  set y : ℝ := (r_num : ℝ) / ((r_den * 2 ^ K : ℕ) : ℝ)
  have hy0 : 0 ≤ y := by positivity
  have hexp_y : (taylorLo W r_num (r_den * 2 ^ K) n : ℝ) / W ≤ Real.exp y :=
    (taylorLo_le_sum hW (Nat.mul_pos hrden (by positivity)) n).trans (Real.sum_le_exp_of_nonneg hy0 n)
  have hpow_eq : Real.exp ((r_num : ℝ) / r_den) = (Real.exp y) ^ (2 ^ K) := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [y, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rw [hpow_eq]
  have hlo := sqLower_spec hW K (taylorLo W r_num (r_den * 2 ^ K) n) (Real.exp y) hexp_y
  have hfin : (t_num : ℝ) / t_den < (sqLower W K (taylorLo W r_num (r_den * 2 ^ K) n) : ℝ) / W := by
    rw [div_lt_div_iff₀ (by positivity) hW_pos]
    exact_mod_cast hsq
  exact lt_of_lt_of_le hfin hlo

/-! ### Exact 355-digit rational brackets for `log 2` and `log 3` -/

def SCALE355 : ℕ := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def W410 : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def L2_355 : ℕ := 6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875420014810205706857336855202357581305570326707516350759619307275708283714351903070386238916734711233501153644979552391204751726815749320651555247341395258829504530070953263666426541042391578149520437404303855008019441706416715186447128399681717845469570262
def L3_355 : ℕ := 10986122886681096913952452369225257046474905578227494517346943336374942932186089668736157548137320887879700290659578657423680042259305198210528018707672774106031627691833813671793736988443609599037425703167959115211455919177506713470549401667755802222031702529468975606901065215056428681380363173732985777823669916547921318181490200301038236301222486527481

private lemma SCALE355_pos : 0 < SCALE355 := by decide +kernel

lemma log2_gt_355 : (L2_355 : ℝ) / SCALE355 < Real.log 2 := by
  have h := log_gt_of_sqUpper (W := W410) (K := 120) (n := 13)
    (r_num := L2_355) (r_den := SCALE355) (t_num := 2) (t_den := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Nat.cast_ofNat, Nat.cast_one, div_one] at h
  exact h

lemma log2_lt_355 : Real.log 2 < ((L2_355 + 1 : ℕ) : ℝ) / SCALE355 := by
  have h := log_lt_of_sqLower (W := W410) (K := 120) (n := 13)
    (r_num := L2_355 + 1) (r_den := SCALE355) (t_num := 2) (t_den := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  rw [Nat.cast_ofNat, Nat.cast_one, div_one] at h
  exact h

lemma log3_gt_355 : (L3_355 : ℝ) / SCALE355 < Real.log 3 := by
  have h := log_gt_of_sqUpper (W := W410) (K := 120) (n := 13)
    (r_num := L3_355) (r_den := SCALE355) (t_num := 3) (t_den := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Nat.cast_ofNat, Nat.cast_one, div_one] at h
  exact h

lemma log3_lt_355 : Real.log 3 < ((L3_355 + 1 : ℕ) : ℝ) / SCALE355 := by
  have h := log_lt_of_sqLower (W := W410) (K := 120) (n := 13)
    (r_num := L3_355 + 1) (r_den := SCALE355) (t_num := 3) (t_den := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  rw [Nat.cast_ofNat, Nat.cast_one, div_one] at h
  exact h

/-! ### 5-digit bounds for `log 2, log 3, log 5, log 7` and 6-digit bounds for `log(33/32)` -/

private lemma nat_div_lt_nat_div {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    (a : ℝ) / b < (c : ℝ) / d := by
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd)]
  exact_mod_cast h

lemma log2_bounds_5 : (69314 / 100000 : ℝ) < Real.log 2 ∧ Real.log 2 < (69315 / 100000 : ℝ) := by
  constructor
  · have h1 : (69314 : ℝ) / (100000 : ℕ) < (L2_355 : ℝ) / SCALE355 :=
      nat_div_lt_nat_div (by decide) SCALE355_pos (by decide +kernel)
    rw [Nat.cast_ofNat] at h1
    exact lt_trans h1 log2_gt_355
  · have h2 : ((L2_355 + 1 : ℕ) : ℝ) / SCALE355 < (69315 : ℝ) / (100000 : ℕ) :=
      nat_div_lt_nat_div SCALE355_pos (by decide) (by decide +kernel)
    rw [Nat.cast_ofNat] at h2
    exact lt_trans log2_lt_355 h2

lemma log3_bounds_5 : (109861 / 100000 : ℝ) < Real.log 3 ∧ Real.log 3 < (109862 / 100000 : ℝ) := by
  constructor
  · have h1 : (109861 : ℝ) / (100000 : ℕ) < (L3_355 : ℝ) / SCALE355 :=
      nat_div_lt_nat_div (by decide) SCALE355_pos (by decide +kernel)
    rw [Nat.cast_ofNat] at h1
    exact lt_trans h1 log3_gt_355
  · have h2 : ((L3_355 + 1 : ℕ) : ℝ) / SCALE355 < (109862 : ℝ) / (100000 : ℕ) :=
      nat_div_lt_nat_div SCALE355_pos (by decide) (by decide +kernel)
    rw [Nat.cast_ofNat] at h2
    exact lt_trans log3_lt_355 h2

lemma log5_bounds_5 : (160943 / 100000 : ℝ) < Real.log 5 ∧ Real.log 5 < (160944 / 100000 : ℝ) := by
  constructor
  · simpa using log_gt_of_sqUpper (W := 10 ^ 16) (K := 20) (n := 5)
      (r_num := 160943) (r_den := 100000) (t_num := 5) (t_den := 1)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa using log_lt_of_sqLower (W := 10 ^ 16) (K := 20) (n := 5)
      (r_num := 160944) (r_den := 100000) (t_num := 5) (t_den := 1)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

lemma log7_bounds_5 : (194591 / 100000 : ℝ) < Real.log 7 ∧ Real.log 7 < (194592 / 100000 : ℝ) := by
  constructor
  · simpa using log_gt_of_sqUpper (W := 10 ^ 16) (K := 20) (n := 5)
      (r_num := 194591) (r_den := 100000) (t_num := 7) (t_den := 1)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa using log_lt_of_sqLower (W := 10 ^ 16) (K := 20) (n := 5)
      (r_num := 194592) (r_den := 100000) (t_num := 7) (t_den := 1)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

lemma log33_32_bounds_6 :
    (30771 / 1000000 : ℝ) < Real.log (33 / 32 : ℝ) ∧ Real.log (33 / 32 : ℝ) < (30772 / 1000000 : ℝ) := by
  constructor
  · simpa using log_gt_of_sqUpper (W := 10 ^ 16) (K := 16) (n := 4)
      (r_num := 30771) (r_den := 1000000) (t_num := 33) (t_den := 32)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa using log_lt_of_sqLower (W := 10 ^ 16) (K := 16) (n := 4)
      (r_num := 30772) (r_den := 1000000) (t_num := 33) (t_den := 32)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

/-! ============================================================================
    SECTION 2: Finite Range `2 ≤ H ≤ 10^106` via 5 Unimodular LLL Matrices
    ============================================================================ -/

structure Mat3 where
  q0 : ℤ
  a0 : ℤ
  b0 : ℤ
  q1 : ℤ
  a1 : ℤ
  b1 : ℤ
  q2 : ℤ
  a2 : ℤ
  b2 : ℤ

def Mat3.det (M : Mat3) : ℤ :=
  M.q0 * (M.a1 * M.b2 - M.b1 * M.a2)
  - M.a0 * (M.q1 * M.b2 - M.b1 * M.q2)
  + M.b0 * (M.q1 * M.a2 - M.a1 * M.q2)

/-- Purely integer worst-case row error check in units of `SCALE355`. -/
def rowErrCheck (q a b Hb : ℤ) : Bool :=
  let e1 := max |q * (L2_355 : ℤ) - a * (SCALE355 : ℤ)| |q * ((L2_355 + 1 : ℕ) : ℤ) - a * (SCALE355 : ℤ)|
  let e2 := max |q * (L3_355 : ℤ) - b * (SCALE355 : ℤ)| |q * ((L3_355 + 1 : ℕ) : ℤ) - b * (SCALE355 : ℤ)|
  decide (2 * Hb * (e1 + e2) ≤ (SCALE355 : ℤ))

def Mat3.errCheck (M : Mat3) (Hb : ℤ) : Bool :=
  rowErrCheck M.q0 M.a0 M.b0 Hb &&
  rowErrCheck M.q1 M.a1 M.b1 Hb &&
  rowErrCheck M.q2 M.a2 M.b2 Hb

lemma abs_linear_le_max_endpoints {x lo hi q a : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    |q * x - a| ≤ max |q * lo - a| |q * hi - a| := by
  rw [abs_le]
  rcases le_total q 0 with hq | hq
  · have h1 : q * hi - a ≤ q * x - a := by nlinarith
    have h2 : q * x - a ≤ q * lo - a := by nlinarith
    exact ⟨le_trans (neg_le_neg (le_max_right _ _)) (le_trans (neg_abs_le _) h1),
           le_trans h2 (le_trans (le_abs_self _) (le_max_left _ _))⟩
  · have h1 : q * lo - a ≤ q * x - a := by nlinarith
    have h2 : q * x - a ≤ q * hi - a := by nlinarith
    exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) h1),
           le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))⟩

private lemma max_div_eq_div_max {a b c : ℝ} (hc : 0 ≤ c) :
    max (a / c) (b / c) = max a b / c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

lemma row_err_of_check {q a b Hb : ℤ} (hHb : 0 ≤ Hb) (hc : rowErrCheck q a b Hb = true) :
    2 * (Hb : ℝ) * (|(q : ℝ) * Real.log 2 - (a : ℝ)| + |(q : ℝ) * Real.log 3 - (b : ℝ)|) ≤ 1 := by
  have hS : (0 : ℝ) < (SCALE355 : ℝ) :=
    Nat.cast_pos.mpr SCALE355_pos
  have scale_abs : ∀ (n : ℕ) (c : ℤ),
      |(q : ℝ) * ((n : ℝ) / SCALE355) - (c : ℝ)| =
        (|q * (n : ℤ) - c * (SCALE355 : ℤ)| : ℝ) / SCALE355 := by
    intro n c
    rw [show (q : ℝ) * ((n : ℝ) / SCALE355) - (c : ℝ) =
        (((q * (n : ℤ) - c * (SCALE355 : ℤ) : ℤ) : ℝ)) / SCALE355 by
        push_cast; field_simp]
    rw [abs_div, abs_of_pos hS]
    push_cast; rfl
  have he1 : |(q : ℝ) * Real.log 2 - (a : ℝ)| ≤
      ((max |q * (L2_355 : ℤ) - a * (SCALE355 : ℤ)|
            |q * ((L2_355 + 1 : ℕ) : ℤ) - a * (SCALE355 : ℤ)| : ℤ) : ℝ) / SCALE355 := by
    have h := abs_linear_le_max_endpoints (q := (q : ℝ)) (a := (a : ℝ)) log2_gt_355.le log2_lt_355.le
    rw [scale_abs L2_355 a, scale_abs (L2_355 + 1) a, max_div_eq_div_max hS.le] at h
    exact_mod_cast h
  have he2 : |(q : ℝ) * Real.log 3 - (b : ℝ)| ≤
      ((max |q * (L3_355 : ℤ) - b * (SCALE355 : ℤ)|
            |q * ((L3_355 + 1 : ℕ) : ℤ) - b * (SCALE355 : ℤ)| : ℤ) : ℝ) / SCALE355 := by
    have h := abs_linear_le_max_endpoints (q := (q : ℝ)) (a := (b : ℝ)) log3_gt_355.le log3_lt_355.le
    rw [scale_abs L3_355 b, scale_abs (L3_355 + 1) b, max_div_eq_div_max hS.le] at h
    exact_mod_cast h
  simp only [rowErrCheck, decide_eq_true_eq] at hc
  have hcR : 2 * (Hb : ℝ) *
      (((max |q * (L2_355 : ℤ) - a * (SCALE355 : ℤ)|
             |q * ((L2_355 + 1 : ℕ) : ℤ) - a * (SCALE355 : ℤ)| : ℤ) : ℝ) +
       ((max |q * (L3_355 : ℤ) - b * (SCALE355 : ℤ)|
             |q * ((L3_355 + 1 : ℕ) : ℤ) - b * (SCALE355 : ℤ)| : ℤ) : ℝ)) ≤ (SCALE355 : ℝ) := by
    exact_mod_cast hc
  have hHb_R : (0 : ℝ) ≤ (Hb : ℝ) := by exact_mod_cast hHb
  calc 2 * (Hb : ℝ) * (|(q : ℝ) * Real.log 2 - (a : ℝ)| + |(q : ℝ) * Real.log 3 - (b : ℝ)|)
      ≤ 2 * (Hb : ℝ) *
          ((((max |q * (L2_355 : ℤ) - a * (SCALE355 : ℤ)|
                  |q * ((L2_355 + 1 : ℕ) : ℤ) - a * (SCALE355 : ℤ)| : ℤ) : ℝ) / SCALE355) +
           (((max |q * (L3_355 : ℤ) - b * (SCALE355 : ℤ)|
                  |q * ((L3_355 + 1 : ℕ) : ℤ) - b * (SCALE355 : ℤ)| : ℤ) : ℝ) / SCALE355)) := by
        gcongr
    _ ≤ 1 := by
        rw [← add_div, ← mul_div_assoc, div_le_one hS]
        exact hcR

lemma log2_log3_355_ok (M : Mat3) (Hb : ℤ) (hc : M.errCheck Hb = true) (hHb : 0 ≤ Hb := by omega) :
    (2 * (Hb : ℝ) * (|(M.q0 : ℝ) * Real.log 2 - (M.a0 : ℝ)| + |(M.q0 : ℝ) * Real.log 3 - (M.b0 : ℝ)|) ≤ 1) ∧
    (2 * (Hb : ℝ) * (|(M.q1 : ℝ) * Real.log 2 - (M.a1 : ℝ)| + |(M.q1 : ℝ) * Real.log 3 - (M.b1 : ℝ)|) ≤ 1) ∧
    (2 * (Hb : ℝ) * (|(M.q2 : ℝ) * Real.log 2 - (M.a2 : ℝ)| + |(M.q2 : ℝ) * Real.log 3 - (M.b2 : ℝ)|) ≤ 1) := by
  simp only [Mat3.errCheck, Bool.and_eq_true] at hc
  exact ⟨row_err_of_check hHb hc.1.1, row_err_of_check hHb hc.1.2, row_err_of_check hHb hc.2⟩

/-- Core Type-II simultaneous approximation lower bound from a nonsingular 3×3 integer matrix. -/
lemma lower_bound_of_mat3 (M : Mat3) (Ha Hb Qmax : ℤ)
    (hdet : M.det ≠ 0)
    (hQ : max (max |M.q0| |M.q1|) |M.q2| ≤ Qmax ∧ 0 < Qmax)
    (hHa : (2 * Qmax) ^ 10 ≤ Ha ^ 133 ∧ 2 ≤ Ha)
    (herr :
      (2 * (Hb : ℝ) * (|(M.q0 : ℝ) * Real.log 2 - (M.a0 : ℝ)| + |(M.q0 : ℝ) * Real.log 3 - (M.b0 : ℝ)|) ≤ 1) ∧
      (2 * (Hb : ℝ) * (|(M.q1 : ℝ) * Real.log 2 - (M.a1 : ℝ)| + |(M.q1 : ℝ) * Real.log 3 - (M.b1 : ℝ)|) ≤ 1) ∧
      (2 * (Hb : ℝ) * (|(M.q2 : ℝ) * Real.log 2 - (M.a2 : ℝ)| + |(M.q2 : ℝ) * Real.log 3 - (M.b2 : ℝ)|) ≤ 1))
    {u0 u1 u2 : ℤ}
    (hlo : Ha ≤ max |u1| |u2|) (hhi : max |u1| |u2| ≤ Hb) :
    (((max |u1| |u2| : ℤ) : ℝ) ^ (-(133 / 10 : ℝ))) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  set H : ℤ := max |u1| |u2|
  -- Since det M ≠ 0 and (u0, u1, u2) ≠ 0 (as H ≥ 2), at least one row dot product is nonzero.
  have hne : M.q0 * u0 + M.a0 * u1 + M.b0 * u2 ≠ 0 ∨
             M.q1 * u0 + M.a1 * u1 + M.b1 * u2 ≠ 0 ∨
             M.q2 * u0 + M.a2 * u1 + M.b2 * u2 ≠ 0 := by
    by_contra hall
    push_neg at hall
    rcases hall with ⟨h0, h1, h2⟩
    -- Cramer's identity: M.det * u1 = 0 and M.det * u2 = 0
    have hu1 : M.det * u1 = 0 := by
      unfold Mat3.det
      linear_combination (M.b1 * M.q2 - M.q1 * M.b2) * h0 +
                         (M.q0 * M.b2 - M.b0 * M.q2) * h1 +
                         (M.b0 * M.q1 - M.q0 * M.b1) * h2
    have hu2 : M.det * u2 = 0 := by
      unfold Mat3.det
      linear_combination (M.q1 * M.a2 - M.a1 * M.q2) * h0 +
                         (M.a0 * M.q2 - M.q0 * M.a2) * h1 +
                         (M.q0 * M.a1 - M.a0 * M.q1) * h2
    have h10 : u1 = 0 := (mul_eq_zero.mp hu1).resolve_left hdet
    have h20 : u2 = 0 := (mul_eq_zero.mp hu2).resolve_left hdet
    have : H = 0 := by simp [H, h10, h20]
    omega
  -- Common row reduction: if q*u0 + a*u1 + b*u2 ≠ 0, then |q * Λ| ≥ 1/2.
  have row_step : ∀ (q a b : ℤ),
      q * u0 + a * u1 + b * u2 ≠ 0 → |q| ≤ Qmax →
      2 * (Hb : ℝ) * (|(q : ℝ) * Real.log 2 - (a : ℝ)| + |(q : ℝ) * Real.log 3 - (b : ℝ)|) ≤ 1 →
      (1 : ℝ) / (2 * (Qmax : ℝ)) ≤ |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
    intro q a b hnz hq he
    set Λ : ℝ := (u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3
    have hint : (1 : ℝ) ≤ |((q * u0 + a * u1 + b * u2 : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |q * u0 + a * u1 + b * u2| := Int.one_le_abs hnz
      exact_mod_cast this
    have hid : ((q * u0 + a * u1 + b * u2 : ℤ) : ℝ) =
        (q : ℝ) * Λ - (u1 : ℝ) * ((q : ℝ) * Real.log 2 - (a : ℝ))
                     - (u2 : ℝ) * ((q : ℝ) * Real.log 3 - (b : ℝ)) := by
      push_cast; simp only [Λ]; ring
    have hu1H : |(u1 : ℝ)| ≤ (H : ℝ) := by exact_mod_cast le_max_left |u1| |u2|
    have hu2H : |(u2 : ℝ)| ≤ (H : ℝ) := by exact_mod_cast le_max_right |u1| |u2|
    have hHR : (H : ℝ) ≤ (Hb : ℝ) := by exact_mod_cast hhi
    have herrH : |(u1 : ℝ) * ((q : ℝ) * Real.log 2 - (a : ℝ))| +
                 |(u2 : ℝ) * ((q : ℝ) * Real.log 3 - (b : ℝ))| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul]
      have h1 : |(u1 : ℝ)| * |(q : ℝ) * Real.log 2 - (a : ℝ)| +
                |(u2 : ℝ)| * |(q : ℝ) * Real.log 3 - (b : ℝ)| ≤
                (Hb : ℝ) * (|(q : ℝ) * Real.log 2 - (a : ℝ)| + |(q : ℝ) * Real.log 3 - (b : ℝ)|) := by
        nlinarith [abs_nonneg ((q : ℝ) * Real.log 2 - (a : ℝ)),
                   abs_nonneg ((q : ℝ) * Real.log 3 - (b : ℝ))]
      linarith
    have hqΛ : (1 : ℝ) / 2 ≤ |(q : ℝ)| * |Λ| := by
      have htri : |((q * u0 + a * u1 + b * u2 : ℤ) : ℝ)| ≤
          |(q : ℝ) * Λ| + |(u1 : ℝ) * ((q : ℝ) * Real.log 2 - (a : ℝ))| +
                          |(u2 : ℝ) * ((q : ℝ) * Real.log 3 - (b : ℝ))| := by
        rw [hid]
        have := abs_sub ((q : ℝ) * Λ - (u1 : ℝ) * ((q : ℝ) * Real.log 2 - (a : ℝ)))
                        ((u2 : ℝ) * ((q : ℝ) * Real.log 3 - (b : ℝ)))
        have := abs_sub ((q : ℝ) * Λ) ((u1 : ℝ) * ((q : ℝ) * Real.log 2 - (a : ℝ)))
        linarith
      rw [abs_mul] at htri
      linarith
    have hqR : |(q : ℝ)| ≤ (Qmax : ℝ) := by exact_mod_cast hq
    have hQpos : (0 : ℝ) < (Qmax : ℝ) := by exact_mod_cast hQ.2
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg Λ]
  have hQ_bound : (1 : ℝ) / (2 * (Qmax : ℝ)) ≤ |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
    have hq0 : |M.q0| ≤ Qmax := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hQ.1)
    have hq1 : |M.q1| ≤ Qmax := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hQ.1)
    have hq2 : |M.q2| ≤ Qmax := le_trans (le_max_right _ _) hQ.1
    rcases hne with h0 | h1 | h2
    · exact row_step M.q0 M.a0 M.b0 h0 hq0 herr.1
    · exact row_step M.q1 M.a1 M.b1 h1 hq1 herr.2.1
    · exact row_step M.q2 M.a2 M.b2 h2 hq2 herr.2.2
  -- Compare H^(-133/10) ≤ 1 / (2 * Qmax) using (2 * Qmax)^10 ≤ Ha^133 ≤ H^133.
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < H)
  have hQpos : (0 : ℝ) < (Qmax : ℝ) := by exact_mod_cast hQ.2
  have hpow : (2 * (Qmax : ℝ)) ≤ (H : ℝ) ^ (133 / 10 : ℝ) := by
    have h10 : (2 * (Qmax : ℝ)) ^ (10 : ℕ) ≤ (H : ℝ) ^ (133 : ℕ) := by
      have hHaH : Ha ≤ H := hlo
      have hpowZ : (2 * Qmax) ^ 10 ≤ H ^ 133 :=
        le_trans hHa.1 (pow_le_pow_left₀ (by omega) hHaH 133)
      exact_mod_cast hpowZ
    have hrhs : ((H : ℝ) ^ (133 / 10 : ℝ)) ^ (10 : ℕ) = (H : ℝ) ^ (133 : ℕ) := by
      rw [← Real.rpow_natCast ((H : ℝ) ^ (133 / 10 : ℝ)) 10, ← Real.rpow_mul hHpos.le]
      norm_num
    rw [← hrhs] at h10
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hHpos.le _) h10
  have hinv : (H : ℝ) ^ (-(133 / 10 : ℝ)) ≤ 1 / (2 * (Qmax : ℝ)) := by
    rw [Real.rpow_neg hHpos.le, one_div]
    exact inv_anti₀ (by positivity) hpow
  exact hinv.trans hQ_bound

def mat1 : Mat3 :=
  { q0 := 365, a0 := 253, b0 := 401
    q1 := 1359, a1 := 942, b1 := 1493
    q2 := 2079, a2 := 1441, b2 := 2284 }

lemma mat1_bound {u0 u1 u2 : ℤ}
    (hlo : (2 : ℤ) ≤ max |u1| |u2|) (hhi : max |u1| |u2| ≤ (7 : ℤ)) :
    (((max |u1| |u2| : ℤ) : ℝ) ^ (-(133 / 10 : ℝ))) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  refine lower_bound_of_mat3 mat1 2 7 2079 ?_ ?_ ?_ ?_ hlo hhi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact log2_log3_355_ok mat1 7 (by decide +kernel)


def mat2 : Mat3 :=
  { q0 := -1584593027, a0 := -1098356189, b0 := -1740853372
    q1 := -11454224978, a1 := -7939463749, b1 := -12583752318
    q2 := -8302562237, a2 := -5754897606, b2 := -9121296901 }

lemma mat2_bound {u0 u1 u2 : ℤ}
    (hlo : (7 : ℤ) ≤ max |u1| |u2|) (hhi : max |u1| |u2| ≤ (10000 : ℤ)) :
    (((max |u1| |u2| : ℤ) : ℝ) ^ (-(133 / 10 : ℝ))) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  refine lower_bound_of_mat3 mat2 7 10000 11454224978 ?_ ?_ ?_ ?_ hlo hhi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact log2_log3_355_ok mat2 10000 (by decide +kernel)


def mat3 : Mat3 :=
  { q0 := -22814253498506473840643953757009863, a0 := -15813635489069630788730503850588070, b0 := -25064019250248625673182055658754769
    q1 := -32515120841675125118023955928716805, a1 := -22537764336973028852135943084501004, b1 := -35721511324192862309809242667280496
    q2 := 5962696210431207815421885154820628, a2 := 4133026066795862055764500278286247, b2 := 6550691330374493809738911441917954 }

lemma mat3_bound {u0 u1 u2 : ℤ}
    (hlo : (10000 : ℤ) ≤ max |u1| |u2|) (hhi : max |u1| |u2| ≤ (10000000000000000 : ℤ)) :
    (((max |u1| |u2| : ℤ) : ℝ) ^ (-(133 / 10 : ℝ))) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  refine lower_bound_of_mat3 mat3 10000 10000000000000000 32515120841675125118023955928716805 ?_ ?_ ?_ ?_ hlo hhi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact log2_log3_355_ok mat3 10000000000000000 (by decide +kernel)


def mat4 : Mat3 :=
  { q0 := -25498662220004014236914970411902885228393933752636248284666308003650494310140016025969918783532850836235332567, a0 := -17674325825846178363503098306321408679003811671471601967381219791912349163898564469702648029503788114484394947, b0 := -28013143659493672796800210466610734709832208030940715296031426384488157658319767075153298273767036046917792977
    q1 := 22745252586865854499285391664916885008077365104562778979532853867617403094335819749309994082238889617908068856, a1 := 15765807701709869581995681476804161678205838145128690913648306263827395950615573959603708563402303948941429024, b1 := 24988214000790938847052867957497476446613664462720612445876370377101521199047306856402448696210501341938629177
    q2 := -120417451501064342466214852541852949564495721093631964494366690757870988697955721030378764148217259210338685271, a2 := -83467016998176703119009086135003865662054558788306887219136509670811839640594728661854620245205454863729329730, b2 := -132292091989165398073001870014953592339065499964428546916201918899304296432447222191025075136397535214460197918 }

lemma mat4_bound {u0 u1 u2 : ℤ}
    (hlo : (10000000000000000 : ℤ) ≤ max |u1| |u2|) (hhi : max |u1| |u2| ≤ (1000000000000000000000000000000000000000000000000000000 : ℤ)) :
    (((max |u1| |u2| : ℤ) : ℝ) ^ (-(133 / 10 : ℝ))) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  refine lower_bound_of_mat3 mat4 10000000000000000 1000000000000000000000000000000000000000000000000000000 120417451501064342466214852541852949564495721093631964494366690757870988697955721030378764148217259210338685271 ?_ ?_ ?_ ?_ hlo hhi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact log2_log3_355_ok mat4 1000000000000000000000000000000000000000000000000000000 (by decide +kernel)


def mat5 : Mat3 :=
  { q0 := -1737732503170937731404648893691167243450415201495820377114228853275065006669214234897704978493806560055305140739484796352425369141768795435266401095315110573134970467786253250453407244430859583022742903945956002801465568330943847, a0 := -1204504385140311710651161846208125384289435931213826207820413175684491574200814996123141608290116607900484632985995998953568053118111208620722602972722677039455188958833398451860257881175413684442201196188554489431336500275592145, b0 := -1909094282401587082625012997767493913012163269829497060974814623947738158053706598194540579175693716745539602020323422530526160932292388353999332844281978685116894254853631143960756089044006095693534198887498862119120168223021956
    q1 := 52409356756092896678361166879311297002655750939916442073676595119115878820626197192568672602513536840736573202669380682034858014925263360880922475527602417557204325208849691876976531786873710806125080046561680978500383171245857473, a1 := 36327397870446112635785951610777101229067470609307967464730005802868024018295666998912409661247779460592366989771027408869057307865603940439696617061399446234390348575386381093773796247480200388960904472717470771807452400157121028, b1 := 57577563373434674328898497830723919611570076484900559388959695500321557197137817234358346127435930277542878032079478998247864774127584515271821572957477348056000066188325357057854259721375453202589548770599009615834680047958765815
    q2 := -68256230274058660548894832277975368125482139112237793918187223918241802817978665592070234794274796328897866735432182866797233243365849340602387997935545360362575346273772049925554279524829967527179278081737778389543522110044606068, a2 := -47311613570114143694505328235211940550007588420291683555807413646934766716986446664062825935192145620255911018470053788384429967980131107210299476807755817015069110709426160524652329595089589498971530064847370321363969678683751522, b2 := -74987133357241101056040814481587574865362324155240277115909222368503849396986247726582653038955057808293077510432371213795500718882941062755996899353882845763258786597347474123609794814203178696972030658338148445116339480268571629 }

lemma mat5_bound {u0 u1 u2 : ℤ}
    (hlo : (1000000000000000000000000000000000000000000000000000000 : ℤ) ≤ max |u1| |u2|) (hhi : max |u1| |u2| ≤ (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ)) :
    (((max |u1| |u2| : ℤ) : ℝ) ^ (-(133 / 10 : ℝ))) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  refine lower_bound_of_mat3 mat5 1000000000000000000000000000000000000000000000000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 68256230274058660548894832277975368125482139112237793918187223918241802817978665592070234794274796328897866735432182866797233243365849340602387997935545360362575346273772049925554279524829967527179278081737778389543522110044606068 ?_ ?_ ?_ ?_ hlo hhi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact log2_log3_355_ok mat5 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel)


lemma finite_range_S0035 {u0 u1 u2 : ℤ}
    (hlo : 2 ≤ max |u1| |u2|) (hhi : max |u1| |u2| ≤ 10 ^ 106) :
    (((max |u1| |u2| : ℤ) : ℝ) ^ (-(133 / 10 : ℝ))) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  set H := max |u1| |u2|
  by_cases h1 : H ≤ 7
  · exact mat1_bound hlo h1
  by_cases h2 : H ≤ 10000
  · exact mat2_bound (by omega) h2
  by_cases h3 : H ≤ 10 ^ 16
  · exact mat3_bound (by omega) h3
  by_cases h4 : H ≤ 10 ^ 54
  · exact mat4_bound (by omega) h4
  exact mat5_bound (by omega) hhi

/-! ============================================================================
    SECTION 3: Elementary Sylvester-210 Chebyshev Bound
               `0.935 * x - 3 ≤ ψ x ≤ 1.066 * x` for all `x ≥ 0`
    ============================================================================ -/

/-!
# Pillar C (Sylvester-210 Chebyshev Bound) — Complete, Zero-`sorry` Proofs for `S0035`

Drop-in replacement for Section 3 of `S0035_draft.lean` (inside `namespace Collatz.P.S0035Aux`).
Requires additional imports in `Collatz/P/S0035.lean`:
  `import Mathlib.Analysis.Calculus.Deriv.MeanValue`
  `import Mathlib.Analysis.SpecialFunctions.Log.Deriv`
(The remaining imports `Mathlib.NumberTheory.Chebyshev`, `Mathlib.Analysis.Complex.Exponential`,
etc. are already in `S0035_draft.lean`.)

Assumes from Section 1 of `S0035_draft.lean`:
  - `SCALE355`, `L2_355`, `log2_gt_355`, `log2_lt_355`
  - `log2_bounds_5`, `log3_bounds_5`, `log5_bounds_5`, `log7_bounds_5`, `log33_32_bounds_6`

Note: `open scoped ArithmeticFunction` is scoped inside `section PillarC ... end PillarC`
so that the `Λ` notation does NOT leak out into later sections (Part C)!

Proves (with ZERO `sorry` and ZERO `native_decide`):
  1. `Tcheb_eq_sum_psi`
  2. `Tcheb_bounds` (via `Tcheb_bounds_sharp` with elementary telescoping `11/12` Stirling bound)
  3. `S210_analytic_bounds`
  4. `step_bounds_g210`
  5. `S210_sandwich`
  6. `prime_iff_le_10000`
  7. `psi_base_10000`
-/

open Chebyshev

section PillarC
open scoped ArithmeticFunction

noncomputable def Tcheb (x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, Real.log n

/-! ### 1. Legendre–Chebyshev Identity: `Tcheb_eq_sum_psi` -/

lemma psi_eq_sum_Icc_one (x : ℝ) : ψ x = ∑ d ∈ Icc 1 ⌊x⌋₊, Λ d := by
  simp only [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]

/-- Legendre–Chebyshev identity: `T(x) = ∑_{k=1}^{⌊x⌋} ψ(x/k)`. -/
lemma Tcheb_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) :
    Tcheb x = ∑ k ∈ Icc 1 ⌊x⌋₊, ψ (x / k) := by
  unfold Tcheb
  simp_rw [← ArithmeticFunction.vonMangoldt_sum, psi_eq_sum_Icc_one, Nat.floor_div_natCast]
  set N := ⌊x⌋₊
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine (Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.2⟩) ?_ ?_ ?_ ?_).symm
  · intro ⟨k, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hk1, hkN⟩, ⟨hd1, hdNk⟩⟩
    have hkd_le : k * d ≤ N := by
      have h1 : k * d ≤ k * (N / k) := Nat.mul_le_mul_left k hdNk
      have h2 := Nat.div_add_mod N k
      omega
    have hkd_pos : 1 ≤ k * d := by
      have := Nat.mul_pos (by omega : 0 < k) (by omega : 0 < d)
      omega
    exact ⟨⟨hkd_pos, hkd_le⟩, ⟨dvd_mul_left d k, by omega⟩⟩
  · intro ⟨k₁, d₁⟩ hp₁ ⟨k₂, d₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hmul, rfl⟩
    have hk : k₁ = k₂ := mul_right_cancel₀ (by omega : d₁ ≠ 0) hmul
    subst hk; rfl
  · intro ⟨n, d⟩ hn
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, ⟨hdn, hn0⟩⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    refine ⟨⟨n / d, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc]
      have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
      have hk1 : 1 ≤ n / d := by
        rcases Nat.eq_zero_or_pos (n / d) with h0 | hpos
        · rw [h0, zero_mul] at hmul; omega
        · exact hpos
      have hkN : n / d ≤ N := le_trans (Nat.div_le_self n d) hnN
      have hdNk : d ≤ N / (n / d) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hmul]; exact hnN)
      exact ⟨⟨hk1, hkN⟩, ⟨hd_pos, hdNk⟩⟩
    · exact Sigma.mk.inj_iff.mpr ⟨Nat.div_mul_cancel hdn, HEq.rfl⟩
  · intro ⟨k, d⟩ _; rfl

/-! ### 2. Elementary Stirling Bounds: `Tcheb_bounds` (Zero Integrals!) -/

private lemma two_mul_le_log_div {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
  let φ : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hcont : ContinuousOn φ (Set.Ico (0 : ℝ) 1) := by
    intro x hx
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hx2 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    refine ContinuousAt.continuousWithinAt ?_
    exact (((continuousAt_const.add continuousAt_id).log hx1).sub
      ((continuousAt_const.sub continuousAt_id).log hx2)).sub
      (continuousAt_const.mul continuousAt_id)
  have hderiv : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivWithinAt φ (2 * x ^ 2 / (1 - x ^ 2)) (interior (Set.Ico (0 : ℝ) 1)) x := by
    intro x hx
    rw [interior_Ico] at hx
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hx2 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have hx3 : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have h1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add (1 : ℝ)).log hx1
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
      ((hasDerivAt_id' x).const_sub (1 : ℝ)).log hx2
    have h3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    have hall : HasDerivAt φ (1 / (1 + x) - (-1) / (1 - x) - 2) x := (h1.sub h2).sub h3
    have heq : 1 / (1 + x) - (-1) / (1 - x) - 2 = 2 * x ^ 2 / (1 - x ^ 2) := by
      field_simp; ring
    exact (heq ▸ hall).hasDerivWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1), 0 ≤ 2 * x ^ 2 / (1 - x ^ 2) := by
    intro x hx
    rw [interior_Ico] at hx
    have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    positivity
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) hcont hderiv hnonneg
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at hle
  rw [Real.log_div (by linarith) (by linarith)]
  simp only [φ] at hle
  linarith

private lemma log_div_le_two_mul_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) := by
  let φ : ℝ → ℝ := fun x =>
    2 * x + 2 * x ^ 3 / (3 * (1 - x ^ 2)) - (Real.log (1 + x) - Real.log (1 - x))
  have hcont : ContinuousOn φ (Set.Ico (0 : ℝ) 1) := by
    intro x hx
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hx2 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have hx3 : 3 * (1 - x ^ 2) ≠ 0 := by nlinarith [hx.1, hx.2]
    refine ContinuousAt.continuousWithinAt ?_
    have hnum : ContinuousAt (fun y : ℝ => 2 * y ^ 3) x :=
      continuousAt_const.mul (continuousAt_id.pow 3)
    have hden : ContinuousAt (fun y : ℝ => 3 * (1 - y ^ 2)) x :=
      continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2))
    exact ((continuousAt_const.mul continuousAt_id).add (hnum.div hden hx3)).sub
      (((continuousAt_const.add continuousAt_id).log hx1).sub
        ((continuousAt_const.sub continuousAt_id).log hx2))
  have hderiv : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivWithinAt φ (4 * x ^ 4 / (3 * (1 - x ^ 2) ^ 2)) (interior (Set.Ico (0 : ℝ) 1)) x := by
    intro x hx
    rw [interior_Ico] at hx
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hx2 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have hxsq_pos : (0 : ℝ) < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hx3 : 3 * (1 - x ^ 2) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    have hnum : HasDerivAt (fun y : ℝ => 2 * y ^ 3) (6 * x ^ 2) x := by
      have hp : HasDerivAt (fun y : ℝ => 2 * y ^ 3) (2 * (3 * x ^ 2)) x := by
        simpa using (hasDerivAt_pow 3 x).const_mul (2 : ℝ)
      convert hp using 1; ring
    have hden : HasDerivAt (fun y : ℝ => 3 * (1 - y ^ 2)) (-6 * x) x := by
      have hp : HasDerivAt (fun y : ℝ => 3 * (1 - y ^ 2)) (3 * -(2 * x)) x := by
        simpa using ((hasDerivAt_pow 2 x).const_sub (1 : ℝ)).const_mul (3 : ℝ)
      convert hp using 1; ring
    have hq := hnum.fun_div hden hx3
    have hl1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add (1 : ℝ)).log hx1
    have hl2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
      ((hasDerivAt_id' x).const_sub (1 : ℝ)).log hx2
    have hall := (h1.add hq).sub (hl1.sub hl2)
    have heq :
        2 + (6 * x ^ 2 * (3 * (1 - x ^ 2)) - 2 * x ^ 3 * (-6 * x)) / (3 * (1 - x ^ 2)) ^ 2
          - (1 / (1 + x) - (-1) / (1 - x)) = 4 * x ^ 4 / (3 * (1 - x ^ 2) ^ 2) := by
      have hxsq : (1 : ℝ) - x ^ 2 ≠ 0 := hxsq_pos.ne'
      field_simp; ring
    exact (heq ▸ hall).hasDerivWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1), 0 ≤ 4 * x ^ 4 / (3 * (1 - x ^ 2) ^ 2) := by
    intro x _
    positivity
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) hcont hderiv hnonneg
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at hle
  rw [Real.log_div (by linarith) (by linarith)]
  simp only [φ] at hle
  linarith

/-- Telescoping Stirling bounds for positive integers `N ≥ 1`:
    `N log N - N + (1/2) log N + 11/12 + 1/(12 N) ≤ Tcheb N ≤ N log N - N + (1/2) log N + 1`. -/
private lemma Tcheb_nat_bounds : ∀ N : ℕ, 1 ≤ N →
    (N : ℝ) * Real.log N - N + (1 / 2) * Real.log N + 11 / 12 + 1 / (12 * (N : ℝ)) ≤ Tcheb N ∧
    Tcheb N ≤ (N : ℝ) * Real.log N - N + (1 / 2) * Real.log N + 1 := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · unfold Tcheb
      simp only [zero_add, Nat.cast_one, Nat.floor_one, Finset.Icc_self, Finset.sum_singleton,
        Real.log_one]
      constructor <;> norm_num
    · have hk1 : 1 ≤ k := by omega
      have ih' := ih hk1
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hstep : Tcheb ((k + 1 : ℕ) : ℝ) = Tcheb (k : ℝ) + Real.log ((k + 1 : ℕ) : ℝ) := by
        unfold Tcheb
        rw [Nat.floor_natCast, Nat.floor_natCast, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      rw [hstep]
      set t : ℝ := 1 / (2 * (k : ℝ) + 1)
      have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by linarith
      have ht_mul : t * (2 * (k : ℝ) + 1) = 1 := div_mul_cancel₀ 1 h2k1
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      have hratio : (1 + t) / (1 - t) = ((k : ℝ) + 1) / (k : ℝ) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]
        linear_combination ht_mul
      have hlo_t := two_mul_le_log_div ht0 ht1
      have hhi_t := log_div_le_two_mul_add ht0 ht1
      rw [hratio, Real.log_div (by linarith) (by linarith)] at hlo_t hhi_t
      have hdiff_lo : 1 ≤ ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
        have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hlo_t hpos.le
        have hlhs : ((k : ℝ) + 1 / 2) * (2 * t) = 1 := by linear_combination ht_mul
        linarith
      have hdiff_hi : ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤
          1 + 1 / (12 * (k : ℝ) * ((k : ℝ) + 1)) := by
        have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hhi_t hpos.le
        have hrhs : ((k : ℝ) + 1 / 2) * (2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2))) =
            1 + 1 / (12 * (k : ℝ) * ((k : ℝ) + 1)) := by
          have h1mt : 1 - t ^ 2 = 4 * (k : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) ^ 2 := by
            simp only [t]; field_simp; ring
          have hpos_den : (0 : ℝ) < 4 * (k : ℝ) * ((k : ℝ) + 1) := by positivity
          rw [h1mt]
          simp only [t]
          field_simp; ring
        linarith
      have hfrac : 1 / (12 * (k : ℝ)) - 1 / (12 * ((k : ℝ) + 1)) =
          1 / (12 * (k : ℝ) * ((k : ℝ) + 1)) := by
        field_simp; ring
      have hring :
          ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) - ((k : ℝ) + 1) + (1 / 2) * Real.log ((k : ℝ) + 1)
            - ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + (1 / 2) * Real.log (k : ℝ))
            - Real.log ((k : ℝ) + 1)
          = ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) - 1 := by ring
      push_cast
      constructor <;> linarith

/-- Sharp elementary Stirling bounds for all real `y ≥ 1` (lower constant `5/12 > 39/100`). -/
lemma Tcheb_bounds_sharp {y : ℝ} (hy : 1 ≤ y) :
    y * Real.log y - y - (1 / 2) * Real.log y + (5 / 12 : ℝ) ≤ Tcheb y ∧
    Tcheb y ≤ y * Real.log y - y + (1 / 2) * Real.log y + 1 := by
  set N : ℕ := ⌊y⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff y).mpr hy
  have hN_le : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hTeq : Tcheb y = Tcheb (N : ℝ) := by
    unfold Tcheb; rw [Nat.floor_natCast]
  rw [hTeq]
  have hnat := Tcheb_nat_bounds N hN1
  let F : ℝ → ℝ := fun t => t * Real.log t - t + (1 / 2) * Real.log t
  have hF_deriv : ∀ t : ℝ, 0 < t → HasDerivAt F (Real.log t + 1 / (2 * t)) t := by
    intro t ht
    have ht' : t ≠ 0 := ht.ne'
    have h1 : HasDerivAt (fun u : ℝ => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht')
    have h2 : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * Real.log u) ((1 / 2 : ℝ) * t⁻¹) t :=
      (Real.hasDerivAt_log ht').const_mul (1 / 2 : ℝ)
    have h3 := (h1.sub (hasDerivAt_id' t)).add h2
    have heq : 1 * Real.log t + t * t⁻¹ - 1 + (1 / 2 : ℝ) * t⁻¹ = Real.log t + 1 / (2 * t) := by
      field_simp; ring
    exact heq ▸ h3
  have hF_mono : F (N : ℝ) ≤ F y := by
    have hcont : ContinuousOn F (Set.Ici (1 : ℝ)) := fun t ht =>
      (hF_deriv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ interior (Set.Ici (1 : ℝ)),
        HasDerivWithinAt F (Real.log t + 1 / (2 * t)) (interior (Set.Ici (1 : ℝ))) t := by
      intro t ht
      rw [interior_Ici] at ht
      exact (hF_deriv t (by linarith [Set.mem_Ioi.mp ht])).hasDerivWithinAt
    have hnn : ∀ t ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ Real.log t + 1 / (2 * t) := by
      intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      have h1 : 0 ≤ Real.log t := Real.log_nonneg (Set.mem_Ioi.mp ht).le
      have h2 : 0 ≤ 1 / (2 * t) := by positivity
      linarith
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) hcont hd hnn hN_ge1 hy hN_le
  have hF_lip : F y - F (N : ℝ) ≤ Real.log y + 1 / 2 := by
    let G : ℝ → ℝ := fun t => (Real.log y + 1 / 2) * t - F t
    have hcont : ContinuousOn G (Set.Icc (N : ℝ) y) := fun t ht =>
      ((continuousAt_const.mul continuousAt_id).sub
        (hF_deriv t (by linarith [ht.1])).continuousAt).continuousWithinAt
    have hd : ∀ t ∈ interior (Set.Icc (N : ℝ) y),
        HasDerivWithinAt G ((Real.log y + 1 / 2) - (Real.log t + 1 / (2 * t)))
          (interior (Set.Icc (N : ℝ) y)) t := by
      intro t ht
      rw [interior_Icc] at ht
      have hlin : HasDerivAt (fun u : ℝ => (Real.log y + 1 / 2) * u) (Real.log y + 1 / 2) t := by
        simpa using (hasDerivAt_id' t).const_mul (Real.log y + 1 / 2)
      exact (hlin.sub (hF_deriv t (by linarith [ht.1]))).hasDerivWithinAt
    have hnn : ∀ t ∈ interior (Set.Icc (N : ℝ) y),
        0 ≤ (Real.log y + 1 / 2) - (Real.log t + 1 / (2 * t)) := by
      intro t ht
      rw [interior_Icc] at ht
      have hlog : Real.log t ≤ Real.log y := Real.log_le_log (by linarith [ht.1]) ht.2.le
      have hinv : 1 / (2 * t) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith [ht.1]) (by norm_num)]
        linarith [ht.1]
      linarith
    have hG := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (N : ℝ) y) hcont hd hnn
      ⟨le_rfl, hN_le⟩ ⟨hN_le, le_rfl⟩ hN_le
    have hmul_sub :
        (Real.log y + 1 / 2) * (y - (N : ℝ)) =
          (Real.log y + 1 / 2) * y - (Real.log y + 1 / 2) * (N : ℝ) := by ring
    have hsub : F y - F (N : ℝ) ≤ (Real.log y + 1 / 2) * (y - (N : ℝ)) := by
      simp only [G] at hG; linarith
    have hlog_nn : 0 ≤ Real.log y + 1 / 2 := by linarith [Real.log_nonneg hy]
    have hsub_le : (Real.log y + 1 / 2) * (y - (N : ℝ)) ≤ (Real.log y + 1 / 2) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hlog_nn
    linarith
  have h12pos : (0 : ℝ) ≤ 1 / (12 * (N : ℝ)) := by positivity
  simp only [F] at hF_mono hF_lip
  constructor <;> linarith

/-- Elementary trapezoidal/midpoint Stirling bounds on `Tcheb y` for all `y ≥ 1`. -/
lemma Tcheb_bounds {y : ℝ} (hy : 1 ≤ y) :
    y * Real.log y - y - (1 / 2) * Real.log y + (39 / 100 : ℝ) ≤ Tcheb y ∧
    Tcheb y ≤ y * Real.log y - y + (1 / 2) * Real.log y + 1 := by
  have hs := Tcheb_bounds_sharp hy
  constructor <;> linarith

/-! ### 3. Sylvester-210 Analytic Bounds: `S210_analytic_bounds` -/

noncomputable def S210 (x : ℝ) : ℝ :=
  Tcheb x + Tcheb (x / 6) + Tcheb (x / 70)
  - Tcheb (x / 2) - Tcheb (x / 3) - Tcheb (x / 5) - Tcheb (x / 7) - Tcheb (x / 210)

noncomputable def A210 : ℝ :=
  (34 / 105 : ℝ) * Real.log 2 + (6 / 35 : ℝ) * Real.log 3
  + (4 / 21 : ℝ) * Real.log 5 + (2 / 15 : ℝ) * Real.log 7

lemma A210_bounds : (97879 / 100000 : ℝ) < A210 ∧ A210 < (97880 / 100000 : ℝ) := by
  unfold A210
  have h2 := log2_bounds_5
  have h3 := log3_bounds_5
  have h5 := log5_bounds_5
  have h7 := log7_bounds_5
  constructor <;> linarith

lemma S210_analytic_bounds {x : ℝ} (hx : 210 ≤ x) :
    A210 * x - 4 * Real.log x + (46 / 10 : ℝ) ≤ S210 x ∧
    S210 x ≤ A210 * x + 4 * Real.log x - (74 / 10 : ℝ) := by
  have hx0 : x ≠ 0 := by linarith
  have h1 := Tcheb_bounds_sharp (y := x) (by linarith)
  have h6 := Tcheb_bounds_sharp (y := x / 6) (by linarith)
  have h70 := Tcheb_bounds_sharp (y := x / 70) (by linarith)
  have h2 := Tcheb_bounds_sharp (y := x / 2) (by linarith)
  have h3 := Tcheb_bounds_sharp (y := x / 3) (by linarith)
  have h5 := Tcheb_bounds_sharp (y := x / 5) (by linarith)
  have h7 := Tcheb_bounds_sharp (y := x / 7) (by linarith)
  have h210 := Tcheb_bounds_sharp (y := x / 210) (by linarith)
  rw [Real.log_div hx0 (by norm_num)] at h6 h70 h2 h3 h5 h7 h210
  have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hl70 : Real.log 70 = Real.log 2 + Real.log 5 + Real.log 7 := by
    rw [show (70 : ℝ) = 2 * 5 * 7 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hl210 : Real.log 210 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (210 : ℝ) = 2 * 3 * 5 * 7 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [hl6] at h6
  rw [hl70] at h70
  rw [hl210] at h210
  have hb2 := log2_bounds_5.1
  have hb3 := log3_bounds_5.1
  have hb5 := log5_bounds_5.1
  have hb7 := log7_bounds_5.1
  constructor
  · have hlo_raw :
        (x * Real.log x - x - (1 / 2) * Real.log x + (5 / 12 : ℝ))
        + (x / 6 * (Real.log x - (Real.log 2 + Real.log 3)) - x / 6
            - (1 / 2) * (Real.log x - (Real.log 2 + Real.log 3)) + (5 / 12 : ℝ))
        + (x / 70 * (Real.log x - (Real.log 2 + Real.log 5 + Real.log 7)) - x / 70
            - (1 / 2) * (Real.log x - (Real.log 2 + Real.log 5 + Real.log 7)) + (5 / 12 : ℝ))
        - (x / 2 * (Real.log x - Real.log 2) - x / 2 + (1 / 2) * (Real.log x - Real.log 2) + 1)
        - (x / 3 * (Real.log x - Real.log 3) - x / 3 + (1 / 2) * (Real.log x - Real.log 3) + 1)
        - (x / 5 * (Real.log x - Real.log 5) - x / 5 + (1 / 2) * (Real.log x - Real.log 5) + 1)
        - (x / 7 * (Real.log x - Real.log 7) - x / 7 + (1 / 2) * (Real.log x - Real.log 7) + 1)
        - (x / 210 * (Real.log x - (Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7)) - x / 210
            + (1 / 2) * (Real.log x - (Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7)) + 1)
        ≤ S210 x := by
      unfold S210
      linarith [h1.1, h6.1, h70.1, h2.2, h3.2, h5.2, h7.2, h210.2]
    have hlo_id :
        (x * Real.log x - x - (1 / 2) * Real.log x + (5 / 12 : ℝ))
        + (x / 6 * (Real.log x - (Real.log 2 + Real.log 3)) - x / 6
            - (1 / 2) * (Real.log x - (Real.log 2 + Real.log 3)) + (5 / 12 : ℝ))
        + (x / 70 * (Real.log x - (Real.log 2 + Real.log 5 + Real.log 7)) - x / 70
            - (1 / 2) * (Real.log x - (Real.log 2 + Real.log 5 + Real.log 7)) + (5 / 12 : ℝ))
        - (x / 2 * (Real.log x - Real.log 2) - x / 2 + (1 / 2) * (Real.log x - Real.log 2) + 1)
        - (x / 3 * (Real.log x - Real.log 3) - x / 3 + (1 / 2) * (Real.log x - Real.log 3) + 1)
        - (x / 5 * (Real.log x - Real.log 5) - x / 5 + (1 / 2) * (Real.log x - Real.log 5) + 1)
        - (x / 7 * (Real.log x - Real.log 7) - x / 7 + (1 / 2) * (Real.log x - Real.log 7) + 1)
        - (x / 210 * (Real.log x - (Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7)) - x / 210
            + (1 / 2) * (Real.log x - (Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7)) + 1)
        = A210 * x - 4 * Real.log x + 2 * Real.log 2 + (3 / 2) * Real.log 3
          + (3 / 2) * Real.log 5 + (3 / 2) * Real.log 7 - 15 / 4 := by
      unfold A210; ring
    linarith [hlo_raw, hlo_id, hb2, hb3, hb5, hb7]
  · have hhi_raw :
        S210 x ≤
        (x * Real.log x - x + (1 / 2) * Real.log x + 1)
        + (x / 6 * (Real.log x - (Real.log 2 + Real.log 3)) - x / 6
            + (1 / 2) * (Real.log x - (Real.log 2 + Real.log 3)) + 1)
        + (x / 70 * (Real.log x - (Real.log 2 + Real.log 5 + Real.log 7)) - x / 70
            + (1 / 2) * (Real.log x - (Real.log 2 + Real.log 5 + Real.log 7)) + 1)
        - (x / 2 * (Real.log x - Real.log 2) - x / 2 - (1 / 2) * (Real.log x - Real.log 2) + (5 / 12 : ℝ))
        - (x / 3 * (Real.log x - Real.log 3) - x / 3 - (1 / 2) * (Real.log x - Real.log 3) + (5 / 12 : ℝ))
        - (x / 5 * (Real.log x - Real.log 5) - x / 5 - (1 / 2) * (Real.log x - Real.log 5) + (5 / 12 : ℝ))
        - (x / 7 * (Real.log x - Real.log 7) - x / 7 - (1 / 2) * (Real.log x - Real.log 7) + (5 / 12 : ℝ))
        - (x / 210 * (Real.log x - (Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7)) - x / 210
            - (1 / 2) * (Real.log x - (Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7)) + (5 / 12 : ℝ)) := by
      unfold S210
      linarith [h1.2, h6.2, h70.2, h2.1, h3.1, h5.1, h7.1, h210.1]
    have hhi_id :
        (x * Real.log x - x + (1 / 2) * Real.log x + 1)
        + (x / 6 * (Real.log x - (Real.log 2 + Real.log 3)) - x / 6
            + (1 / 2) * (Real.log x - (Real.log 2 + Real.log 3)) + 1)
        + (x / 70 * (Real.log x - (Real.log 2 + Real.log 5 + Real.log 7)) - x / 70
            + (1 / 2) * (Real.log x - (Real.log 2 + Real.log 5 + Real.log 7)) + 1)
        - (x / 2 * (Real.log x - Real.log 2) - x / 2 - (1 / 2) * (Real.log x - Real.log 2) + (5 / 12 : ℝ))
        - (x / 3 * (Real.log x - Real.log 3) - x / 3 - (1 / 2) * (Real.log x - Real.log 3) + (5 / 12 : ℝ))
        - (x / 5 * (Real.log x - Real.log 5) - x / 5 - (1 / 2) * (Real.log x - Real.log 5) + (5 / 12 : ℝ))
        - (x / 7 * (Real.log x - Real.log 7) - x / 7 - (1 / 2) * (Real.log x - Real.log 7) + (5 / 12 : ℝ))
        - (x / 210 * (Real.log x - (Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7)) - x / 210
            - (1 / 2) * (Real.log x - (Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7)) + (5 / 12 : ℝ))
        = A210 * x + 4 * Real.log x - 2 * Real.log 2 - (3 / 2) * Real.log 3
          - (3 / 2) * Real.log 5 - (3 / 2) * Real.log 7 + 11 / 12 := by
      unfold A210; ring
    linarith [hhi_raw, hhi_id, hb2, hb3, hb5, hb7]

/-! ### 4. Period-210 Step Functions: `step_bounds_g210` -/

def g210 (n : ℕ) : ℤ :=
  (n : ℤ) + (n / 6 : ℕ) + (n / 70 : ℕ)
  - (n / 2 : ℕ) - (n / 3 : ℕ) - (n / 5 : ℕ) - (n / 7 : ℕ) - (n / 210 : ℕ)

lemma g210_periodic (n : ℕ) : g210 (n + 210) = g210 n := by
  unfold g210; omega

lemma g210_mod (n : ℕ) : g210 n = g210 (n % 210) := by
  unfold g210; omega

def h210Jumps : List (ℕ × ℤ) :=
  [(10, -1), (11, 1), (15, -1), (17, 1), (21, -1), (23, 1),
   (28, -1), (31, 1), (35, -1), (71, 1), (100, -1), (137, 1), (190, -1)]

def H210Jumps : List (ℕ × ℤ) :=
  [(13, 1), (14, -1), (15, -1), (17, 1), (19, 1), (20, -1),
   (73, 1), (110, -1), (139, 1)]

def evalStep (jumps : List (ℕ × ℤ)) (n : ℕ) : ℤ :=
  jumps.foldl (fun acc ⟨m, d⟩ => if m ≤ n then acc + d else acc) 1

private lemma g210_range_fin : ∀ m : Fin 210, 0 ≤ g210 m.1 ∧ g210 m.1 ≤ 2 := by
  decide +kernel

private lemma step_bounds_g210_fin :
    ∀ m : Fin 210, 1 ≤ m.1 → evalStep h210Jumps m.1 ≤ g210 m.1 ∧ g210 m.1 ≤ evalStep H210Jumps m.1 := by
  decide +kernel

private lemma evalStep_h210_ge {n : ℕ} (hn : 190 ≤ n) : evalStep h210Jumps n = 0 := by
  unfold evalStep h210Jumps
  simp only [List.foldl_cons, List.foldl_nil]
  repeat rw [if_pos (by omega)]
  rfl

private lemma evalStep_H210_ge {n : ℕ} (hn : 139 ≤ n) : evalStep H210Jumps n = 2 := by
  unfold evalStep H210Jumps
  simp only [List.foldl_cons, List.foldl_nil]
  repeat rw [if_pos (by omega)]
  rfl

lemma step_bounds_g210 :
    ∀ n : ℕ, 1 ≤ n → evalStep h210Jumps n ≤ g210 n ∧ g210 n ≤ evalStep H210Jumps n := by
  intro n hn
  by_cases hlt : n < 210
  · exact step_bounds_g210_fin ⟨n, hlt⟩ hn
  · rw [evalStep_h210_ge (by omega), evalStep_H210_ge (by omega), g210_mod n]
    exact g210_range_fin ⟨n % 210, Nat.mod_lt n (by omega)⟩

/-! ### 5. Abel Summation Sandwich: `S210_sandwich` -/

private lemma nat_div_eq {a d q r : ℕ} (hr : r < d) (h : a = d * q + r) : a / d = q := by
  have hd : 0 < d := by omega
  have h1 := Nat.div_add_mod a d
  have h2 := Nat.mod_lt a hd
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : d * (a / d + 1) ≤ d * q := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_add, mul_one] at hm; omega
  · have hm : d * (q + 1) ≤ d * (a / d) := Nat.mul_le_mul_left d hgt
    rw [Nat.mul_add, mul_one] at hm; omega

private lemma abel_sum (N : ℕ) (c f : ℕ → ℝ) (hc0 : c 0 = 0) :
    ∑ n ∈ Icc 1 N, c n * (f n - f (n + 1)) =
      (∑ n ∈ Icc 1 N, (c n - c (n - 1)) * f n) - c N * f (N + 1) := by
  induction N with
  | zero => simp [hc0]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma Tcheb_div_eq_abel (d : ℕ) (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    Tcheb (x / d) = ∑ n ∈ Icc 1 ⌊x⌋₊, ((n / d : ℕ) : ℝ) * (ψ (x / n) - ψ (x / ((n + 1 : ℕ) : ℝ))) := by
  set N := ⌊x⌋₊
  have hfN : ψ (x / ((N + 1 : ℕ) : ℝ)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hlt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    push_cast; linarith
  have hab := abel_sum N (fun n => ((n / d : ℕ) : ℝ)) (fun n => ψ (x / n)) (by simp)
  rw [hfN, mul_zero, sub_zero] at hab
  have hfl : ⌊x / (d : ℝ)⌋₊ = N / d := Nat.floor_div_natCast x d
  rw [hab, Tcheb_eq_sum_psi (by positivity), hfl]
  have hstep : ∀ n ∈ Icc 1 N,
      (((n / d : ℕ) : ℝ) - (((n - 1) / d : ℕ) : ℝ)) * ψ (x / n) =
        if d ∣ n then ψ (x / n) else 0 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    by_cases hdn : d ∣ n
    · rw [if_pos hdn]
      rcases hdn with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        simp [hk0] at hn
      have h1 : (d * k) / d = k := nat_div_eq (by omega) (by ring : d * k = d * k + 0)
      have h2 : (d * k - 1) / d = k - 1 := by
        refine nat_div_eq (by omega : d - 1 < d) ?_
        cases k with
        | zero => omega
        | succ k' => simp [Nat.mul_succ]; omega
      rw [h1, h2]
      have : ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) = 1 := by
        rw [Nat.cast_sub hk1]; push_cast; ring
      rw [this, one_mul]
    · rw [if_neg hdn]
      have hmod : 0 < n % d := Nat.pos_of_ne_zero (fun h => hdn (Nat.dvd_of_mod_eq_zero h))
      have heq : (n - 1) / d = n / d := by
        have hdm := Nat.div_add_mod n d
        have hml := Nat.mod_lt n (by omega : 0 < d)
        exact nat_div_eq (by omega : n % d - 1 < d) (by omega)
      rw [heq, sub_self, zero_mul]
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
    have hpos : 1 ≤ d * k := by
      have := Nat.mul_pos (by omega : 0 < d) (by omega : 0 < k)
      omega
    have hle : d * k ≤ N := by
      have h1 : d * k ≤ d * (N / d) := Nat.mul_le_mul_left d hk.2
      have h2 := Nat.div_add_mod N d
      omega
    exact ⟨⟨hpos, hle⟩, dvd_mul_right d k⟩
  · intro k₁ _ k₂ _ heq
    exact mul_left_cancel₀ (by omega : d ≠ 0) heq
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, ⟨k, rfl⟩⟩
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      simp [hk0] at hn1
    have hkNd : k ≤ N / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hnN)
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkNd⟩, rfl⟩
  · intro k _
    rw [div_div, Nat.cast_mul]

private lemma sum_Icc_ind_sub_succ (m N : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, (if m ≤ n then (1 : ℝ) else 0) * (f n - f (n + 1)) = f m - f (N + 1) := by
  have h1 : ∀ n ∈ Icc 1 N,
      (if m ≤ n then (1 : ℝ) else 0) * (f n - f (n + 1)) = if m ≤ n then f n - f (n + 1) else 0 := by
    intro n _; split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have hfilt : (Icc 1 N).filter (m ≤ ·) = Icc m N := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfilt]
  clear h1 hfilt hm1
  induction N with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; simp
  | succ N ih =>
    by_cases hEq : m = N + 1
    · subst hEq; simp
    · rw [Finset.sum_Icc_succ_top (by omega : m ≤ N + 1), ih (by omega)]
      ring

private lemma foldl_step_add (jumps : List (ℕ × ℤ)) (n : ℕ) (init : ℤ) :
    jumps.foldl (fun acc ⟨m, d⟩ => if m ≤ n then acc + d else acc) init =
      init + (jumps.map (fun p => if p.1 ≤ n then p.2 else 0)).sum := by
  induction jumps generalizing init with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨m, d⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs <;> rw [ih] <;> ring

private lemma evalStep_cast_eq (jumps : List (ℕ × ℤ)) (n : ℕ) :
    (evalStep jumps n : ℝ) = 1 + (jumps.map (fun p => if p.1 ≤ n then (p.2 : ℝ) else 0)).sum := by
  unfold evalStep
  rw [foldl_step_add, Int.cast_add, Int.cast_one]
  congr 1
  induction jumps with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
    congr 1
    split_ifs <;> simp

private lemma sum_evalStep_mul_diff (jumps : List (ℕ × ℤ)) (N : ℕ) (hN : 1 ≤ N)
    (hjumps : ∀ p ∈ jumps, 1 ≤ p.1 ∧ p.1 ≤ N) (f : ℕ → ℝ) (hfN : f (N + 1) = 0) :
    ∑ n ∈ Icc 1 N, (evalStep jumps n : ℝ) * (f n - f (n + 1)) =
      f 1 + (jumps.map (fun p => (p.2 : ℝ) * f p.1)).sum := by
  simp_rw [evalStep_cast_eq, add_mul, one_mul, Finset.sum_add_distrib]
  have hbase : ∑ n ∈ Icc 1 N, (f n - f (n + 1)) = f 1 := by
    have := sum_Icc_ind_sub_succ 1 N le_rfl hN f
    have hcongr : ∀ n ∈ Icc 1 N, (if 1 ≤ n then (1 : ℝ) else 0) * (f n - f (n + 1)) = f n - f (n + 1) := by
      intro n hn; rw [if_pos (Finset.mem_Icc.mp hn).1, one_mul]
    rw [← Finset.sum_congr rfl hcongr, this, hfN, sub_zero]
  rw [hbase]
  congr 1
  induction jumps with
  | nil => simp
  | cons hd tl ih =>
    have hhd : 1 ≤ hd.1 ∧ hd.1 ≤ N := hjumps hd (by simp)
    have htl : ∀ p ∈ tl, 1 ≤ p.1 ∧ p.1 ≤ N := fun p hp => hjumps p (by simp [hp])
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [ih htl]
    congr 1
    have hterm : ∀ n ∈ Icc 1 N,
        (if hd.1 ≤ n then (hd.2 : ℝ) else 0) * (f n - f (n + 1)) =
          (hd.2 : ℝ) * ((if hd.1 ≤ n then (1 : ℝ) else 0) * (f n - f (n + 1))) := by
      intro n _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_Icc_ind_sub_succ hd.1 N hhd.1 hhd.2 f, hfN, sub_zero]

lemma S210_sandwich {x : ℝ} (hx : 210 ≤ x) :
    ψ x - ψ (x / 10) + ψ (x / 11) - ψ (x / 15) + ψ (x / 17) - ψ (x / 21) + ψ (x / 23)
      - ψ (x / 28) + ψ (x / 31) - ψ (x / 35) + ψ (x / 71) - ψ (x / 100) + ψ (x / 137) - ψ (x / 190)
      ≤ S210 x ∧
    S210 x ≤
    ψ x + ψ (x / 13) - ψ (x / 14) - ψ (x / 15) + ψ (x / 17) + ψ (x / 19) - ψ (x / 20)
      + ψ (x / 73) - ψ (x / 110) + ψ (x / 139) := by
  have hx0 : 0 ≤ x := by linarith
  set N := ⌊x⌋₊
  have hN210 : 210 ≤ N := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx)
  have hfN : ψ (x / ((N + 1 : ℕ) : ℝ)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hlt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]; push_cast; linarith
  have hS210_eq :
      S210 x = ∑ n ∈ Icc 1 N, (g210 n : ℝ) * (ψ (x / n) - ψ (x / ((n + 1 : ℕ) : ℝ))) := by
    have hd_eq : ∀ d : ℕ, 1 ≤ d →
        Tcheb (x / (d : ℝ)) =
          ∑ n ∈ Icc 1 N, ((n / d : ℕ) : ℝ) * (ψ (x / n) - ψ (x / ((n + 1 : ℕ) : ℝ))) :=
      fun d hd => Tcheb_div_eq_abel d hd hx0
    have h1 := hd_eq 1 (by omega); rw [Nat.cast_one, div_one] at h1
    have h6 := hd_eq 6 (by omega); rw [Nat.cast_ofNat] at h6
    have h70 := hd_eq 70 (by omega); rw [Nat.cast_ofNat] at h70
    have h2 := hd_eq 2 (by omega); rw [Nat.cast_ofNat] at h2
    have h3 := hd_eq 3 (by omega); rw [Nat.cast_ofNat] at h3
    have h5 := hd_eq 5 (by omega); rw [Nat.cast_ofNat] at h5
    have h7 := hd_eq 7 (by omega); rw [Nat.cast_ofNat] at h7
    have h210 := hd_eq 210 (by omega); rw [Nat.cast_ofNat] at h210
    unfold S210
    rw [h1, h6, h70, h2, h3, h5, h7, h210]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold g210
    have hd_cast (d : ℕ) : (((n : ℤ) / (d : ℤ) : ℤ) : ℝ) = ((n / d : ℕ) : ℝ) := by
      rw [← Int.natCast_ediv, Int.cast_natCast]
    have hd6 : (((n : ℤ) / 6 : ℤ) : ℝ) = ((n / 6 : ℕ) : ℝ) := hd_cast 6
    have hd70 : (((n : ℤ) / 70 : ℤ) : ℝ) = ((n / 70 : ℕ) : ℝ) := hd_cast 70
    have hd2 : (((n : ℤ) / 2 : ℤ) : ℝ) = ((n / 2 : ℕ) : ℝ) := hd_cast 2
    have hd3 : (((n : ℤ) / 3 : ℤ) : ℝ) = ((n / 3 : ℕ) : ℝ) := hd_cast 3
    have hd5 : (((n : ℤ) / 5 : ℤ) : ℝ) = ((n / 5 : ℕ) : ℝ) := hd_cast 5
    have hd7 : (((n : ℤ) / 7 : ℤ) : ℝ) = ((n / 7 : ℕ) : ℝ) := hd_cast 7
    have hd210 : (((n : ℤ) / 210 : ℤ) : ℝ) = ((n / 210 : ℕ) : ℝ) := hd_cast 210
    push_cast
    simp only [Nat.div_one, hd6, hd70, hd2, hd3, hd5, hd7, hd210]
    ring
  have hdiff_nn : ∀ n ∈ Icc 1 N, 0 ≤ ψ (x / n) - ψ (x / ((n + 1 : ℕ) : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hdiv : x / ((n + 1 : ℕ) : ℝ) ≤ x / (n : ℝ) :=
      div_le_div_of_nonneg_left hx0 (by positivity) (by push_cast; linarith)
    exact sub_nonneg.mpr (Chebyshev.psi_mono hdiv)
  have hlo_sum :
      ∑ n ∈ Icc 1 N, (evalStep h210Jumps n : ℝ) * (ψ (x / n) - ψ (x / ((n + 1 : ℕ) : ℝ))) ≤ S210 x := by
    rw [hS210_eq]
    refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (hdiff_nn n hn)
    exact_mod_cast (step_bounds_g210 n (Finset.mem_Icc.mp hn).1).1
  have hhi_sum :
      S210 x ≤ ∑ n ∈ Icc 1 N, (evalStep H210Jumps n : ℝ) * (ψ (x / n) - ψ (x / ((n + 1 : ℕ) : ℝ))) := by
    rw [hS210_eq]
    refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (hdiff_nn n hn)
    exact_mod_cast (step_bounds_g210 n (Finset.mem_Icc.mp hn).1).2
  have hh_eval := sum_evalStep_mul_diff h210Jumps N (by omega)
    (by intro p hp; simp only [h210Jumps, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    (fun n => ψ (x / n)) hfN
  have hH_eval := sum_evalStep_mul_diff H210Jumps N (by omega)
    (by intro p hp; simp only [H210Jumps, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    (fun n => ψ (x / n)) hfN
  rw [hh_eval] at hlo_sum
  rw [hH_eval] at hhi_sum
  simp only [h210Jumps, H210Jumps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_one, div_one, Nat.cast_ofNat, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    add_zero] at hlo_sum hhi_sum
  constructor <;> linarith

/-! ### 6. Exact Characterization of Primes ≤ 10000: `prime_iff_le_10000` -/

def primorial97 : ℕ := 2305567963945518424753102147331756070

def primes97 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma primorial97_eq_prod : primorial97 = primes97.prod := by decide +kernel
private lemma primes97_prime : ∀ p ∈ primes97, p.Prime := by decide +kernel
private lemma primes97_le : ∀ p ∈ primes97, p ≤ 97 := by decide +kernel
private lemma primes97_complete : ∀ p : Fin 101, p.1.Prime → p.1 ∈ primes97 := by decide +kernel

private lemma dvd_list_prod {a : ℕ} : ∀ {L : List ℕ}, a ∈ L → a ∣ L.prod
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [List.mem_cons, List.prod_cons] at h ⊢
    rcases h with rfl | hmem
    · exact dvd_mul_right a xs.prod
    · exact dvd_mul_of_dvd_right (dvd_list_prod hmem) x

private lemma coprime_list_prod {m : ℕ} : ∀ {L : List ℕ}, (∀ p ∈ L, m.Coprime p) → m.Coprime L.prod
  | [], _ => Nat.coprime_one_right m
  | x :: xs, h => by
    simp only [List.prod_cons]
    exact (h x (by simp)).mul_right (coprime_list_prod fun p hp => h p (by simp [hp]))

/-- Exact characterization of primes `≤ 10000` (since `101^2 = 10201 > 10000`). -/
lemma prime_iff_le_10000 {m : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ 10000) :
    m.Prime ↔ m ∈ primes97 ∨ Nat.gcd m primorial97 = 1 := by
  constructor
  · intro hmp
    by_cases h100 : m ≤ 100
    · left; exact primes97_complete ⟨m, by omega⟩ hmp
    · right
      rw [primorial97_eq_prod]
      change m.Coprime primes97.prod
      refine coprime_list_prod fun p hp => ?_
      have hp97 : p ≤ 97 := primes97_le p hp
      have hp_pos : 0 < p := (primes97_prime p hp).pos
      exact hmp.coprime_iff_not_dvd.mpr fun hdvd => by
        have := Nat.le_of_dvd hp_pos hdvd; omega
  · rintro (hmem | hgcd)
    · exact primes97_prime m hmem
    · by_contra hnp
      set q := m.minFac
      have hqp : q.Prime := Nat.minFac_prime (by omega)
      have hqm : q ∣ m := Nat.minFac_dvd m
      have hqsq : q ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
      have hq100 : q ≤ 100 := by nlinarith
      have hqmem : q ∈ primes97 := primes97_complete ⟨q, by omega⟩ hqp
      have hqprim : q ∣ primorial97 := by rw [primorial97_eq_prod]; exact dvd_list_prod hqmem
      have hq1 : q ∣ 1 := hgcd ▸ Nat.dvd_gcd hqm hqprim
      have := Nat.le_of_dvd Nat.zero_lt_one hq1
      have := hqp.two_le
      omega

/-! ### 7. Certified Base Case `1 ≤ n ≤ 10000`: `psi_base_10000` -/

lemma log2_bounds_6 : (693147 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < (693148 / 1000000 : ℝ) := by
  have hS : (0 : ℝ) < (SCALE355 : ℝ) := by
    exact_mod_cast (by decide +kernel : 0 < SCALE355)
  constructor
  · refine lt_trans ?_ log2_gt_355
    rw [div_lt_div_iff₀ (by norm_num) hS]
    exact_mod_cast (by decide +kernel : 693147 * SCALE355 < L2_355 * 1000000)
  · refine lt_trans log2_lt_355 ?_
    rw [div_lt_div_iff₀ hS (by norm_num)]
    exact_mod_cast (by decide +kernel : (L2_355 + 1) * 1000000 < 693148 * SCALE355)

/-- Sorted list of all 51 proper prime powers `(p^r, p, r)` with `r ≥ 2` and `p^r ≤ 10000`. -/
def primePowsGe2Triples : List (ℕ × ℕ × ℕ) :=
  [(4, 2, 2), (8, 2, 3), (9, 3, 2), (16, 2, 4), (25, 5, 2), (27, 3, 3), (32, 2, 5),
   (49, 7, 2), (64, 2, 6), (81, 3, 4), (121, 11, 2), (125, 5, 3), (128, 2, 7), (169, 13, 2),
   (243, 3, 5), (256, 2, 8), (289, 17, 2), (343, 7, 3), (361, 19, 2), (512, 2, 9), (529, 23, 2),
   (625, 5, 4), (729, 3, 6), (841, 29, 2), (961, 31, 2), (1024, 2, 10), (1331, 11, 3),
   (1369, 37, 2), (1681, 41, 2), (1849, 43, 2), (2048, 2, 11), (2187, 3, 7), (2197, 13, 3),
   (2209, 47, 2), (2401, 7, 4), (2809, 53, 2), (3125, 5, 5), (3481, 59, 2), (3721, 61, 2),
   (4096, 2, 12), (4489, 67, 2), (4913, 17, 3), (5041, 71, 2), (5329, 73, 2), (6241, 79, 2),
   (6561, 3, 8), (6859, 19, 3), (6889, 83, 2), (7921, 89, 2), (8192, 2, 13), (9409, 97, 2)]

def primePowsGe2 : List (ℕ × ℕ) := primePowsGe2Triples.map (fun t => (t.1, t.2.1))

private lemma primePowsGe2Triples_sound :
    ∀ t ∈ primePowsGe2Triples, t.2.1.Prime ∧ t.2.1 ≤ 97 ∧ 2 ≤ t.2.2 ∧ t.2.1 ^ t.2.2 = t.1 := by
  decide +kernel

private lemma list_all_mem {α : Type*} {L : List α} {p : α → Bool}
    (h : L.all p = true) : ∀ x ∈ L, p x = true := by
  induction L with
  | nil => intro _ hx; cases hx
  | cons a tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

private lemma primePowsGe2Triples_complete_bool :
    primes97.all (fun p => ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List ℕ).all (fun r =>
      decide (p ^ r ≤ 10000 → (p ^ r, p, r) ∈ primePowsGe2Triples))) = true := by
  decide +kernel

private lemma primePowsGe2Triples_complete :
    ∀ p ∈ primes97, ∀ r : ℕ, 2 ≤ r → r < 14 → p ^ r ≤ 10000 →
      (p ^ r, p, r) ∈ primePowsGe2Triples := by
  intro p hp r hr2 hr14 hle
  have h1 := list_all_mem primePowsGe2Triples_complete_bool p hp
  have hr_mem : r ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have h2 := list_all_mem h1 r hr_mem
  exact (decide_eq_true_eq.mp h2) hle

private lemma primes97_sorted : primes97.Pairwise (· < ·) := by decide +kernel
private lemma primePowsGe2_sorted : primePowsGe2.Pairwise (fun a b => a.1 < b.1) := by decide +kernel
private lemma primes97_ge1 : primes97.filter (fun x => decide (1 ≤ x)) = primes97 := by decide +kernel
private lemma primePowsGe2_ge1 :
    primePowsGe2.filter (fun x => decide (1 ≤ x.1)) = primePowsGe2 := by decide +kernel

private lemma pow_not_prime_of_ge2 {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) : ¬ (p ^ r).Prime := by
  intro hpr
  have hdvd : p ∣ p ^ r := dvd_pow_self p (by omega)
  have h1 : p = 1 ∨ p = p ^ r := (Nat.prime_def.mp hpr).2 p hdvd
  rcases h1 with h1 | h1
  · exact hp.ne_one h1
  · have hlt : p < p ^ r := by
      calc p = p ^ 1 := (pow_one p).symm
        _ < p ^ r := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega

private lemma mem_primePowsGe2_spec {m p : ℕ} (hmem : (m, p) ∈ primePowsGe2) :
    p.Prime ∧ p ≤ 97 ∧ ¬ m.Prime ∧ Λ m = Real.log p := by
  unfold primePowsGe2 at hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨q, p', r⟩, htr, heq⟩
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  rcases primePowsGe2Triples_sound (q, p', r) htr with ⟨hp', h97, hr, hpow⟩
  dsimp only at hp' h97 hr hpow
  refine ⟨hp', h97, ?_, ?_⟩
  · rw [← hpow]; exact pow_not_prime_of_ge2 hp' hr
  · rw [← hpow, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp']

private lemma isPrimePow_not_prime_mem {m : ℕ} (hm : m ≤ 10000) (hpp : IsPrimePow m) (hnp : ¬ m.Prime) :
    ∃ p, (m, p) ∈ primePowsGe2 := by
  rw [isPrimePow_nat_iff] at hpp
  rcases hpp with ⟨p, r, hp, hrpos, hpow⟩
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    rw [hr1, pow_one] at hpow
    exact hnp (hpow ▸ hp)
  have hp2 : p ^ 2 ≤ 10000 := by
    calc p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr2
      _ = m := hpow
      _ ≤ 10000 := hm
  have hp100 : p ≤ 100 := by nlinarith
  have hpmem : p ∈ primes97 := primes97_complete ⟨p, by omega⟩ hp
  have hr14 : r < 14 := by
    by_contra hge
    have h14 : 2 ^ 14 ≤ p ^ r :=
      le_trans (Nat.pow_le_pow_left hp.two_le 14) (Nat.pow_le_pow_right hp.pos (by omega))
    have : 2 ^ 14 = 16384 := by norm_num
    omega
  have htr := primePowsGe2Triples_complete p hpmem r hr2 hr14 (hpow ▸ hm)
  refine ⟨p, ?_⟩
  unfold primePowsGe2
  rw [List.mem_map]
  exact ⟨(p ^ r, p, r), htr, by simp [hpow]⟩

/-! ### Structurally recursive `log2Fuel`, `coprimeFuel`, and `2^j * (33/32)^k` log buckets -/

/-- Structurally recursive binary logarithm (zero `WellFounded.fix` in kernel). -/
def log2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, p => if 2 ≤ p then log2Fuel fuel (p / 2) + 1 else 0

private lemma log2Fuel_spec : ∀ fuel p : ℕ, 1 ≤ p → p < 2 ^ fuel →
    let j := log2Fuel fuel p
    2 ^ j ≤ p ∧ p < 2 ^ (j + 1) := by
  intro fuel
  induction fuel with
  | zero => intro p h1 h2; simp at h2; omega
  | succ fuel ih =>
    intro p h1 h2
    dsimp only [log2Fuel]
    split_ifs with h2p
    · have hih := ih (p / 2) (by omega) (by rw [pow_succ] at h2; omega)
      dsimp only at hih
      rw [pow_succ, pow_succ]
      constructor <;> omega
    · simp only [pow_zero, zero_add, pow_one]
      omega

/-- Structurally recursive Euclidean coprimality check (`coprimeFuel 20 primorial97 n`). -/
def coprimeFuel : ℕ → ℕ → ℕ → Option Bool
  | 0, _, _ => none
  | fuel + 1, a, b =>
    if b = 0 then some (decide (a = 1))
    else coprimeFuel fuel b (a % b)

private lemma coprimeFuel_spec : ∀ fuel a b res,
    coprimeFuel fuel a b = some res → (res = true ↔ Nat.gcd a b = 1) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ fuel ih =>
    intro a b res h
    dsimp only [coprimeFuel] at h
    split_ifs at h with hb
    · subst hb
      simp only [Option.some.injEq] at h
      simp only [← h, decide_eq_true_eq, Nat.gcd_zero_right]
    · rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm]
      exact ih b (a % b) res h

/-- Bucket search for `k` with `2^j * 33^k ≤ p * 32^k` and `p * 32^(k+1) < 2^j * 33^(k+1)`. -/
def findKLoop (p pow2j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, k, _, _ => k
  | fuel + 1, k, p33, p32 =>
    let p33' := p33 * 33
    let p32' := p32 * 32
    if pow2j * p33' ≤ p * p32' then
      findKLoop p pow2j fuel (k + 1) p33' p32'
    else
      k

def logBucketLo (p : ℕ) : ℕ :=
  let j := log2Fuel 14 p
  let k := findKLoop p (2 ^ j) 23 0 1 1
  j * 693147 + k * 30771

def logBucketHi (p : ℕ) : ℕ :=
  let j := log2Fuel 14 p
  let k := findKLoop p (2 ^ j) 23 0 1 1
  j * 693148 + (k + 1) * 30772

private lemma findKLoop_spec (p pow2j : ℕ) :
    ∀ (fuel k p33 p32 : ℕ), p33 = 33 ^ k → p32 = 32 ^ k → pow2j * p33 ≤ p * p32 →
      let k' := findKLoop p pow2j fuel k p33 p32
      pow2j * 33 ^ k' ≤ p * 32 ^ k' ∧
      (p * 32 ^ (k' + 1) < pow2j * 33 ^ (k' + 1) ∨ k' = k + fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k p33 p32 h33 h32 hle
    subst h33; subst h32
    exact ⟨hle, Or.inr (by simp [findKLoop])⟩
  | succ fuel ih =>
    intro k p33 p32 h33 h32 hle
    subst h33; subst h32
    simp only [findKLoop]
    split_ifs with hcond
    · have hih := ih (k + 1) (33 ^ k * 33) (32 ^ k * 32)
        (by rw [pow_succ]) (by rw [pow_succ]) hcond
      refine ⟨hih.1, hih.2.imp id (fun h => by omega)⟩
    · exact ⟨hle, Or.inl (by rw [pow_succ, pow_succ]; omega)⟩

private lemma pow33_23_gt : 2 * 32 ^ 23 < 33 ^ 23 := by decide +kernel

private lemma logBucket_spec {p : ℕ} (hp : 2 ≤ p) (hp_le : p ≤ 10000) :
    (logBucketLo p : ℝ) / 1000000 ≤ Real.log p ∧
    Real.log p ≤ (logBucketHi p : ℝ) / 1000000 := by
  set j := log2Fuel 14 p
  set k := findKLoop p (2 ^ j) 23 0 1 1
  have hlog2 := log2Fuel_spec 14 p (by omega) (by omega)
  have h2j_le : 2 ^ j ≤ p := hlog2.1
  have hp_lt : p < 2 ^ (j + 1) := hlog2.2
  have hfk := findKLoop_spec p (2 ^ j) 23 0 1 1 rfl rfl (by simpa using h2j_le)
  have hlo_nat : 2 ^ j * 33 ^ k ≤ p * 32 ^ k := hfk.1
  have hhi_nat : p * 32 ^ (k + 1) < 2 ^ j * 33 ^ (k + 1) := by
    rcases hfk.2 with hlt | hk23
    · exact hlt
    · exfalso
      have hk23' : k = 23 := by simpa only [zero_add] using hk23
      rw [hk23'] at hlo_nat
      have h1 : p * 32 ^ 23 < 2 ^ (j + 1) * 32 ^ 23 :=
        Nat.mul_lt_mul_of_pos_right hp_lt (by positivity)
      have h2 : 2 ^ (j + 1) * 32 ^ 23 < 2 ^ j * 33 ^ 23 := by
        rw [pow_succ, mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left pow33_23_gt (by positivity)
      omega
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlo_R : (2 : ℝ) ^ j * (33 / 32 : ℝ) ^ k ≤ (p : ℝ) := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact_mod_cast hlo_nat
  have hhi_R : (p : ℝ) ≤ (2 : ℝ) ^ j * (33 / 32 : ℝ) ^ (k + 1) := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact_mod_cast hhi_nat.le
  have hlog_lo : (j : ℝ) * Real.log 2 + (k : ℝ) * Real.log (33 / 32) ≤ Real.log p := by
    have h := Real.log_le_log (by positivity) hlo_R
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  have hlog_hi : Real.log p ≤ (j : ℝ) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * Real.log (33 / 32) := by
    have h := Real.log_le_log hpR hhi_R
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  have hl2 := log2_bounds_6
  have hl33 := log33_32_bounds_6
  unfold logBucketLo logBucketHi
  change (((j * 693147 + k * 30771 : ℕ) : ℝ) / 1000000 ≤ Real.log p) ∧
         (Real.log p ≤ ((j * 693148 + (k + 1) * 30772 : ℕ) : ℝ) / 1000000)
  push_cast at hlog_hi ⊢
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  constructor <;> nlinarith

/-! ### Pointer-based 10-chunk verifier for `1 ≤ n ≤ 10000` -/

def stepLookup (n : ℕ) (ps : List ℕ) (pws : List (ℕ × ℕ)) :
    Option ℕ × List ℕ × List (ℕ × ℕ) :=
  match ps with
  | q :: rest =>
    if q = n then (some n, rest, pws)
    else match pws with
      | (r, b) :: restw => if r = n then (some b, ps, restw) else (none, ps, pws)
      | [] => (none, ps, [])
  | [] =>
    match pws with
    | (r, b) :: restw => if r = n then (some b, [], restw) else (none, [], pws)
    | [] => (none, [], [])

def fallbackPrime (n : ℕ) : Option ℕ :=
  if 97 < n then
    match coprimeFuel 20 primorial97 n with
    | some true => some n
    | some false => some 0
    | none => none
  else some 0

def stepPsi (n accLo accHi : ℕ) (ps : List ℕ) (pws : List (ℕ × ℕ)) :
    Option (ℕ × ℕ × List ℕ × List (ℕ × ℕ)) :=
  let res := stepLookup n ps pws
  let optP := match res.1 with | some p => some p | none => fallbackPrime n
  match optP with
  | none => none
  | some p =>
    let accLo' := accLo + (if p = 0 then 0 else logBucketLo p)
    let accHi' := accHi + (if p = 0 then 0 else logBucketHi p)
    if 935000 * (n + 1) ≤ accLo' + 3000000 ∧ accHi' ≤ 1066000 * n then
      some (accLo', accHi', res.2.1, res.2.2)
    else
      none

def runChunk (start : ℕ) : ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) →
    Option (ℕ × ℕ × List ℕ × List (ℕ × ℕ))
  | 0, accLo, accHi, ps, pws => some (accLo, accHi, ps, pws)
  | steps + 1, accLo, accHi, ps, pws =>
    match stepPsi start accLo accHi ps pws with
    | none => none
    | some (accLo', accHi', ps', pws') => runChunk (start + 1) steps accLo' accHi' ps' pws'

private lemma ite_some_none_eq_some {α : Type*} {P : Prop} [Decidable P] {a b : α}
    (h : (if P then some a else none) = some b) : P ∧ a = b := by
  by_cases hP : P
  · simp [hP] at h; exact ⟨hP, h⟩
  · simp [hP] at h

private lemma filter_sorted_head {L : List ℕ} (hsort : L.Pairwise (· < ·)) (n : ℕ) :
    match L.filter (fun x => decide (n ≤ x)) with
    | [] => n ∉ L ∧ L.filter (fun x => decide (n + 1 ≤ x)) = []
    | q :: rest =>
      n ≤ q ∧
      (q = n → n ∈ L ∧ L.filter (fun x => decide (n + 1 ≤ x)) = rest) ∧
      (q ≠ n → n ∉ L ∧ L.filter (fun x => decide (n + 1 ≤ x)) = q :: rest) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have hsort_tl : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    have hlt_tl : ∀ x ∈ tl, a < x := (List.pairwise_cons.mp hsort).1
    simp only [List.filter_cons]
    by_cases hna : n ≤ a
    · simp only [decide_eq_true hna, ↓reduceIte]
      refine ⟨hna, ?_, ?_⟩
      · intro heq
        subst heq
        refine ⟨by simp, ?_⟩
        have h1 : ¬ (a + 1 ≤ a) := by omega
        simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
        have htl_eq : tl.filter (fun x => decide (a + 1 ≤ x)) = tl.filter (fun x => decide (a ≤ x)) := by
          refine List.filter_congr fun x hx => ?_
          have hax := hlt_tl x hx
          simp [show a + 1 ≤ x by omega, show a ≤ x by omega]
        exact htl_eq
      · intro hne
        have hna1 : n + 1 ≤ a := by omega
        refine ⟨?_, ?_⟩
        · intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | htl
          · exact hne rfl
          · have := hlt_tl n htl; omega
        · simp only [decide_eq_true hna1, ↓reduceIte]
          congr 1
          refine List.filter_congr fun x hx => ?_
          have hax := hlt_tl x hx
          simp [show n + 1 ≤ x by omega, show n ≤ x by omega]
    · simp only [decide_eq_false hna, Bool.false_eq_true, ↓reduceIte]
      have hna1 : ¬ (n + 1 ≤ a) := by omega
      simp only [decide_eq_false hna1, Bool.false_eq_true, ↓reduceIte]
      have hih := ih hsort_tl
      cases hfl : tl.filter (fun x => decide (n ≤ x)) with
      | nil =>
        rw [hfl] at hih
        exact ⟨by simp [show n ≠ a by omega, hih.1], hih.2⟩
      | cons q rest =>
        rw [hfl] at hih
        refine ⟨hih.1, ?_, ?_⟩
        · intro heq
          exact ⟨by simp [(hih.2.1 heq).1], (hih.2.1 heq).2⟩
        · intro hne
          exact ⟨by simp [show n ≠ a by omega, (hih.2.2 hne).1], (hih.2.2 hne).2⟩

private lemma filter_sorted_head_pair {L : List (ℕ × ℕ)} (hsort : L.Pairwise (fun a b => a.1 < b.1)) (n : ℕ) :
    match L.filter (fun x => decide (n ≤ x.1)) with
    | [] => (∀ b, (n, b) ∉ L) ∧ L.filter (fun x => decide (n + 1 ≤ x.1)) = []
    | (r, b) :: rest =>
      n ≤ r ∧
      (r = n → (n, b) ∈ L ∧ L.filter (fun x => decide (n + 1 ≤ x.1)) = rest) ∧
      (r ≠ n → (∀ b', (n, b') ∉ L) ∧ L.filter (fun x => decide (n + 1 ≤ x.1)) = (r, b) :: rest) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rcases a with ⟨a1, a2⟩
    have hsort_tl := (List.pairwise_cons.mp hsort).2
    have hlt_tl := (List.pairwise_cons.mp hsort).1
    simp only [List.filter_cons]
    by_cases hna : n ≤ a1
    · simp only [decide_eq_true hna, ↓reduceIte]
      refine ⟨hna, ?_, ?_⟩
      · intro heq
        subst heq
        refine ⟨by simp, ?_⟩
        have h1 : ¬ (a1 + 1 ≤ a1) := by omega
        simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
        refine List.filter_congr fun x hx => ?_
        have hax := hlt_tl x hx
        simp [show a1 + 1 ≤ x.1 by omega, show a1 ≤ x.1 by omega]
      · intro hne
        have hna1 : n + 1 ≤ a1 := by omega
        refine ⟨?_, ?_⟩
        · intro b' hmem
          simp only [List.mem_cons, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, _⟩ | htl
          · exact hne rfl
          · have := hlt_tl (n, b') htl; omega
        · simp only [decide_eq_true hna1, ↓reduceIte]
          congr 1
          refine List.filter_congr fun x hx => ?_
          have hax := hlt_tl x hx
          simp [show n + 1 ≤ x.1 by omega, show n ≤ x.1 by omega]
    · simp only [decide_eq_false hna, Bool.false_eq_true, ↓reduceIte]
      have hna1 : ¬ (n + 1 ≤ a1) := by omega
      simp only [decide_eq_false hna1, Bool.false_eq_true, ↓reduceIte]
      have hih := ih hsort_tl
      cases hfl : tl.filter (fun x => decide (n ≤ x.1)) with
      | nil =>
        rw [hfl] at hih
        refine ⟨fun b' hmem => ?_, hih.2⟩
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, _⟩ | htl
        · omega
        · exact hih.1 b' htl
      | cons hd rest =>
        rcases hd with ⟨r, b⟩
        rw [hfl] at hih
        refine ⟨hih.1, ?_, ?_⟩
        · intro heq
          exact ⟨by simp [(hih.2.1 heq).1], (hih.2.1 heq).2⟩
        · intro hne
          refine ⟨fun b' hmem => ?_, (hih.2.2 hne).2⟩
          simp only [List.mem_cons, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, _⟩ | htl
          · omega
          · exact (hih.2.2 hne).1 b' htl

private lemma stepLookup_spec {n : ℕ}
    {ps : List ℕ} {pws : List (ℕ × ℕ)}
    (hps : ps = primes97.filter (fun x => decide (n ≤ x)))
    (hpws : pws = primePowsGe2.filter (fun x => decide (n ≤ x.1))) :
    let res := stepLookup n ps pws
    res.2.1 = primes97.filter (fun x => decide (n + 1 ≤ x)) ∧
    res.2.2 = primePowsGe2.filter (fun x => decide (n + 1 ≤ x.1)) ∧
    match res.1 with
    | some p => 2 ≤ p ∧ p ≤ 10000 ∧ Λ n = Real.log p
    | none => n ∉ primes97 ∧ ∀ b, (n, b) ∉ primePowsGe2 := by
  have hhead_p := filter_sorted_head primes97_sorted n
  have hhead_w := filter_sorted_head_pair primePowsGe2_sorted n
  rw [← hps] at hhead_p
  rw [← hpws] at hhead_w
  cases ps with
  | nil =>
    cases pws with
    | nil =>
      exact ⟨hhead_p.2.symm, hhead_w.2.symm, hhead_p.1, hhead_w.1⟩
    | cons hd restw =>
      rcases hd with ⟨r, b⟩
      dsimp only [stepLookup]
      by_cases hrn : r = n
      · rw [if_pos hrn]; dsimp only
        rcases hhead_w.2.1 hrn with ⟨hmem, hfilt_w⟩
        rcases mem_primePowsGe2_spec hmem with ⟨hbp, hb97, _, hlam⟩
        exact ⟨hhead_p.2.symm, hfilt_w.symm, hbp.two_le, by omega, hlam⟩
      · rw [if_neg hrn]; dsimp only
        rcases hhead_w.2.2 hrn with ⟨hnw, hfilt_w⟩
        exact ⟨hhead_p.2.symm, hfilt_w.symm, hhead_p.1, hnw⟩
  | cons q rest =>
    dsimp only [stepLookup]
    by_cases hqn : q = n
    · rw [if_pos hqn]; dsimp only
      rcases hhead_p.2.1 hqn with ⟨hmem, hfilt_p⟩
      have hnp : n.Prime := primes97_prime n hmem
      have hn97 : n ≤ 97 := primes97_le n hmem
      have hfilt_w : primePowsGe2.filter (fun x => decide (n + 1 ≤ x.1)) = pws := by
        cases hpws_c : pws with
        | nil => rw [hpws_c] at hhead_w; exact hhead_w.2
        | cons hd restw =>
          rcases hd with ⟨r, b⟩
          rw [hpws_c] at hhead_w
          have hrne : r ≠ n := by
            intro heq
            exact (mem_primePowsGe2_spec (hhead_w.2.1 heq).1).2.2.1 hnp
          exact (hhead_w.2.2 hrne).2
      exact ⟨hfilt_p.symm, hfilt_w.symm, hnp.two_le, by omega, ArithmeticFunction.vonMangoldt_apply_prime hnp⟩
    · rw [if_neg hqn]
      rcases hhead_p.2.2 hqn with ⟨hnp, hfilt_p⟩
      cases pws with
      | nil =>
        exact ⟨hfilt_p.symm, hhead_w.2.symm, hnp, hhead_w.1⟩
      | cons hd restw =>
        rcases hd with ⟨r, b⟩
        dsimp only
        by_cases hrn : r = n
        · rw [if_pos hrn]; dsimp only
          rcases hhead_w.2.1 hrn with ⟨hmem, hfilt_w⟩
          rcases mem_primePowsGe2_spec hmem with ⟨hbp, hb97, _, hlam⟩
          exact ⟨hfilt_p.symm, hfilt_w.symm, hbp.two_le, by omega, hlam⟩
        · rw [if_neg hrn]; dsimp only
          rcases hhead_w.2.2 hrn with ⟨hnw, hfilt_w⟩
          exact ⟨hfilt_p.symm, hfilt_w.symm, hnp, hnw⟩

private lemma fallbackPrime_spec {n p : ℕ} (hn : n ≤ 10000)
    (hnp : n ∉ primes97) (hnw : ∀ b, (n, b) ∉ primePowsGe2)
    (hfb : fallbackPrime n = some p) :
    (p = 0 → Λ n = 0) ∧ (p ≠ 0 → 2 ≤ p ∧ p ≤ 10000 ∧ Λ n = Real.log p) := by
  unfold fallbackPrime at hfb
  have hzero : ¬ (97 < n ∧ Nat.gcd n primorial97 = 1) → Λ n = 0 := by
    intro hcond
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
    intro hpp
    by_cases hpr : n.Prime
    · rcases (prime_iff_le_10000 hpr.two_le hn).mp hpr with hm | hgcd
      · exact hnp hm
      · have hn97 : 97 < n := by
          by_contra hle
          exact hnp (primes97_complete ⟨n, by omega⟩ hpr)
        exact hcond ⟨hn97, hgcd⟩
    · rcases isPrimePow_not_prime_mem hn hpp hpr with ⟨b, hb⟩
      exact hnw b hb
  by_cases h97 : 97 < n
  · rw [if_pos h97] at hfb
    cases hc : coprimeFuel 20 primorial97 n with
    | none => rw [hc] at hfb; cases hfb
    | some b =>
      rw [hc] at hfb
      have hspec := coprimeFuel_spec 20 primorial97 n b hc
      cases b with
      | true =>
        simp only [Option.some.injEq] at hfb
        rcases hfb with rfl
        have hgcd : Nat.gcd n primorial97 = 1 := by
          rw [Nat.gcd_comm]; exact hspec.mp rfl
        have hnpr : n.Prime := (prime_iff_le_10000 (by omega) hn).mpr (Or.inr hgcd)
        exact ⟨fun h0 => by omega, fun _ => ⟨by omega, hn, ArithmeticFunction.vonMangoldt_apply_prime hnpr⟩⟩
      | false =>
        simp only [Option.some.injEq] at hfb
        rcases hfb with rfl
        have hngcd : Nat.gcd n primorial97 ≠ 1 := by
          intro heq
          rw [Nat.gcd_comm] at heq
          have := hspec.mpr heq
          cases this
        exact ⟨fun _ => hzero (fun h => hngcd h.2), fun h => (h rfl).elim⟩
  · rw [if_neg h97] at hfb
    simp only [Option.some.injEq] at hfb
    rcases hfb with rfl
    exact ⟨fun _ => hzero (fun h => h97 h.1), fun h => (h rfl).elim⟩

private lemma stepPsi_spec {n accLo accHi accLo' accHi' : ℕ}
    {ps ps' : List ℕ} {pws pws' : List (ℕ × ℕ)}
    (hn1 : 1 ≤ n) (hn : n ≤ 10000)
    (hlo : (accLo : ℝ) / 1000000 ≤ ψ ((n - 1 : ℕ) : ℝ))
    (hhi : ψ ((n - 1 : ℕ) : ℝ) ≤ (accHi : ℝ) / 1000000)
    (hps : ps = primes97.filter (fun x => decide (n ≤ x)))
    (hpws : pws = primePowsGe2.filter (fun x => decide (n ≤ x.1)))
    (hstep : stepPsi n accLo accHi ps pws = some (accLo', accHi', ps', pws')) :
    (accLo' : ℝ) / 1000000 ≤ ψ (n : ℝ) ∧
    ψ (n : ℝ) ≤ (accHi' : ℝ) / 1000000 ∧
    ps' = primes97.filter (fun x => decide (n + 1 ≤ x)) ∧
    pws' = primePowsGe2.filter (fun x => decide (n + 1 ≤ x.1)) ∧
    ((935 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ) - 3 ≤ ψ (n : ℝ) ∧
     ψ (n : ℝ) ≤ (1066 / 1000 : ℝ) * (n : ℝ)) := by
  have hpsi_succ : ψ (n : ℝ) = ψ ((n - 1 : ℕ) : ℝ) + Λ n := by
    rw [psi_eq_sum_Icc_one, psi_eq_sum_Icc_one, Nat.floor_natCast, Nat.floor_natCast]
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      exact Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) _
  have hlu := stepLookup_spec hps hpws
  dsimp only at hlu
  rcases hlu with ⟨hps_next, hpws_next, hhit⟩
  unfold stepPsi at hstep
  dsimp only at hstep
  have ⟨p, hp0, hpne, hrest⟩ :
      ∃ p : ℕ, (p = 0 → Λ n = 0) ∧ (p ≠ 0 → 2 ≤ p ∧ p ≤ 10000 ∧ Λ n = Real.log p) ∧
        (if 935000 * (n + 1) ≤ accLo + (if p = 0 then 0 else logBucketLo p) + 3000000 ∧
            accHi + (if p = 0 then 0 else logBucketHi p) ≤ 1066000 * n
         then some (accLo + (if p = 0 then 0 else logBucketLo p),
                    accHi + (if p = 0 then 0 else logBucketHi p),
                    (stepLookup n ps pws).2.1, (stepLookup n ps pws).2.2)
         else none) = some (accLo', accHi', ps', pws') := by
    cases hres1 : (stepLookup n ps pws).1 with
    | some p =>
      rw [hres1] at hhit hstep
      dsimp only at hhit hstep
      exact ⟨p, fun h0 => by have := hhit.1; omega, fun _ => hhit, hstep⟩
    | none =>
      rw [hres1] at hhit hstep
      dsimp only at hhit hstep
      cases hfb : fallbackPrime n with
      | none => rw [hfb] at hstep; cases hstep
      | some p =>
        rw [hfb] at hstep
        dsimp only at hstep
        have hfbs := fallbackPrime_spec hn hhit.1 hhit.2 hfb
        exact ⟨p, hfbs.1, hfbs.2, hstep⟩
  rcases ite_some_none_eq_some hrest with ⟨⟨hchk_lo, hchk_hi⟩, heq⟩
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨hlo_eq, hhi_eq, hps_eq, hpws_eq⟩
  rw [hlo_eq] at hchk_lo
  rw [hhi_eq] at hchk_hi
  have hlam_lo : ((if p = 0 then 0 else logBucketLo p : ℕ) : ℝ) / 1000000 ≤ Λ n := by
    by_cases h0 : p = 0
    · rw [if_pos h0, hp0 h0]; simp
    · rw [if_neg h0]
      rcases hpne h0 with ⟨hp2, hp10000, hlam⟩
      rw [hlam]; exact (logBucket_spec hp2 hp10000).1
  have hlam_hi : Λ n ≤ ((if p = 0 then 0 else logBucketHi p : ℕ) : ℝ) / 1000000 := by
    by_cases h0 : p = 0
    · rw [if_pos h0, hp0 h0]; simp
    · rw [if_neg h0]
      rcases hpne h0 with ⟨hp2, hp10000, hlam⟩
      rw [hlam]; exact (logBucket_spec hp2 hp10000).2
  have hlo' : (accLo' : ℝ) / 1000000 ≤ ψ (n : ℝ) := by
    rw [← hlo_eq, hpsi_succ, Nat.cast_add, add_div]; linarith
  have hhi' : ψ (n : ℝ) ≤ (accHi' : ℝ) / 1000000 := by
    rw [← hhi_eq, hpsi_succ, Nat.cast_add, add_div]; linarith
  have hchk_lo_R : (935000 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (accLo' : ℝ) + 3000000 := by
    exact_mod_cast hchk_lo
  have hchk_hi_R : (accHi' : ℝ) ≤ (1066000 : ℝ) * (n : ℝ) := by
    exact_mod_cast hchk_hi
  exact ⟨hlo', hhi', hps_eq.symm.trans hps_next, hpws_eq.symm.trans hpws_next, by linarith, by linarith⟩

private lemma runChunk_spec :
    ∀ (steps start accLo accHi accLo' accHi' : ℕ)
      (ps ps' : List ℕ) (pws pws' : List (ℕ × ℕ)),
      1 ≤ start → start + steps ≤ 10001 →
      (accLo : ℝ) / 1000000 ≤ ψ ((start - 1 : ℕ) : ℝ) →
      ψ ((start - 1 : ℕ) : ℝ) ≤ (accHi : ℝ) / 1000000 →
      ps = primes97.filter (fun x => decide (start ≤ x)) →
      pws = primePowsGe2.filter (fun x => decide (start ≤ x.1)) →
      runChunk start steps accLo accHi ps pws = some (accLo', accHi', ps', pws') →
      (accLo' : ℝ) / 1000000 ≤ ψ ((start + steps - 1 : ℕ) : ℝ) ∧
      ψ ((start + steps - 1 : ℕ) : ℝ) ≤ (accHi' : ℝ) / 1000000 ∧
      ps' = primes97.filter (fun x => decide (start + steps ≤ x)) ∧
      pws' = primePowsGe2.filter (fun x => decide (start + steps ≤ x.1)) ∧
      ∀ n : ℕ, start ≤ n → n < start + steps →
        (935 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ) - 3 ≤ ψ (n : ℝ) ∧
        ψ (n : ℝ) ≤ (1066 / 1000 : ℝ) * (n : ℝ)
  | 0, start, accLo, accHi, accLo', accHi', ps, ps', pws, pws', _, _, hlo, hhi, hps, hpws, hrun => by
    change some (accLo, accHi, ps, pws) = some (accLo', accHi', ps', pws') at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl, rfl⟩
    simp only [Nat.add_zero]
    exact ⟨hlo, hhi, hps, hpws, fun n h1 h2 => by omega⟩
  | steps + 1, start, accLo, accHi, accLo', accHi', ps, ps', pws, pws', hs1, hlim, hlo, hhi, hps, hpws, hrun => by
    have hrun' :
        (match stepPsi start accLo accHi ps pws with
         | none => none
         | some (accLo', accHi', ps', pws') => runChunk (start + 1) steps accLo' accHi' ps' pws') =
        some (accLo', accHi', ps', pws') := hrun
    cases hst : stepPsi start accLo accHi ps pws with
    | none => rw [hst] at hrun'; cases hrun'
    | some val =>
      rcases val with ⟨aL, aH, ps1, pws1⟩
      rw [hst] at hrun'
      dsimp only at hrun'
      have hs := stepPsi_spec hs1 (by omega) hlo hhi hps hpws hst
      have hlo1 : (aL : ℝ) / 1000000 ≤ ψ (((start + 1) - 1 : ℕ) : ℝ) := by
        rw [Nat.add_sub_cancel]; exact hs.1
      have hhi1 : ψ (((start + 1) - 1 : ℕ) : ℝ) ≤ (aH : ℝ) / 1000000 := by
        rw [Nat.add_sub_cancel]; exact hs.2.1
      have hih := runChunk_spec steps (start + 1) aL aH accLo' accHi' ps1 ps' pws1 pws'
        (by omega) (by omega) hlo1 hhi1 hs.2.2.1 hs.2.2.2.1 hrun'
      have hsub_eq : start + 1 + steps - 1 = start + (steps + 1) - 1 := by omega
      have hadd_eq : start + 1 + steps = start + (steps + 1) := by omega
      rw [hsub_eq, hadd_eq] at hih
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, fun n h1 h2 => ?_⟩
      by_cases heq : n = start
      · subst heq; exact hs.2.2.2.2
      · exact hih.2.2.2.2 n (by omega) (by omega)

/-! ### The 10 independent kernel-verified chunks covering `[1, 10000]` -/

private lemma chunk1_ok :
    runChunk 1 1000 0 0 primes97 primePowsGe2 =
      some (993803733, 999746224, [], primePowsGe2.drop 25) := by decide +kernel
private lemma chunk2_ok :
    runChunk 1001 1000 993803733 999746224 [] (primePowsGe2.drop 25) =
      some (1989398385, 1999651928, [], primePowsGe2.drop 30) := by decide +kernel
private lemma chunk3_ok :
    runChunk 2001 1000 1989398385 1999651928 [] (primePowsGe2.drop 30) =
      some (2994089475, 3008438036, [], primePowsGe2.drop 36) := by decide +kernel
private lemma chunk4_ok :
    runChunk 3001 1000 2994089475 3008438036 [] (primePowsGe2.drop 36) =
      some (3980872623, 3999009536, [], primePowsGe2.drop 39) := by decide +kernel
private lemma chunk5_ok :
    runChunk 4001 1000 3980872623 3999009536 [] (primePowsGe2.drop 39) =
      some (4987500492, 5009393628, [], primePowsGe2.drop 42) := by decide +kernel
private lemma chunk6_ok :
    runChunk 5001 1000 4987500492 5009393628 [] (primePowsGe2.drop 42) =
      some (5975829795, 6001294896, [], primePowsGe2.drop 44) := by decide +kernel
private lemma chunk7_ok :
    runChunk 6001 1000 5975829795 6001294896 [] (primePowsGe2.drop 44) =
      some (7013871657, 7043063316, [], primePowsGe2.drop 48) := by decide +kernel
private lemma chunk8_ok :
    runChunk 7001 1000 7013871657 7043063316 [] (primePowsGe2.drop 48) =
      some (7971388776, 8003907160, [], primePowsGe2.drop 49) := by decide +kernel
private lemma chunk9_ok :
    runChunk 8001 1000 7971388776 8003907160 [] (primePowsGe2.drop 49) =
      some (8965619325, 9001555360, [], primePowsGe2.drop 50) := by decide +kernel
private lemma chunk10_ok :
    runChunk 9001 1000 8965619325 9001555360 [] (primePowsGe2.drop 50) =
      some (9994108800, 10033524024, [], []) := by decide +kernel

private lemma psi_nat_base_10000 (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 10000) :
    (935 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ) - 3 ≤ ψ (n : ℝ) ∧
    ψ (n : ℝ) ≤ (1066 / 1000 : ℝ) * (n : ℝ) := by
  have h1 := runChunk_spec 1000 1 0 0 993803733 999746224 primes97 [] primePowsGe2 (primePowsGe2.drop 25)
    (by omega) (by omega) (by simp) (by simp) primes97_ge1.symm primePowsGe2_ge1.symm chunk1_ok
  have h2 := runChunk_spec 1000 1001 _ _ _ _ _ _ _ _ (by omega) (by omega)
    h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 chunk2_ok
  have h3 := runChunk_spec 1000 2001 _ _ _ _ _ _ _ _ (by omega) (by omega)
    h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 chunk3_ok
  have h4 := runChunk_spec 1000 3001 _ _ _ _ _ _ _ _ (by omega) (by omega)
    h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1 chunk4_ok
  have h5 := runChunk_spec 1000 4001 _ _ _ _ _ _ _ _ (by omega) (by omega)
    h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1 chunk5_ok
  have h6 := runChunk_spec 1000 5001 _ _ _ _ _ _ _ _ (by omega) (by omega)
    h5.1 h5.2.1 h5.2.2.1 h5.2.2.2.1 chunk6_ok
  have h7 := runChunk_spec 1000 6001 _ _ _ _ _ _ _ _ (by omega) (by omega)
    h6.1 h6.2.1 h6.2.2.1 h6.2.2.2.1 chunk7_ok
  have h8 := runChunk_spec 1000 7001 _ _ _ _ _ _ _ _ (by omega) (by omega)
    h7.1 h7.2.1 h7.2.2.1 h7.2.2.2.1 chunk8_ok
  have h9 := runChunk_spec 1000 8001 _ _ _ _ _ _ _ _ (by omega) (by omega)
    h8.1 h8.2.1 h8.2.2.1 h8.2.2.2.1 chunk9_ok
  have h10 := runChunk_spec 1000 9001 _ _ _ _ _ _ _ _ (by omega) (by omega)
    h9.1 h9.2.1 h9.2.2.1 h9.2.2.2.1 chunk10_ok
  by_cases c1 : n ≤ 1000
  · exact h1.2.2.2.2 n hn1 (by omega)
  by_cases c2 : n ≤ 2000
  · exact h2.2.2.2.2 n (by omega) (by omega)
  by_cases c3 : n ≤ 3000
  · exact h3.2.2.2.2 n (by omega) (by omega)
  by_cases c4 : n ≤ 4000
  · exact h4.2.2.2.2 n (by omega) (by omega)
  by_cases c5 : n ≤ 5000
  · exact h5.2.2.2.2 n (by omega) (by omega)
  by_cases c6 : n ≤ 6000
  · exact h6.2.2.2.2 n (by omega) (by omega)
  by_cases c7 : n ≤ 7000
  · exact h7.2.2.2.2 n (by omega) (by omega)
  by_cases c8 : n ≤ 8000
  · exact h8.2.2.2.2 n (by omega) (by omega)
  by_cases c9 : n ≤ 9000
  · exact h9.2.2.2.2 n (by omega) (by omega)
  exact h10.2.2.2.2 n (by omega) (by omega)

/-- Base case verified by computable `ℕ` bucket loop (`2^j * (33/32)^k`, `max_k = 22`). -/
lemma psi_base_10000 {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 10001) :
    (935 / 1000 : ℝ) * x - 3 ≤ ψ x ∧ ψ x ≤ (1066 / 1000 : ℝ) * x := by
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  set n := ⌊x⌋₊
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  rcases eq_or_ne n 0 with hn0 | hn0
  · rw [hn0, Nat.cast_zero, Chebyshev.psi_zero]
    rw [hn0, Nat.cast_zero, zero_add] at hx_lt
    constructor <;> linarith
  · have hn1 : 1 ≤ n := by omega
    have hn10000 : n ≤ 10000 := by
      have : n < 10001 := (Nat.floor_lt hx0).mpr (by exact_mod_cast hx)
      omega
    have hbase := psi_nat_base_10000 n hn1 hn10000
    push_cast at hbase
    constructor <;> linarith

end PillarC


theorem psi_sylv210_bounds (x : ℝ) (hx : 0 ≤ x) :
    (935 / 1000 : ℝ) * x - 3 ≤ ψ x ∧ ψ x ≤ (1066 / 1000 : ℝ) * x := by
  -- Strong induction on `N = ⌊x⌋₊`:
  -- Base `N ≤ 10000`: `psi_base_10000`.
  -- Step `N ≥ 10001` (so `x ≥ 10000`): every `⌊x / d⌋₊ < N` for `d ≥ 10`;
  -- plug inductive hypothesis into `S210_sandwich` + `S210_analytic_bounds` +
  -- `Real.log x ≤ Real.log 10000 + x / 10000 - 1` (`Real.log_le_sub_one_of_pos (x / 10000)`).
  -- Linear gaps: `gap_up > 0.00478`, `gap_lo > 0.00507`, both dominating `4 * log x + const` at `x ≥ 10000`.
  induction hN : ⌊x⌋₊ using Nat.strongRecOn generalizing x with
  | ind N ih =>
    by_cases hbase : N ≤ 10000
    · apply psi_base_10000 hx
      have : x < (N : ℝ) + 1 := by rw [← hN]; exact Nat.lt_floor_add_one x
      linarith [show (N : ℝ) ≤ 10000 by exact_mod_cast hbase]
    · have hx10000 : (10000 : ℝ) ≤ x := by
        have hNge : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 10000 ≤ N)
        have hfl : (N : ℝ) ≤ x := by rw [← hN]; exact Nat.floor_le hx
        linarith
      have hlogx : Real.log x ≤ 822 / 100 + x / 10000 := by
        have h1 : Real.log (x / 10000) ≤ x / 10000 - 1 :=
          Real.log_le_sub_one_of_pos (by linarith)
        rw [Real.log_div (by linarith) (by norm_num)] at h1
        have h10000 : Real.log 10000 ≤ 922 / 100 := by
          have : (10000 : ℝ) = (2 : ℝ) ^ 4 * (5 : ℝ) ^ 4 := by norm_num
          rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          linarith [log2_bounds_5.2, log5_bounds_5.2]
        linarith
      -- Apply IH to `x / d` for each `d ≥ 10` (since `⌊x / d⌋₊ < N`):
      have ih_div : ∀ d : ℕ, 10 ≤ d →
          (935 / 1000 : ℝ) * (x / d) - 3 ≤ ψ (x / d) ∧ ψ (x / d) ≤ (1066 / 1000 : ℝ) * (x / d) := by
        intro d hd
        have hlt : ⌊x / d⌋₊ < N := by
          rw [← hN]
          have hdR : (10 : ℝ) ≤ d := by exact_mod_cast hd
          have hdiv_lt : x / d < ⌊x⌋₊ := by
            have hfl : (⌊x⌋₊ : ℝ) > x - 1 := Nat.sub_one_lt_floor x
            have : x / d ≤ x / 10 := div_le_div_of_nonneg_left hx (by norm_num) hdR
            linarith
          exact Nat.floor_lt (by positivity) |>.mpr hdiv_lt
        exact ih ⌊x / d⌋₊ hlt (x / d) (by positivity) rfl
      have hs := S210_sandwich (x := x) (by linarith)
      have ha := S210_analytic_bounds (x := x) (by linarith)
      have hA := A210_bounds
      have h10 := ih_div 10 (by omega); have h11 := ih_div 11 (by omega)
      have h13 := ih_div 13 (by omega); have h14 := ih_div 14 (by omega)
      have h15 := ih_div 15 (by omega); have h17 := ih_div 17 (by omega)
      have h19 := ih_div 19 (by omega); have h20 := ih_div 20 (by omega)
      have h21 := ih_div 21 (by omega); have h23 := ih_div 23 (by omega)
      have h28 := ih_div 28 (by omega); have h31 := ih_div 31 (by omega)
      have h35 := ih_div 35 (by omega); have h71 := ih_div 71 (by omega)
      have h73 := ih_div 73 (by omega); have h100 := ih_div 100 (by omega)
      have h110 := ih_div 110 (by omega); have h137 := ih_div 137 (by omega)
      have h139 := ih_div 139 (by omega); have h190 := ih_div 190 (by omega)
      simp only [Nat.cast_ofNat] at h10 h11 h13 h14 h15 h17 h19 h20 h21 h23 h28 h31 h35 h71 h73 h100 h110 h137 h139 h190
      have hA_lo : (97879 / 100000 : ℝ) * x ≤ A210 * x := mul_le_mul_of_nonneg_right hA.1.le hx
      have hA_hi : A210 * x ≤ (97880 / 100000 : ℝ) * x := mul_le_mul_of_nonneg_right hA.2.le hx
      constructor
      · have hsum_ub : ψ (x / 13) - ψ (x / 14) - ψ (x / 15) + ψ (x / 17) + ψ (x / 19)
            - ψ (x / 20) + ψ (x / 73) - ψ (x / 110) + ψ (x / 139) ≤
            (1066 / 1000 : ℝ) * (x / 13) - ((935 / 1000 : ℝ) * (x / 14) - 3)
            - ((935 / 1000 : ℝ) * (x / 15) - 3) + (1066 / 1000 : ℝ) * (x / 17)
            + (1066 / 1000 : ℝ) * (x / 19) - ((935 / 1000 : ℝ) * (x / 20) - 3)
            + (1066 / 1000 : ℝ) * (x / 73) - ((935 / 1000 : ℝ) * (x / 110) - 3)
            + (1066 / 1000 : ℝ) * (x / 139) := by
          linarith only [h13.2, h14.1, h15.1, h17.2, h19.2, h20.1, h73.2, h110.1, h139.2]
        have hcoeff_ub : (1066 / 1000 : ℝ) * (x / 13) - ((935 / 1000 : ℝ) * (x / 14) - 3)
            - ((935 / 1000 : ℝ) * (x / 15) - 3) + (1066 / 1000 : ℝ) * (x / 17)
            + (1066 / 1000 : ℝ) * (x / 19) - ((935 / 1000 : ℝ) * (x / 20) - 3)
            + (1066 / 1000 : ℝ) * (x / 73) - ((935 / 1000 : ℝ) * (x / 110) - 3)
            + (1066 / 1000 : ℝ) * (x / 139) ≤ (388 / 10000 : ℝ) * x + 12 := by
          have hc : (1066 / 1000 : ℝ) / 13 - (935 / 1000) / 14 - (935 / 1000) / 15
              + (1066 / 1000) / 17 + (1066 / 1000) / 19 - (935 / 1000) / 20
              + (1066 / 1000) / 73 - (935 / 1000) / 110 + (1066 / 1000) / 139 ≤ 388 / 10000 := by
            norm_num
          have hmx := mul_le_mul_of_nonneg_right hc hx
          linarith only [hmx]
        linarith only [hs.2, ha.1, hA_lo, hlogx, hx10000, hsum_ub, hcoeff_ub]
      · have hsum_lb : -((1066 / 1000 : ℝ) * (x / 10)) + ((935 / 1000 : ℝ) * (x / 11) - 3)
            - (1066 / 1000 : ℝ) * (x / 15) + ((935 / 1000 : ℝ) * (x / 17) - 3)
            - (1066 / 1000 : ℝ) * (x / 21) + ((935 / 1000 : ℝ) * (x / 23) - 3)
            - (1066 / 1000 : ℝ) * (x / 28) + ((935 / 1000 : ℝ) * (x / 31) - 3)
            - (1066 / 1000 : ℝ) * (x / 35) + ((935 / 1000 : ℝ) * (x / 71) - 3)
            - (1066 / 1000 : ℝ) * (x / 100) + ((935 / 1000 : ℝ) * (x / 137) - 3)
            - (1066 / 1000 : ℝ) * (x / 190) ≤
            -ψ (x / 10) + ψ (x / 11) - ψ (x / 15) + ψ (x / 17) - ψ (x / 21)
            + ψ (x / 23) - ψ (x / 28) + ψ (x / 31) - ψ (x / 35) + ψ (x / 71)
            - ψ (x / 100) + ψ (x / 137) - ψ (x / 190) := by
          linarith only [h10.2, h11.1, h15.2, h17.1, h21.2, h23.1, h28.2, h31.1, h35.2, h71.1, h100.2, h137.1, h190.2]
        have hcoeff_lb : -(8243 / 100000 : ℝ) * x - 18 ≤
            -((1066 / 1000 : ℝ) * (x / 10)) + ((935 / 1000 : ℝ) * (x / 11) - 3)
            - (1066 / 1000 : ℝ) * (x / 15) + ((935 / 1000 : ℝ) * (x / 17) - 3)
            - (1066 / 1000 : ℝ) * (x / 21) + ((935 / 1000 : ℝ) * (x / 23) - 3)
            - (1066 / 1000 : ℝ) * (x / 28) + ((935 / 1000 : ℝ) * (x / 31) - 3)
            - (1066 / 1000 : ℝ) * (x / 35) + ((935 / 1000 : ℝ) * (x / 71) - 3)
            - (1066 / 1000 : ℝ) * (x / 100) + ((935 / 1000 : ℝ) * (x / 137) - 3)
            - (1066 / 1000 : ℝ) * (x / 190) := by
          have hc : -(8243 / 100000 : ℝ) ≤
              -(1066 / 1000) / 10 + (935 / 1000) / 11 - (1066 / 1000) / 15 + (935 / 1000) / 17
              - (1066 / 1000) / 21 + (935 / 1000) / 23 - (1066 / 1000) / 28 + (935 / 1000) / 31
              - (1066 / 1000) / 35 + (935 / 1000) / 71 - (1066 / 1000) / 100 + (935 / 1000) / 137
              - (1066 / 1000) / 190 := by
            norm_num
          have hmx := mul_le_mul_of_nonneg_right hc hx
          linarith only [hmx]
        linarith only [hs.1, ha.2, hA_hi, hlogx, hx10000, hsum_lb, hcoeff_lb]

lemma lcmUpto_le_exp (n : ℕ) : (Nat.lcmUpto n : ℝ) ≤ Real.exp ((1066 / 1000 : ℝ) * n) := by
  rw [← Real.log_le_iff_le_exp (by exact_mod_cast Nat.lcmUpto_pos n), ← Chebyshev.psi_eq_log_lcmUpto]
  exact (psi_sylv210_bounds n (Nat.cast_nonneg n)).2

/-! ============================================================================
    SECTION 4: Elementary 1D Rational Integral `J1, J2` & Exact Denominators
    ============================================================================ -/

noncomputable def Ppoly (a b c : ℕ) : ℤ[X] :=
  (C 3 - X) ^ a * (C 2 - X) ^ b * (C 4 - X) ^ c

noncomputable def J1 (a b c D : ℕ) : ℝ :=
  ∫ u in (3 : ℝ)..4, (3 - u) ^ a * (2 - u) ^ b * (4 - u) ^ c / u ^ (D + 1)

noncomputable def J2 (a b c D : ℕ) : ℝ :=
  ∫ u in (2 : ℝ)..3, (3 - u) ^ a * (2 - u) ^ b * (4 - u) ^ c / u ^ (D + 1)

noncomputable def r1Rat (a b c D : ℕ) : ℚ :=
  ∑ k ∈ range (a + b + c + 1),
    if k = D then 0
    else -((Ppoly a b c).coeff k : ℚ) * ((4 : ℚ) ^ ((k : ℤ) - D) - (3 : ℚ) ^ ((k : ℤ) - D)) / ((k : ℤ) - D)

noncomputable def r2Rat (a b c D : ℕ) : ℚ :=
  ∑ k ∈ range (a + b + c + 1),
    if k = D then 0
    else -((Ppoly a b c).coeff k : ℚ) * ((3 : ℚ) ^ ((k : ℤ) - D) - (2 : ℚ) ^ ((k : ℤ) - D)) / ((k : ℤ) - D)

private lemma natDegree_C_sub_X_pow_le (r : ℤ) (n : ℕ) :
    ((C r - X : ℤ[X]) ^ n).natDegree ≤ n := by
  have h1 : (C r - X : ℤ[X]).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp [Polynomial.natDegree_X]
  calc ((C r - X : ℤ[X]) ^ n).natDegree
      ≤ n * (C r - X : ℤ[X]).natDegree := Polynomial.natDegree_pow_le
    _ ≤ n * 1 := Nat.mul_le_mul_left n h1
    _ = n := Nat.mul_one n

private lemma natDegree_Ppoly_le (a b c : ℕ) : (Ppoly a b c).natDegree ≤ a + b + c := by
  unfold Ppoly
  have h1 : (((C 3 - X : ℤ[X]) ^ a * (C 2 - X) ^ b) * (C 4 - X) ^ c).natDegree ≤
      ((C 3 - X : ℤ[X]) ^ a * (C 2 - X) ^ b).natDegree + ((C 4 - X : ℤ[X]) ^ c).natDegree :=
    Polynomial.natDegree_mul_le
  have h2 : ((C 3 - X : ℤ[X]) ^ a * (C 2 - X) ^ b).natDegree ≤
      ((C 3 - X : ℤ[X]) ^ a).natDegree + ((C 2 - X : ℤ[X]) ^ b).natDegree :=
    Polynomial.natDegree_mul_le
  have ha := natDegree_C_sub_X_pow_le 3 a
  have hb := natDegree_C_sub_X_pow_le 2 b
  have hc := natDegree_C_sub_X_pow_le 4 c
  omega

private lemma eval_Ppoly_real (a b c : ℕ) (u : ℝ) :
    (3 - u) ^ a * (2 - u) ^ b * (4 - u) ^ c =
      ∑ k ∈ range (a + b + c + 1), ((Ppoly a b c).coeff k : ℝ) * u ^ k := by
  let pR : ℝ[X] := (Ppoly a b c).map (Int.castRingHom ℝ)
  have hdeg : pR.natDegree < a + b + c + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (natDegree_Ppoly_le a b c))
  have heval : pR.eval u = (3 - u) ^ a * (2 - u) ^ b * (4 - u) ^ c := by
    simp only [pR, Ppoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Int.coe_castRingHom,
      Int.cast_ofNat]
  rw [← heval, Polynomial.eval_eq_sum_range' hdeg u]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pR, Polynomial.coeff_map, Int.coe_castRingHom]

private lemma integral_Ppoly_div_pow (a b c D : ℕ) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ u in (α : ℝ)..(β : ℝ), (3 - u) ^ a * (2 - u) ^ b * (4 - u) ^ c / u ^ (D + 1) =
      ((Ppoly a b c).coeff D : ℝ) * Real.log ((β : ℝ) / (α : ℝ)) -
      ((∑ k ∈ range (a + b + c + 1),
        if k = D then (0 : ℚ)
        else -((Ppoly a b c).coeff k : ℚ) *
          (β ^ ((k : ℤ) - D) - α ^ ((k : ℤ) - D)) / ((k : ℤ) - D) : ℚ) : ℝ) := by
  have hαR : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  have h0notmem : (0 : ℝ) ∉ Set.uIcc (α : ℝ) (β : ℝ) := Set.notMem_uIcc_of_lt hαR hβR
  have hu_ne : ∀ u ∈ Set.uIcc (α : ℝ) (β : ℝ), u ≠ 0 := fun u hu h0 => h0notmem (h0 ▸ hu)
  have hcongr :
      ∫ u in (α : ℝ)..(β : ℝ), (3 - u) ^ a * (2 - u) ^ b * (4 - u) ^ c / u ^ (D + 1) =
      ∫ u in (α : ℝ)..(β : ℝ),
        ∑ k ∈ range (a + b + c + 1),
          ((Ppoly a b c).coeff k : ℝ) * u ^ ((k : ℤ) - (D : ℤ) - 1) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hune : u ≠ 0 := hu_ne u hu
    rw [eval_Ppoly_real a b c u, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_div_assoc, ← zpow_natCast u k, ← zpow_natCast u (D + 1), ← zpow_sub₀ hune,
      show (k : ℤ) - ((D + 1 : ℕ) : ℤ) = (k : ℤ) - (D : ℤ) - 1 by push_cast; ring]
  rw [hcongr]
  have hint : ∀ k ∈ range (a + b + c + 1),
      IntervalIntegrable
        (fun u : ℝ => ((Ppoly a b c).coeff k : ℝ) * u ^ ((k : ℤ) - (D : ℤ) - 1))
        MeasureTheory.volume (α : ℝ) (β : ℝ) := fun k _ =>
    (continuousOn_const.mul
      (continuousOn_id.zpow₀ _ fun u hu => Or.inl (hu_ne u hu))).intervalIntegrable
  rw [intervalIntegral.integral_finsetSum hint]
  have hdiag :
      ∑ k ∈ range (a + b + c + 1),
        (if k = D then ((Ppoly a b c).coeff D : ℝ) * Real.log ((β : ℝ) / (α : ℝ)) else 0) =
      ((Ppoly a b c).coeff D : ℝ) * Real.log ((β : ℝ) / (α : ℝ)) := by
    rw [Finset.sum_ite_eq']
    split_ifs with hDlt
    · rfl
    · rw [Finset.mem_range] at hDlt
      have h0 : (Ppoly a b c).coeff D = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_Ppoly_le a b c) (by omega))
      simp [h0]
  rw [← hdiag, Rat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]
  by_cases hk : k = D
  · subst hk
    have hexp : (k : ℤ) - (k : ℤ) - 1 = -1 := by ring
    rw [hexp]
    simp only [zpow_neg_one, integral_inv_of_pos hαR hβR, ite_true,
      Rat.cast_zero, sub_zero]
  · have hne1 : (k : ℤ) - (D : ℤ) - 1 ≠ -1 := by omega
    rw [integral_zpow (Or.inr ⟨hne1, h0notmem⟩)]
    rw [show ((k : ℤ) - (D : ℤ) - 1) + 1 = (k : ℤ) - (D : ℤ) by ring, if_neg hk, if_neg hk]
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_sub, Rat.cast_zpow,
      Rat.cast_intCast, Rat.cast_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_add,
      Int.cast_one]
    ring

/-- Exact evaluation of `J1` and `J2` by termwise integration of `u^(k - D - 1)`. -/
lemma J1_eq (a b c D : ℕ) :
    J1 a b c D = ((Ppoly a b c).coeff D : ℝ) * Real.log (4 / 3) - (r1Rat a b c D : ℝ) := by
  have h := integral_Ppoly_div_pow a b c D (α := 3) (β := 4) (by norm_num) (by norm_num)
  simpa only [J1, r1Rat, Rat.cast_ofNat] using h

lemma J2_eq (a b c D : ℕ) :
    J2 a b c D = ((Ppoly a b c).coeff D : ℝ) * Real.log (3 / 2) - (r2Rat a b c D : ℝ) := by
  have h := integral_Ppoly_div_pow a b c D (α := 2) (β := 3) (by norm_num) (by norm_num)
  simpa only [J2, r2Rat, Rat.cast_ofNat] using h

/-! ### Helpers & Proofs for `Delta_mul_r1_int`, `Delta_mul_r2_int` -/

/-! ### 2-adic and 3-adic polynomial coefficient divisibility (pure induction, no padics!) -/

lemma coeff_mul_three_sub_X_pow_dvd (R : ℤ[X]) :
    ∀ a k : ℕ, (3 : ℤ) ^ (a - k) ∣ ((C 3 - X) ^ a * R).coeff k := by
  intro a
  induction a with
  | zero => intro k; simp
  | succ a ih =>
    intro k
    rw [pow_succ', mul_assoc, sub_mul, coeff_sub, coeff_C_mul]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero]
      simp only [Nat.sub_zero, pow_succ', sub_zero]
      exact mul_dvd_mul_left 3 (by simpa using ih 0)
    | succ k =>
      rw [coeff_X_mul]
      have h1 : (3 : ℤ) ^ ((a + 1) - (k + 1)) ∣ 3 * ((C 3 - X) ^ a * R).coeff (k + 1) := by
        rcases le_or_gt (k + 1) a with hka | hka
        · have heq : (a + 1) - (k + 1) = (a - (k + 1)) + 1 := by omega
          rw [heq, pow_succ']
          exact mul_dvd_mul_left 3 (ih (k + 1))
        · have : (a + 1) - (k + 1) = 0 := by omega
          rw [this, pow_zero]; exact one_dvd _
      have h2 : (3 : ℤ) ^ ((a + 1) - (k + 1)) ∣ ((C 3 - X) ^ a * R).coeff k := by
        simpa [Nat.succ_sub_succ] using ih k
      exact dvd_sub h1 h2

lemma coeff_mul_two_four_pow_dvd_linear (R : ℤ[X]) :
    ∀ b c k : ℕ, (2 : ℤ) ^ (b + c - k) ∣ ((C 2 - X) ^ b * (C 4 - X) ^ c * R).coeff k := by
  intro b
  induction b with
  | zero =>
    intro c
    induction c with
    | zero => intro k; simp
    | succ c ihc =>
      intro k
      rw [pow_zero, one_mul, pow_succ', mul_assoc, sub_mul, coeff_sub, coeff_C_mul]
      cases k with
      | zero =>
        rw [coeff_X_mul_zero, sub_zero]
        simp only [Nat.zero_add, Nat.sub_zero]
        have h0 := ihc 0
        simp only [Nat.zero_add, Nat.sub_zero, pow_zero, one_mul] at h0
        rw [pow_succ']
        have h42 : (2 : ℤ) ∣ 4 := by decide
        have := mul_dvd_mul h42 h0
        simpa using this
      | succ k =>
        rw [coeff_X_mul]
        have h1 : (2 : ℤ) ^ (0 + (c + 1) - (k + 1)) ∣ 4 * ((C 4 - X) ^ c * R).coeff (k + 1) := by
          rcases le_or_gt (k + 1) c with hkc | hkc
          · have heq : 0 + (c + 1) - (k + 1) = (0 + c - (k + 1)) + 1 := by omega
            rw [heq, pow_succ']
            have ih' := ihc (k + 1); simp only [pow_zero, one_mul] at ih'
            exact mul_dvd_mul (by decide : (2 : ℤ) ∣ 4) ih'
          · have : 0 + (c + 1) - (k + 1) = 0 := by omega
            rw [this, pow_zero]; exact one_dvd _
        have h2 : (2 : ℤ) ^ (0 + (c + 1) - (k + 1)) ∣ ((C 4 - X) ^ c * R).coeff k := by
          have ih' := ihc k; simp only [pow_zero, one_mul] at ih'
          simpa [Nat.zero_add, Nat.succ_sub_succ] using ih'
        exact dvd_sub h1 h2
  | succ b ihb =>
    intro c k
    rw [pow_succ', mul_assoc, mul_assoc, sub_mul, coeff_sub, coeff_C_mul]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, sub_zero]
      have h0 := ihb c 0
      rw [show (b + 1) + c - 0 = (b + c - 0) + 1 by omega, pow_succ']
      simpa [mul_assoc] using mul_dvd_mul_left 2 h0
    | succ k =>
      rw [coeff_X_mul]
      have h1 : (2 : ℤ) ^ ((b + 1) + c - (k + 1)) ∣ 2 * ((C 2 - X) ^ b * ((C 4 - X) ^ c * R)).coeff (k + 1) := by
        rcases le_or_gt (k + 1) (b + c) with hk | hk
        · have heq : (b + 1) + c - (k + 1) = (b + c - (k + 1)) + 1 := by omega
          rw [heq, pow_succ']
          simpa [mul_assoc] using mul_dvd_mul_left 2 (ihb c (k + 1))
        · have : (b + 1) + c - (k + 1) = 0 := by omega
          rw [this, pow_zero]; exact one_dvd _
      have h2 : (2 : ℤ) ^ ((b + 1) + c - (k + 1)) ∣ ((C 2 - X) ^ b * ((C 4 - X) ^ c * R)).coeff k := by
        simpa [mul_assoc, show (b + 1) + c - (k + 1) = b + c - k by omega] using ihb c k
      exact dvd_sub h1 h2

lemma coeff_mul_two_four_pow_dvd_quad (R : ℤ[X]) :
    ∀ b c k : ℕ, (2 : ℤ) ^ (b + 2 * c - 2 * k) ∣ ((C 2 - X) ^ b * (C 4 - X) ^ c * R).coeff k := by
  intro b
  induction b with
  | zero =>
    intro c
    induction c with
    | zero => intro k; simp
    | succ c ihc =>
      intro k
      rw [pow_zero, one_mul, pow_succ', mul_assoc, sub_mul, coeff_sub, coeff_C_mul]
      cases k with
      | zero =>
        rw [coeff_X_mul_zero, sub_zero]
        simp only [Nat.zero_add, mul_zero, Nat.sub_zero]
        have h0 := ihc 0
        simp only [Nat.zero_add, mul_zero, Nat.sub_zero, pow_zero, one_mul] at h0
        rw [show 2 * (c + 1) = 2 * c + 2 by omega, pow_add]
        exact mul_dvd_mul h0 (by decide : (2 : ℤ) ^ 2 ∣ 4) |>.trans (by rw [mul_comm])
      | succ k =>
        rw [coeff_X_mul]
        have h1 : (2 : ℤ) ^ (0 + 2 * (c + 1) - 2 * (k + 1)) ∣ 4 * ((C 4 - X) ^ c * R).coeff (k + 1) := by
          rcases le_or_gt (2 * (k + 1)) (2 * c) with hkc | hkc
          · have heq : 0 + 2 * (c + 1) - 2 * (k + 1) = (0 + 2 * c - 2 * (k + 1)) + 2 := by omega
            rw [heq, pow_add]
            have ih' := ihc (k + 1); simp only [pow_zero, one_mul] at ih'
            rw [mul_comm]
            exact mul_dvd_mul (by decide : (2 : ℤ) ^ 2 ∣ 4) ih'
          · have : 0 + 2 * (c + 1) - 2 * (k + 1) = 0 := by omega
            rw [this, pow_zero]; exact one_dvd _
        have h2 : (2 : ℤ) ^ (0 + 2 * (c + 1) - 2 * (k + 1)) ∣ ((C 4 - X) ^ c * R).coeff k := by
          have ih' := ihc k; simp only [pow_zero, one_mul, Nat.zero_add] at ih'
          rw [show 0 + 2 * (c + 1) - 2 * (k + 1) = 2 * c - 2 * k by omega]
          exact ih'
        exact dvd_sub h1 h2
  | succ b ihb =>
    intro c k
    rw [pow_succ', mul_assoc, mul_assoc, sub_mul, coeff_sub, coeff_C_mul]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, sub_zero]
      have h0 := ihb c 0
      rw [show (b + 1) + 2 * c - 2 * 0 = (b + 2 * c - 2 * 0) + 1 by omega, pow_succ']
      simpa [mul_assoc] using mul_dvd_mul_left 2 h0
    | succ k =>
      rw [coeff_X_mul]
      have h1 : (2 : ℤ) ^ ((b + 1) + 2 * c - 2 * (k + 1)) ∣
          2 * ((C 2 - X) ^ b * ((C 4 - X) ^ c * R)).coeff (k + 1) := by
        rcases le_or_gt (2 * (k + 1)) (b + 2 * c) with hk | hk
        · have heq : (b + 1) + 2 * c - 2 * (k + 1) = (b + 2 * c - 2 * (k + 1)) + 1 := by omega
          rw [heq, pow_succ']
          simpa [mul_assoc] using mul_dvd_mul_left 2 (ihb c (k + 1))
        · have : (b + 1) + 2 * c - 2 * (k + 1) = 0 := by omega
          rw [this, pow_zero]; exact one_dvd _
      have h2 : (2 : ℤ) ^ ((b + 1) + 2 * c - 2 * (k + 1)) ∣
          ((C 2 - X) ^ b * ((C 4 - X) ^ c * R)).coeff k := by
        have hle : (b + 1) + 2 * c - 2 * (k + 1) ≤ b + 2 * c - 2 * k := by omega
        exact dvd_trans (pow_dvd_pow 2 hle) (by simpa [mul_assoc] using ihb c k)
      exact dvd_sub h1 h2

/-- Denominator clearing: `Δ_m = 2^m * lcmUpto (35*m + 2)` clears `r1Rat` and `r2Rat` for all `j ∈ {0,1,2}`. -/
def Delta (m : ℕ) : ℕ := 2 ^ m * Nat.lcmUpto (35 * m + 2)

private lemma exists_int_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, ∃ z : ℤ, f i = (z : ℚ)) :
    ∃ p : ℤ, ∑ i ∈ s, f i = (p : ℚ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨za, hza⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨zs, hzs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨za + zs, ?_⟩
    rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]

private lemma two_pow_three_pow_dvd {a b : ℕ} {z : ℤ}
    (h2 : (2 : ℤ) ^ a ∣ z) (h3 : (3 : ℤ) ^ b ∣ z) :
    (2 : ℤ) ^ a * (3 : ℤ) ^ b ∣ z := by
  have hcop : IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) :=
    IsCoprime.pow (⟨-1, 1, by norm_num⟩ : IsCoprime (2 : ℤ) (3 : ℤ))
  exact IsCoprime.mul_dvd hcop h2 h3

private lemma dvd_lcmUpto_of_pos_le {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    d ∣ Nat.lcmUpto n :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd, hdn⟩)

lemma Delta_mul_r1_int (m j : ℕ) (hj : j ≤ 2) :
    ∃ p : ℤ, (Delta m : ℚ) * r1Rat (25 * m + j) (21 * m) (14 * m) (25 * m) = p := by
  unfold r1Rat
  rw [Finset.mul_sum]
  apply exists_int_sum
  intro k hk
  rw [Finset.mem_range] at hk
  set γ : ℤ := (Ppoly (25 * m + j) (21 * m) (14 * m)).coeff k
  rcases lt_trichotomy k (25 * m) with hlt | heq | hgt
  · set d : ℕ := 25 * m - k
    have hd1 : 1 ≤ d := by omega
    have hdle : d ≤ 35 * m + 2 := by omega
    have hksub : (k : ℤ) - (25 * m : ℕ) = -(d : ℤ) := by omega
    obtain ⟨qd, hqd⟩ := dvd_lcmUpto_of_pos_le hd1 hdle
    have h3 : (3 : ℤ) ^ d ∣ γ := by
      have h3raw := coeff_mul_three_sub_X_pow_dvd
        ((C 2 - X) ^ (21 * m) * (C 4 - X) ^ (14 * m)) (25 * m + j) k
      have hpeq : Ppoly (25 * m + j) (21 * m) (14 * m) =
          (C 3 - X) ^ (25 * m + j) * ((C 2 - X) ^ (21 * m) * (C 4 - X) ^ (14 * m)) := by
        unfold Ppoly; ring
      rw [← hpeq] at h3raw
      exact (pow_dvd_pow (3 : ℤ) (by omega : d ≤ 25 * m + j - k)).trans h3raw
    have h3' : (3 : ℤ) ^ d ∣ (2 : ℤ) ^ m * γ := dvd_mul_of_dvd_right h3 _
    have h2' : (2 : ℤ) ^ (2 * d) ∣ (2 : ℤ) ^ m * γ := by
      have h2raw := coeff_mul_two_four_pow_dvd_quad
        ((C 3 - X) ^ (25 * m + j)) (21 * m) (14 * m) k
      have hpeq : Ppoly (25 * m + j) (21 * m) (14 * m) =
          (C 2 - X) ^ (21 * m) * (C 4 - X) ^ (14 * m) * (C 3 - X) ^ (25 * m + j) := by
        unfold Ppoly; ring
      rw [← hpeq] at h2raw
      have hmul : (2 : ℤ) ^ (m + (21 * m + 2 * (14 * m) - 2 * k)) ∣ (2 : ℤ) ^ m * γ := by
        rw [pow_add]
        exact mul_dvd_mul_left _ h2raw
      exact (pow_dvd_pow (2 : ℤ) (by omega : 2 * d ≤ m + (21 * m + 2 * (14 * m) - 2 * k))).trans hmul
    obtain ⟨q23, hq23⟩ := two_pow_three_pow_dvd h2' h3'
    have hq23Q : (2 : ℚ) ^ m * (γ : ℚ) = (4 : ℚ) ^ d * (3 : ℚ) ^ d * (q23 : ℚ) := by
      have h4 : (2 : ℤ) ^ (2 * d) = (4 : ℤ) ^ d := by rw [pow_mul]; norm_num
      rw [h4] at hq23
      exact_mod_cast hq23
    have hDelta : (Delta m : ℚ) = (2 : ℚ) ^ m * ((d : ℚ) * (qd : ℚ)) := by
      simp only [Delta, hqd, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have h40 : (4 : ℚ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    have h30 : (3 : ℚ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    have hksubQ : (k : ℚ) - 25 * (m : ℚ) = -(d : ℚ) := by
      have h : (k + d : ℕ) = 25 * m := by omega
      have hQ : ((k + d : ℕ) : ℚ) = ((25 * m : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at hQ
      linarith
    refine ⟨(qd : ℤ) * q23 * ((3 : ℤ) ^ d - (4 : ℤ) ^ d), ?_⟩
    rw [if_neg (by omega : k ≠ 25 * m), hksub, hDelta, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast]
    push_cast
    rw [hksubQ]
    have hstep : (2 : ℚ) ^ m * ((d : ℚ) * (qd : ℚ)) *
        (-(γ : ℚ) * (((4 : ℚ) ^ d)⁻¹ - ((3 : ℚ) ^ d)⁻¹) / -(d : ℚ)) =
        ((2 : ℚ) ^ m * (γ : ℚ)) * (qd : ℚ) * (((4 : ℚ) ^ d)⁻¹ - ((3 : ℚ) ^ d)⁻¹) := by
      field_simp <;> ring
    rw [hstep, hq23Q]
    field_simp <;> ring
  · refine ⟨0, ?_⟩
    simp [heq]
  · set d : ℕ := k - 25 * m
    have hd1 : 1 ≤ d := by omega
    have hdle : d ≤ 35 * m + 2 := by omega
    have hksub : (k : ℤ) - (25 * m : ℕ) = (d : ℤ) := by omega
    have hksubQ : (k : ℚ) - 25 * (m : ℚ) = (d : ℚ) := by
      have h : (25 * m + d : ℕ) = k := by omega
      have hQ : ((25 * m + d : ℕ) : ℚ) = (k : ℚ) := by exact_mod_cast h
      push_cast at hQ
      linarith
    obtain ⟨qd, hqd⟩ := dvd_lcmUpto_of_pos_le hd1 hdle
    have hDelta : (Delta m : ℚ) = (2 : ℚ) ^ m * ((d : ℚ) * (qd : ℚ)) := by
      simp only [Delta, hqd, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    refine ⟨(2 : ℤ) ^ m * (qd : ℤ) * (-γ) * ((4 : ℤ) ^ d - (3 : ℤ) ^ d), ?_⟩
    rw [if_neg (by omega : k ≠ 25 * m), hksub, hDelta, zpow_natCast, zpow_natCast]
    push_cast
    rw [hksubQ]
    field_simp <;> ring

lemma Delta_mul_r2_int (m j : ℕ) (hj : j ≤ 2) :
    ∃ p : ℤ, (Delta m : ℚ) * r2Rat (25 * m + j) (21 * m) (14 * m) (25 * m) = p := by
  unfold r2Rat
  rw [Finset.mul_sum]
  apply exists_int_sum
  intro k hk
  rw [Finset.mem_range] at hk
  set γ : ℤ := (Ppoly (25 * m + j) (21 * m) (14 * m)).coeff k
  rcases lt_trichotomy k (25 * m) with hlt | heq | hgt
  · set d : ℕ := 25 * m - k
    have hd1 : 1 ≤ d := by omega
    have hdle : d ≤ 35 * m + 2 := by omega
    have hksub : (k : ℤ) - (25 * m : ℕ) = -(d : ℤ) := by omega
    obtain ⟨qd, hqd⟩ := dvd_lcmUpto_of_pos_le hd1 hdle
    have h3 : (3 : ℤ) ^ d ∣ γ := by
      have h3raw := coeff_mul_three_sub_X_pow_dvd
        ((C 2 - X) ^ (21 * m) * (C 4 - X) ^ (14 * m)) (25 * m + j) k
      have hpeq : Ppoly (25 * m + j) (21 * m) (14 * m) =
          (C 3 - X) ^ (25 * m + j) * ((C 2 - X) ^ (21 * m) * (C 4 - X) ^ (14 * m)) := by
        unfold Ppoly; ring
      rw [← hpeq] at h3raw
      exact (pow_dvd_pow (3 : ℤ) (by omega : d ≤ 25 * m + j - k)).trans h3raw
    have h2 : (2 : ℤ) ^ d ∣ γ := by
      have h2raw := coeff_mul_two_four_pow_dvd_linear
        ((C 3 - X) ^ (25 * m + j)) (21 * m) (14 * m) k
      have hpeq : Ppoly (25 * m + j) (21 * m) (14 * m) =
          (C 2 - X) ^ (21 * m) * (C 4 - X) ^ (14 * m) * (C 3 - X) ^ (25 * m + j) := by
        unfold Ppoly; ring
      rw [← hpeq] at h2raw
      exact (pow_dvd_pow (2 : ℤ) (by omega : d ≤ 21 * m + 14 * m - k)).trans h2raw
    obtain ⟨q23, hq23⟩ := two_pow_three_pow_dvd h2 h3
    have hq23Q : (γ : ℚ) = (2 : ℚ) ^ d * (3 : ℚ) ^ d * (q23 : ℚ) := by
      exact_mod_cast hq23
    have hDelta : (Delta m : ℚ) = (2 : ℚ) ^ m * ((d : ℚ) * (qd : ℚ)) := by
      simp only [Delta, hqd, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have h30 : (3 : ℚ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    have h20 : (2 : ℚ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    have hksubQ : (k : ℚ) - 25 * (m : ℚ) = -(d : ℚ) := by
      have h : (k + d : ℕ) = 25 * m := by omega
      have hQ : ((k + d : ℕ) : ℚ) = ((25 * m : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at hQ
      linarith
    refine ⟨(2 : ℤ) ^ m * (qd : ℤ) * q23 * ((2 : ℤ) ^ d - (3 : ℤ) ^ d), ?_⟩
    rw [if_neg (by omega : k ≠ 25 * m), hksub, hDelta, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, hq23Q]
    push_cast
    rw [hksubQ]
    field_simp <;> ring
  · refine ⟨0, ?_⟩
    simp [heq]
  · set d : ℕ := k - 25 * m
    have hd1 : 1 ≤ d := by omega
    have hdle : d ≤ 35 * m + 2 := by omega
    have hksub : (k : ℤ) - (25 * m : ℕ) = (d : ℤ) := by omega
    have hksubQ : (k : ℚ) - 25 * (m : ℚ) = (d : ℚ) := by
      have h : (25 * m + d : ℕ) = k := by omega
      have hQ : ((25 * m + d : ℕ) : ℚ) = (k : ℚ) := by exact_mod_cast h
      push_cast at hQ
      linarith
    obtain ⟨qd, hqd⟩ := dvd_lcmUpto_of_pos_le hd1 hdle
    have hDelta : (Delta m : ℚ) = (2 : ℚ) ^ m * ((d : ℚ) * (qd : ℚ)) := by
      simp only [Delta, hqd, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    refine ⟨(2 : ℤ) ^ m * (qd : ℤ) * (-γ) * ((3 : ℤ) ^ d - (2 : ℤ) ^ d), ?_⟩
    rw [if_neg (by omega : k ≠ 25 * m), hksub, hDelta, zpow_natCast, zpow_natCast]
    push_cast
    rw [hksubQ]
    field_simp <;> ring

/-! ### Helpers & Proof for `coeff_Ppoly_bound` -/

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : R) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, show (-X : R[X]) = C (-1) * X by simp, mul_pow,
      ← mul_assoc, ← map_pow, ← map_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_monomial_apply]
    by_cases h : k = n
    · subst h
      simp only [ite_true]
      ring
    · simp [h, Ne.symm h]

private lemma coeff_nonneg_of_mul {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {P Q : R[X]} (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k) :
    ∀ k, 0 ≤ (P * Q).coeff k := by
  intro k
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)

private lemma coeff_nonneg_of_pow {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {P : R[X]} (hP : ∀ k, 0 ≤ P.coeff k) : ∀ n k, 0 ≤ (P ^ n).coeff k
  | 0, k => by
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | n + 1, k => by
    rw [pow_succ]
    exact coeff_nonneg_of_mul (coeff_nonneg_of_pow hP n) hP k

private lemma coeff_C_add_X_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {r : R} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ (C r + X : R[X]).coeff k := by
  rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]
  split_ifs
  · exact add_nonneg hr zero_le_one
  · rw [add_zero]; exact hr
  · rw [zero_add]; exact zero_le_one
  · rw [add_zero]

/-- 1-line upper bound on `|(Ppoly (25m+j) (21m) (14m)).coeff (25m)|` by evaluating `P(-2)`. -/
lemma coeff_Ppoly_bound (m j : ℕ) (hj : j ≤ 2) :
    (|(Ppoly (25 * m + j) (21 * m) (14 * m)).coeff (25 * m)| : ℝ) ≤
      25 * ((5 : ℝ) ^ 25 * (2 : ℝ) ^ 31 * (3 : ℝ) ^ 14) ^ m := by
  set a := 25 * m + j
  set b := 21 * m
  set c := 14 * m
  set D := 25 * m
  let Q : ℤ[X] := (C 3 + X) ^ a * (C 2 + X) ^ b * (C 4 + X) ^ c
  have hcomp : (Ppoly a b c).comp (-X) = Q := by
    simp only [Ppoly, Q, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.C_comp, Polynomial.X_comp, sub_neg_eq_add]
  have hQ_nonneg : ∀ k, 0 ≤ Q.coeff k :=
    coeff_nonneg_of_mul
      (coeff_nonneg_of_mul
        (coeff_nonneg_of_pow (coeff_C_add_X_nonneg (by norm_num : (0 : ℤ) ≤ 3)) a)
        (coeff_nonneg_of_pow (coeff_C_add_X_nonneg (by norm_num : (0 : ℤ) ≤ 2)) b))
      (coeff_nonneg_of_pow (coeff_C_add_X_nonneg (by norm_num : (0 : ℤ) ≤ 4)) c)
  have habs : |(Ppoly a b c).coeff D| = Q.coeff D := by
    have h1 : Q.coeff D = (-1 : ℤ) ^ D * (Ppoly a b c).coeff D := by
      rw [← hcomp, coeff_comp_neg_X]
    have h2 : |Q.coeff D| = |(Ppoly a b c).coeff D| := by
      rw [h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← h2, abs_of_nonneg (hQ_nonneg D)]
  have hterm_le : Q.coeff D * (2 : ℤ) ^ D ≤ Q.eval 2 := by
    rw [Polynomial.eval_eq_sum_range]
    by_cases hD : D < Q.natDegree + 1
    · exact Finset.single_le_sum
        (f := fun k => Q.coeff k * (2 : ℤ) ^ k)
        (fun k _ => mul_nonneg (hQ_nonneg k) (pow_nonneg (by norm_num) k))
        (Finset.mem_range.mpr hD)
    · have h0 : Q.coeff D = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, zero_mul]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hQ_nonneg k) (pow_nonneg (by norm_num) k)
  have heval : Q.eval 2 = (5 : ℤ) ^ a * (4 : ℤ) ^ b * (6 : ℤ) ^ c := by
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  have hpow_le : (5 : ℤ) ^ a * (4 : ℤ) ^ b * (6 : ℤ) ^ c ≤
      (25 * ((5 : ℤ) ^ 25 * (2 : ℤ) ^ 31 * (3 : ℤ) ^ 14) ^ m) * (2 : ℤ) ^ D := by
    have h5j : (5 : ℤ) ^ j ≤ 25 := by interval_cases j <;> norm_num
    have hbase : (5 : ℤ) ^ 25 * (4 : ℤ) ^ 21 * (6 : ℤ) ^ 14 =
        ((5 : ℤ) ^ 25 * (2 : ℤ) ^ 31 * (3 : ℤ) ^ 14) * (2 : ℤ) ^ 25 := by norm_num
    have hid : (5 : ℤ) ^ a * (4 : ℤ) ^ b * (6 : ℤ) ^ c =
        (5 : ℤ) ^ j * (((5 : ℤ) ^ 25 * (2 : ℤ) ^ 31 * (3 : ℤ) ^ 14) ^ m * (2 : ℤ) ^ D) := by
      simp only [a, b, c, D]
      calc (5 : ℤ) ^ (25 * m + j) * (4 : ℤ) ^ (21 * m) * (6 : ℤ) ^ (14 * m)
          = (5 : ℤ) ^ j * (((5 : ℤ) ^ 25) ^ m * ((4 : ℤ) ^ 21) ^ m * ((6 : ℤ) ^ 14) ^ m) := by
            rw [pow_add, pow_mul, pow_mul, pow_mul]; ring
        _ = (5 : ℤ) ^ j * ((5 : ℤ) ^ 25 * (4 : ℤ) ^ 21 * (6 : ℤ) ^ 14) ^ m := by
            rw [mul_pow, mul_pow]
        _ = (5 : ℤ) ^ j * (((5 : ℤ) ^ 25 * (2 : ℤ) ^ 31 * (3 : ℤ) ^ 14) * (2 : ℤ) ^ 25) ^ m := by
            rw [hbase]
        _ = (5 : ℤ) ^ j * (((5 : ℤ) ^ 25 * (2 : ℤ) ^ 31 * (3 : ℤ) ^ 14) ^ m * (2 : ℤ) ^ (25 * m)) := by
            rw [mul_pow, ← pow_mul]
    rw [hid]
    have hpos : (0 : ℤ) ≤ ((5 : ℤ) ^ 25 * (2 : ℤ) ^ 31 * (3 : ℤ) ^ 14) ^ m * (2 : ℤ) ^ D :=
      mul_nonneg (pow_nonneg (by norm_num) m) (pow_nonneg (by norm_num) D)
    nlinarith
  rw [heval] at hterm_le
  have hZ : |(Ppoly a b c).coeff D| ≤ 25 * ((5 : ℤ) ^ 25 * (2 : ℤ) ^ 31 * (3 : ℤ) ^ 14) ^ m := by
    rw [habs]
    exact le_of_mul_le_mul_right (hterm_le.trans hpow_le) (pow_pos (by norm_num) D)
  exact_mod_cast hZ

/-! ### Helpers & Proof for `integrand_max_bound` -/

private lemma F1_integrand_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 25 * (1 - t) ^ 21 * (1 + t) ^ 14 / (3 - t) ^ 25 ≤ (335 / 10 ^ 23 : ℝ) := by
  let F1 : ℝ → ℝ := fun x => x ^ 25 * (1 - x) ^ 21 * (1 + x) ^ 14 / (3 - x) ^ 25
  let g1 : ℝ → ℝ := fun x => 25 / x - 21 / (1 - x) + 14 / (1 + x) + 25 / (3 - x)
  change F1 t ≤ (335 / 10 ^ 23 : ℝ)
  have hcont : ContinuousOn F1 (Set.Icc 0 1) := by
    have hnum : ContinuousOn (fun x : ℝ => x ^ 25 * (1 - x) ^ 21 * (1 + x) ^ 14) (Set.Icc 0 1) :=
      ((continuousOn_id.pow 25).mul ((continuousOn_const.sub continuousOn_id).pow 21)).mul
        ((continuousOn_const.add continuousOn_id).pow 14)
    have hden : ContinuousOn (fun x : ℝ => (3 - x) ^ 25) (Set.Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).pow 25
    exact hnum.div₀ hden fun x hx => pow_ne_zero 25 (by linarith [hx.2])
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F1 (F1 x * g1 x) x := by
    intro x ⟨hx0, hx1⟩
    have h1 : HasDerivAt (fun y : ℝ => y ^ 25) (25 * x ^ 24) x := by
      convert (hasDerivAt_id' x).fun_pow 25 using 1; norm_num <;> ring
    have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ 21) (-(21 * (1 - x) ^ 20)) x := by
      have := ((hasDerivAt_const (x := x) (c := (1 : ℝ))).fun_sub (hasDerivAt_id' x)).fun_pow 21
      convert this using 1; norm_num <;> ring
    have h3 : HasDerivAt (fun y : ℝ => (1 + y) ^ 14) (14 * (1 + x) ^ 13) x := by
      have := ((hasDerivAt_const (x := x) (c := (1 : ℝ))).fun_add (hasDerivAt_id' x)).fun_pow 14
      convert this using 1; norm_num <;> ring
    have h4 : HasDerivAt (fun y : ℝ => (3 - y) ^ 25) (-(25 * (3 - x) ^ 24)) x := by
      have := ((hasDerivAt_const (x := x) (c := (3 : ℝ))).fun_sub (hasDerivAt_id' x)).fun_pow 25
      convert this using 1; norm_num <;> ring
    have hraw := ((h1.fun_mul h2).fun_mul h3).fun_div h4 (pow_ne_zero 25 (by linarith))
    convert hraw using 1
    simp only [F1, g1]
    have hx_ne : x ≠ 0 := by linarith
    have h1mx_ne : 1 - x ≠ 0 := by linarith
    have h1px_ne : 1 + x ≠ 0 := by linarith
    have h3mx_ne : 3 - x ≠ 0 := by linarith
    field_simp <;> ring
  have hg1_anti : ∀ {x y : ℝ}, 0 < x → x ≤ y → y < 1 → g1 y ≤ g1 x := by
    intro x y hx0 hxy hy1
    simp only [g1]
    have hcomb_x : 25 / x + 25 / (3 - x) = 75 / (x * (3 - x)) := by
      have : x ≠ 0 := by linarith
      have : 3 - x ≠ 0 := by linarith
      field_simp <;> ring
    have hcomb_y : 25 / y + 25 / (3 - y) = 75 / (y * (3 - y)) := by
      have : y ≠ 0 := by linarith
      have : 3 - y ≠ 0 := by linarith
      field_simp <;> ring
    have hpair : 25 / y + 25 / (3 - y) ≤ 25 / x + 25 / (3 - x) := by
      rw [hcomb_x, hcomb_y]
      exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
    have h1p : 14 / (1 + y) ≤ 14 / (1 + x) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have h1m : 21 / (1 - x) ≤ 21 / (1 - y) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith
  have hr1_pos : 0 < g1 (6393 / 10000) := by simp only [g1]; norm_num
  have hr2_neg : g1 (6394 / 10000) < 0 := by simp only [g1]; norm_num
  have hmono : MonotoneOn F1 (Set.Icc 0 (6393 / 10000)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (6393 / 10000))
      (hcont.mono (Set.Icc_subset_Icc_right (by norm_num)))
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hFx : 0 ≤ F1 x := by
        simp only [F1]
        exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hx.1.le 25)
          (pow_nonneg (by linarith [hx.2]) 21)) (pow_nonneg (by linarith [hx.1]) 14))
          (pow_nonneg (by linarith [hx.2]) 25)
      have hgx : 0 ≤ g1 x := le_trans hr1_pos.le (hg1_anti hx.1 hx.2.le (by norm_num))
      exact mul_nonneg hFx hgx
  have hanti : AntitoneOn F1 (Set.Icc (6394 / 10000) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (6394 / 10000) 1)
      (hcont.mono (Set.Icc_subset_Icc_left (by norm_num)))
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨by linarith [hx.1], hx.2⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hFx : 0 ≤ F1 x := by
        simp only [F1]
        exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hx.1]) 25)
          (pow_nonneg (by linarith [hx.2]) 21)) (pow_nonneg (by linarith [hx.1]) 14))
          (pow_nonneg (by linarith [hx.2]) 25)
      have hgx : g1 x ≤ 0 := le_trans (hg1_anti (by norm_num) hx.1.le hx.2) hr2_neg.le
      exact mul_nonpos_of_nonneg_of_nonpos hFx hgx
  have hbox : ∀ x ∈ Set.Icc (6393 / 10000 : ℝ) (6394 / 10000), F1 x ≤ (335 / 10 ^ 23 : ℝ) := by
    intro x ⟨hx1, hx2⟩
    have hp1 : x ^ 25 ≤ (6394 / 10000 : ℝ) ^ 25 := pow_le_pow_left₀ (by linarith) hx2 25
    have hp2 : (1 - x) ^ 21 ≤ (1 - 6393 / 10000 : ℝ) ^ 21 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 21
    have hp3 : (1 + x) ^ 14 ≤ (1 + 6394 / 10000 : ℝ) ^ 14 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 14
    have hnum : x ^ 25 * (1 - x) ^ 21 * (1 + x) ^ 14 ≤
        (6394 / 10000 : ℝ) ^ 25 * (1 - 6393 / 10000 : ℝ) ^ 21 * (1 + 6394 / 10000 : ℝ) ^ 14 :=
      mul_le_mul
        (mul_le_mul hp1 hp2 (pow_nonneg (by linarith) 21) (pow_nonneg (by norm_num) 25))
        hp3 (pow_nonneg (by linarith) 14)
        (mul_nonneg (pow_nonneg (by norm_num) 25) (pow_nonneg (by norm_num) 21))
    have hden : (3 - 6394 / 10000 : ℝ) ^ 25 ≤ (3 - x) ^ 25 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 25
    have hdiv : F1 x ≤
        (6394 / 10000 : ℝ) ^ 25 * (1 - 6393 / 10000 : ℝ) ^ 21 * (1 + 6394 / 10000 : ℝ) ^ 14 /
          (3 - 6394 / 10000 : ℝ) ^ 25 :=
      div_le_div₀ (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) 25) (pow_nonneg (by norm_num) 21))
        (pow_nonneg (by norm_num) 14)) hnum (pow_pos (by norm_num) 25) hden
    have hnat : (6394 : ℕ) ^ 25 * 3607 ^ 21 * 16394 ^ 14 * 10 ^ 23 ≤
        335 * 23606 ^ 25 * 10000 ^ 35 := by decide +kernel
    have hreal :
        (6394 / 10000 : ℝ) ^ 25 * (1 - 6393 / 10000 : ℝ) ^ 21 * (1 + 6394 / 10000 : ℝ) ^ 14 /
          (3 - 6394 / 10000 : ℝ) ^ 25 ≤ (335 / 10 ^ 23 : ℝ) := by
      have hcast :
          ((6394 : ℝ) ^ 25 * (3607 : ℝ) ^ 21 * (16394 : ℝ) ^ 14) * (10 : ℝ) ^ 23 ≤
            335 * ((23606 : ℝ) ^ 25 * (10000 : ℝ) ^ 35) := by
        have hc : (((6394 : ℕ) ^ 25 * 3607 ^ 21 * 16394 ^ 14 * 10 ^ 23 : ℕ) : ℝ) ≤
            (((335 * 23606 ^ 25 * 10000 ^ 35 : ℕ) : ℝ)) := by exact_mod_cast hnat
        push_cast at hc
        linarith
      rw [show (1 - 6393 / 10000 : ℝ) = 3607 / 10000 by norm_num,
          show (1 + 6394 / 10000 : ℝ) = 16394 / 10000 by norm_num,
          show (3 - 6394 / 10000 : ℝ) = 23606 / 10000 by norm_num]
      rw [div_pow, div_pow, div_pow, div_pow]
      have hsimp :
          (6394 : ℝ) ^ 25 / 10000 ^ 25 * ((3607 : ℝ) ^ 21 / 10000 ^ 21) *
            ((16394 : ℝ) ^ 14 / 10000 ^ 14) / ((23606 : ℝ) ^ 25 / 10000 ^ 25) =
          ((6394 : ℝ) ^ 25 * (3607 : ℝ) ^ 21 * (16394 : ℝ) ^ 14) /
            ((23606 : ℝ) ^ 25 * (10000 : ℝ) ^ 35) := by
        have h10k : (10000 : ℝ) ≠ 0 := by norm_num
        have h23k : (23606 : ℝ) ≠ 0 := by norm_num
        field_simp <;> ring
      rw [hsimp, div_le_div_iff₀
        (mul_pos (pow_pos (by norm_num) 25) (pow_pos (by norm_num) 35))
        (pow_pos (by norm_num) 23)]
      exact hcast
    exact hdiv.trans hreal
  by_cases h1 : t ≤ 6393 / 10000
  · exact (hmono ⟨ht0, h1⟩ ⟨by norm_num, le_rfl⟩ h1).trans
      (hbox (6393 / 10000) ⟨le_rfl, by norm_num⟩)
  · by_cases h2 : 6394 / 10000 ≤ t
    · exact (hanti ⟨le_rfl, by norm_num⟩ ⟨h2, ht1⟩ h2).trans
        (hbox (6394 / 10000) ⟨by norm_num, le_rfl⟩)
    · exact hbox t ⟨by linarith, by linarith⟩

private lemma F2_integrand_bound {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s ^ 25 * (1 + s) ^ 21 * (1 - s) ^ 14 / (3 + s) ^ 25 ≤ (335 / 10 ^ 23 : ℝ) := by
  let F2 : ℝ → ℝ := fun x => x ^ 25 * (1 + x) ^ 21 * (1 - x) ^ 14 / (3 + x) ^ 25
  let g2 : ℝ → ℝ := fun x => 25 / x + 21 / (1 + x) - 14 / (1 - x) - 25 / (3 + x)
  change F2 s ≤ (335 / 10 ^ 23 : ℝ)
  have hcont : ContinuousOn F2 (Set.Icc 0 1) := by
    have hnum : ContinuousOn (fun x : ℝ => x ^ 25 * (1 + x) ^ 21 * (1 - x) ^ 14) (Set.Icc 0 1) :=
      ((continuousOn_id.pow 25).mul ((continuousOn_const.add continuousOn_id).pow 21)).mul
        ((continuousOn_const.sub continuousOn_id).pow 14)
    have hden : ContinuousOn (fun x : ℝ => (3 + x) ^ 25) (Set.Icc 0 1) :=
      (continuousOn_const.add continuousOn_id).pow 25
    exact hnum.div₀ hden fun x hx => pow_ne_zero 25 (by linarith [hx.1])
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F2 (F2 x * g2 x) x := by
    intro x ⟨hx0, hx1⟩
    have h1 : HasDerivAt (fun y : ℝ => y ^ 25) (25 * x ^ 24) x := by
      convert (hasDerivAt_id' x).fun_pow 25 using 1; norm_num <;> ring
    have h2 : HasDerivAt (fun y : ℝ => (1 + y) ^ 21) (21 * (1 + x) ^ 20) x := by
      have := ((hasDerivAt_const (x := x) (c := (1 : ℝ))).fun_add (hasDerivAt_id' x)).fun_pow 21
      convert this using 1; norm_num <;> ring
    have h3 : HasDerivAt (fun y : ℝ => (1 - y) ^ 14) (-(14 * (1 - x) ^ 13)) x := by
      have := ((hasDerivAt_const (x := x) (c := (1 : ℝ))).fun_sub (hasDerivAt_id' x)).fun_pow 14
      convert this using 1; norm_num <;> ring
    have h4 : HasDerivAt (fun y : ℝ => (3 + y) ^ 25) (25 * (3 + x) ^ 24) x := by
      have := ((hasDerivAt_const (x := x) (c := (3 : ℝ))).fun_add (hasDerivAt_id' x)).fun_pow 25
      convert this using 1; norm_num <;> ring
    have hraw := ((h1.fun_mul h2).fun_mul h3).fun_div h4 (pow_ne_zero 25 (by linarith))
    convert hraw using 1
    simp only [F2, g2]
    have hx_ne : x ≠ 0 := by linarith
    have h1px_ne : 1 + x ≠ 0 := by linarith
    have h1mx_ne : 1 - x ≠ 0 := by linarith
    have h3px_ne : 3 + x ≠ 0 := by linarith
    field_simp <;> ring
  have hg2_anti : ∀ {x y : ℝ}, 0 < x → x ≤ y → y < 1 → g2 y ≤ g2 x := by
    intro x y hx0 hxy hy1
    simp only [g2]
    have hcomb_x : 25 / x - 25 / (3 + x) = 75 / (x * (3 + x)) := by
      have : x ≠ 0 := by linarith
      have : 3 + x ≠ 0 := by linarith
      field_simp <;> ring
    have hcomb_y : 25 / y - 25 / (3 + y) = 75 / (y * (3 + y)) := by
      have : y ≠ 0 := by linarith
      have : 3 + y ≠ 0 := by linarith
      field_simp <;> ring
    have hpair : 25 / y - 25 / (3 + y) ≤ 25 / x - 25 / (3 + x) := by
      rw [hcomb_x, hcomb_y]
      exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
    have h1p : 21 / (1 + y) ≤ 21 / (1 + x) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have h1m : 14 / (1 - x) ≤ 14 / (1 - y) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith
  have hs1_pos : 0 < g2 (336 / 500) := by simp only [g2]; norm_num
  have hs2_neg : g2 (337 / 500) < 0 := by simp only [g2]; norm_num
  have hmono : MonotoneOn F2 (Set.Icc 0 (336 / 500)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (336 / 500))
      (hcont.mono (Set.Icc_subset_Icc_right (by norm_num)))
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hFx : 0 ≤ F2 x := by
        simp only [F2]
        exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hx.1.le 25)
          (pow_nonneg (by linarith [hx.1]) 21)) (pow_nonneg (by linarith [hx.2]) 14))
          (pow_nonneg (by linarith [hx.1]) 25)
      have hgx : 0 ≤ g2 x := le_trans hs1_pos.le (hg2_anti hx.1 hx.2.le (by norm_num))
      exact mul_nonneg hFx hgx
  have hanti : AntitoneOn F2 (Set.Icc (337 / 500) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (337 / 500) 1)
      (hcont.mono (Set.Icc_subset_Icc_left (by norm_num)))
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨by linarith [hx.1], hx.2⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hFx : 0 ≤ F2 x := by
        simp only [F2]
        exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hx.1]) 25)
          (pow_nonneg (by linarith [hx.1]) 21)) (pow_nonneg (by linarith [hx.2]) 14))
          (pow_nonneg (by linarith [hx.1]) 25)
      have hgx : g2 x ≤ 0 := le_trans (hg2_anti (by norm_num) hx.1.le hx.2) hs2_neg.le
      exact mul_nonpos_of_nonneg_of_nonpos hFx hgx
  have hbox : ∀ x ∈ Set.Icc (336 / 500 : ℝ) (337 / 500), F2 x ≤ (335 / 10 ^ 23 : ℝ) := by
    intro x ⟨hx1, hx2⟩
    have hp1 : x ^ 25 ≤ (337 / 500 : ℝ) ^ 25 := pow_le_pow_left₀ (by linarith) hx2 25
    have hp2 : (1 + x) ^ 21 ≤ (1 + 337 / 500 : ℝ) ^ 21 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 21
    have hp3 : (1 - x) ^ 14 ≤ (1 - 336 / 500 : ℝ) ^ 14 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 14
    have hnum : x ^ 25 * (1 + x) ^ 21 * (1 - x) ^ 14 ≤
        (337 / 500 : ℝ) ^ 25 * (1 + 337 / 500 : ℝ) ^ 21 * (1 - 336 / 500 : ℝ) ^ 14 :=
      mul_le_mul
        (mul_le_mul hp1 hp2 (pow_nonneg (by linarith) 21) (pow_nonneg (by norm_num) 25))
        hp3 (pow_nonneg (by linarith) 14)
        (mul_nonneg (pow_nonneg (by norm_num) 25) (pow_nonneg (by norm_num) 21))
    have hden : (3 + 336 / 500 : ℝ) ^ 25 ≤ (3 + x) ^ 25 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 25
    have hdiv : F2 x ≤
        (337 / 500 : ℝ) ^ 25 * (1 + 337 / 500 : ℝ) ^ 21 * (1 - 336 / 500 : ℝ) ^ 14 /
          (3 + 336 / 500 : ℝ) ^ 25 :=
      div_le_div₀ (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) 25) (pow_nonneg (by norm_num) 21))
        (pow_nonneg (by norm_num) 14)) hnum (pow_pos (by norm_num) 25) hden
    have hnat : (337 : ℕ) ^ 25 * 837 ^ 21 * 164 ^ 14 * 10 ^ 23 ≤
        335 * 1836 ^ 25 * 500 ^ 35 := by decide +kernel
    have hreal :
        (337 / 500 : ℝ) ^ 25 * (1 + 337 / 500 : ℝ) ^ 21 * (1 - 336 / 500 : ℝ) ^ 14 /
          (3 + 336 / 500 : ℝ) ^ 25 ≤ (335 / 10 ^ 23 : ℝ) := by
      have hcast :
          ((337 : ℝ) ^ 25 * (837 : ℝ) ^ 21 * (164 : ℝ) ^ 14) * (10 : ℝ) ^ 23 ≤
            335 * ((1836 : ℝ) ^ 25 * (500 : ℝ) ^ 35) := by
        have hc : (((337 : ℕ) ^ 25 * 837 ^ 21 * 164 ^ 14 * 10 ^ 23 : ℕ) : ℝ) ≤
            (((335 * 1836 ^ 25 * 500 ^ 35 : ℕ) : ℝ)) := by exact_mod_cast hnat
        push_cast at hc
        linarith
      rw [show (1 + 337 / 500 : ℝ) = 837 / 500 by norm_num,
          show (1 - 336 / 500 : ℝ) = 164 / 500 by norm_num,
          show (3 + 336 / 500 : ℝ) = 1836 / 500 by norm_num]
      rw [div_pow, div_pow, div_pow, div_pow]
      have hsimp :
          (337 : ℝ) ^ 25 / 500 ^ 25 * ((837 : ℝ) ^ 21 / 500 ^ 21) *
            ((164 : ℝ) ^ 14 / 500 ^ 14) / ((1836 : ℝ) ^ 25 / 500 ^ 25) =
          ((337 : ℝ) ^ 25 * (837 : ℝ) ^ 21 * (164 : ℝ) ^ 14) /
            ((1836 : ℝ) ^ 25 * (500 : ℝ) ^ 35) := by
        have h500 : (500 : ℝ) ≠ 0 := by norm_num
        have h1836 : (1836 : ℝ) ≠ 0 := by norm_num
        field_simp <;> ring
      rw [hsimp, div_le_div_iff₀
        (mul_pos (pow_pos (by norm_num) 25) (pow_pos (by norm_num) 35))
        (pow_pos (by norm_num) 23)]
      exact hcast
    exact hdiv.trans hreal
  by_cases h1 : s ≤ 336 / 500
  · exact (hmono ⟨hs0, h1⟩ ⟨by norm_num, le_rfl⟩ h1).trans
      (hbox (336 / 500) ⟨le_rfl, by norm_num⟩)
  · by_cases h2 : 337 / 500 ≤ s
    · exact (hanti ⟨le_rfl, by norm_num⟩ ⟨h2, hs1⟩ h2).trans
        (hbox (337 / 500) ⟨by norm_num, le_rfl⟩)
    · exact hbox s ⟨by linarith, by linarith⟩

/-- Exact rational max bound on `[2, 4]`: `|3-u|^25 * |2-u|^21 * |4-u|^14 / u^25 ≤ 335 / 10^23`. -/
lemma integrand_max_bound {u : ℝ} (hu2 : 2 ≤ u) (hu4 : u ≤ 4) :
    |3 - u| ^ 25 * |2 - u| ^ 21 * |4 - u| ^ 14 / u ^ 25 ≤ (335 / 10 ^ 23 : ℝ) := by
  rcases le_or_gt u 3 with hu3 | hu3
  · set t := 3 - u
    have h1 : |3 - u| = t := abs_of_nonneg (by linarith)
    have h2 : |2 - u| = 1 - t := by
      rw [show 2 - u = -(1 - t) by linarith, abs_neg, abs_of_nonneg (by linarith)]
    have h3 : |4 - u| = 1 + t := by
      rw [show 4 - u = 1 + t by linarith, abs_of_nonneg (by linarith)]
    have h4 : u = 3 - t := by linarith
    rw [h1, h2, h3, h4]
    exact F1_integrand_bound (by linarith) (by linarith)
  · set s := u - 3
    have h1 : |3 - u| = s := by
      rw [show 3 - u = -s by linarith, abs_neg, abs_of_nonneg (by linarith)]
    have h2 : |2 - u| = 1 + s := by
      rw [show 2 - u = -(1 + s) by linarith, abs_neg, abs_of_nonneg (by linarith)]
    have h3 : |4 - u| = 1 - s := by
      rw [show 4 - u = 1 - s by linarith, abs_of_nonneg (by linarith)]
    have h4 : u = 3 + s := by linarith
    rw [h1, h2, h3, h4]
    exact F2_integrand_bound (by linarith) (by linarith)

/-! ### Helper & Proof for `J1_J2_bound` -/

private lemma integrand_norm_le (m j : ℕ) {u : ℝ} (hu2 : 2 ≤ u) (hu4 : u ≤ 4) :
    |(3 - u) ^ (25 * m + j) * (2 - u) ^ (21 * m) * (4 - u) ^ (14 * m) / u ^ (25 * m + 1)| ≤
      (1 / 2 : ℝ) * (335 / 10 ^ 23 : ℝ) ^ m := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hrew :
      |(3 - u) ^ (25 * m + j) * (2 - u) ^ (21 * m) * (4 - u) ^ (14 * m) / u ^ (25 * m + 1)| =
      (|3 - u| ^ j * (1 / u)) *
        (|3 - u| ^ 25 * |2 - u| ^ 21 * |4 - u| ^ 14 / u ^ 25) ^ m := by
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow, abs_of_pos hu0,
      pow_add, pow_succ, div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have hune : u ≠ 0 := hu0.ne'
    field_simp <;> ring
  rw [hrew]
  have h3u : |3 - u| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h3uj : |3 - u| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) h3u
  have h1u : 1 / u ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hu2
  have hpref : |3 - u| ^ j * (1 / u) ≤ 1 / 2 := by
    calc |3 - u| ^ j * (1 / u)
        ≤ 1 * (1 / 2) := mul_le_mul h3uj h1u (by positivity) (by norm_num)
      _ = 1 / 2 := one_mul _
  have hpow :
      (|3 - u| ^ 25 * |2 - u| ^ 21 * |4 - u| ^ 14 / u ^ 25) ^ m ≤
        (335 / 10 ^ 23 : ℝ) ^ m :=
    pow_le_pow_left₀
      (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) 25)
        (pow_nonneg (abs_nonneg _) 21)) (pow_nonneg (abs_nonneg _) 14))
        (pow_nonneg hu0.le 25))
      (integrand_max_bound hu2 hu4) m
  exact mul_le_mul hpref hpow
    (pow_nonneg (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) 25)
      (pow_nonneg (abs_nonneg _) 21)) (pow_nonneg (abs_nonneg _) 14))
      (pow_nonneg hu0.le 25)) m)
    (by norm_num)

lemma J1_J2_bound (m j : ℕ) (hj : j ≤ 2) :
    |J1 (25 * m + j) (21 * m) (14 * m) (25 * m)| ≤ (1 / 2 : ℝ) * (335 / 10 ^ 23 : ℝ) ^ m ∧
    |J2 (25 * m + j) (21 * m) (14 * m) (25 * m)| ≤ (1 / 2 : ℝ) * (335 / 10 ^ 23 : ℝ) ^ m := by
  have _ := hj
  constructor
  · unfold J1
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (3 : ℝ)) (b := 4) (C := (1 / 2 : ℝ) * (335 / 10 ^ 23 : ℝ) ^ m)
      (f := fun u : ℝ =>
        (3 - u) ^ (25 * m + j) * (2 - u) ^ (21 * m) * (4 - u) ^ (14 * m) / u ^ (25 * m + 1))
      fun u hu => by
        rw [Set.uIoc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at hu
        rw [Real.norm_eq_abs]
        exact integrand_norm_le m j (by linarith [hu.1]) hu.2
    rw [Real.norm_eq_abs, show |(4 : ℝ) - 3| = 1 by norm_num, mul_one] at h1
    exact h1
  · unfold J2
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (2 : ℝ)) (b := 3) (C := (1 / 2 : ℝ) * (335 / 10 ^ 23 : ℝ) ^ m)
      (f := fun u : ℝ =>
        (3 - u) ^ (25 * m + j) * (2 - u) ^ (21 * m) * (4 - u) ^ (14 * m) / u ^ (25 * m + 1))
      fun u hu => by
        rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hu
        rw [Real.norm_eq_abs]
        exact integrand_norm_le m j hu.1.le (by linarith [hu.2])
    rw [Real.norm_eq_abs, show |(3 : ℝ) - 2| = 1 by norm_num, mul_one] at h2
    exact h2

/-! ### Helpers & Proof for `shifts_linear_indep` (Section 5) -/

/-! ============================================================================
    SECTION 5: Elementary 6-Line Proof of 3×3 Determinant Non-Vanishing
    ============================================================================ -/

/-- A product of polynomials with nonnegative coefficients that are strictly positive on `0..d1`
    and `0..d2` has strictly positive coefficients on `0..(d1 + d2)`. -/
lemma coeff_pos_of_mul_pos {P Q : ℝ[X]} {d1 d2 : ℕ}
    (hP0 : ∀ k, 0 ≤ P.coeff k) (hQ0 : ∀ k, 0 ≤ Q.coeff k)
    (hP : ∀ k ≤ d1, 0 < P.coeff k) (hQ : ∀ k ≤ d2, 0 < Q.coeff k) :
    ∀ k ≤ d1 + d2, 0 < (P * Q).coeff k := by
  intro k hk
  rw [Polynomial.coeff_mul]
  let a := min k d1
  let b := k - a
  have ha : a ≤ d1 := min_le_right k d1
  have hb : b ≤ d2 := by omega
  have hab : (a, b) ∈ Finset.antidiagonal k := by
    rw [Finset.mem_antidiagonal]
    have : a ≤ k := min_le_left k d1
    omega
  refine Finset.sum_pos' (fun x _ => mul_nonneg (hP0 x.1) (hQ0 x.2)) ?_
  exact ⟨(a, b), hab, mul_pos (hP a ha) (hQ b hb)⟩

/-- For every `a, b, c, D` with `D ≤ a + b + c`, the 3×3 matrix of `(q, r1, r2)` for shifts
    `(a + j, b, c, D)` (`j = 0, 1, 2`) is nonsingular. -/
private lemma exists_left_kernel_3x3
    (m00 m01 m02 m10 m11 m12 m20 m21 m22 u0 u1 u2 : ℝ)
    (hu : u0 ≠ 0 ∨ u1 ≠ 0 ∨ u2 ≠ 0)
    (hr0 : m00 * u0 + m01 * u1 + m02 * u2 = 0)
    (hr1 : m10 * u0 + m11 * u1 + m12 * u2 = 0)
    (hr2 : m20 * u0 + m21 * u1 + m22 * u2 = 0) :
    ∃ l0 l1 l2 : ℝ, (l0 ≠ 0 ∨ l1 ≠ 0 ∨ l2 ≠ 0) ∧
      l0 * m00 + l1 * m10 + l2 * m20 = 0 ∧
      l0 * m01 + l1 * m11 + l2 * m21 = 0 ∧
      l0 * m02 + l1 * m12 + l2 * m22 = 0 := by
  let det := m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) +
      m02 * (m10 * m21 - m11 * m20)
  have hcu0 : det * u0 = 0 := by
    dsimp only [det]
    linear_combination
      (m11 * m22 - m12 * m21) * hr0 +
      (m02 * m21 - m01 * m22) * hr1 +
      (m01 * m12 - m02 * m11) * hr2
  have hcu1 : det * u1 = 0 := by
    dsimp only [det]
    linear_combination
      (m12 * m20 - m10 * m22) * hr0 +
      (m00 * m22 - m02 * m20) * hr1 +
      (m02 * m10 - m00 * m12) * hr2
  have hcu2 : det * u2 = 0 := by
    dsimp only [det]
    linear_combination
      (m10 * m21 - m11 * m20) * hr0 +
      (m01 * m20 - m00 * m21) * hr1 +
      (m00 * m11 - m01 * m10) * hr2
  have hdet : det = 0 := by
    rcases hu with h | h | h
    · exact (mul_eq_zero.mp hcu0).resolve_right h
    · exact (mul_eq_zero.mp hcu1).resolve_right h
    · exact (mul_eq_zero.mp hcu2).resolve_right h
  -- Cross product of columns 0 and 1
  by_cases h01 : m10 * m21 - m20 * m11 ≠ 0 ∨ m20 * m01 - m00 * m21 ≠ 0 ∨ m00 * m11 - m10 * m01 ≠ 0
  · refine ⟨m10 * m21 - m20 * m11, m20 * m01 - m00 * m21, m00 * m11 - m10 * m01, h01,
      by ring, by ring, ?_⟩
    dsimp only [det] at hdet
    linear_combination hdet
  -- Cross product of columns 0 and 2
  by_cases h02 : m10 * m22 - m20 * m12 ≠ 0 ∨ m20 * m02 - m00 * m22 ≠ 0 ∨ m00 * m12 - m10 * m02 ≠ 0
  · refine ⟨m10 * m22 - m20 * m12, m20 * m02 - m00 * m22, m00 * m12 - m10 * m02, h02,
      by ring, ?_, by ring⟩
    dsimp only [det] at hdet
    linear_combination -hdet
  -- Cross product of columns 1 and 2
  by_cases h12 : m11 * m22 - m21 * m12 ≠ 0 ∨ m21 * m02 - m01 * m22 ≠ 0 ∨ m01 * m12 - m11 * m02 ≠ 0
  · refine ⟨m11 * m22 - m21 * m12, m21 * m02 - m01 * m22, m01 * m12 - m11 * m02, h12,
      ?_, by ring, by ring⟩
    dsimp only [det] at hdet
    linear_combination hdet
  -- All 2×2 minors vanish (rank ≤ 1)
  push Not at h01 h02 h12
  by_cases hm00 : m00 ≠ 0
  · refine ⟨-m10, m00, 0, Or.inr (Or.inl hm00), by ring, ?_, ?_⟩
    · linear_combination h01.2.2
    · linear_combination h02.2.2
  by_cases hm01 : m01 ≠ 0
  · refine ⟨-m11, m01, 0, Or.inr (Or.inl hm01), ?_, by ring, ?_⟩
    · linear_combination -h01.2.2
    · linear_combination h12.2.2
  by_cases hm02 : m02 ≠ 0
  · refine ⟨-m12, m02, 0, Or.inr (Or.inl hm02), ?_, ?_, by ring⟩
    · linear_combination -h02.2.2
    · linear_combination -h12.2.2
  push Not at hm00 hm01 hm02
  exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [hm00], by simp [hm01], by simp [hm02]⟩

private lemma exists_root_of_integral_mul_eq_zero {α β : ℝ} (hαβ : α < β)
    {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc α β))
    (hg : ContinuousOn g (Set.Icc α β))
    (hg_nonneg : ∀ x ∈ Set.Icc α β, 0 ≤ g x)
    (hg_pos : ∀ x ∈ Set.Ioo α β, 0 < g x)
    (hint : ∫ x in α..β, f x * g x = 0) :
    ∃ x ∈ Set.Ioo α β, f x = 0 := by
  by_contra hno
  push Not at hno
  let mid := (α + β) / 2
  have hmid : mid ∈ Set.Ioo α β := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have pos_contra : ∀ (f' : ℝ → ℝ),
      ContinuousOn f' (Set.Icc α β) →
      (∀ x ∈ Set.Ioo α β, f' x ≠ 0) →
      0 < f' mid →
      (∫ x in α..β, f' x * g x = 0) → False := by
    intro f' hf' hno' hmid_pos hint'
    have hf'_nonneg : ∀ x ∈ Set.Icc α β, 0 ≤ f' x := by
      intro x hx
      by_contra hlt
      push Not at hlt
      rcases le_total x mid with hxm | hmx
      · have hsub : Set.Icc x mid ⊆ Set.Icc α β :=
          Set.Icc_subset_Icc hx.1 hmid.2.le
        obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo hxm (hf'.mono hsub) ⟨hlt, hmid_pos⟩
        exact hno' z ⟨lt_of_le_of_lt hx.1 hz.1, lt_trans hz.2 hmid.2⟩ hfz
      · have hsub : Set.Icc mid x ⊆ Set.Icc α β :=
          Set.Icc_subset_Icc hmid.1.le hx.2
        obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo' hmx (hf'.mono hsub) ⟨hlt, hmid_pos⟩
        exact hno' z ⟨lt_trans hmid.1 hz.1, lt_of_lt_of_le hz.2 hx.2⟩ hfz
    have hpos_int : 0 < ∫ x in α..β, f' x * g x :=
      intervalIntegral.integral_pos hαβ (hf'.mul hg)
        (fun x hx => mul_nonneg (hf'_nonneg x (Set.Ioc_subset_Icc_self hx))
          (hg_nonneg x (Set.Ioc_subset_Icc_self hx)))
        ⟨mid, ⟨hmid.1.le, hmid.2.le⟩, mul_pos hmid_pos (hg_pos mid hmid)⟩
    linarith
  rcases lt_or_gt_of_ne (hno mid hmid) with hneg | hpos
  · apply pos_contra (fun x => -f x) hf.neg
      (fun x hx => neg_ne_zero.mpr (hno x hx))
      (neg_pos.mpr hneg)
    have hneg_int : ∫ x in α..β, (-f x) * g x = -(∫ x in α..β, f x * g x) := by
      simp_rw [neg_mul]
      exact intervalIntegral.integral_neg
    rw [hneg_int, hint, neg_zero]
  · exact pos_contra f hf hno hpos hint

private lemma coeff_C_add_X_pos_le_one {r : ℝ} (hr : 0 < r) :
    ∀ k ≤ 1, 0 < (C r + X : ℝ[X]).coeff k := by
  intro k hk
  interval_cases k
  · simp [hr]
  · simp

private lemma coeff_C_add_X_pow_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∀ k ≤ n, 0 < ((C r + X : ℝ[X]) ^ n).coeff k := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ n ih =>
    rw [pow_succ]
    exact coeff_pos_of_mul_pos
      (coeff_nonneg_of_pow (coeff_C_add_X_nonneg hr.le) n)
      (coeff_C_add_X_nonneg hr.le)
      ih (coeff_C_add_X_pos_le_one hr)

/-- For every `a, b, c, D` with `D ≤ a + b + c`, the 3×3 matrix of `(q, r1, r2)` for shifts
    `(a + j, b, c, D)` (`j = 0, 1, 2`) is nonsingular. -/
theorem shifts_linear_indep (a b c D : ℕ) (hD : D ≤ a + b + c)
    (u0 v1 v2 : ℤ) (huv : u0 ≠ 0 ∨ v1 ≠ 0 ∨ v2 ≠ 0) :
    ∃ j ∈ ({0, 1, 2} : Finset ℕ),
      ((Ppoly (a + j) b c).coeff D : ℚ) * u0
        + r1Rat (a + j) b c D * v1 + r2Rat (a + j) b c D * v2 ≠ 0 := by
  by_contra hall
  push Not at hall
  have hrow : ∀ j : ℕ, j ∈ ({0, 1, 2} : Finset ℕ) →
      ((Ppoly (a + j) b c).coeff D : ℝ) * (u0 : ℝ) +
      (r1Rat (a + j) b c D : ℝ) * (v1 : ℝ) +
      (r2Rat (a + j) b c D : ℝ) * (v2 : ℝ) = 0 := by
    intro j hj
    have hq := hall j hj
    have hcast :
        ((((Ppoly (a + j) b c).coeff D : ℚ) * (u0 : ℚ) +
          r1Rat (a + j) b c D * (v1 : ℚ) +
          r2Rat (a + j) b c D * (v2 : ℚ) : ℚ) : ℝ) = 0 := by
      rw [hq, Rat.cast_zero]
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_intCast] using hcast
  have huvR : (u0 : ℝ) ≠ 0 ∨ (v1 : ℝ) ≠ 0 ∨ (v2 : ℝ) ≠ 0 := by
    rcases huv with h | h | h
    · exact Or.inl (Int.cast_ne_zero.mpr h)
    · exact Or.inr (Or.inl (Int.cast_ne_zero.mpr h))
    · exact Or.inr (Or.inr (Int.cast_ne_zero.mpr h))
  obtain ⟨l0, l1, l2, hl_ne, hl_q, hl_r1, hl_r2⟩ := exists_left_kernel_3x3
    ((Ppoly (a + 0) b c).coeff D : ℝ) (r1Rat (a + 0) b c D : ℝ) (r2Rat (a + 0) b c D : ℝ)
    ((Ppoly (a + 1) b c).coeff D : ℝ) (r1Rat (a + 1) b c D : ℝ) (r2Rat (a + 1) b c D : ℝ)
    ((Ppoly (a + 2) b c).coeff D : ℝ) (r1Rat (a + 2) b c D : ℝ) (r2Rat (a + 2) b c D : ℝ)
    (u0 : ℝ) (v1 : ℝ) (v2 : ℝ) huvR
    (hrow 0 (by decide)) (hrow 1 (by decide)) (hrow 2 (by decide))
  have hl_J1 :
      l0 * J1 (a + 0) b c D + l1 * J1 (a + 1) b c D + l2 * J1 (a + 2) b c D = 0 := by
    rw [J1_eq, J1_eq, J1_eq]
    linear_combination Real.log (4 / 3) * hl_q - hl_r1
  have hl_J2 :
      l0 * J2 (a + 0) b c D + l1 * J2 (a + 1) b c D + l2 * J2 (a + 2) b c D = 0 := by
    rw [J2_eq, J2_eq, J2_eq]
    linear_combination Real.log (3 / 2) * hl_q - hl_r2
  let Q : ℝ[X] := C l0 + C l1 * (C 3 - X) + C l2 * (C 3 - X) ^ 2
  let qf : ℝ → ℝ := fun u => l0 + l1 * (3 - u) + l2 * (3 - u) ^ 2
  let w : ℕ → ℝ → ℝ := fun k u => (3 - u) ^ k * (2 - u) ^ b * (4 - u) ^ c / u ^ (D + 1)
  have hw_cont : ∀ k (α β : ℝ), 0 < α → ContinuousOn (w k) (Set.Icc α β) := fun k α β hα => by
    have hnum : ContinuousOn (fun u : ℝ => (3 - u) ^ k * (2 - u) ^ b * (4 - u) ^ c) (Set.Icc α β) :=
      (((continuousOn_const.sub continuousOn_id).pow k).mul
        ((continuousOn_const.sub continuousOn_id).pow b)).mul
        ((continuousOn_const.sub continuousOn_id).pow c)
    have hden : ContinuousOn (fun u : ℝ => u ^ (D + 1)) (Set.Icc α β) :=
      continuousOn_id.pow (D + 1)
    exact hnum.div₀ hden fun u hu => pow_ne_zero (D + 1) (by linarith [hu.1])
  have hqf_cont : ∀ α β : ℝ, ContinuousOn qf (Set.Icc α β) := fun α β =>
    (continuousOn_const.add
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).add
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))
  have hqf_mul_w : ∀ u : ℝ,
      qf u * w a u = l0 * w (a + 0) u + l1 * w (a + 1) u + l2 * w (a + 2) u := by
    intro u
    simp only [qf, w, Nat.add_zero, pow_succ]
    ring
  -- Vanishing of ∫_3^4 qf(u) * w(a, u) du
  have hint_J1 : ∫ u in (3 : ℝ)..4, qf u * w a u = 0 := by
    have hi0 : IntervalIntegrable (fun u => l0 * w (a + 0) u) MeasureTheory.volume 3 4 :=
      (continuousOn_const.mul (hw_cont (a + 0) 3 4 (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have hi1 : IntervalIntegrable (fun u => l1 * w (a + 1) u) MeasureTheory.volume 3 4 :=
      (continuousOn_const.mul (hw_cont (a + 1) 3 4 (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun u => l2 * w (a + 2) u) MeasureTheory.volume 3 4 :=
      (continuousOn_const.mul (hw_cont (a + 2) 3 4 (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    simp_rw [hqf_mul_w]
    rw [intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    exact hl_J1
  -- Vanishing of ∫_2^3 qf(u) * w(a, u) du
  have hint_J2 : ∫ u in (2 : ℝ)..3, qf u * w a u = 0 := by
    have hi0 : IntervalIntegrable (fun u => l0 * w (a + 0) u) MeasureTheory.volume 2 3 :=
      (continuousOn_const.mul (hw_cont (a + 0) 2 3 (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have hi1 : IntervalIntegrable (fun u => l1 * w (a + 1) u) MeasureTheory.volume 2 3 :=
      (continuousOn_const.mul (hw_cont (a + 1) 2 3 (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun u => l2 * w (a + 2) u) MeasureTheory.volume 2 3 :=
      (continuousOn_const.mul (hw_cont (a + 2) 2 3 (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    simp_rw [hqf_mul_w]
    rw [intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    exact hl_J2
  -- Root u1 ∈ (3, 4)
  have hu1_ex : ∃ u1 ∈ Set.Ioo (3 : ℝ) 4, qf u1 = 0 := by
    let g1 : ℝ → ℝ := fun u => (-1 : ℝ) ^ (a + b) * w a u
    have hg1_eq : ∀ u : ℝ, g1 u = (u - 3) ^ a * (u - 2) ^ b * (4 - u) ^ c / u ^ (D + 1) := by
      intro u
      simp only [g1, w]
      rw [show u - 3 = (-1 : ℝ) * (3 - u) by ring, show u - 2 = (-1 : ℝ) * (2 - u) by ring,
        mul_pow, mul_pow, pow_add]
      ring
    have hg1_cont : ContinuousOn g1 (Set.Icc 3 4) :=
      continuousOn_const.mul (hw_cont a 3 4 (by norm_num))
    apply exists_root_of_integral_mul_eq_zero (g := g1) (by norm_num : (3 : ℝ) < 4)
      (hqf_cont 3 4) hg1_cont
    · intro u ⟨hu3, hu4⟩
      rw [hg1_eq u]
      exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) a)
        (pow_nonneg (by linarith) b)) (pow_nonneg (by linarith) c))
        (pow_nonneg (by linarith) (D + 1))
    · intro u ⟨hu3, hu4⟩
      rw [hg1_eq u]
      exact div_pos (mul_pos (mul_pos (pow_pos (by linarith) a)
        (pow_pos (by linarith) b)) (pow_pos (by linarith) c))
        (pow_pos (by linarith) (D + 1))
    · have hpull : ∫ u in (3 : ℝ)..4, qf u * g1 u =
          (-1 : ℝ) ^ (a + b) * ∫ u in (3 : ℝ)..4, qf u * w a u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        simp only [g1]; ring
      rw [hpull, hint_J1, mul_zero]
  -- Root u2 ∈ (2, 3)
  have hu2_ex : ∃ u2 ∈ Set.Ioo (2 : ℝ) 3, qf u2 = 0 := by
    let g2 : ℝ → ℝ := fun u => (-1 : ℝ) ^ b * w a u
    have hg2_eq : ∀ u : ℝ, g2 u = (3 - u) ^ a * (u - 2) ^ b * (4 - u) ^ c / u ^ (D + 1) := by
      intro u
      simp only [g2, w]
      rw [show u - 2 = (-1 : ℝ) * (2 - u) by ring, mul_pow]
      ring
    have hg2_cont : ContinuousOn g2 (Set.Icc 2 3) :=
      continuousOn_const.mul (hw_cont a 2 3 (by norm_num))
    apply exists_root_of_integral_mul_eq_zero (g := g2) (by norm_num : (2 : ℝ) < 3)
      (hqf_cont 2 3) hg2_cont
    · intro u ⟨hu2, hu3⟩
      rw [hg2_eq u]
      exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) a)
        (pow_nonneg (by linarith) b)) (pow_nonneg (by linarith) c))
        (pow_nonneg (by linarith) (D + 1))
    · intro u ⟨hu2, hu3⟩
      rw [hg2_eq u]
      exact div_pos (mul_pos (mul_pos (pow_pos (by linarith) a)
        (pow_pos (by linarith) b)) (pow_pos (by linarith) c))
        (pow_pos (by linarith) (D + 1))
    · have hpull : ∫ u in (2 : ℝ)..3, qf u * g2 u =
          (-1 : ℝ) ^ b * ∫ u in (2 : ℝ)..3, qf u * w a u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        simp only [g2]; ring
      rw [hpull, hint_J2, mul_zero]
  obtain ⟨u1, ⟨hu1_lo, hu1_hi⟩, hqu1⟩ := hu1_ex
  obtain ⟨u2, ⟨hu2_lo, hu2_hi⟩, hqu2⟩ := hu2_ex
  have hu21_ne : u2 - u1 ≠ 0 := by linarith
  have hl2_ne : l2 ≠ 0 := by
    intro hl2_zero
    have h1 : l0 + l1 * (3 - u1) = 0 := by
      simp only [qf, hl2_zero, zero_mul, add_zero] at hqu1; exact hqu1
    have h2 : l0 + l1 * (3 - u2) = 0 := by
      simp only [qf, hl2_zero, zero_mul, add_zero] at hqu2; exact hqu2
    have hdiff : l1 * (u2 - u1) = 0 := by linear_combination h1 - h2
    have hl1_zero : l1 = 0 := (mul_eq_zero.mp hdiff).resolve_right hu21_ne
    have hl0_zero : l0 = 0 := by rw [hl1_zero, zero_mul, add_zero] at h1; exact h1
    rcases hl_ne with h | h | h
    · exact h hl0_zero
    · exact h hl1_zero
    · exact h hl2_zero
  -- Factor `Q = C l2 * (X - C u1) * (X - C u2)`
  have hc1 : l1 + l2 * (6 - u1 - u2) = 0 := by
    have hdiff : (u2 - u1) * (l1 + l2 * (6 - u1 - u2)) = 0 := by
      simp only [qf] at hqu1 hqu2
      linear_combination hqu1 - hqu2
    exact (mul_eq_zero.mp hdiff).resolve_left hu21_ne
  have hc0 : l0 + 3 * l1 + 9 * l2 = l2 * u1 * u2 := by
    simp only [qf] at hqu1
    linear_combination hqu1 + u1 * hc1
  have hQ_fac : Q = C l2 * (X - C u1) * (X - C u2) := by
    have h1 : Q = C (l0 + 3 * l1 + 9 * l2) + C (-l1 - 6 * l2) * X + C l2 * X ^ 2 := by
      simp only [Q, map_add, map_mul, map_neg, map_sub, map_ofNat]
      ring
    have h2 : C l2 * (X - C u1) * (X - C u2) =
        C (l2 * u1 * u2) + C (-l2 * (u1 + u2)) * X + C l2 * X ^ 2 := by
      simp only [map_add, map_mul, map_neg]
      ring
    rw [h1, h2, hc0, show -l1 - 6 * l2 = -l2 * (u1 + u2) by linarith]
  -- Evaluate `(Q * P_ℝ).coeff D = 0` vs `((Q * P_ℝ).comp (-X)).coeff D ≠ 0`
  let PR : ℝ[X] := (Ppoly a b c).map (Int.castRingHom ℝ)
  have hshift_map : ∀ j : ℕ,
      (C 3 - X : ℝ[X]) ^ j * PR = (Ppoly (a + j) b c).map (Int.castRingHom ℝ) := by
    intro j
    have hZ : Ppoly (a + j) b c = (C 3 - X) ^ j * Ppoly a b c := by
      unfold Ppoly; rw [pow_add]; ring
    rw [hZ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_X]
    simp only [PR, Int.coe_castRingHom, Int.cast_ofNat]
  have hQP_coeff0 : (Q * PR).coeff D = 0 := by
    have hQP : Q * PR =
        C l0 * ((Ppoly (a + 0) b c).map (Int.castRingHom ℝ)) +
        C l1 * ((Ppoly (a + 1) b c).map (Int.castRingHom ℝ)) +
        C l2 * ((Ppoly (a + 2) b c).map (Int.castRingHom ℝ)) := by
      rw [← hshift_map 0, ← hshift_map 1, ← hshift_map 2]
      simp only [Q, pow_zero, one_mul, pow_one]
      ring
    rw [hQP, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map,
      Int.coe_castRingHom]
    exact hl_q
  let R : ℝ[X] :=
    (C u1 + X) * (C u2 + X) * (C 3 + X) ^ a * (C 2 + X) ^ b * (C 4 + X) ^ c
  have hcomp_eq : (Q * PR).comp (-X) = C l2 * R := by
    rw [hQ_fac, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.sub_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_comp]
    have hPR_comp : PR.comp (-X) = (C 3 + X) ^ a * (C 2 + X) ^ b * (C 4 + X) ^ c := by
      simp only [PR, Ppoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom, Int.cast_ofNat,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.C_comp, Polynomial.X_comp, sub_neg_eq_add]
    rw [hPR_comp]
    simp only [R]
    ring
  have hR_pos : 0 < R.coeff D := by
    have hu1_pos : (0 : ℝ) < u1 := by linarith
    have hu2_pos : (0 : ℝ) < u2 := by linarith
    have h12_nn : ∀ k, 0 ≤ ((C u1 + X) * (C u2 + X) : ℝ[X]).coeff k :=
      coeff_nonneg_of_mul (coeff_C_add_X_nonneg hu1_pos.le) (coeff_C_add_X_nonneg hu2_pos.le)
    have h12_pos : ∀ k ≤ 1 + 1, 0 < ((C u1 + X) * (C u2 + X) : ℝ[X]).coeff k :=
      coeff_pos_of_mul_pos
        (coeff_C_add_X_nonneg hu1_pos.le) (coeff_C_add_X_nonneg hu2_pos.le)
        (coeff_C_add_X_pos_le_one hu1_pos) (coeff_C_add_X_pos_le_one hu2_pos)
    have ha_nn : ∀ k, 0 ≤ ((C 3 + X : ℝ[X]) ^ a).coeff k :=
      coeff_nonneg_of_pow (coeff_C_add_X_nonneg (by norm_num : (0 : ℝ) ≤ 3)) a
    have hb_nn : ∀ k, 0 ≤ ((C 2 + X : ℝ[X]) ^ b).coeff k :=
      coeff_nonneg_of_pow (coeff_C_add_X_nonneg (by norm_num : (0 : ℝ) ≤ 2)) b
    have hc_nn : ∀ k, 0 ≤ ((C 4 + X : ℝ[X]) ^ c).coeff k :=
      coeff_nonneg_of_pow (coeff_C_add_X_nonneg (by norm_num : (0 : ℝ) ≤ 4)) c
    have h12a_nn := coeff_nonneg_of_mul h12_nn ha_nn
    have h12a_pos := coeff_pos_of_mul_pos h12_nn ha_nn h12_pos
      (coeff_C_add_X_pow_pos (by norm_num : (0 : ℝ) < 3) a)
    have h12ab_nn := coeff_nonneg_of_mul h12a_nn hb_nn
    have h12ab_pos := coeff_pos_of_mul_pos h12a_nn hb_nn h12a_pos
      (coeff_C_add_X_pow_pos (by norm_num : (0 : ℝ) < 2) b)
    have hR_all := coeff_pos_of_mul_pos h12ab_nn hc_nn h12ab_pos
      (coeff_C_add_X_pow_pos (by norm_num : (0 : ℝ) < 4) c)
    exact hR_all D (by omega)
  have hzero : l2 * R.coeff D = 0 := by
    have h1 : ((Q * PR).comp (-X)).coeff D = 0 := by
      rw [coeff_comp_neg_X, hQP_coeff0, mul_zero]
    rw [hcomp_eq, Polynomial.coeff_C_mul] at h1
    exact h1
  exact mul_ne_zero hl2_ne hR_pos.ne' hzero

/-!
Drop-in replacement for Section 6 (`large_range_S0035`) of `S0035_draft.lean`,
to be placed inside `namespace Collatz.P.S0035Aux` (where `open Real Finset Polynomial`
and `open Chebyshev` are already in scope).

Uses ONLY declarations already in `S0035_draft.lean` and its existing imports:
`psi_sylv210_bounds`, `Chebyshev.psi_eq_log_lcmUpto`, `J1_eq`, `J2_eq`,
`Delta`, `Delta_mul_r1_int`, `Delta_mul_r2_int`, `coeff_Ppoly_bound`, `J1_J2_bound`,
`shifts_linear_indep`, `log2_bounds_5`, `log3_bounds_5`, `log5_bounds_5`, `log7_bounds_5`.
Zero `sorry`, zero `native_decide`, zero `(10 : ℝ) ^ 106` real-power reduction.
-/

private def D106_S0035 : ℕ := 10 ^ 106

private lemma D106_S0035_pos : 0 < D106_S0035 :=
  Nat.pow_pos (by decide : 0 < 10)

private lemma log_nat_pow_S0035 (a n : ℕ) :
    Real.log ((a ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log (a : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow]

private lemma log_M_bound_S0035 :
    Real.log (335 / 10 ^ 23 : ℝ) ≤ -(4714201 / 100000 : ℝ) := by
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ 23 := pow_pos (by norm_num : (0 : ℝ) < 10) 23
  have hM_pos : (0 : ℝ) < (335 / 10 ^ 23 : ℝ) := div_pos (by norm_num : (0 : ℝ) < 335) h10_pos
  have h2_19_pos : (0 : ℝ) < (2 : ℝ) ^ 19 := pow_pos (by norm_num : (0 : ℝ) < 2) 19
  have h5_23_pos : (0 : ℝ) < (5 : ℝ) ^ 23 := pow_pos (by norm_num : (0 : ℝ) < 5) 23
  have hle : (335 / 10 ^ 23 : ℝ) ≤ ((3 : ℝ) * 7) / ((2 : ℝ) ^ 19 * (5 : ℝ) ^ 23) := by
    have h10_eq : (10 : ℝ) ^ 23 = (2 : ℝ) ^ 4 * ((2 : ℝ) ^ 19 * (5 : ℝ) ^ 23) := by
      have h2_23 : (2 : ℝ) ^ 23 = (2 : ℝ) ^ 4 * (2 : ℝ) ^ 19 := by rw [← pow_add]
      rw [show (10 : ℝ) = 2 * 5 by norm_num, mul_pow, h2_23]
      exact mul_assoc _ _ _
    have h336 : ((3 : ℝ) * 7) / ((2 : ℝ) ^ 19 * (5 : ℝ) ^ 23) = (336 : ℝ) / (10 : ℝ) ^ 23 := by
      rw [h10_eq, show (336 : ℝ) = (2 : ℝ) ^ 4 * ((3 : ℝ) * 7) by norm_num,
        mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ^ 4 ≠ 0)]
    rw [h336]
    exact div_le_div_of_nonneg_right (by norm_num : (335 : ℝ) ≤ 336) h10_pos.le
  have h1 : Real.log (335 / 10 ^ 23 : ℝ) ≤
      Real.log (((3 : ℝ) * 7) / ((2 : ℝ) ^ 19 * (5 : ℝ) ^ 23)) :=
    Real.log_le_log hM_pos hle
  rw [Real.log_div (by norm_num : (3 : ℝ) * 7 ≠ 0) (mul_pos h2_19_pos h5_23_pos).ne',
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0),
    Real.log_mul h2_19_pos.ne' h5_23_pos.ne',
    Real.log_pow, Real.log_pow] at h1
  simp only [Nat.cast_ofNat] at h1
  linarith [log2_bounds_5.1, log3_bounds_5.2, log5_bounds_5.1, log7_bounds_5.2]

private lemma log_Q_bound_S0035 :
    Real.log ((5 : ℝ) ^ 25 * (2 : ℝ) ^ 31 * (3 : ℝ) ^ 14) ≤
      25 * (160944 / 100000 : ℝ) + 31 * (69315 / 100000 : ℝ) + 14 * (109862 / 100000 : ℝ) := by
  have h5_pos : (0 : ℝ) < (5 : ℝ) ^ 25 := pow_pos (by norm_num : (0 : ℝ) < 5) 25
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ 31 := pow_pos (by norm_num : (0 : ℝ) < 2) 31
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ 14 := pow_pos (by norm_num : (0 : ℝ) < 3) 14
  rw [Real.log_mul (mul_pos h5_pos h2_pos).ne' h3_pos.ne',
    Real.log_mul h5_pos.ne' h2_pos.ne',
    Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [Nat.cast_ofNat]
  linarith [log5_bounds_5.2, log2_bounds_5.2, log3_bounds_5.2]

private lemma log_Delta_bound_S0035 (m : ℕ) :
    Real.log (Delta m : ℝ) ≤
      (m : ℝ) * (69315 / 100000 : ℝ) + (1066 / 1000 : ℝ) * (35 * (m : ℝ) + 2) := by
  have h1 : (Delta m : ℝ) = (2 : ℝ) ^ m * (Nat.lcmUpto (35 * m + 2) : ℝ) := by
    rw [Delta, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num : (0 : ℝ) < 2) m
  have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto (35 * m + 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.lcmUpto_pos (35 * m + 2))
  rw [h1, Real.log_mul h2m_pos.ne' hlcm_pos.ne', Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto]
  have hpsi := (psi_sylv210_bounds ((35 * m + 2 : ℕ) : ℝ) (Nat.cast_nonneg _)).2
  have hcast : ((35 * m + 2 : ℕ) : ℝ) = 35 * (m : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hpsi ⊢
  have hm_l2 : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * (69315 / 100000 : ℝ) :=
    mul_le_mul_of_nonneg_left log2_bounds_5.2.le (Nat.cast_nonneg m)
  linarith [hm_l2, hpsi]

private lemma log_50_bound_S0035 :
    Real.log 50 ≤ (69315 / 100000 : ℝ) + 2 * (160944 / 100000 : ℝ) := by
  rw [show (50 : ℝ) = 2 * (5 : ℝ) ^ 2 by norm_num,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ^ 2 ≠ 0),
    Real.log_pow]
  simp only [Nat.cast_ofNat]
  linarith [log2_bounds_5.2, log5_bounds_5.2]

lemma large_range_S0035 {u0 u1 u2 : ℤ} (hH : (10 ^ 106 : ℤ) ≤ max |u1| |u2|) :
    (((max |u1| |u2| : ℤ) : ℝ) ^ (-(133 / 10 : ℝ))) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  set H : ℤ := max |u1| |u2|
  set v1 : ℤ := u1 + u2
  set v2 : ℤ := u1 + 2 * u2
  set Λ : ℝ := (u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3
  -- Extract `1 ≤ H` and `106 * (log 2 + log 5) ≤ log H` without reducing `10 ^ 106`, then clear `hH`.
  have h10_106_ge1 : (1 : ℤ) ≤ (10 ^ 106 : ℤ) := one_le_pow₀ (by decide : (1 : ℤ) ≤ 10)
  have hH1 : (1 : ℤ) ≤ H := h10_106_ge1.trans hH
  have hH_pos : (0 : ℝ) < (H : ℝ) :=
    Int.cast_pos.mpr (lt_of_lt_of_le (by decide : (0 : ℤ) < 1) hH1)
  have hlogH_lb : 106 * (69314 / 100000 + 160943 / 100000 : ℝ) < Real.log (H : ℝ) := by
    have hD106_eq : ((D106_S0035 : ℕ) : ℤ) = (10 ^ 106 : ℤ) := by
      rw [D106_S0035, Nat.cast_pow, Nat.cast_ofNat]
    have hD106_le_H_int : ((D106_S0035 : ℕ) : ℤ) ≤ H := by
      rw [hD106_eq]
      exact hH
    have hD106_le_H : ((D106_S0035 : ℕ) : ℝ) ≤ (H : ℝ) := by
      have h' : (((D106_S0035 : ℕ) : ℤ) : ℝ) ≤ (H : ℝ) := Int.cast_le.mpr hD106_le_H_int
      simpa only [Int.cast_natCast] using h'
    have hD106_pos : (0 : ℝ) < ((D106_S0035 : ℕ) : ℝ) := Nat.cast_pos.mpr D106_S0035_pos
    have hlog_D106 : Real.log ((D106_S0035 : ℕ) : ℝ) = 106 * (Real.log 2 + Real.log 5) := by
      have h1 : Real.log ((D106_S0035 : ℕ) : ℝ) =
          ((106 : ℕ) : ℝ) * Real.log ((10 : ℕ) : ℝ) :=
        log_nat_pow_S0035 10 106
      have h10 : Real.log ((10 : ℕ) : ℝ) = Real.log 2 + Real.log 5 := by
        rw [show ((10 : ℕ) : ℝ) = (2 : ℝ) * 5 by norm_num,
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
      rw [h1, h10, Nat.cast_ofNat]
    have hmono : Real.log ((D106_S0035 : ℕ) : ℝ) ≤ Real.log (H : ℝ) :=
      Real.log_le_log hD106_pos hD106_le_H
    linarith [hmono, hlog_D106, log2_bounds_5.1, log5_bounds_5.1]
  clear hH h10_106_ge1
  -- Basis change to `log(4/3)` and `log(3/2)`:
  --   `u0 + u1 log 2 + u2 log 3 = u0 + (u1 + u2) log(4/3) + (u1 + 2*u2) log(3/2)`.
  have hbasis : Λ = (u0 : ℝ) + (v1 : ℝ) * Real.log (4 / 3) + (v2 : ℝ) * Real.log (3 / 2) := by
    have hl2 : Real.log 2 = Real.log (4 / 3) + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num : (4 / 3 : ℝ) ≠ 0) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      norm_num
    have hl3 : Real.log 3 = Real.log (4 / 3) + 2 * Real.log (3 / 2) := by
      have h94 : Real.log (3 / 2) + Real.log (3 / 2) = Real.log (9 / 4) := by
        rw [← Real.log_mul (by norm_num : (3 / 2 : ℝ) ≠ 0) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
        norm_num
      have h3 : Real.log (4 / 3) + Real.log (9 / 4) = Real.log 3 := by
        rw [← Real.log_mul (by norm_num : (4 / 3 : ℝ) ≠ 0) (by norm_num : (9 / 4 : ℝ) ≠ 0)]
        norm_num
      linarith
    have hv1_cast : (v1 : ℝ) = (u1 : ℝ) + (u2 : ℝ) := by dsimp only [v1]; push_cast; ring
    have hv2_cast : (v2 : ℝ) = (u1 : ℝ) + 2 * (u2 : ℝ) := by dsimp only [v2]; push_cast; ring
    dsimp only [Λ]
    rw [hv1_cast, hv2_cast, hl2, hl3]
    ring
  have huv : u0 ≠ 0 ∨ v1 ≠ 0 ∨ v2 ≠ 0 := by
    by_contra hall
    push_neg at hall
    rcases hall with ⟨_, hv1, hv2⟩
    dsimp only [v1, v2] at hv1 hv2
    have hu1 : u1 = 0 := by linarith
    have hu2 : u2 = 0 := by linarith
    have hH0 : H = 0 := by simp [H, hu1, hu2]
    linarith [hH1, hH0]
  have hv_sum : |(v1 : ℝ)| + |(v2 : ℝ)| ≤ 5 * (H : ℝ) := by
    have hu1H : |u1| ≤ H := le_max_left |u1| |u2|
    have hu2H : |u2| ≤ H := le_max_right |u1| |u2|
    have hv1_le : |v1| ≤ 2 * H := by
      have h1 : |u1 + u2| ≤ |u1| + |u2| := abs_add_le u1 u2
      change |u1 + u2| ≤ 2 * H
      linarith
    have hv2_le : |v2| ≤ 3 * H := by
      have h1 : |u1 + 2 * u2| ≤ |u1| + |2 * u2| := abs_add_le u1 (2 * u2)
      have h2 : |2 * u2| = 2 * |u2| := by
        rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
      change |u1 + 2 * u2| ≤ 3 * H
      linarith
    have hv1_r : |(v1 : ℝ)| ≤ 2 * (H : ℝ) := by exact_mod_cast hv1_le
    have hv2_r : |(v2 : ℝ)| ≤ 3 * (H : ℝ) := by exact_mod_cast hv2_le
    linarith
  -- Choose `m = ⌊(log H + cf) / β⌋₊ + 1 ≥ 28`, where:
  --   `β = 456943 / 50000 = -(l2_hi + 35 * (1066/1000) + lM_hi)`,
  --   `cf = 11692 / 3125 = l5_hi + 2 * (1066/1000)`.
  let β : ℝ := 456943 / 50000
  let cf : ℝ := 11692 / 3125
  have hβ_pos : (0 : ℝ) < β := by norm_num [β]
  let m : ℕ := ⌊(Real.log (H : ℝ) + cf) / β⌋₊ + 1
  have h27 : (27 : ℝ) ≤ (Real.log (H : ℝ) + cf) / β := by
    rw [le_div_iff₀ hβ_pos]
    dsimp only [β, cf]
    linarith [hlogH_lb]
  have hm_ge : 28 ≤ m := by
    have hfl : 27 ≤ ⌊(Real.log (H : ℝ) + cf) / β⌋₊ :=
      Nat.le_floor (by simpa only [Nat.cast_ofNat] using h27)
    exact Nat.succ_le_succ hfl
  have hm_ge_r : (28 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hlogH_upper : Real.log (H : ℝ) + cf < β * (m : ℝ) := by
    have hlt : (Real.log (H : ℝ) + cf) / β < (m : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((Real.log (H : ℝ) + cf) / β)
      have hm_cast : (m : ℝ) = (⌊(Real.log (H : ℝ) + cf) / β⌋₊ : ℝ) + 1 := by
        dsimp only [m]; push_cast; rfl
      rw [hm_cast]
      exact h1
    have hmul := (div_lt_iff₀ hβ_pos).mp hlt
    rw [mul_comm] at hmul
    exact hmul
  have hlogH_lower : β * ((m : ℝ) - 1) ≤ Real.log (H : ℝ) + cf := by
    have hnn : (0 : ℝ) ≤ (Real.log (H : ℝ) + cf) / β := by linarith [h27]
    have hle : (m : ℝ) - 1 ≤ (Real.log (H : ℝ) + cf) / β := by
      have h1 := Nat.floor_le hnn
      have hm_cast : (m : ℝ) - 1 = (⌊(Real.log (H : ℝ) + cf) / β⌋₊ : ℝ) := by
        dsimp only [m]; push_cast; ring
      rw [hm_cast]
      exact h1
    have hmul := (le_div_iff₀ hβ_pos).mp hle
    rw [mul_comm] at hmul
    exact hmul
  -- Pick shift `j ∈ {0, 1, 2}` with nonvanishing linear form and clear denominators by `Delta m`.
  have hD_le : 25 * m ≤ 25 * m + 21 * m + 14 * m :=
    (Nat.le_add_right (25 * m) (21 * m)).trans (Nat.le_add_right _ (14 * m))
  obtain ⟨j, hj_mem, hj_nz⟩ :=
    shifts_linear_indep (25 * m) (21 * m) (14 * m) (25 * m) hD_le u0 v1 v2 huv
  have hj : j ≤ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
    rcases hj_mem with rfl | rfl | rfl <;> decide
  obtain ⟨p1, hp1⟩ := Delta_mul_r1_int m j hj
  obtain ⟨p2, hp2⟩ := Delta_mul_r2_int m j hj
  let γ : ℤ := (Ppoly (25 * m + j) (21 * m) (14 * m)).coeff (25 * m)
  let N : ℤ := ((Delta m : ℤ) * γ) * u0 + p1 * v1 + p2 * v2
  have hDelta_pos_nat : 0 < Delta m :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.lcmUpto_pos (35 * m + 2))
  have hDelta_pos : (0 : ℝ) < (Delta m : ℝ) := Nat.cast_pos.mpr hDelta_pos_nat
  have hN_ge1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have hN_q : (N : ℚ) = (Delta m : ℚ) *
        ((γ : ℚ) * (u0 : ℚ) + r1Rat (25 * m + j) (21 * m) (14 * m) (25 * m) * (v1 : ℚ) +
          r2Rat (25 * m + j) (21 * m) (14 * m) (25 * m) * (v2 : ℚ)) := by
      dsimp only [N]
      push_cast
      rw [← hp1, ← hp2]
      ring
    have hN_ne : N ≠ 0 := by
      intro hN0
      have hq0 : (N : ℚ) = 0 := by exact_mod_cast hN0
      rw [hN_q] at hq0
      have hD_ne : (Delta m : ℚ) ≠ 0 := by exact_mod_cast hDelta_pos_nat.ne'
      exact hj_nz ((mul_eq_zero.mp hq0).resolve_left hD_ne)
    have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
    exact_mod_cast h1
  have hp1_r : (p1 : ℝ) = (Delta m : ℝ) * (r1Rat (25 * m + j) (21 * m) (14 * m) (25 * m) : ℝ) := by
    have h' := congrArg (fun q : ℚ => (q : ℝ)) hp1
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using h'.symm
  have hp2_r : (p2 : ℝ) = (Delta m : ℝ) * (r2Rat (25 * m + j) (21 * m) (14 * m) (25 * m) : ℝ) := by
    have h' := congrArg (fun q : ℚ => (q : ℝ)) hp2
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using h'.symm
  have hJ1 := J1_eq (25 * m + j) (21 * m) (14 * m) (25 * m)
  have hJ2 := J2_eq (25 * m + j) (21 * m) (14 * m) (25 * m)
  have hN_id : (N : ℝ) =
      (Delta m : ℝ) * (γ : ℝ) * Λ -
      (v1 : ℝ) * ((Delta m : ℝ) * J1 (25 * m + j) (21 * m) (14 * m) (25 * m)) -
      (v2 : ℝ) * ((Delta m : ℝ) * J2 (25 * m + j) (21 * m) (14 * m) (25 * m)) := by
    have hN_cast : (N : ℝ) =
        (Delta m : ℝ) * (γ : ℝ) * (u0 : ℝ) + (p1 : ℝ) * (v1 : ℝ) + (p2 : ℝ) * (v2 : ℝ) := by
      dsimp only [N]; push_cast; ring
    rw [hN_cast, hp1_r, hp2_r, hbasis]
    change _ = (γ : ℝ) * Real.log (4 / 3) - _ at hJ1
    change _ = (γ : ℝ) * Real.log (3 / 2) - _ at hJ2
    linear_combination (v1 : ℝ) * (Delta m : ℝ) * hJ1 + (v2 : ℝ) * (Delta m : ℝ) * hJ2
  -- Show the integral remainder `|v1| * Delta m * |J1| + |v2| * Delta m * |J2| ≤ 1/2`.
  have hM_pos : (0 : ℝ) < (335 / 10 ^ 23 : ℝ) :=
    div_pos (by norm_num : (0 : ℝ) < 335) (pow_pos (by norm_num : (0 : ℝ) < 10) 23)
  have hprod_le1 : 5 * (H : ℝ) * (Delta m : ℝ) * (335 / 10 ^ 23 : ℝ) ^ m ≤ 1 := by
    have hprod_pos : (0 : ℝ) < 5 * (H : ℝ) * (Delta m : ℝ) * (335 / 10 ^ 23 : ℝ) ^ m :=
      mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5) hH_pos) hDelta_pos) (pow_pos hM_pos m)
    have hlog_le : Real.log (5 * (H : ℝ) * (Delta m : ℝ) * (335 / 10 ^ 23 : ℝ) ^ m) ≤ 0 := by
      rw [Real.log_mul (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5) hH_pos) hDelta_pos).ne'
            (pow_pos hM_pos m).ne',
          Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 5) hH_pos).ne' hDelta_pos.ne',
          Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) hH_pos.ne',
          Real.log_pow]
      have hD := log_Delta_bound_S0035 m
      have hM := mul_le_mul_of_nonneg_left log_M_bound_S0035 (Nat.cast_nonneg m)
      have h5 := log5_bounds_5.2
      dsimp only [β, cf] at hlogH_upper
      linarith [hD, hM, h5, hlogH_upper]
    rw [← Real.exp_log hprod_pos, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr hlog_le
  have hJ := J1_J2_bound m j hj
  have herr_le :
      |(v1 : ℝ) * ((Delta m : ℝ) * J1 (25 * m + j) (21 * m) (14 * m) (25 * m))| +
      |(v2 : ℝ) * ((Delta m : ℝ) * J2 (25 * m + j) (21 * m) (14 * m) (25 * m))| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hDelta_pos]
    let F : ℝ := (Delta m : ℝ) * ((1 / 2 : ℝ) * (335 / 10 ^ 23 : ℝ) ^ m)
    have hF_nn : 0 ≤ F :=
      mul_nonneg hDelta_pos.le (mul_nonneg (by norm_num) (pow_nonneg hM_pos.le m))
    have h1 : |(v1 : ℝ)| * ((Delta m : ℝ) * |J1 (25 * m + j) (21 * m) (14 * m) (25 * m)|) ≤
        |(v1 : ℝ)| * F :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ.1 hDelta_pos.le) (abs_nonneg _)
    have h2 : |(v2 : ℝ)| * ((Delta m : ℝ) * |J2 (25 * m + j) (21 * m) (14 * m) (25 * m)|) ≤
        |(v2 : ℝ)| * F :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ.2 hDelta_pos.le) (abs_nonneg _)
    have h3 : (|(v1 : ℝ)| + |(v2 : ℝ)|) * F ≤ (5 * (H : ℝ)) * F :=
      mul_le_mul_of_nonneg_right hv_sum hF_nn
    have heq1 : (|(v1 : ℝ)| + |(v2 : ℝ)|) * F = |(v1 : ℝ)| * F + |(v2 : ℝ)| * F :=
      add_mul _ _ _
    have heq2 : (5 * (H : ℝ)) * F =
        (1 / 2 : ℝ) * (5 * (H : ℝ) * (Delta m : ℝ) * (335 / 10 ^ 23 : ℝ) ^ m) := by
      dsimp only [F]
      ac_rfl
    linarith [h1, h2, h3, heq1, heq2, hprod_le1]
  have hmain : (1 / 2 : ℝ) ≤ (Delta m : ℝ) * |(γ : ℝ)| * |Λ| := by
    have htri : |(N : ℝ)| ≤ |(Delta m : ℝ) * (γ : ℝ) * Λ| +
        |(v1 : ℝ) * ((Delta m : ℝ) * J1 (25 * m + j) (21 * m) (14 * m) (25 * m))| +
        |(v2 : ℝ) * ((Delta m : ℝ) * J2 (25 * m + j) (21 * m) (14 * m) (25 * m))| := by
      rw [hN_id]
      have t1 := abs_sub
        ((Delta m : ℝ) * (γ : ℝ) * Λ -
          (v1 : ℝ) * ((Delta m : ℝ) * J1 (25 * m + j) (21 * m) (14 * m) (25 * m)))
        ((v2 : ℝ) * ((Delta m : ℝ) * J2 (25 * m + j) (21 * m) (14 * m) (25 * m)))
      have t2 := abs_sub
        ((Delta m : ℝ) * (γ : ℝ) * Λ)
        ((v1 : ℝ) * ((Delta m : ℝ) * J1 (25 * m + j) (21 * m) (14 * m) (25 * m)))
      linarith
    rw [abs_mul, abs_mul, abs_of_pos hDelta_pos] at htri
    linarith [hN_ge1, herr_le, htri]
  -- Combine with `|γ| ≤ 25 * Q^m` and `50 * Delta m * Q^m ≤ H^(133/10)` for all `m ≥ 28`.
  let Q : ℝ := (5 : ℝ) ^ 25 * (2 : ℝ) ^ 31 * (3 : ℝ) ^ 14
  have hQ_pos : (0 : ℝ) < Q :=
    mul_pos (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 5) 25)
      (pow_pos (by norm_num : (0 : ℝ) < 2) 31))
      (pow_pos (by norm_num : (0 : ℝ) < 3) 14)
  have hγ_le : |(γ : ℝ)| ≤ 25 * Q ^ m := by
    dsimp only [γ, Q]
    exact_mod_cast coeff_Ppoly_bound m j hj
  have h1_le_prod : (1 : ℝ) ≤ (50 * (Delta m : ℝ) * Q ^ m) * |Λ| := by
    have h1 : (Delta m : ℝ) * |(γ : ℝ)| * |Λ| ≤ (Delta m : ℝ) * (25 * Q ^ m) * |Λ| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_le hDelta_pos.le) (abs_nonneg Λ)
    have h2 : 2 * ((Delta m : ℝ) * (25 * Q ^ m) * |Λ|) = (50 * (Delta m : ℝ) * Q ^ m) * |Λ| := by
      calc 2 * ((Delta m : ℝ) * (25 * Q ^ m) * |Λ|)
          = ((2 : ℝ) * 25 * (Delta m : ℝ) * Q ^ m) * |Λ| := by ac_rfl
        _ = (50 * (Delta m : ℝ) * Q ^ m) * |Λ| := by rw [show (2 : ℝ) * 25 = 50 by norm_num]
    linarith [hmain, h1, h2]
  have hpow_le : 50 * (Delta m : ℝ) * Q ^ m ≤ (H : ℝ) ^ (133 / 10 : ℝ) := by
    have hLHS_pos : (0 : ℝ) < 50 * (Delta m : ℝ) * Q ^ m :=
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 50) hDelta_pos) (pow_pos hQ_pos m)
    have hlog_le : Real.log (50 * (Delta m : ℝ) * Q ^ m) ≤ Real.log (H : ℝ) * (133 / 10 : ℝ) := by
      rw [Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 50) hDelta_pos).ne' (pow_pos hQ_pos m).ne',
          Real.log_mul (by norm_num : (50 : ℝ) ≠ 0) hDelta_pos.ne',
          Real.log_pow]
      have h50 := log_50_bound_S0035
      have hD := log_Delta_bound_S0035 m
      have hQ : (m : ℝ) * Real.log Q ≤
          (m : ℝ) * (25 * (160944 / 100000 : ℝ) + 31 * (69315 / 100000 : ℝ) +
            14 * (109862 / 100000 : ℝ)) :=
        mul_le_mul_of_nonneg_left log_Q_bound_S0035 (Nat.cast_nonneg m)
      dsimp only [β, cf] at hlogH_lower
      linarith [h50, hD, hQ, hlogH_lower, hm_ge_r]
    rw [← Real.exp_log hLHS_pos, Real.rpow_def_of_pos hH_pos]
    exact Real.exp_le_exp.mpr hlog_le
  have h1_le : (1 : ℝ) ≤ (H : ℝ) ^ (133 / 10 : ℝ) * |Λ| :=
    h1_le_prod.trans (mul_le_mul_of_nonneg_right hpow_le (abs_nonneg Λ))
  have hHpow_pos : (0 : ℝ) < (H : ℝ) ^ (133 / 10 : ℝ) := Real.rpow_pos_of_pos hH_pos _
  rw [Real.rpow_neg hH_pos.le]
  exact (inv_le_iff_one_le_mul₀' hHpow_pos).mpr h1_le


end Collatz.P.S0035Aux

theorem Collatz.P.S0035 : Collatz.S.S0035 := by
  intro u0 u1 u2 hH
  by_cases hsmall : max |u1| |u2| ≤ 10 ^ 106
  · exact Collatz.P.S0035Aux.finite_range_S0035 hH hsmall
  · exact Collatz.P.S0035Aux.large_range_S0035 (by omega)
