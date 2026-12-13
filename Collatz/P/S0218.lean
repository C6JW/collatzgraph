import Collatz.S.S0218
import Collatz.P.S0004
import Collatz.P.S0035
import Collatz.P.S0219
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Collatz.P

-- Self-contained Brox theorem by applying the exact S0220 argument to P.S0219, P.S0035, P.S0004!
-- (Wait: we'll import Collatz.P.S0220 once S0220 merges OR build standalone right now!)
private lemma iter_mod_period_218 {x p : ℕ} (hper : T^[p] x = x) (n : ℕ) :
    T^[n] x = T^[n % p] x := by
  have hmul : ∀ q : ℕ, T^[p * q] x = x := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div n p, Function.iterate_add_apply, hmul (n / p)]

private lemma iter_add_period_shift_218 {x p : ℕ} (hper : T^[p] x = x) (r : ℕ) :
    T^[p] (T^[r] x) = T^[r] x := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]

private lemma oddCount_eq_filter_card_218 (x k : ℕ) :
    oddCount T x k = ((Finset.range k).filter (fun i => T^[i] x % 2 = 1)).card := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    simp only [oddCount, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : T^[k] x % 2 = 1
    · simp [h]
    · have h0 : T^[k] x % 2 = 0 := by omega
      simp [h0]

private lemma oddCount_le_218 (x k : ℕ) : oddCount T x k ≤ k := by
  rw [oddCount_eq_filter_card_218]
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma rotate_bij_card_218 {x p : ℕ} (hp : 0 < p) (hper : T^[p] x = x) (r : ℕ)
    (P : ℕ → ℕ → Prop) [DecidablePred (fun i => P (T^[i] (T^[r] x)) (T^[i + 1] (T^[r] x)))]
    [DecidablePred (fun i => P (T^[i] x) (T^[i + 1] x))] :
    ((Finset.range p).filter (fun i => P (T^[i] (T^[r] x)) (T^[i + 1] (T^[r] x)))).card =
    ((Finset.range p).filter (fun i => P (T^[i] x) (T^[i + 1] x))).card := by
  refine Finset.card_bij (fun i _ => (i + r) % p) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨Nat.mod_lt _ hp, ?_⟩
    have h0 : T^[(i + r) % p] x = T^[i] (T^[r] x) := by
      rw [← iter_mod_period_218 hper (i + r), Function.iterate_add_apply]
    have h1 : T^[(i + r) % p + 1] x = T^[i + 1] (T^[r] x) := by
      rw [Function.iterate_succ_apply', h0, Function.iterate_succ_apply']
    rw [h0, h1]
    exact hi.2
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hmod : (i + r) % p = (j + r) % p := hij
    have h1 : i = (i + r + (p - r % p)) % p := by
      have : i + r + (p - r % p) = i + p * (r / p + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.div_add_mod r p
        have := Nat.mod_lt r hp
        omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi.1]
    have h2 : j = (j + r + (p - r % p)) % p := by
      have : j + r + (p - r % p) = j + p * (r / p + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.div_add_mod r p
        have := Nat.mod_lt r hp
        omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj.1]
    rw [h1, h2, Nat.add_mod (i + r), Nat.add_mod (j + r), hmod]
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨(b + (p - r % p)) % p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      have hlt : (b + (p - r % p)) % p < p := Nat.mod_lt _ hp
      have hsum : ((b + (p - r % p)) % p + r) % p = b := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : b + (p - r % p) + r = b + p * (r / p + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          have := Nat.div_add_mod r p
          have := Nat.mod_lt r hp
          omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb.1]
      have h0 : T^[(b + (p - r % p)) % p] (T^[r] x) = T^[b] x := by
        rw [← Function.iterate_add_apply, iter_mod_period_218 hper, hsum]
      have h1 : T^[(b + (p - r % p)) % p + 1] (T^[r] x) = T^[b + 1] x := by
        rw [Function.iterate_succ_apply', h0, Function.iterate_succ_apply']
      exact ⟨hlt, h0.symm ▸ h1.symm ▸ hb.2⟩
    · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : b + (p - r % p) + r = b + p * (r / p + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.div_add_mod r p
        have := Nat.mod_lt r hp
        omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb.1]

private lemma cycle_has_min_218 {x p : ℕ} (hp : 0 < p) (hper : T^[p] x = x) :
    ∃ r, r < p ∧ ∀ j, T^[r] x ≤ T^[j] (T^[r] x) := by
  let S := (Finset.range p).image (fun i => T^[i] x)
  have hne : S.Nonempty := ⟨T^[0] x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩⟩
  obtain ⟨y, hyS, hymin⟩ := Finset.exists_min_image S id hne
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hyS
  refine ⟨r, Finset.mem_range.mp hr, ?_⟩
  intro j
  rw [← Function.iterate_add_apply, iter_mod_period_218 hper (j + r)]
  exact hymin (T^[(j + r) % p] x)
    (Finset.mem_image.mpr ⟨(j + r) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), rfl⟩)

private lemma iter_T_zero_218 (k : ℕ) : T^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; decide

private lemma iter_T_one_le_two_218 (k : ℕ) : T^[k] 1 ≤ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h : T^[k] 1 = 0 ∨ T^[k] 1 = 1 ∨ T^[k] 1 = 2 := by omega
    rcases h with h | h | h <;> rw [h] <;> decide

private lemma iter_le_two_pow_mul_218 {z : ℕ} (hz : 0 < z) (k : ℕ) : T^[k] z ≤ 2 ^ k * z := by
  have hpos : ∀ m, 0 < T^[m] z := fun m => by
    induction m with
    | zero => exact hz
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : T^[m] z % 2 = 0 <;> simp only [T, h, ↓reduceIte] <;> omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have hstep : T (T^[k] z) ≤ 2 * T^[k] z := by
      have := hpos k
      by_cases h : T^[k] z % 2 = 0 <;> simp only [T, h, ↓reduceIte] <;> omega
    calc
      T (T^[k] z) ≤ 2 * T^[k] z := hstep
      _ ≤ 2 * (2 ^ k * z) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ k * 2 * z := by ring

private lemma min_cycle_exp_bound_218 {y : ℕ} (hy : 0 < y) (hmin : ∀ j, y ≤ T^[j] y) (k : ℕ) :
    (2 : ℝ) ^ k * (T^[k] y : ℝ) ≤
      (y : ℝ) * (3 : ℝ) ^ oddCount T y k * Real.exp ((oddCount T y k : ℝ) / (3 * (y : ℝ))) := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    set z := T^[k] y with hz_def
    have hz_ge : y ≤ z := hmin k
    have hy_r : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
    have hz_r : (y : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge
    have hodd : oddCount T y (k + 1) = oddCount T y k + z % 2 := by simp only [oddCount, hz_def]
    rw [Function.iterate_succ_apply', hodd]
    by_cases hpar : z % 2 = 0
    · rw [hpar, add_zero]
      have hT : (2 : ℝ) * (T z : ℝ) = (z : ℝ) := by
        have : 2 * T z = z := by simp only [T, hpar, ↓reduceIte]; omega
        exact_mod_cast this
      calc
        (2 : ℝ) ^ (k + 1) * (T z : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ) * (T z : ℝ)) := by ring
        _ = (2 : ℝ) ^ k * (z : ℝ) := by rw [hT]
        _ ≤ _ := ih
    · have h1 : z % 2 = 1 := by omega
      rw [h1]
      have hT : (2 : ℝ) * (T z : ℝ) = 3 * (z : ℝ) + 1 := by
        have : 2 * T z = 3 * z + 1 := by simp only [T, hpar, ↓reduceIte]; omega
        exact_mod_cast this
      have hfac : 3 * (z : ℝ) + 1 ≤ 3 * (z : ℝ) * Real.exp (1 / (3 * (y : ℝ))) := by
        have h1le : 1 / (3 * (z : ℝ)) ≤ 1 / (3 * (y : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        have hadd := Real.add_one_le_exp (1 / (3 * (y : ℝ)))
        have hstep : 1 + 1 / (3 * (z : ℝ)) ≤ Real.exp (1 / (3 * (y : ℝ))) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 3 * (z : ℝ) by positivity)
        have hsimp : 3 * (z : ℝ) * (1 + 1 / (3 * (z : ℝ))) = 3 * (z : ℝ) + 1 := by
          field_simp [show (z : ℝ) ≠ 0 by linarith]
        linarith
      have hexp_eq :
          Real.exp (((oddCount T y k + 1 : ℕ) : ℝ) / (3 * (y : ℝ))) =
          Real.exp ((oddCount T y k : ℝ) / (3 * (y : ℝ))) * Real.exp (1 / (3 * (y : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp_eq, pow_succ]
      calc
        (2 : ℝ) ^ (k + 1) * (T z : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ) * (T z : ℝ)) := by ring
        _ = (2 : ℝ) ^ k * (3 * (z : ℝ) + 1) := by rw [hT]
        _ ≤ (2 : ℝ) ^ k * (3 * (z : ℝ) * Real.exp (1 / (3 * (y : ℝ)))) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = 3 * ((2 : ℝ) ^ k * (z : ℝ)) * Real.exp (1 / (3 * (y : ℝ))) := by ring
        _ ≤ 3 * ((y : ℝ) * (3 : ℝ) ^ oddCount T y k *
              Real.exp ((oddCount T y k : ℝ) / (3 * (y : ℝ)))) * Real.exp (1 / (3 * (y : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
            exact mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by ring

private lemma strict_lower_affine_218 (y k : ℕ) :
    3 ^ oddCount T y k * y ≤ 2 ^ k * T^[k] y ∧
      (0 < oddCount T y k → 3 ^ oddCount T y k * y < 2 ^ k * T^[k] y) := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    set z := T^[k] y with hz_def
    have hodd : oddCount T y (k + 1) = oddCount T y k + z % 2 := by simp only [oddCount, hz_def]
    rw [Function.iterate_succ_apply', hodd]
    by_cases hpar : z % 2 = 0
    · rw [hpar, add_zero]
      have hT : 2 * T z = z := by simp only [T, hpar, ↓reduceIte]; omega
      have hEq : 2 ^ (k + 1) * T z = 2 ^ k * z := by
        calc 2 ^ (k + 1) * T z = 2 ^ k * (2 * T z) := by rw [pow_succ]; ring
          _ = 2 ^ k * z := by rw [hT]
      rw [hEq]
      exact ih
    · have h1 : z % 2 = 1 := by omega
      rw [h1]
      have hT : 2 * T z = 3 * z + 1 := by simp only [T, hpar, ↓reduceIte]; omega
      have hstrict : 3 ^ (oddCount T y k + 1) * y < 2 ^ (k + 1) * T z := by
        have h2pos : 0 < 2 ^ k := by positivity
        calc
          3 ^ (oddCount T y k + 1) * y = 3 * (3 ^ oddCount T y k * y) := by rw [pow_succ]; ring
          _ ≤ 3 * (2 ^ k * z) := Nat.mul_le_mul_left 3 ih.1
          _ < 3 * (2 ^ k * z) + 2 ^ k := by omega
          _ = 2 ^ k * (3 * z + 1) := by ring
          _ = 2 ^ k * (2 * T z) := by rw [hT]
          _ = 2 ^ (k + 1) * T z := by rw [pow_succ]; ring
      exact ⟨le_of_lt hstrict, fun _ => hstrict⟩

private lemma two_mul_log_eight_fifths_le_218 : 2 * Real.log (8 / 5 : ℝ) ≤ 19 / 20 := by
  have hexp : (64 / 25 : ℝ) ≤ Real.exp (19 / 20 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 20) 5
    have hval : ∑ i ∈ Finset.range 5, (19 / 20 : ℝ) ^ i / (Nat.factorial i : ℝ) =
        1 + 19 / 20 + (19 / 20) ^ 2 / 2 + (19 / 20) ^ 3 / 6 + (19 / 20) ^ 4 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hval] at hsum
    linarith
  have hlog := Real.log_le_log (by norm_num) hexp
  rw [Real.log_exp] at hlog
  have hsq : (64 / 25 : ℝ) = (8 / 5 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [hsq, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma brox_bound_aux_218 (K0 : ℕ) (hK0 : (4640 : ℝ) ^ (40 : ℕ) ≤ (K0 : ℝ)) :
    ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
      (∀ i, 0 < i → i < p → T^[i] x ≠ x) →
      ((((Finset.range p).filter
          (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card : ℕ) : ℝ) <
        2 * Real.log (oddCount T x p : ℝ) →
      x ≤ 2 ^ (2 * K0) * (K0 * (2 * K0) ^ 14) := by
  intro x p hx3 hp hper _ hbrox
  obtain ⟨r, hr, hmin⟩ := cycle_has_min_218 hp hper
  set y := T^[r] x with hy_def
  have hper_y : T^[p] y = y := iter_add_period_shift_218 hper r
  have hy3 : 3 ≤ y := by
    by_contra hlt
    have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    have hreach : T^[p - r] y = x := by
      rw [hy_def, ← Function.iterate_add_apply, show p - r + r = p by omega, hper]
    rcases hy_cases with hy0 | hy1 | hy2
    · rw [hy0, iter_T_zero_218] at hreach; omega
    · have := iter_T_one_le_two_218 (p - r); rw [← hy1, hreach] at this; omega
    · have h1 := hmin 1
      have hT2 : T^[1] 2 = 1 := by decide
      rw [hy2, hT2] at h1
      omega
  have hp2 : 2 ≤ p := by
    by_contra hp1
    have hpeq : p = 1 := by omega
    rw [hpeq, Function.iterate_one] at hper_y
    by_cases hpar : y % 2 = 0
    · simp only [T, hpar, ↓reduceIte] at hper_y; omega
    · simp only [T, hpar, ↓reduceIte] at hper_y; omega
  have hK_eq : oddCount T y p = oddCount T x p := by
    rw [oddCount_eq_filter_card_218, oddCount_eq_filter_card_218]
    exact rotate_bij_card_218 hp hper r (fun a _ => a % 2 = 1)
  have hm_eq : ((Finset.range p).filter
      (fun i => T^[i] y % 2 = 0 ∧ T^[i + 1] y % 2 = 1)).card =
      ((Finset.range p).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card :=
    rotate_bij_card_218 hp hper r (fun a b => a % 2 = 0 ∧ b % 2 = 1)
  set K := oddCount T x p with hK_def
  set m := ((Finset.range p).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card with hm_def
  have h5p_lt_8K : 5 * p < 8 * K := by
    by_contra hle
    have := Collatz.P.S0004 x p (by omega) hp hper (by omega)
    omega
  have hK2 : 2 ≤ K := by omega
  have hK_le_p : K ≤ p := oddCount_le_218 x p
  have h3K_lt_2p : 3 ^ K < 2 ^ p := by
    have hstr := (strict_lower_affine_218 y p).2 (by rw [hK_eq]; omega)
    rw [hper_y, hK_eq] at hstr
    exact Nat.lt_of_mul_lt_mul_right hstr
  have hexp_cyc := min_cycle_exp_bound_218 (by omega) hmin p
  rw [hper_y, hK_eq] at hexp_cyc
  have hy_pos_r : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have h2p_le : (2 : ℝ) ^ p ≤ (3 : ℝ) ^ K * Real.exp ((K : ℝ) / (3 * (y : ℝ))) := by
    have hmul : (2 : ℝ) ^ p * (y : ℝ) ≤ (3 : ℝ) ^ K * Real.exp ((K : ℝ) / (3 * (y : ℝ))) * (y : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hy_pos_r
  have hlog_upper : (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≤ (K : ℝ) / (3 * (y : ℝ)) := by
    have hl := Real.log_le_log (by positivity) h2p_le
    rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp] at hl
    linarith
  have hmax : max |(p : ℤ)| |-(K : ℤ)| = (p : ℤ) := by
    rw [abs_neg, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
    exact max_eq_left (by exact_mod_cast hK_le_p)
  have hrhin := Collatz.P.S0035 0 (p : ℤ) (-(K : ℤ)) (by rw [hmax]; exact_mod_cast hp2)
  rw [hmax] at hrhin
  have hlog_pos : (0 : ℝ) < (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have hlt_r : (3 : ℝ) ^ K < (2 : ℝ) ^ p := by exact_mod_cast h3K_lt_2p
    have hl := Real.log_lt_log (by positivity) hlt_r
    rw [Real.log_pow, Real.log_pow] at hl
    linarith
  push_cast at hrhin
  have habs : |(0 : ℝ) + (p : ℝ) * Real.log 2 + -(K : ℝ) * Real.log 3| =
      (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    rw [show (0 : ℝ) + (p : ℝ) * Real.log 2 + -(K : ℝ) * Real.log 3 =
        (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 by ring]
    exact abs_of_pos hlog_pos
  rw [habs] at hrhin
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_ge1_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hp14_ge : ((p : ℝ) ^ (14 : ℕ))⁻¹ ≤ (p : ℝ) ^ (-(133 / 10 : ℝ)) := by
    rw [← Real.rpow_natCast (p : ℝ) 14, ← Real.rpow_neg hp_pos_r.le]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1_r (by norm_num)
  have hy_bound_r : (y : ℝ) ≤ (K : ℝ) * (p : ℝ) ^ (14 : ℕ) / 3 := by
    have hchain : ((p : ℝ) ^ (14 : ℕ))⁻¹ ≤ (K : ℝ) / (3 * (y : ℝ)) := by linarith
    have hp14_pos : (0 : ℝ) < (p : ℝ) ^ (14 : ℕ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hchain (show (0 : ℝ) ≤ (p : ℝ) ^ (14 : ℕ) * (3 * (y : ℝ)) by positivity)
    have hL : (p : ℝ) ^ (14 : ℕ) * (3 * (y : ℝ)) * ((p : ℝ) ^ (14 : ℕ))⁻¹ = 3 * (y : ℝ) := by
      field_simp [hp14_pos.ne']
    have hR : (p : ℝ) ^ (14 : ℕ) * (3 * (y : ℝ)) * ((K : ℝ) / (3 * (y : ℝ))) =
        (K : ℝ) * (p : ℝ) ^ (14 : ℕ) := by
      field_simp [hy_pos_r.ne']
    linarith
  have hp_le_2K : p ≤ 2 * K := by omega
  have hy_nat : y ≤ K * (2 * K) ^ 14 := by
    have h1 : (y : ℝ) ≤ (K : ℝ) * (p : ℝ) ^ (14 : ℕ) := by
      have : (0 : ℝ) ≤ (K : ℝ) * (p : ℝ) ^ (14 : ℕ) := by positivity
      linarith
    have h2 : (K : ℝ) * (p : ℝ) ^ (14 : ℕ) ≤ (K : ℝ) * ((2 * K : ℕ) : ℝ) ^ (14 : ℕ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp_le_2K) 14
    exact_mod_cast (h1.trans h2)
  have hy1_le_r : (y : ℝ) + 1 ≤ (2 : ℝ) ^ (14 : ℕ) * (K : ℝ) ^ (15 : ℕ) := by
    have hK_ge2_r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    have h1 : (y : ℝ) ≤ (K : ℝ) * (2 * (K : ℝ)) ^ (14 : ℕ) / 3 := by
      have hp_r : (p : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hp_le_2K
      have hpow : (p : ℝ) ^ (14 : ℕ) ≤ (2 * (K : ℝ)) ^ (14 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hp_r 14
      have := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ (K : ℝ) by positivity)
      linarith
    have hbig : (3 : ℝ) ≤ (K : ℝ) * (2 * (K : ℝ)) ^ (14 : ℕ) := by
      have hpow : (2 : ℝ) ^ (14 : ℕ) ≤ (2 * (K : ℝ)) ^ (14 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 14
      have h214 : (16384 : ℝ) = (2 : ℝ) ^ (14 : ℕ) := by norm_num
      nlinarith
    have heq : (K : ℝ) * (2 * (K : ℝ)) ^ (14 : ℕ) = (2 : ℝ) ^ (14 : ℕ) * (K : ℝ) ^ (15 : ℕ) := by
      rw [mul_pow]; ring
    linarith
  have htel := Collatz.P.S0219 y p hy3 hp hper_y
  rw [hK_eq, hm_eq] at htel
  set δ := Real.logb 2 3 with hδ_def
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hδ_gt : (3 / 2 : ℝ) < δ := by
    rw [hδ_def, Real.logb, div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have h89 : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by positivity) h89
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    linarith
  have hδ_lt : δ < (8 / 5 : ℝ) := by
    rw [hδ_def, Real.logb, div_lt_div_iff₀ hlog2_pos (by norm_num)]
    have h243 : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by positivity) h243
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    linarith
  have hδ_pos : (0 : ℝ) < δ := by linarith
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_ge2_r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hlogK_pos : (0 : ℝ) < Real.log (K : ℝ) := Real.log_pos (by linarith)
  have hlogbK_ge1 : (1 : ℝ) ≤ Real.logb 2 (K : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) hK_ge2_r
  have hlogby_le : Real.logb 2 ((y : ℝ) + 1) ≤ 29 * Real.logb 2 (K : ℝ) := by
    have h1 : Real.logb 2 ((y : ℝ) + 1) ≤ Real.logb 2 ((2 : ℝ) ^ (14 : ℕ) * (K : ℝ) ^ (15 : ℕ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hy1_le_r
    have h2 : Real.logb 2 ((2 : ℝ) ^ (14 : ℕ) * (K : ℝ) ^ (15 : ℕ)) =
        14 + 15 * Real.logb 2 (K : ℝ) := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
      push_cast
      ring
    linarith
  have hδm_le : δ ^ m ≤ (K : ℝ) ^ (19 / 20 : ℝ) := by
    have hpow_eq : δ ^ m = Real.exp ((m : ℝ) * Real.log δ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hδ_pos, mul_comm]
    have hlogδ_pos : (0 : ℝ) < Real.log δ := Real.log_pos (by linarith)
    have hlogδ_le : Real.log δ ≤ Real.log (8 / 5 : ℝ) := Real.log_le_log hδ_pos hδ_lt.le
    have hexp_le : (m : ℝ) * Real.log δ ≤ (19 / 20 : ℝ) * Real.log (K : ℝ) := by
      calc
        (m : ℝ) * Real.log δ ≤ (2 * Real.log (K : ℝ)) * Real.log δ :=
            mul_le_mul_of_nonneg_right hbrox.le hlogδ_pos.le
        _ ≤ (2 * Real.log (K : ℝ)) * Real.log (8 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left hlogδ_le (by positivity)
        _ = (2 * Real.log (8 / 5 : ℝ)) * Real.log (K : ℝ) := by ring
        _ ≤ (19 / 20 : ℝ) * Real.log (K : ℝ) :=
            mul_le_mul_of_nonneg_right two_mul_log_eight_fifths_le_218 hlogK_pos.le
    rw [hpow_eq, Real.rpow_def_of_pos hK_pos_r, mul_comm (Real.log (K : ℝ))]
    exact Real.exp_le_exp.mpr hexp_le
  have hlogbK_rpow : Real.logb 2 (K : ℝ) ≤ 80 * (K : ℝ) ^ (1 / 40 : ℝ) := by
    have h1 : (1 / 40 : ℝ) * Real.log (K : ℝ) ≤ (K : ℝ) ^ (1 / 40 : ℝ) := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hK_pos_r (1 / 40 : ℝ))
      rw [Real.log_rpow hK_pos_r] at hsub
      linarith
    have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have : Real.log (K : ℝ) ≤ 40 * (K : ℝ) ^ (1 / 40 : ℝ) := by linarith
    have hrpow_pos : (0 : ℝ) < (K : ℝ) ^ (1 / 40 : ℝ) := Real.rpow_pos_of_pos hK_pos_r _
    nlinarith
  have hK_rpow_le : (K : ℝ) ^ (1 / 40 : ℝ) ≤ 4640 := by
    have hlogby_nonneg : (0 : ℝ) ≤ Real.logb 2 ((y : ℝ) + 1) := by
      rw [Real.logb]
      exact div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
    have hmain : (1 / 2 : ℝ) * (K : ℝ) ≤ (2320 : ℝ) * (K : ℝ) ^ (39 / 40 : ℝ) := by
      calc
        (1 / 2 : ℝ) * (K : ℝ) ≤ (δ - 1) * (K : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hK_pos_r.le
        _ ≤ (δ ^ m - 1) * Real.logb 2 ((y : ℝ) + 1) := htel
        _ ≤ δ ^ m * Real.logb 2 ((y : ℝ) + 1) := by nlinarith
        _ ≤ (K : ℝ) ^ (19 / 20 : ℝ) * (29 * Real.logb 2 (K : ℝ)) :=
            mul_le_mul hδm_le hlogby_le hlogby_nonneg (by positivity)
        _ ≤ (K : ℝ) ^ (19 / 20 : ℝ) * (29 * (80 * (K : ℝ) ^ (1 / 40 : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
        _ = 2320 * ((K : ℝ) ^ (19 / 20 : ℝ) * (K : ℝ) ^ (1 / 40 : ℝ)) := by ring
        _ = 2320 * (K : ℝ) ^ (39 / 40 : ℝ) := by
            rw [← Real.rpow_add hK_pos_r]
            norm_num
    have hsplit : (K : ℝ) = (K : ℝ) ^ (1 / 40 : ℝ) * (K : ℝ) ^ (39 / 40 : ℝ) := by
      rw [← Real.rpow_add hK_pos_r]
      norm_num
    have hpos39 : (0 : ℝ) < (K : ℝ) ^ (39 / 40 : ℝ) := Real.rpow_pos_of_pos hK_pos_r _
    have hmain2 : (1 / 2 : ℝ) * ((K : ℝ) ^ (1 / 40 : ℝ) * (K : ℝ) ^ (39 / 40 : ℝ)) ≤
        2320 * (K : ℝ) ^ (39 / 40 : ℝ) := by
      rw [← hsplit]
      exact hmain
    have hcancel : (1 / 2 : ℝ) * (K : ℝ) ^ (1 / 40 : ℝ) ≤ 2320 :=
      le_of_mul_le_mul_right (by linarith) hpos39
    linarith
  have hK_le_K0 : K ≤ K0 := by
    have hpow40 : ((K : ℝ) ^ (1 / 40 : ℝ)) ^ (40 : ℕ) ≤ (4640 : ℝ) ^ (40 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_pos_of_pos hK_pos_r _).le hK_rpow_le 40
    have hleft : ((K : ℝ) ^ (1 / 40 : ℝ)) ^ (40 : ℕ) = (K : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos_r.le]
      norm_num
    rw [hleft] at hpow40
    exact_mod_cast (hpow40.trans hK0)
  have hx_eq : x = T^[p - r] y := by
    rw [hy_def, ← Function.iterate_add_apply, show p - r + r = p by omega, hper]
  have hx_le : x ≤ 2 ^ (p - r) * y := by
    rw [hx_eq]
    exact iter_le_two_pow_mul_218 (by omega) (p - r)
  have hpr_le : p - r ≤ 2 * K0 := by omega
  have hy_le_K0 : y ≤ K0 * (2 * K0) ^ 14 := by
    calc
      y ≤ K * (2 * K) ^ 14 := hy_nat
      _ ≤ K0 * (2 * K0) ^ 14 :=
        Nat.mul_le_mul hK_le_K0 (Nat.pow_le_pow_left (by omega) 14)
  exact hx_le.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hpr_le) hy_le_K0)

theorem S0218 : Collatz.S.S0218 :=
  ⟨2 ^ (2 * 4640 ^ 40) * (4640 ^ 40 * (2 * 4640 ^ 40) ^ 14),
    brox_bound_aux_218 (4640 ^ 40) (by exact_mod_cast (le_rfl : (4640 ^ 40 : ℕ) ≤ 4640 ^ 40))⟩

end Collatz.P
