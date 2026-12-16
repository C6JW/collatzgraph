import Collatz.S.S0468
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Collatz.P.S0468Aux

open BigOperators Finset Real Collatz.D

/-! ### Basic oddCountQ and TQ telescoping identities -/

lemma oddCountQ_zero (x : ℚ) : oddCountQ x 0 = 0 := by
  simp [oddCountQ]

lemma oddCountQ_succ (x : ℚ) (N : ℕ) :
    oddCountQ x (N + 1) = oddCountQ x N + if (TQ^[N] x).num % 2 ≠ 0 then 1 else 0 := by
  unfold oddCountQ
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    intro hm
    exact Nat.lt_irrefl N (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
  · simp

lemma oddCountQ_add (x : ℚ) (i t : ℕ) :
    oddCountQ x (i + t) = oddCountQ x i + oddCountQ (TQ^[i] x) t := by
  induction t with
  | zero => simp [oddCountQ_zero]
  | succ t ih =>
    rw [← Nat.add_assoc, oddCountQ_succ, oddCountQ_succ, ih, add_assoc]
    congr 2
    rw [Nat.add_comm i t, Function.iterate_add_apply]

lemma oddCountQ_mono (x : ℚ) {a b : ℕ} (hab : a ≤ b) :
    oddCountQ x a ≤ oddCountQ x b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [oddCountQ_add]
  omega

lemma tq_identity (x : ℚ) (N : ℕ) :
    (∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ oddCountQ x t) - ((-(4 * x + 1) : ℚ) : ℝ) =
      (2 : ℝ) ^ N * (4 * (TQ^[N] x : ℝ) + 1) / (3 : ℝ) ^ oddCountQ x N := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, oddCountQ_zero, pow_zero, Function.iterate_zero,
      id_eq, one_mul, div_one]
    push_cast
    ring
  | succ N ih =>
    set y := TQ^[N] x with hy_def
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', oddCountQ_succ, ← hy_def]
    have h3ne : (3 : ℝ) ^ oddCountQ x N ≠ 0 := by positivity
    by_cases hpar : y.num % 2 = 0
    · have hne : ¬ (y.num % 2 ≠ 0) := not_not.mpr hpar
      simp only [hne, ↓reduceIte, add_zero]
      have hTQ : (TQ y : ℝ) = (y : ℝ) / 2 := by
        have : TQ y = y / 2 := by simp [TQ, hpar]
        rw [this]; push_cast; rfl
      rw [hTQ, pow_succ]
      have hstep :
          (2 : ℝ) ^ N * (4 * (y : ℝ) + 1) / (3 : ℝ) ^ oddCountQ x N +
            (2 : ℝ) ^ N / (3 : ℝ) ^ oddCountQ x N =
          (2 : ℝ) ^ N * 2 * (4 * ((y : ℝ) / 2) + 1) / (3 : ℝ) ^ oddCountQ x N := by
        field_simp [h3ne]; ring
      linarith
    · simp only [ne_eq, hpar, not_false_eq_true, ↓reduceIte]
      have hTQ : (TQ y : ℝ) = (3 * (y : ℝ) + 1) / 2 := by
        have : TQ y = (3 * y + 1) / 2 := by simp [TQ, hpar]
        rw [this]; push_cast; rfl
      rw [hTQ, pow_succ, pow_succ]
      have hstep :
          (2 : ℝ) ^ N * (4 * (y : ℝ) + 1) / (3 : ℝ) ^ oddCountQ x N +
            (2 : ℝ) ^ N / (3 : ℝ) ^ oddCountQ x N =
          (2 : ℝ) ^ N * 2 * (4 * ((3 * (y : ℝ) + 1) / 2) + 1) / ((3 : ℝ) ^ oddCountQ x N * 3) := by
        field_simp [h3ne]; ring
      linarith

/-! ### Nonnegative orbits cannot have error tending to 0 -/

lemma tq_nonneg {x : ℚ} (hx : 0 ≤ x) : 0 ≤ TQ x := by
  unfold TQ
  split_ifs <;> linarith

lemma tq_iter_nonneg {x : ℚ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ TQ^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact tq_nonneg ih

lemma tq_zero_iter (k : ℕ) : TQ^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [TQ]

lemma oddCountQ_zero_start (k : ℕ) : oddCountQ 0 k = 0 := by
  induction k with
  | zero => exact oddCountQ_zero 0
  | succ k ih => rw [oddCountQ_succ, ih, tq_zero_iter]; simp

lemma R_pos_ge {x : ℚ} (hx : 0 ≤ x) (k : ℕ) :
    (x : ℝ) ≤ (2 : ℝ) ^ k * (TQ^[k] x : ℝ) / (3 : ℝ) ^ oddCountQ x k := by
  induction k with
  | zero => simp [oddCountQ_zero]
  | succ k ih =>
    set y := TQ^[k] x with hy_def
    have hy0 : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast tq_iter_nonneg hx k
    rw [Function.iterate_succ_apply', oddCountQ_succ, ← hy_def]
    have h3ne : (3 : ℝ) ^ oddCountQ x k ≠ 0 := by positivity
    by_cases hpar : y.num % 2 = 0
    · have hne : ¬ (y.num % 2 ≠ 0) := not_not.mpr hpar
      simp only [hne, ↓reduceIte, add_zero]
      have hTQ : (TQ y : ℝ) = (y : ℝ) / 2 := by
        have : TQ y = y / 2 := by simp [TQ, hpar]
        rw [this]; push_cast; rfl
      rw [hTQ, pow_succ]
      have heq : (2 : ℝ) ^ k * 2 * ((y : ℝ) / 2) / (3 : ℝ) ^ oddCountQ x k =
          (2 : ℝ) ^ k * (y : ℝ) / (3 : ℝ) ^ oddCountQ x k := by ring
      linarith
    · simp only [ne_eq, hpar, not_false_eq_true, ↓reduceIte]
      have hTQ : (TQ y : ℝ) = (3 * (y : ℝ) + 1) / 2 := by
        have : TQ y = (3 * y + 1) / 2 := by simp [TQ, hpar]
        rw [this]; push_cast; rfl
      rw [hTQ, pow_succ, pow_succ]
      have hstep :
          (2 : ℝ) ^ k * 2 * ((3 * (y : ℝ) + 1) / 2) / ((3 : ℝ) ^ oddCountQ x k * 3) =
            (2 : ℝ) ^ k * (y : ℝ) / (3 : ℝ) ^ oddCountQ x k +
              (2 : ℝ) ^ k / ((3 : ℝ) ^ oddCountQ x k * 3) := by
        field_simp [h3ne]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ k / ((3 : ℝ) ^ oddCountQ x k * 3) := by positivity
      linarith

lemma conv_impl_all_neg {x : ℚ}
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ oddCountQ x t) - ((-(4 * x + 1) : ℚ) : ℝ)| < ε) :
    ∀ j : ℕ, TQ^[j] x < 0 := by
  intro j
  by_contra hnot
  have hj : 0 ≤ TQ^[j] x := le_of_not_gt hnot
  set x' := TQ^[j] x with hx'_def
  have hbase : ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ,
      δ ≤ (2 : ℝ) ^ k * (4 * (TQ^[k] x' : ℝ) + 1) / (3 : ℝ) ^ oddCountQ x' k := by
    by_cases hx0 : x' = 0
    · refine ⟨1, by norm_num, fun k => ?_⟩
      rw [hx0, tq_zero_iter, oddCountQ_zero_start]
      simp only [Rat.cast_zero, mul_zero, zero_add, mul_one, pow_zero, div_one]
      exact one_le_pow₀ (by norm_num)
    · have hpos : (0 : ℝ) < (x' : ℝ) := by
        exact_mod_cast lt_of_le_of_ne hj (Ne.symm hx0)
      refine ⟨4 * (x' : ℝ), by positivity, fun k => ?_⟩
      have hR := R_pos_ge hj k
      have h23 : (0 : ℝ) ≤ (2 : ℝ) ^ k / (3 : ℝ) ^ oddCountQ x' k := by positivity
      have hsplit : (2 : ℝ) ^ k * (4 * (TQ^[k] x' : ℝ) + 1) / (3 : ℝ) ^ oddCountQ x' k =
          4 * ((2 : ℝ) ^ k * (TQ^[k] x' : ℝ) / (3 : ℝ) ^ oddCountQ x' k) +
            (2 : ℝ) ^ k / (3 : ℝ) ^ oddCountQ x' k := by ring
      linarith
  obtain ⟨δ, hδ, hδ_le⟩ := hbase
  let ε : ℝ := (2 : ℝ) ^ j / (3 : ℝ) ^ oddCountQ x j * δ
  have hε : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := hconv ε hε
  let N := j + N₀
  have hlt := hN₀ N (Nat.le_add_left N₀ j)
  rw [tq_identity] at hlt
  have hge : ε ≤ (2 : ℝ) ^ N * (4 * (TQ^[N] x : ℝ) + 1) / (3 : ℝ) ^ oddCountQ x N := by
    dsimp [N, ε]
    rw [oddCountQ_add, pow_add, pow_add, Nat.add_comm j N₀, Function.iterate_add_apply, ← hx'_def]
    have heq : (2 : ℝ) ^ j * (2 : ℝ) ^ N₀ * (4 * (TQ^[N₀] x' : ℝ) + 1) /
        ((3 : ℝ) ^ oddCountQ x j * (3 : ℝ) ^ oddCountQ x' N₀) =
        ((2 : ℝ) ^ j / (3 : ℝ) ^ oddCountQ x j) *
          ((2 : ℝ) ^ N₀ * (4 * (TQ^[N₀] x' : ℝ) + 1) / (3 : ℝ) ^ oddCountQ x' N₀) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hδ_le N₀) (by positivity)
  have habs : (2 : ℝ) ^ N * (4 * (TQ^[N] x : ℝ) + 1) / (3 : ℝ) ^ oddCountQ x N ≤
      |(2 : ℝ) ^ N * (4 * (TQ^[N] x : ℝ) + 1) / (3 : ℝ) ^ oddCountQ x N| := le_abs_self _
  linarith

/-! ### Integer map Um3dZ d and conjugation with TQ -/

def Um3dZ (d : ℕ) (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else (3 * z - d) / 2

def oddCountZ (d : ℕ) (z : ℤ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddCountZ d z k + if ((Um3dZ d)^[k] z) % 2 = 0 then 0 else 1

lemma oddCountZ_add (d : ℕ) (z : ℤ) (i t : ℕ) :
    oddCountZ d z (i + t) = oddCountZ d z i + oddCountZ d ((Um3dZ d)^[i] z) t := by
  induction t with
  | zero => simp [oddCountZ]
  | succ t ih =>
    rw [← Nat.add_assoc, oddCountZ, oddCountZ, ih, add_assoc]
    congr 2
    rw [Nat.add_comm i t, Function.iterate_add_apply]

lemma oddCountZ_mono (d : ℕ) (z : ℤ) {a b : ℕ} (hab : a ≤ b) :
    oddCountZ d z a ≤ oddCountZ d z b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [oddCountZ_add]
  omega

lemma oddCountZ_cycle_mul {d : ℕ} {z : ℤ} {p : ℕ} (hcyc : (Um3dZ d)^[p] z = z) (q : ℕ) :
    oddCountZ d z (q * p) = q * oddCountZ d z p := by
  induction q with
  | zero => simp [oddCountZ]
  | succ q ih =>
    rw [Nat.succ_mul, oddCountZ_add]
    have hq : (Um3dZ d)^[q * p] z = z := by
      clear ih
      induction q with
      | zero => simp
      | succ q ihq => rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ihq, hcyc]
    rw [hq, ih]; ring

lemma rat_num_parity_of_neg_div {d : ℕ} (hd : d % 2 = 1) (z : ℤ) :
    ((-(z : ℚ) / (d : ℚ)).num % 2 = 0) ↔ z % 2 = 0 := by
  set q : ℚ := -(z : ℚ) / (d : ℚ) with hq_def
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hmulQ : (q.num : ℚ) * (d : ℚ) = -(z : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = -(z : ℚ) / (d : ℚ) := by
      rw [Rat.num_div_den]
    field_simp [hden0, hd0] at h1
    linarith
  have hmulZ : q.num * (d : ℤ) = -z * (q.den : ℤ) := by exact_mod_cast hmulQ
  have hdvd : q.den ∣ d := by
    have h1 : q = Rat.divInt (-z) d := by
      rw [hq_def, Rat.divInt_eq_div]
      push_cast; rfl
    rw [h1]
    have hdiv := Rat.den_dvd (-z) d
    exact Int.natCast_dvd_natCast.mp (by simpa using hdiv)
  have hden_odd : (q.den : ℤ) % 2 = 1 := by
    obtain ⟨c, hc⟩ := hdvd
    have hmod_nat := congrArg (· % 2) hc
    rw [Nat.mul_mod] at hmod_nat
    have : q.den % 2 = 1 := by
      by_contra hnot
      have h0 : q.den % 2 = 0 := by omega
      rw [h0, zero_mul, Nat.zero_mod] at hmod_nat
      omega
    exact_mod_cast this
  have hd_odd : (d : ℤ) % 2 = 1 := by exact_mod_cast hd
  have hmod := congrArg (· % 2) hmulZ
  have hL : (q.num * (d : ℤ)) % 2 = q.num % 2 := by
    rw [Int.mul_emod, hd_odd, mul_one, Int.emod_emod]
  have hR : (-z * (q.den : ℤ)) % 2 = (-z) % 2 := by
    rw [Int.mul_emod, hden_odd, mul_one, Int.emod_emod]
  rw [hL, hR] at hmod
  omega

lemma tq_neg_div_eq {d : ℕ} (hd : d % 2 = 1) (z : ℤ) :
    TQ (-(z : ℚ) / (d : ℚ)) = -(Um3dZ d z : ℚ) / (d : ℚ) := by
  have hpar := rat_num_parity_of_neg_div hd z
  unfold TQ Um3dZ
  by_cases hz : z % 2 = 0
  · have hq : (-(z : ℚ) / (d : ℚ)).num % 2 = 0 := hpar.mpr hz
    simp only [hq, hz, ↓reduceIte]
    have h2 : 2 * (z / 2) = z := by omega
    have h2Q : (2 : ℚ) * ((z / 2 : ℤ) : ℚ) = (z : ℚ) := by exact_mod_cast h2
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    field_simp [hd0]
    linarith
  · have hq : ¬ ((-(z : ℚ) / (d : ℚ)).num % 2 = 0) := fun h => hz (hpar.mp h)
    simp only [hq, hz, ↓reduceIte]
    have h2 : 2 * ((3 * z - d) / 2) = 3 * z - d := by omega
    have h2Q : (2 : ℚ) * (((3 * z - d) / 2 : ℤ) : ℚ) = 3 * (z : ℚ) - (d : ℚ) := by
      exact_mod_cast h2
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    field_simp [hd0]
    linarith

lemma tq_iter_neg_div {d : ℕ} (hd : d % 2 = 1) (z : ℤ) (j : ℕ) :
    TQ^[j] (-(z : ℚ) / (d : ℚ)) = -((Um3dZ d)^[j] z : ℚ) / (d : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tq_neg_div_eq hd]

lemma oddCountQ_neg_div {d : ℕ} (hd : d % 2 = 1) (z : ℤ) (N : ℕ) :
    oddCountQ (-(z : ℚ) / (d : ℚ)) N = oddCountZ d z N := by
  induction N with
  | zero => simp [oddCountQ_zero, oddCountZ]
  | succ N ih =>
    rw [oddCountQ_succ, oddCountZ, ih, tq_iter_neg_div hd]
    have hpar := rat_num_parity_of_neg_div hd ((Um3dZ d)^[N] z)
    by_cases hz : (Um3dZ d)^[N] z % 2 = 0
    · have hq : ¬ ((-((Um3dZ d)^[N] z : ℚ) / (d : ℚ)).num % 2 ≠ 0) := not_not.mpr (hpar.mpr hz)
      simp [hz, hq]
    · have hq : (-((Um3dZ d)^[N] z : ℚ) / (d : ℚ)).num % 2 ≠ 0 := fun h => hz (hpar.mp h)
      simp [hz, hq]

/-! ### Affine identity and 2-adic parity-vector bijection for Um3dZ d -/

def corrUm3dZ (d : ℕ) (z : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
    if (Um3dZ d)^[k] z % 2 = 0 then corrUm3dZ d z k
    else 3 * corrUm3dZ d z k + (d : ℤ) * 2 ^ k

lemma corrUm3dZ_nonneg (d : ℕ) (z : ℤ) (k : ℕ) : 0 ≤ corrUm3dZ d z k := by
  induction k with
  | zero => simp [corrUm3dZ]
  | succ k ih =>
    simp only [corrUm3dZ]
    split_ifs
    · exact ih
    · positivity

lemma corrUm3dZ_pos_of_oddCountZ_pos {d : ℕ} (hd : 0 < d) {z : ℤ} {k : ℕ}
    (h : 0 < oddCountZ d z k) : 0 < corrUm3dZ d z k := by
  induction k with
  | zero => simp [oddCountZ] at h
  | succ k ih =>
    simp only [oddCountZ] at h
    simp only [corrUm3dZ]
    split_ifs with hpar
    · simp only [hpar, ↓reduceIte, add_zero] at h
      exact ih h
    · have hc := corrUm3dZ_nonneg d z k
      have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
      have h2k : (0 : ℤ) < 2 ^ k := by positivity
      linarith [mul_pos hdZ h2k]

lemma corrUm3dZ_eq_zero_of_oddCountZ_eq_zero {d : ℕ} {z : ℤ} {k : ℕ}
    (h : oddCountZ d z k = 0) : corrUm3dZ d z k = 0 := by
  induction k with
  | zero => simp [corrUm3dZ]
  | succ k ih =>
    simp only [oddCountZ] at h
    simp only [corrUm3dZ]
    split_ifs with hpar
    · simp only [hpar, ↓reduceIte, add_zero] at h
      exact ih h
    · simp only [hpar, ↓reduceIte] at h
      omega

lemma um3dZ_affine {d : ℕ} (hd : d % 2 = 1) (z : ℤ) (k : ℕ) :
    2 ^ k * (Um3dZ d)^[k] z + corrUm3dZ d z k = 3 ^ oddCountZ d z k * z := by
  induction k with
  | zero => simp [oddCountZ, corrUm3dZ]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [oddCountZ, corrUm3dZ]
    by_cases hpar : (Um3dZ d)^[k] z % 2 = 0
    · simp only [hpar, ↓reduceIte, add_zero]
      have hU : 2 * Um3dZ d ((Um3dZ d)^[k] z) = (Um3dZ d)^[k] z := by
        simp only [Um3dZ, hpar, ↓reduceIte]; omega
      calc 2 ^ (k + 1) * Um3dZ d ((Um3dZ d)^[k] z) + corrUm3dZ d z k
          = 2 ^ k * (2 * Um3dZ d ((Um3dZ d)^[k] z)) + corrUm3dZ d z k := by ring
        _ = 2 ^ k * (Um3dZ d)^[k] z + corrUm3dZ d z k := by rw [hU]
        _ = 3 ^ oddCountZ d z k * z := ih
    · simp only [hpar, ↓reduceIte]
      have hU : 2 * Um3dZ d ((Um3dZ d)^[k] z) + d = 3 * (Um3dZ d)^[k] z := by
        simp only [Um3dZ, hpar, ↓reduceIte]; omega
      calc 2 ^ (k + 1) * Um3dZ d ((Um3dZ d)^[k] z) + (3 * corrUm3dZ d z k + d * 2 ^ k)
          = 2 ^ k * (2 * Um3dZ d ((Um3dZ d)^[k] z) + d) + 3 * corrUm3dZ d z k := by ring
        _ = 2 ^ k * (3 * (Um3dZ d)^[k] z) + 3 * corrUm3dZ d z k := by rw [hU]
        _ = 3 * (2 ^ k * (Um3dZ d)^[k] z + corrUm3dZ d z k) := by ring
        _ = 3 * (3 ^ oddCountZ d z k * z) := by rw [ih]
        _ = 3 ^ (oddCountZ d z k + 1) * z := by rw [pow_succ']; ring

lemma um3dZ_iter_add_pow {d : ℕ} (_hd : d % 2 = 1) (r : ℤ) (k : ℕ) (a : ℤ) :
    (Um3dZ d)^[k] (r + 2 ^ k * a) = (Um3dZ d)^[k] r + 3 ^ oddCountZ d r k * a := by
  induction k generalizing a with
  | zero => simp [oddCountZ]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hpow : r + 2 ^ (k + 1) * a = r + 2 ^ k * (2 * a) := by rw [pow_succ']; ring
    rw [hpow, ih (2 * a)]
    set x := (Um3dZ d)^[k] r with hx_def
    set b := oddCountZ d r k with hb_def
    have hmod : (x + 3 ^ b * (2 * a)) % 2 = x % 2 := by
      have : x + 3 ^ b * (2 * a) = x + 2 * (3 ^ b * a) := by ring
      rw [this]; omega
    simp only [oddCountZ, ← hx_def, ← hb_def]
    by_cases hx : x % 2 = 0
    · have hy : (x + 3 ^ b * (2 * a)) % 2 = 0 := by rw [hmod, hx]
      simp only [Um3dZ, hx, hy, ↓reduceIte, add_zero]
      have : x + 3 ^ b * (2 * a) = x + (3 ^ b * a) * 2 := by ring
      rw [this, Int.add_mul_ediv_right _ _ (by norm_num)]
    · have hy : ¬ ((x + 3 ^ b * (2 * a)) % 2 = 0) := by rw [hmod]; exact hx
      simp only [Um3dZ, hx, hy, ↓reduceIte]
      have hsub : 3 * (x + 3 ^ b * (2 * a)) - d = (3 * x - d) + (3 ^ (b + 1) * a) * 2 := by
        rw [pow_succ']; ring
      rw [hsub, Int.add_mul_ediv_right _ _ (by norm_num)]

lemma oddCountZ_congr {d : ℕ} {n m : ℤ} :
    ∀ k, (∀ i, i < k → ((Um3dZ d)^[i] n % 2 = 0 ↔ (Um3dZ d)^[i] m % 2 = 0)) →
      oddCountZ d n k = oddCountZ d m k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    simp only [oddCountZ]
    rw [ih (fun i hi => h i (by omega))]
    have hk := h k (by omega)
    by_cases hn : (Um3dZ d)^[k] n % 2 = 0
    · simp [hn, hk.mp hn]
    · have hm : ¬ ((Um3dZ d)^[k] m % 2 = 0) := fun h => hn (hk.mpr h)
      simp [hn, hm]

lemma oddCountZ_top {d : ℕ} (hd : d % 2 = 1) (r : ℤ) (k : ℕ) :
    oddCountZ d ((2 : ℤ) ^ k + r) (k + 1) =
      oddCountZ d r k + if (Um3dZ d)^[k] r % 2 = 0 then 1 else 0 := by
  simp only [oddCountZ]
  have hcongr : oddCountZ d ((2 : ℤ) ^ k + r) k = oddCountZ d r k := by
    apply oddCountZ_congr
    intro i hi
    have hdecomp : (2 : ℤ) ^ k + r = r + 2 ^ i * 2 ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi.le, add_comm]
    rw [hdecomp, um3dZ_iter_add_pow hd]
    have heven : (2 : ℤ) ∣ 2 ^ (k - i) := dvd_pow_self (2 : ℤ) (by omega)
    rcases heven with ⟨c, hc⟩
    rw [hc]
    have h2c : (Um3dZ d)^[i] r + 3 ^ oddCountZ d r i * (2 * c) = (Um3dZ d)^[i] r + 2 * (3 ^ oddCountZ d r i * c) := by ring
    rw [h2c]; omega
  rw [hcongr]
  congr 1
  have h1 : (2 : ℤ) ^ k + r = r + 2 ^ k * 1 := by ring
  rw [h1, um3dZ_iter_add_pow hd, mul_one]
  have h3odd : ((3 : ℤ) ^ oddCountZ d r k) % 2 = 1 := by
    have : (3 ^ oddCountZ d r k) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    exact_mod_cast this
  by_cases hr : (Um3dZ d)^[k] r % 2 = 0
  · have : ¬ (((Um3dZ d)^[k] r + 3 ^ oddCountZ d r k) % 2 = 0) := by omega
    simp [hr, this]
  · have : ((Um3dZ d)^[k] r + 3 ^ oddCountZ d r k) % 2 = 0 := by omega
    simp [hr, this]

lemma weighted_sum_um3dZ {d : ℕ} (hd : d % 2 = 1) (w : ℝ) (k : ℕ) :
    ∑ r ∈ Finset.range (2 ^ k), w ^ oddCountZ d (r : ℤ) k = (1 + w) ^ k := by
  induction k with
  | zero => simp [oddCountZ]
  | succ k ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib, pow_succ, ← ih,
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have h0 : oddCountZ d (r : ℤ) (k + 1) =
        oddCountZ d (r : ℤ) k + if (Um3dZ d)^[k] (r : ℤ) % 2 = 0 then 0 else 1 := rfl
    have h1 : oddCountZ d ((2 ^ k + r : ℕ) : ℤ) (k + 1) =
        oddCountZ d (r : ℤ) k + if (Um3dZ d)^[k] (r : ℤ) % 2 = 0 then 1 else 0 := by
      push_cast
      exact oddCountZ_top hd (r : ℤ) k
    rw [h0, h1]
    by_cases hr : (Um3dZ d)^[k] (r : ℤ) % 2 = 0 <;> simp [hr] <;> ring

/-! ### Forward (bounded + all negative → convergence) -/

lemma bounded_neg_impl_conv {x : ℚ} (hx_den : x.den % 2 = 1)
    (hb : ∃ B : ℚ, ∀ j : ℕ, |TQ^[j] x| ≤ B) (hneg : ∀ j : ℕ, TQ^[j] x < 0) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ oddCountQ x t) - ((-(4 * x + 1) : ℚ) : ℝ)| < ε := by
  obtain ⟨B, hB⟩ := hb
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  set d := x.den
  have hd_odd : d % 2 = 1 := hx_den
  have hd_pos : 0 < d := x.den_pos
  have hx0 : x < 0 := hneg 0
  set z0 : ℤ := -x.num
  have hx_eq : x = -(z0 : ℚ) / (d : ℚ) := by
    dsimp [z0, d]
    simp [Rat.num_div_den]
  have hz_pos : ∀ j : ℕ, 0 < (Um3dZ d)^[j] z0 := by
    intro j
    have hj := hneg j
    rw [hx_eq, tq_iter_neg_div hd_odd] at hj
    have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
    have hlt : -((Um3dZ d)^[j] z0 : ℚ) < 0 := (div_neg_iff.mp hj).resolve_left (fun h => by linarith [h.2]) |>.1
    exact_mod_cast (by linarith : (0 : ℚ) < ((Um3dZ d)^[j] z0 : ℚ))
  obtain ⟨M, hM⟩ := exists_nat_gt (B * (d : ℚ))
  have hz_le : ∀ j : ℕ, ((Um3dZ d)^[j] z0).toNat < M := by
    intro j
    have hj := hB j
    rw [hx_eq, tq_iter_neg_div hd_odd] at hj
    have hpos_j := hz_pos j
    have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
    have habs : |-((Um3dZ d)^[j] z0 : ℚ) / (d : ℚ)| = ((Um3dZ d)^[j] z0 : ℚ) / (d : ℚ) := by
      rw [abs_div, abs_neg, abs_of_pos (by exact_mod_cast hpos_j), abs_of_pos hdQ]
    rw [habs, div_le_iff₀ hdQ] at hj
    have hltQ : ((Um3dZ d)^[j] z0 : ℚ) < (M : ℚ) := lt_of_le_of_lt hj hM
    have hltZ : (Um3dZ d)^[j] z0 < (M : ℤ) := by exact_mod_cast hltQ
    omega
  have hmaps : ∀ j ∈ Finset.range (M + 1), ((Um3dZ d)^[j] z0).toNat ∈ Finset.range M := by
    intro j _; exact Finset.mem_range.mpr (hz_le j)
  have hcard : (Finset.range M).card < (Finset.range (M + 1)).card := by simp
  obtain ⟨i, _, j, _, hij, heq_nat⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have heqZ : (Um3dZ d)^[i] z0 = (Um3dZ d)^[j] z0 := by
    have hi := hz_pos i
    have hj := hz_pos j
    omega
  have hij' : ∃ a b, a < b ∧ (Um3dZ d)^[a] z0 = (Um3dZ d)^[b] z0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, heqZ⟩
    · exact ⟨j, i, h, heqZ.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hij'
  let p := j - i
  have hp : 0 < p := by omega
  let zc := (Um3dZ d)^[i] z0
  have hzc : 0 < zc := hz_pos i
  have hcyc : (Um3dZ d)^[p] zc = zc := by
    dsimp [zc, p]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, heq]
  set a := oddCountZ d zc p
  have ha_pos : 0 < a := by
    by_contra ha0
    have ha' : oddCountZ d zc p = 0 := by omega
    have hcorr := corrUm3dZ_eq_zero_of_oddCountZ_eq_zero ha'
    have haff := um3dZ_affine hd_odd zc p
    rw [hcyc, ha', hcorr, pow_zero, one_mul, add_zero] at haff
    have h2p : (1 : ℤ) < 2 ^ p := by exact_mod_cast Nat.one_lt_two_pow hp.ne'
    nlinarith
  have h2lt3 : 2 ^ p < 3 ^ a := by
    have hcorr : 0 < corrUm3dZ d zc p := corrUm3dZ_pos_of_oddCountZ_pos hd_pos ha_pos
    have haff := um3dZ_affine hd_odd zc p
    rw [hcyc] at haff
    change 2 ^ p * zc + corrUm3dZ d zc p = 3 ^ a * zc at haff
    have hmul : (2 : ℤ) ^ p * zc < (3 : ℤ) ^ a * zc := by linarith
    have hltZ : (2 : ℤ) ^ p < (3 : ℤ) ^ a := lt_of_mul_lt_mul_right hmul hzc.le
    exact_mod_cast hltZ
  let r : ℝ := (2 : ℝ) ^ p / (3 : ℝ) ^ a
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast h2lt3
  let C : ℝ := (4 * (B : ℝ) + 1) * (2 : ℝ) ^ (i + p) + 1
  have hC : 0 < C := by
    have : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB0
    positivity
  intro ε hε
  obtain ⟨Q, hQ⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) hr1
  refine ⟨i + Q * p, fun N hN => ?_⟩
  rw [tq_identity, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ N),
    abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ oddCountQ x N)]
  let q := (N - i) / p
  let rem := (N - i) % p
  have hN_eq : N = i + q * p + rem := by
    have hdiv := Nat.div_add_mod (N - i) p
    have hqp : q * p = p * ((N - i) / p) := Nat.mul_comm _ _
    omega
  have hrem_lt : rem < p := Nat.mod_lt (N - i) hp
  have hq_ge : Q ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hb_ge : q * a ≤ oddCountQ x N := by
    rw [hx_eq, oddCountQ_neg_div hd_odd, hN_eq, Nat.add_assoc, oddCountZ_add]
    calc q * a = oddCountZ d zc (q * p) := (oddCountZ_cycle_mul hcyc q).symm
      _ ≤ oddCountZ d zc (q * p + rem) := oddCountZ_mono d zc (Nat.le_add_right _ _)
      _ ≤ oddCountZ d z0 i + oddCountZ d zc (q * p + rem) := Nat.le_add_left _ _
  have h2_le : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (i + p) * ((2 : ℝ) ^ p) ^ q := by
    rw [hN_eq, show i + q * p + rem = (i + rem) + p * q by ring, pow_add, pow_mul]
    gcongr
    linarith
  have h3_ge : ((3 : ℝ) ^ a) ^ q ≤ (3 : ℝ) ^ oddCountQ x N := by
    rw [← pow_mul, mul_comm a q]
    exact pow_le_pow_right₀ (by norm_num) hb_ge
  have hU_le : |4 * (TQ^[N] x : ℝ) + 1| ≤ 4 * (B : ℝ) + 1 := by
    have hBN : |(TQ^[N] x : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB N
    calc |4 * (TQ^[N] x : ℝ) + 1|
        ≤ |4 * (TQ^[N] x : ℝ)| + |1| := abs_add_le _ _
      _ = 4 * |(TQ^[N] x : ℝ)| + 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_one]
      _ ≤ 4 * (B : ℝ) + 1 := by linarith
  calc (2 : ℝ) ^ N * |4 * (TQ^[N] x : ℝ) + 1| / (3 : ℝ) ^ oddCountQ x N
      ≤ ((2 : ℝ) ^ (i + p) * ((2 : ℝ) ^ p) ^ q) * (4 * (B : ℝ) + 1) / ((3 : ℝ) ^ a) ^ q := by
        gcongr
    _ = (4 * (B : ℝ) + 1) * (2 : ℝ) ^ (i + p) * r ^ q := by
        rw [div_pow]; ring
    _ ≤ C * r ^ q := by
        gcongr
        dsimp [C]; linarith
    _ ≤ C * r ^ Q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hq_ge) hC.le
    _ < C * (ε / C) := by gcongr
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-! ### Backward (convergence → bounded) via harmonic bound on Um3dZ d -/

lemma low_odd_endpoint_um3dZ {d m : ℕ} (hd : d % 2 = 1) {z : ℤ}
    (hz_pos : 0 < z) (hz_lt : z < 32 ^ m)
    (ha : oddCountZ d z (5 * m) ≤ 3 * m) :
    (Um3dZ d)^[5 * m] z < 2 * 27 ^ m := by
  have h2 : (2 : ℤ) ^ (5 * m) = 32 ^ m := by rw [pow_mul]; norm_num
  have h3 : (3 : ℤ) ^ (3 * m) = 27 ^ m := by rw [pow_mul]; norm_num
  have hmain : (3 : ℤ) ^ oddCountZ d z (5 * m) ≤ 27 ^ m := by
    rw [← h3]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) ha
  have hcorr : 0 ≤ corrUm3dZ d z (5 * m) := corrUm3dZ_nonneg d z (5 * m)
  have haff := um3dZ_affine hd z (5 * m)
  have hscaled : (32 : ℤ) ^ m * (Um3dZ d)^[5 * m] z < (32 : ℤ) ^ m * (2 * 27 ^ m) := calc
    (32 : ℤ) ^ m * (Um3dZ d)^[5 * m] z
        ≤ (2 : ℤ) ^ (5 * m) * (Um3dZ d)^[5 * m] z + corrUm3dZ d z (5 * m) := by
          rw [h2]; linarith
    _ = (3 : ℤ) ^ oddCountZ d z (5 * m) * z := haff
    _ ≤ (27 : ℤ) ^ m * z := mul_le_mul_of_nonneg_right hmain hz_pos.le
    _ < (27 : ℤ) ^ m * (32 : ℤ) ^ m := mul_lt_mul_of_pos_left hz_lt (by positivity)
    _ ≤ (32 : ℤ) ^ m * (2 * (27 : ℤ) ^ m) := by
          have : (0 : ℤ) < 27 ^ m * 32 ^ m := by positivity
          linarith
  exact lt_of_mul_lt_mul_left hscaled (by positivity)

lemma high_odd_count_um3dZ {d : ℕ} (hd : d % 2 = 1) (s : Finset ℕ) (m : ℕ)
    (h : ∀ x ∈ s, x < 32 ^ m ∧ 3 * m < oddCountZ d (x : ℤ) (5 * m)) :
    (s.card : ℝ) ≤ 30 ^ m := by
  have hsub : s ⊆ Finset.range (2 ^ (5 * m)) := by
    intro x hx
    rw [Finset.mem_range, pow_mul, show (2 : ℕ) ^ 5 = 32 by decide]
    exact (h x hx).1
  have hscaled : (s.card : ℝ) * (3 / 2) ^ (3 * m) ≤ 30 ^ m * (3 / 2) ^ (3 * m) := calc
    _ = ∑ _x ∈ s, (3 / 2 : ℝ) ^ (3 * m) := by simp
    _ ≤ ∑ x ∈ s, (3 / 2 : ℝ) ^ oddCountZ d (x : ℤ) (5 * m) := by
      exact Finset.sum_le_sum fun x hx => pow_le_pow_right₀ (by norm_num) (h x hx).2.le
    _ ≤ ∑ x ∈ Finset.range (2 ^ (5 * m)), (3 / 2 : ℝ) ^ oddCountZ d (x : ℤ) (5 * m) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1 + 3 / 2 : ℝ) ^ (5 * m) := weighted_sum_um3dZ hd _ _
    _ ≤ (30 * (3 / 2 : ℝ) ^ 3) ^ m := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := by rw [mul_pow, pow_mul]
  exact le_of_mul_le_mul_right hscaled (by positivity)

lemma visit_count_um3dZ {d : ℕ} (hd : d % 2 = 1) {z0 : ℤ}
    (hpos : ∀ j, 0 < (Um3dZ d)^[j] z0)
    (hinj : Function.Injective (fun j => (Um3dZ d)^[j] z0))
    (s : Finset ℕ) (m : ℕ) (h : ∀ j ∈ s, (Um3dZ d)^[j] z0 < 32 ^ m) :
    (s.card : ℝ) ≤ 3 * 30 ^ m := by
  let p := fun j : ℕ => oddCountZ d ((Um3dZ d)^[j] z0) (5 * m) ≤ 3 * m
  have hlo : (s.filter p).card ≤ 2 * 27 ^ m := by
    rw [← Finset.card_range (2 * 27 ^ m)]
    apply Finset.card_le_card_of_injOn (fun j => ((Um3dZ d)^[j + 5 * m] z0).toNat)
    · intro j hj
      have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      rw [Finset.mem_coe, Finset.mem_range]
      have hlt : (Um3dZ d)^[j + 5 * m] z0 < 2 * 27 ^ m := by
        rw [Nat.add_comm j, Function.iterate_add_apply]
        exact low_odd_endpoint_um3dZ hd (hpos j) (h j hj'.1) hj'.2
      exact (Int.toNat_lt (hpos (j + 5 * m)).le).mpr (by exact_mod_cast hlt)
    · intro i _ j _ hij
      dsimp at hij
      have hi : (((Um3dZ d)^[i + 5 * m] z0).toNat : ℤ) = (Um3dZ d)^[i + 5 * m] z0 :=
        Int.toNat_of_nonneg (hpos (i + 5 * m)).le
      have hj : (((Um3dZ d)^[j + 5 * m] z0).toNat : ℤ) = (Um3dZ d)^[j + 5 * m] z0 :=
        Int.toNat_of_nonneg (hpos (j + 5 * m)).le
      have heqZ : (Um3dZ d)^[i + 5 * m] z0 = (Um3dZ d)^[j + 5 * m] z0 := by
        linarith [congrArg (Nat.cast (R := ℤ)) hij]
      exact Nat.add_right_cancel (hinj heqZ)
  have hhi : ((s.filter fun j => ¬ p j).card : ℝ) ≤ 30 ^ m := by
    have hinj_nat : Function.Injective (fun j => ((Um3dZ d)^[j] z0).toNat) := by
      intro i j hij
      dsimp at hij
      have hi : (((Um3dZ d)^[i] z0).toNat : ℤ) = (Um3dZ d)^[i] z0 :=
        Int.toNat_of_nonneg (hpos i).le
      have hj : (((Um3dZ d)^[j] z0).toNat : ℤ) = (Um3dZ d)^[j] z0 :=
        Int.toNat_of_nonneg (hpos j).le
      exact hinj (by linarith [congrArg (Nat.cast (R := ℤ)) hij])
    rw [← Finset.card_image_of_injective _ hinj_nat]
    apply high_odd_count_um3dZ hd
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hjs, hj'⟩ := Finset.mem_filter.mp hj
    have hpos_j := hpos j
    have hlt_j := h j hjs
    have heq_cast : ((((Um3dZ d)^[j] z0).toNat : ℕ) : ℤ) = (Um3dZ d)^[j] z0 :=
      Int.toNat_of_nonneg hpos_j.le
    rw [heq_cast]
    exact ⟨(Int.toNat_lt hpos_j.le).mpr (by exact_mod_cast hlt_j), Nat.lt_of_not_ge hj'⟩
  have hadd := Finset.card_filter_add_card_filter_not (s := s) p
  have hsplit : ((s.filter p).card : ℝ) + ((s.filter fun j => ¬ p j).card : ℝ) = s.card :=
    by exact_mod_cast hadd
  have hlo' : ((s.filter p).card : ℝ) ≤ 2 * 27 ^ m := by exact_mod_cast hlo
  have hpow : (27 : ℝ) ^ m ≤ 30 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  linarith

lemma shells_um3dZ {d : ℕ} (hd : d % 2 = 1) {z0 : ℤ} {m : ℕ}
    (hpos : ∀ j, 0 < (Um3dZ d)^[j] z0)
    (hinj : Function.Injective (fun j => (Um3dZ d)^[j] z0))
    (floor_bound : ∀ t, (32 : ℤ) ^ m ≤ (Um3dZ d)^[t] z0) (D : ℕ) (s : Finset ℕ)
    (upper : ∀ t ∈ s, (Um3dZ d)^[t] z0 < 32 ^ (m + D)) :
    (∑ t ∈ s, (1 : ℝ) / ((Um3dZ d)^[t] z0 : ℝ)) ≤
      1440 * ((30 / 32 : ℝ) ^ m - (30 / 32 : ℝ) ^ (m + D)) := by
  induction D generalizing s with
  | zero =>
    have empty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht =>
      (upper t ht).not_ge (floor_bound t)
    simp [empty]
  | succ D ih =>
    let k := m + D
    let p := fun j : ℕ => (Um3dZ d)^[j] z0 < 32 ^ k
    have low := ih (s.filter p) fun j hj => (Finset.mem_filter.mp hj).2
    have high : (∑ j ∈ s.filter (fun j => ¬ p j), (1 : ℝ) / ((Um3dZ d)^[j] z0 : ℝ)) ≤
        90 * (30 / 32 : ℝ) ^ k := calc
      _ ≤ ∑ _j ∈ s.filter (fun j => ¬ p j), (1 : ℝ) / 32 ^ k := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : (32 : ℤ) ^ k ≤ (Um3dZ d)^[j] z0 := le_of_not_gt (Finset.mem_filter.mp hj).2
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj')
      _ = ((s.filter fun j => ¬ p j).card : ℝ) * (1 / 32 ^ k) := by simp
      _ ≤ (3 * 30 ^ (k + 1)) * (1 / 32 ^ k) := by
        gcongr
        apply visit_count_um3dZ hd hpos hinj
        exact fun j hj => upper j (Finset.mem_filter.mp hj).1
      _ = _ := by rw [pow_succ, div_pow]; ring
    rw [← Finset.sum_filter_add_sum_filter_not s p]
    change _ ≤ 1440 * ((30 / 32 : ℝ) ^ m - (30 / 32 : ℝ) ^ (k + 1))
    rw [pow_succ]
    change _ ≤ 1440 * ((30 / 32 : ℝ) ^ m - (30 / 32 : ℝ) ^ k) at low
    linarith

lemma um3dZ_harmonic_bound {d : ℕ} (hd : d % 2 = 1) {z0 : ℤ} {m : ℕ}
    (hpos : ∀ j, 0 < (Um3dZ d)^[j] z0)
    (hinj : Function.Injective (fun j => (Um3dZ d)^[j] z0))
    (floor_bound : ∀ t, (32 : ℤ) ^ m ≤ (Um3dZ d)^[t] z0) (K : ℕ) :
    ∑ t ∈ Finset.range K, (1 : ℝ) / ((Um3dZ d)^[t] z0 : ℝ) ≤ 1440 * (15 / 16 : ℝ) ^ m := by
  let D := ∑ t ∈ Finset.range K, ((Um3dZ d)^[t] z0).toNat
  have upper (t) (ht : t ∈ Finset.range K) : (Um3dZ d)^[t] z0 < 32 ^ (m + D) := by
    have hpos_t := hpos t
    have hle : ((Um3dZ d)^[t] z0).toNat ≤ D :=
      Finset.single_le_sum (f := fun j => ((Um3dZ d)^[j] z0).toNat) (fun _ _ => Nat.zero_le _) ht
    have hlt_nat : ((Um3dZ d)^[t] z0).toNat < 32 ^ (m + D) := calc
      ((Um3dZ d)^[t] z0).toNat ≤ D := hle
      _ < 2 ^ D := Nat.lt_two_pow_self
      _ ≤ 32 ^ D := Nat.pow_le_pow_left (by decide) _
      _ ≤ 32 ^ (m + D) := Nat.pow_le_pow_right (by decide) (by omega)
    have hltZ : (((Um3dZ d)^[t] z0).toNat : ℤ) < (32 : ℤ) ^ (m + D) := by exact_mod_cast hlt_nat
    omega
  have h := shells_um3dZ hd hpos hinj floor_bound D (Finset.range K) upper
  rw [show (30 / 32 : ℝ) = 15 / 16 by norm_num] at h
  linarith [show 0 ≤ (15 / 16 : ℝ) ^ (m + D) by positivity]

lemma um3dZ_bounded_of_repeat (d : ℕ) (z0 : ℤ) (i j : ℕ) (hij : i < j)
    (heq : (Um3dZ d)^[i] z0 = (Um3dZ d)^[j] z0) :
    ∃ B : ℤ, ∀ t : ℕ, |(Um3dZ d)^[t] z0| ≤ B := by
  let B := ∑ k ∈ Finset.range j, |(Um3dZ d)^[k] z0|
  refine ⟨B, fun t => ?_⟩
  have hsmall : ∀ k < j, |(Um3dZ d)^[k] z0| ≤ B := fun k hk =>
    Finset.single_le_sum (f := fun r => |(Um3dZ d)^[r] z0|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hk)
  by_cases ht : t < j
  · exact hsmall t ht
  · let p := j - i
    have hp : 0 < p := by omega
    have hcyc0 : ∀ q, (Um3dZ d)^[i + q * p] z0 = (Um3dZ d)^[i] z0 := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, show i + (q * p + p) = p + (i + q * p) by ring,
          Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
          show p + i = j by omega, ← heq]
    have hcyc : ∀ q r, (Um3dZ d)^[i + q * p + r] z0 = (Um3dZ d)^[i + r] z0 := by
      intro q r
      rw [show i + q * p + r = r + (i + q * p) by ring, Function.iterate_add_apply,
        hcyc0 q, ← Function.iterate_add_apply, show r + i = i + r by ring]
    have hdiv := Nat.div_add_mod (t - i) p
    have hrem : (t - i) % p < p := Nat.mod_lt (t - i) hp
    have hmul : ((t - i) / p) * p = p * ((t - i) / p) := Nat.mul_comm _ _
    have ht_eq : t = i + ((t - i) / p) * p + (t - i) % p := by omega
    rw [ht_eq, hcyc]
    exact hsmall (i + (t - i) % p) (by omega)

lemma prod_one_sub_ge (K : ℕ) (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1) :
    1 - ∑ k ∈ Finset.range K, u k ≤ ∏ k ∈ Finset.range K, (1 - u k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hK := hu K
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range K, u k :=
      Finset.sum_nonneg fun k _ => (hu k).1
    nlinarith [hK.1, hK.2, ih, hsum_nonneg]

noncomputable def R_um3dZ (d : ℕ) (z0 : ℤ) (N : ℕ) : ℝ :=
  (2 : ℝ) ^ N * ((Um3dZ d)^[N] z0 : ℝ) / (3 : ℝ) ^ oddCountZ d z0 N

lemma R_um3dZ_succ {d : ℕ} (hd : d % 2 = 1) {z0 : ℤ}
    (hpos : ∀ j, 0 < (Um3dZ d)^[j] z0) (N : ℕ) :
    R_um3dZ d z0 (N + 1) =
      R_um3dZ d z0 N * (1 - if (Um3dZ d)^[N] z0 % 2 = 0 then 0 else
        (d : ℝ) / (3 * ((Um3dZ d)^[N] z0 : ℝ))) := by
  unfold R_um3dZ
  set z := (Um3dZ d)^[N] z0 with hz_def
  have hzne : (z : ℝ) ≠ 0 := by exact_mod_cast (hpos N).ne'
  have h3ne : (3 : ℝ) ^ oddCountZ d z0 N ≠ 0 := by positivity
  rw [Function.iterate_succ_apply', oddCountZ, ← hz_def]
  by_cases hpar : z % 2 = 0
  · simp only [hpar, ↓reduceIte, add_zero, sub_zero, mul_one]
    have hU : (2 : ℝ) * (Um3dZ d z : ℝ) = (z : ℝ) := by
      have : 2 * Um3dZ d z = z := by simp only [Um3dZ, hpar, ↓reduceIte]; omega
      exact_mod_cast this
    rw [pow_succ]
    field_simp [h3ne]
    linarith
  · simp only [hpar, ↓reduceIte]
    have hU : (2 : ℝ) * (Um3dZ d z : ℝ) + (d : ℝ) = 3 * (z : ℝ) := by
      have : 2 * Um3dZ d z + d = 3 * z := by simp only [Um3dZ, hpar, ↓reduceIte]; omega
      exact_mod_cast this
    rw [pow_succ, pow_succ]
    field_simp [h3ne, hzne]
    linarith

lemma R_um3dZ_add {d : ℕ} (hd : d % 2 = 1) {z0 : ℤ}
    (hpos : ∀ j, 0 < (Um3dZ d)^[j] z0) (N₀ K : ℕ) :
    R_um3dZ d z0 (N₀ + K) =
      R_um3dZ d z0 N₀ * ∏ k ∈ Finset.range K,
        (1 - if (Um3dZ d)^[N₀ + k] z0 % 2 = 0 then 0 else
          (d : ℝ) / (3 * ((Um3dZ d)^[N₀ + k] z0 : ℝ))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Nat.add_assoc, R_um3dZ_succ hd hpos (N₀ + K), ih, Finset.prod_range_succ, mul_assoc]

lemma conv_impl_bounded {x : ℚ} (hx_den : x.den % 2 = 1)
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ oddCountQ x t) - ((-(4 * x + 1) : ℚ) : ℝ)| < ε) :
    ∃ B : ℚ, ∀ j : ℕ, |TQ^[j] x| ≤ B := by
  have hneg := conv_impl_all_neg hconv
  set d := x.den
  have hd_odd : d % 2 = 1 := hx_den
  have hd_pos : 0 < d := x.den_pos
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  set z0 : ℤ := -x.num
  have hx_eq : x = -(z0 : ℚ) / (d : ℚ) := by
    dsimp [z0, d]
    simp [Rat.num_div_den]
  have hz_pos : ∀ j : ℕ, 0 < (Um3dZ d)^[j] z0 := by
    intro j
    have hj := hneg j
    rw [hx_eq, tq_iter_neg_div hd_odd] at hj
    have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
    have hlt : -((Um3dZ d)^[j] z0 : ℚ) < 0 := (div_neg_iff.mp hj).resolve_left (fun h => by linarith [h.2]) |>.1
    exact_mod_cast (by linarith : (0 : ℚ) < ((Um3dZ d)^[j] z0 : ℚ))
  by_contra hunb
  have hinj : Function.Injective (fun j => (Um3dZ d)^[j] z0) := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨B, hB⟩ := um3dZ_bounded_of_repeat d z0 i j h hij
      exfalso; apply hunb
      refine ⟨(B : ℚ) / (d : ℚ), fun t => ?_⟩
      rw [hx_eq, tq_iter_neg_div hd_odd, abs_div, abs_neg,
        abs_of_pos (by exact_mod_cast hd_pos : (0 : ℚ) < (d : ℚ))]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hB t) (by positivity)
    · exact h
    · obtain ⟨B, hB⟩ := um3dZ_bounded_of_repeat d z0 j i h hij.symm
      exfalso; apply hunb
      refine ⟨(B : ℚ) / (d : ℚ), fun t => ?_⟩
      rw [hx_eq, tq_iter_neg_div hd_odd, abs_div, abs_neg,
        abs_of_pos (by exact_mod_cast hd_pos : (0 : ℚ) < (d : ℚ))]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hB t) (by positivity)
  obtain ⟨M₁, hM₁⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 1 / (2880 * (d : ℝ)) by positivity)
    (show (15 / 16 : ℝ) < 1 by norm_num)
  let M := max M₁ d
  have hM_bound : 1440 * (d : ℝ) * (15 / 16 : ℝ) ^ M ≤ 1 / 2 := by
    have hpow : (15 / 16 : ℝ) ^ M ≤ (15 / 16 : ℝ) ^ M₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    have hmul : 1440 * (d : ℝ) * (15 / 16 : ℝ) ^ M₁ < 1 / 2 := by
      have h2880 : 2880 * (d : ℝ) * (15 / 16 : ℝ) ^ M₁ < 1 := by
        have := mul_lt_mul_of_pos_left hM₁ (show (0 : ℝ) < 2880 * (d : ℝ) by positivity)
        rwa [mul_one_div_cancel (by positivity)] at this
      linarith
    have : 1440 * (d : ℝ) * (15 / 16 : ℝ) ^ M ≤ 1440 * (d : ℝ) * (15 / 16 : ℝ) ^ M₁ :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith
  have hd_le_32M : (d : ℤ) ≤ 32 ^ M := by
    have h1 : d ≤ M := le_max_right _ _
    have h2 : M < 2 ^ M := Nat.lt_two_pow_self
    have h3 : 2 ^ M ≤ 32 ^ M := Nat.pow_le_pow_left (by decide) _
    exact_mod_cast (show d ≤ 32 ^ M by omega)
  classical
  let f : Fin (32 ^ M) → ℕ := fun y =>
    if h : ∃ t, (Um3dZ d)^[t] z0 = (y.1 : ℤ) then Classical.choose h else 0
  let N₀ := Finset.univ.sup f + 1
  have hfloor : ∀ k, (32 : ℤ) ^ M ≤ (Um3dZ d)^[N₀ + k] z0 := by
    intro k
    by_contra hlt
    have hpos_k := hz_pos (N₀ + k)
    have hlt_nat : ((Um3dZ d)^[N₀ + k] z0).toNat < 32 ^ M := (Int.toNat_lt hpos_k.le).mpr (by exact_mod_cast lt_of_not_ge hlt)
    let y : Fin (32 ^ M) := ⟨((Um3dZ d)^[N₀ + k] z0).toNat, hlt_nat⟩
    have hy_eq : (y.1 : ℤ) = (Um3dZ d)^[N₀ + k] z0 := by dsimp [y]; omega
    have hex : ∃ t, (Um3dZ d)^[t] z0 = (y.1 : ℤ) := ⟨N₀ + k, hy_eq.symm⟩
    have hspec : (Um3dZ d)^[f y] z0 = (Um3dZ d)^[N₀ + k] z0 := by
      dsimp [f]
      simp only [hex, ↓reduceDIte, ← hy_eq]
      exact Classical.choose_spec hex
    have heq_idx : f y = N₀ + k := hinj hspec
    have hle : f y ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ y)
    omega
  let zN₀ := (Um3dZ d)^[N₀] z0
  have hpos_n : ∀ k, 0 < (Um3dZ d)^[k] zN₀ := fun k => by
    simpa [zN₀, Nat.add_comm N₀, Function.iterate_add_apply] using hz_pos (N₀ + k)
  have hinj_n : Function.Injective (fun k => (Um3dZ d)^[k] zN₀) := by
    intro i j hij
    have hij' : (Um3dZ d)^[N₀ + i] z0 = (Um3dZ d)^[N₀ + j] z0 := by
      simpa [zN₀, Nat.add_comm N₀, Function.iterate_add_apply] using hij
    exact Nat.add_left_cancel (hinj hij')
  have hfloor_n : ∀ k, (32 : ℤ) ^ M ≤ (Um3dZ d)^[k] zN₀ := fun k => by
    simpa [zN₀, Nat.add_comm N₀, Function.iterate_add_apply] using hfloor k
  have hR0 : 0 < R_um3dZ d z0 N₀ := by
    dsimp [R_um3dZ]
    have : (0 : ℝ) < ((Um3dZ d)^[N₀] z0 : ℝ) := by exact_mod_cast hz_pos N₀
    positivity
  let ε : ℝ := (5 / 2 : ℝ) * R_um3dZ d z0 N₀ / (d : ℝ)
  have hε : 0 < ε := by positivity
  obtain ⟨N₁, hN₁⟩ := hconv ε hε
  let N := N₀ + N₁
  have hlt := hN₁ N (Nat.le_add_left N₁ N₀)
  rw [tq_identity] at hlt
  have hzN_ge_d : (d : ℤ) ≤ (Um3dZ d)^[N] z0 := le_trans hd_le_32M (hfloor N₁)
  have h_lower_diff : 3 * R_um3dZ d z0 N / (d : ℝ) ≤
      |(2 : ℝ) ^ N * (4 * (TQ^[N] x : ℝ) + 1) / (3 : ℝ) ^ oddCountQ x N| := by
    have hTQ_eq : (TQ^[N] x : ℝ) = -((Um3dZ d)^[N] z0 : ℝ) / (d : ℝ) := by
      rw [hx_eq, tq_iter_neg_div hd_odd]; push_cast; rfl
    have hodd_eq : oddCountQ x N = oddCountZ d z0 N := by
      rw [hx_eq, oddCountQ_neg_div hd_odd]
    rw [hTQ_eq, hodd_eq]
    have h4zd : (3 : ℝ) * ((Um3dZ d)^[N] z0 : ℝ) ≤ 4 * ((Um3dZ d)^[N] z0 : ℝ) - (d : ℝ) := by
      have : (d : ℝ) ≤ ((Um3dZ d)^[N] z0 : ℝ) := by exact_mod_cast hzN_ge_d
      linarith
    have hrewrite :
        (2 : ℝ) ^ N * (4 * (-((Um3dZ d)^[N] z0 : ℝ) / (d : ℝ)) + 1) / (3 : ℝ) ^ oddCountZ d z0 N =
          -((2 : ℝ) ^ N * (4 * ((Um3dZ d)^[N] z0 : ℝ) - (d : ℝ)) /
            ((3 : ℝ) ^ oddCountZ d z0 N * (d : ℝ))) := by
      field_simp [hdR_pos.ne']
      ring
    rw [hrewrite, abs_neg, abs_of_nonneg (by
      have : (0 : ℝ) ≤ 4 * ((Um3dZ d)^[N] z0 : ℝ) - (d : ℝ) := by
        have : (0 : ℝ) < ((Um3dZ d)^[N] z0 : ℝ) := by exact_mod_cast hz_pos N
        linarith
      positivity)]
    dsimp [R_um3dZ]
    calc 3 * ((2 : ℝ) ^ N * ((Um3dZ d)^[N] z0 : ℝ) / (3 : ℝ) ^ oddCountZ d z0 N) / (d : ℝ)
        = (2 : ℝ) ^ N * (3 * ((Um3dZ d)^[N] z0 : ℝ)) / ((3 : ℝ) ^ oddCountZ d z0 N * (d : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ N * (4 * ((Um3dZ d)^[N] z0 : ℝ) - (d : ℝ)) /
            ((3 : ℝ) ^ oddCountZ d z0 N * (d : ℝ)) := by gcongr
  let u : ℕ → ℝ := fun k =>
    if (Um3dZ d)^[N₀ + k] z0 % 2 = 0 then 0 else (d : ℝ) / (3 * ((Um3dZ d)^[N₀ + k] z0 : ℝ))
  have hu_bounds : ∀ k, 0 ≤ u k ∧ u k ≤ 1 := by
    intro k
    dsimp [u]
    split_ifs
    · exact ⟨le_refl 0, by norm_num⟩
    · have hk_ge : (d : ℝ) ≤ ((Um3dZ d)^[N₀ + k] z0 : ℝ) := by
        exact_mod_cast le_trans hd_le_32M (hfloor k)
      have hk_pos : (0 : ℝ) < ((Um3dZ d)^[N₀ + k] z0 : ℝ) := by linarith
      constructor
      · positivity
      · rw [div_le_one (by linarith)]; linarith
  have hsum_u : ∑ k ∈ Finset.range N₁, u k ≤ 1 / 6 := by
    calc ∑ k ∈ Finset.range N₁, u k
        ≤ ∑ k ∈ Finset.range N₁, ((d : ℝ) / 3) * ((1 : ℝ) / ((Um3dZ d)^[k] zN₀ : ℝ)) := by
          apply Finset.sum_le_sum
          intro k _
          have hk_eq : (Um3dZ d)^[k] zN₀ = (Um3dZ d)^[N₀ + k] z0 := by
            simp [zN₀, Nat.add_comm N₀, Function.iterate_add_apply]
          rw [hk_eq]
          dsimp [u]
          split_ifs
          · have : (0 : ℝ) < ((Um3dZ d)^[N₀ + k] z0 : ℝ) := by exact_mod_cast hz_pos (N₀ + k)
            positivity
          · ring_nf; rfl
      _ = ((d : ℝ) / 3) * ∑ k ∈ Finset.range N₁, (1 : ℝ) / ((Um3dZ d)^[k] zN₀ : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ ((d : ℝ) / 3) * (1440 * (15 / 16 : ℝ) ^ M) := by
          gcongr
          exact um3dZ_harmonic_bound hd_odd hpos_n hinj_n hfloor_n N₁
      _ = (1 / 3 : ℝ) * (1440 * (d : ℝ) * (15 / 16 : ℝ) ^ M) := by ring
      _ ≤ (1 / 3 : ℝ) * (1 / 2 : ℝ) := by gcongr
      _ = 1 / 6 := by norm_num
  have hR_N : (5 / 6 : ℝ) * R_um3dZ d z0 N₀ ≤ R_um3dZ d z0 N := by
    dsimp [N]
    rw [R_um3dZ_add hd_odd hz_pos N₀ N₁]
    have hprod := prod_one_sub_ge N₁ u hu_bounds
    have h56 : (5 / 6 : ℝ) ≤ ∏ k ∈ Finset.range N₁, (1 - u k) := by linarith
    have heq_prod :
        ∏ k ∈ Finset.range N₁, (1 - u k) =
          ∏ k ∈ Finset.range N₁, (1 - if (Um3dZ d)^[N₀ + k] z0 % 2 = 0 then 0 else
            (d : ℝ) / (3 * ((Um3dZ d)^[N₀ + k] z0 : ℝ))) := rfl
    rw [← heq_prod]
    nlinarith [hR0]
  have hε_le : ε ≤ 3 * R_um3dZ d z0 N / (d : ℝ) := by
    dsimp [ε]
    have : (5 / 2 : ℝ) * R_um3dZ d z0 N₀ ≤ 3 * R_um3dZ d z0 N := by linarith
    exact div_le_div_of_nonneg_right this hdR_pos.le
  linarith

end Collatz.P.S0468Aux

open Collatz.P.S0468Aux in
theorem Collatz.P.S0468 : Collatz.S.S0468 := by
  intro x hx_den
  exact ⟨fun hconv => ⟨conv_impl_bounded hx_den hconv, conv_impl_all_neg hconv⟩,
    fun ⟨hb, hneg⟩ => bounded_neg_impl_conv hx_den hb hneg⟩
