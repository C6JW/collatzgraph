import Collatz.S.S0248
import Collatz.P.S0125
import Collatz.P.S0128

namespace Collatz.P.S0248Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.D.CarryLessFamily Collatz.P.S0125Aux

private lemma char_two_add_self (p : R) : p + p = 0 := by
  have h : (2 : R) = 0 := by
    change ((2 : ℕ) : R) = 0
    rw [← map_natCast C 2]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, map_zero]
  calc
    p + p = (2 : R) * p := by ring
    _ = 0 := by rw [h, zero_mul]

private lemma add_pow_two_pow (a b : R) : ∀ j : ℕ, (a + b) ^ (2 ^ j) = a ^ (2 ^ j) + b ^ (2 ^ j)
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_two_pow a b j, add_pow_char (p := 2)]

private lemma poly_ne_zero_of_pos {n : ℕ} (hn : 0 < n) : poly n ≠ 0 := by
  intro h
  have := poly_inj (h.trans poly_zero.symm)
  omega

private lemma step_CL5_even {n : ℕ} (h : n % 2 = 0) : X * poly (CL5 n) = poly n := by
  rw [← Collatz.P.S0128Aux.CLG_five]
  exact step_even h

private lemma step_CL5_odd {n : ℕ} (h : n % 2 = 1) :
    X * poly (CL5 n) = (1 + X ^ 2) * poly n + 1 := by
  rw [← Collatz.P.S0128Aux.CLG_five, ← Collatz.P.S0128Aux.poly_five]
  exact step_odd (by decide) h

private lemma CL5_pos_and_deg_even {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) :
    0 < CL5 n ∧ (poly (CL5 n)).natDegree + 1 = (poly n).natDegree := by
  have hP := step_CL5_even he
  have hne : poly n ≠ 0 := poly_ne_zero_of_pos hn
  have hne' : poly (CL5 n) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hP
    exact hne hP.symm
  have hpos : 0 < CL5 n := by
    by_contra h0
    have : CL5 n = 0 := by omega
    rw [this, poly_zero] at hne'
    exact hne' rfl
  have hdeg := congrArg Polynomial.natDegree hP
  rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := ZMod 2)) hne',
    Polynomial.natDegree_X] at hdeg
  exact ⟨hpos, by omega⟩

private lemma CL5_pos_and_deg_odd {n : ℕ} (hn : 0 < n) (ho : n % 2 = 1) :
    0 < CL5 n ∧ (poly (CL5 n)).natDegree = (poly n).natDegree + 1 := by
  have hP := step_CL5_odd ho
  have hne : poly n ≠ 0 := poly_ne_zero_of_pos hn
  have h1X_deg : (1 + X ^ 2 : R).natDegree = 2 := by
    rw [add_comm]
    have hlt : (1 : R).natDegree < (X ^ 2 : R).natDegree := by simp
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have h1X_ne : (1 + X ^ 2 : R) ≠ 0 := by
    intro h0; rw [h0] at h1X_deg; simp at h1X_deg
  have hmul_deg : ((1 + X ^ 2) * poly n).natDegree = 2 + (poly n).natDegree := by
    rw [Polynomial.natDegree_mul h1X_ne hne, h1X_deg]
  have hrhs_deg : ((1 + X ^ 2) * poly n + 1).natDegree = 2 + (poly n).natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hmul_deg]; simp), hmul_deg]
  have hrhs_ne : (1 + X ^ 2) * poly n + 1 ≠ 0 := by
    intro h0; rw [h0] at hrhs_deg; simp at hrhs_deg; omega
  have hne' : poly (CL5 n) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hP; exact hrhs_ne hP.symm
  have hpos : 0 < CL5 n := by
    by_contra h0
    have : CL5 n = 0 := by omega
    rw [this, poly_zero] at hne'
    exact hne' rfl
  have hdeg := congrArg Polynomial.natDegree hP
  rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := ZMod 2)) hne',
    Polynomial.natDegree_X, hrhs_deg] at hdeg
  exact ⟨hpos, by omega⟩

private noncomputable def Z (P : R) : R := (X ^ 2 + X + 1) * P + 1

private lemma step_Z_odd {n : ℕ} (ho : n % 2 = 1) :
    X * Z (poly (CL5 n)) = (1 + X ^ 2) * Z (poly n) := by
  unfold Z
  calc
    X * ((X ^ 2 + X + 1) * poly (CL5 n) + 1)
        = (X ^ 2 + X + 1) * (X * poly (CL5 n)) + X := by ring
    _ = (X ^ 2 + X + 1) * ((1 + X ^ 2) * poly n + 1) + X := by rw [step_CL5_odd ho]
    _ = (1 + X ^ 2) * ((X ^ 2 + X + 1) * poly n + 1) + (X + X) := by ring
    _ = (1 + X ^ 2) * ((X ^ 2 + X + 1) * poly n + 1) := by rw [char_two_add_self, add_zero]

private lemma iter_odd_Z (y : ℕ) :
    ∀ k, (∀ i, i < k → CL5^[i] y % 2 = 1) →
      X ^ k * Z (poly (CL5^[k] y)) = (1 + X ^ 2) ^ k * Z (poly y)
  | 0, _ => by simp
  | k + 1, ho => by
    have ih := iter_odd_Z y k (fun i hi => ho i (by omega))
    have hstep := step_Z_odd (ho k (by omega))
    rw [Function.iterate_succ_apply']
    calc
      X ^ (k + 1) * Z (poly (CL5 (CL5^[k] y)))
          = X ^ k * (X * Z (poly (CL5 (CL5^[k] y)))) := by rw [pow_succ]; ring
      _ = X ^ k * ((1 + X ^ 2) * Z (poly (CL5^[k] y))) := by rw [hstep]
      _ = (1 + X ^ 2) * (X ^ k * Z (poly (CL5^[k] y))) := by ring
      _ = (1 + X ^ 2) * ((1 + X ^ 2) ^ k * Z (poly y)) := by rw [ih]
      _ = (1 + X ^ 2) ^ (k + 1) * Z (poly y) := by rw [pow_succ']; ring

private lemma iter_even_poly (z : ℕ) :
    ∀ k, (∀ i, i < k → CL5^[i] z % 2 = 0) →
      X ^ k * poly (CL5^[k] z) = poly z
  | 0, _ => by simp
  | k + 1, he => by
    have ih := iter_even_poly z k (fun i hi => he i (by omega))
    have hstep := step_CL5_even (he k (by omega))
    rw [Function.iterate_succ_apply']
    calc
      X ^ (k + 1) * poly (CL5 (CL5^[k] z))
          = X ^ k * (X * poly (CL5 (CL5^[k] z))) := by rw [pow_succ]; ring
      _ = X ^ k * poly (CL5^[k] z) := by rw [hstep]
      _ = poly z := ih

private lemma iter_odd_pos_deg (y : ℕ) (hy : 0 < y) :
    ∀ k, (∀ i, i < k → CL5^[i] y % 2 = 1) →
      0 < CL5^[k] y ∧ (poly (CL5^[k] y)).natDegree = (poly y).natDegree + k
  | 0, _ => ⟨hy, by simp⟩
  | k + 1, ho => by
    obtain ⟨hpos, hdeg⟩ := iter_odd_pos_deg y hy k (fun i hi => ho i (by omega))
    obtain ⟨hpos', hdeg'⟩ := CL5_pos_and_deg_odd hpos (ho k (by omega))
    rw [Function.iterate_succ_apply']
    exact ⟨hpos', by omega⟩

private lemma iter_even_pos_deg (z : ℕ) (hz : 0 < z) :
    ∀ k, (∀ i, i < k → CL5^[i] z % 2 = 0) →
      0 < CL5^[k] z ∧ (poly (CL5^[k] z)).natDegree + k = (poly z).natDegree
  | 0, _ => ⟨hz, by simp⟩
  | k + 1, he => by
    obtain ⟨hpos, hdeg⟩ := iter_even_pos_deg z hz k (fun i hi => he i (by omega))
    obtain ⟨hpos', hdeg'⟩ := CL5_pos_and_deg_even hpos (he k (by omega))
    rw [Function.iterate_succ_apply']
    exact ⟨hpos', by omega⟩

private lemma pow_X_dvd_of_mul {F : R} (hF : F.coeff 0 = 1) :
    ∀ m (Q : R), X ^ m ∣ F * Q → X ^ m ∣ Q
  | 0, _, _ => one_dvd _
  | m + 1, Q, h => by
    have hX : X ∣ F * Q := dvd_trans (dvd_pow_self X (Nat.succ_ne_zero m)) h
    have h0 : (F * Q).coeff 0 = 0 := Polynomial.X_dvd_iff.mp hX
    rw [Polynomial.mul_coeff_zero, hF, one_mul] at h0
    obtain ⟨Q', hQ'⟩ := Polynomial.X_dvd_iff.mpr h0
    have hm : X ^ m ∣ F * Q' := by
      obtain ⟨H, hH⟩ := h
      refine ⟨H, ?_⟩
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
      calc
        X * (F * Q') = F * (X * Q') := by ring
        _ = F * Q := by rw [← hQ']
        _ = X ^ (m + 1) * H := hH
        _ = X * (X ^ m * H) := by rw [pow_succ']; ring
    obtain ⟨K, hK⟩ := pow_X_dvd_of_mul hF m Q' hm
    refine ⟨K, ?_⟩
    rw [hQ', hK, pow_succ', mul_assoc]

private lemma one_add_X_sq_pow_coeffs :
    ∀ n : ℕ, ((1 + X ^ 2 : R) ^ n).coeff (2 * n) = 1 ∧
      (∀ k, 2 * n < k → ((1 + X ^ 2 : R) ^ n).coeff k = 0) ∧
      (1 ≤ n → ((1 + X ^ 2 : R) ^ n).coeff (2 * n - 2) = (n : ZMod 2))
  | 0 => by
    refine ⟨by simp, ?_, by omega⟩
    intro k hk
    simp [Polynomial.coeff_one, show k ≠ 0 by omega]
  | n + 1 => by
    obtain ⟨htop, hhi, hsub⟩ := one_add_X_sq_pow_coeffs n
    have hexp : (1 + X ^ 2 : R) ^ (n + 1) = (1 + X ^ 2) ^ n + X ^ 2 * (1 + X ^ 2) ^ n := by
      rw [pow_succ]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hexp, coeff_add, coeff_X_pow_mul']
      rw [ite_eq_left (by omega : 2 ≤ 2 * (n + 1)),
        show 2 * (n + 1) = 2 * n + 2 by omega,
        show 2 * n + 2 - 2 = 2 * n by omega,
        hhi (2 * n + 2) (by omega), htop, zero_add]
    · intro k hk
      rw [hexp, coeff_add, coeff_X_pow_mul']
      split_ifs with h2
      · rw [hhi k (by omega), hhi (k - 2) (by omega), add_zero]
      · omega
    · intro _
      rw [show 2 * (n + 1) - 2 = 2 * n by omega, hexp, coeff_add, coeff_X_pow_mul']
      cases n with
      | zero => simp
      | succ m =>
        have hle : 2 ≤ 2 * (m + 1) := by omega
        rw [ite_eq_left hle, htop, hsub (by omega)]
        push_cast
        ring

private lemma factor_two_pow : ∀ a : ℕ, 0 < a → ∃ j u : ℕ, a = 2 ^ j * u ∧ u % 2 = 1 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    rcases Nat.mod_two_eq_zero_or_one a with he | ho
    · obtain ⟨j, u, hju, hu⟩ := ih (a / 2) (by omega) (by omega)
      refine ⟨j + 1, u, ?_, hu⟩
      rw [pow_succ', mul_assoc, ← hju]
      omega
    · exact ⟨0, a, by simp, ho⟩

private lemma iter_mod_period {x p : ℕ} (hper : CL5^[p] x = x) (n : ℕ) :
    CL5^[n % p] x = CL5^[n] x := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hmul : ∀ q, CL5^[p * q] x = x := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
    conv_rhs => rw [← Nat.mod_add_div n p]
    rw [Function.iterate_add_apply, hmul (n / p)]

private lemma rotate_minima_card {x p : ℕ} (hp : 0 < p) (hper : CL5^[p] x = x) (r : ℕ) :
    ((Finset.range p).filter
        (fun i => CL5^[i] (CL5^[r] x) % 2 = 0 ∧ CL5^[i + 1] (CL5^[r] x) % 2 = 1)).card =
    ((Finset.range p).filter
        (fun i => CL5^[i] x % 2 = 0 ∧ CL5^[i + 1] x % 2 = 1)).card := by
  refine Finset.card_bij (fun i _ => (i + r) % p) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨Nat.mod_lt _ hp, ?_⟩
    have h0 : CL5^[(i + r) % p] x = CL5^[i] (CL5^[r] x) := by
      rw [iter_mod_period hper, Function.iterate_add_apply]
    have h1 : CL5^[(i + r) % p + 1] x = CL5^[i + 1] (CL5^[r] x) := by
      rw [Function.iterate_succ_apply', h0, Function.iterate_succ_apply']
    rw [h0, h1]
    exact hi.2
  · intro i₁ hi₁ i₂ hi₂ hEq
    simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    have hmod : (i₁ + r) % p = (i₂ + r) % p := hEq
    have hd₁ := Nat.div_add_mod (i₁ + r) p
    have hd₂ := Nat.div_add_mod (i₂ + r) p
    by_cases hlt : (i₁ + r) / p < (i₂ + r) / p
    · have : p * ((i₁ + r) / p + 1) ≤ p * ((i₂ + r) / p) := Nat.mul_le_mul_left p (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · by_cases hgt : (i₂ + r) / p < (i₁ + r) / p
      · have : p * ((i₂ + r) / p + 1) ≤ p * ((i₁ + r) / p) := Nat.mul_le_mul_left p (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      · have hq : (i₁ + r) / p = (i₂ + r) / p := by omega
        rw [hq] at hd₁
        omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    let i := (b + p - r % p) % p
    have hi_lt : i < p := Nat.mod_lt _ hp
    have himod : (i + r) % p = b := by
      have hrlt : r % p < p := Nat.mod_lt r hp
      have h1 : (i + r) % p = ((b + p - r % p) + r % p) % p := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod (b + p - r % p), Nat.mod_mod]
      rw [h1, show b + p - r % p + r % p = b + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hb.1]
    refine ⟨i, ?_, himod⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hi_lt, ?_⟩
    have h0 : CL5^[i] (CL5^[r] x) = CL5^[b] x := by
      rw [← Function.iterate_add_apply, ← iter_mod_period hper, himod]
    have h1 : CL5^[i + 1] (CL5^[r] x) = CL5^[b + 1] x := by
      rw [Function.iterate_succ_apply', h0, Function.iterate_succ_apply']
    rw [h0, h1]
    exact hb.2

end Collatz.P.S0248Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.D.CarryLessFamily
  Collatz.P.S0125Aux Collatz.P.S0248Aux in
theorem Collatz.P.S0248 : Collatz.S.S0248 := by
  intro x p hp hper hcard
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard
  have hr_mem : r ∈ (Finset.range p).filter
      (fun i => CL5^[i] x % 2 = 0 ∧ CL5^[i + 1] x % 2 = 1) := by
    rw [hr_eq]; exact Finset.mem_singleton_self r
  simp only [Finset.mem_filter, Finset.mem_range] at hr_mem
  obtain ⟨hr_lt, hr_ev, hr_odd⟩ := hr_mem
  let y := CL5^[r + 1] x
  have hy_odd : y % 2 = 1 := hr_odd
  have hy_pos : 0 < y := by omega
  have hper_y : CL5^[p] y = y := by
    dsimp only [y]
    rw [← Function.iterate_add_apply, add_comm p (r + 1), Function.iterate_add_apply, hper]
  have hcard_y : ((Finset.range p).filter
      (fun i => CL5^[i] y % 2 = 0 ∧ CL5^[i + 1] y % 2 = 1)).card = 1 := by
    simpa [y] using (rotate_minima_card hp hper (r + 1)).trans hcard
  have hlast_ev : CL5^[p - 1] y % 2 = 0 := by
    have h1 : CL5^[p - 1] y = CL5^[r] x := by
      simp only [y, ← Function.iterate_add_apply]
      rw [show p - 1 + (r + 1) = r + p by omega, Function.iterate_add_apply, hper]
    rw [h1]; exact hr_ev
  have hlast_mem : p - 1 ∈ (Finset.range p).filter
      (fun i => CL5^[i] y % 2 = 0 ∧ CL5^[i + 1] y % 2 = 1) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hlast_ev, ?_⟩
    rw [show p - 1 + 1 = p by omega, hper_y]
    exact hy_odd
  have hfilter_y : (Finset.range p).filter
      (fun i => CL5^[i] y % 2 = 0 ∧ CL5^[i + 1] y % 2 = 1) = {p - 1} := by
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard_y
    rw [hm] at hlast_mem ⊢
    have : p - 1 = m := Finset.mem_singleton.mp hlast_mem
    rw [this]
  have hex_ev : ∃ i, CL5^[i] y % 2 = 0 := ⟨p - 1, hlast_ev⟩
  classical
  let a := Nat.find hex_ev
  have ha_ev : CL5^[a] y % 2 = 0 := Nat.find_spec hex_ev
  have ha_le : a ≤ p - 1 := Nat.find_min' hex_ev hlast_ev
  have ha_pos : 0 < a := by
    by_contra h0
    have : a = 0 := by omega
    rw [this] at ha_ev
    simp at ha_ev
    omega
  have ha_odd : ∀ i, i < a → CL5^[i] y % 2 = 1 := by
    intro i hi
    have hne : CL5^[i] y % 2 ≠ 0 := Nat.find_min hex_ev hi
    omega
  have hrest_ev : ∀ t, a + t < p → CL5^[a + t] y % 2 = 0 := by
    intro t
    induction t with
    | zero => intro _; simpa using ha_ev
    | succ t ih =>
      intro hlt
      have hcur : CL5^[a + t] y % 2 = 0 := ih (by omega)
      rcases Nat.mod_two_eq_zero_or_one (CL5^[a + t + 1] y) with he | ho
      · exact he
      · have hmem : a + t ∈ (Finset.range p).filter
            (fun i => CL5^[i] y % 2 = 0 ∧ CL5^[i + 1] y % 2 = 1) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hcur, ho⟩
        rw [hfilter_y, Finset.mem_singleton] at hmem
        omega
  -- Degree balance: p = 2 * a
  obtain ⟨hza_pos, hza_deg⟩ := iter_odd_pos_deg y hy_pos a ha_odd
  let z := CL5^[a] y
  have hze : ∀ i, i < p - a → CL5^[i] z % 2 = 0 := by
    intro i hi
    simp only [z, ← Function.iterate_add_apply, add_comm i a]
    exact hrest_ev i (by omega)
  obtain ⟨_, hzp_deg⟩ := iter_even_pos_deg z hza_pos (p - a) hze
  have hzp_eq : CL5^[p - a] z = y := by
    simp only [z, ← Function.iterate_add_apply, show p - a + a = p by omega, hper_y]
  rw [hzp_eq] at hzp_deg
  dsimp only [z] at hzp_deg
  have hp_eq : p = 2 * a := by omega
  -- Polynomial identity
  have hZ_eq : X ^ a * Z (poly z) = (1 + X ^ 2) ^ a * Z (poly y) :=
    iter_odd_Z y a ha_odd
  have hpoly_z : poly z = X ^ a * poly y := by
    have he := iter_even_poly z a (by intro i hi; exact hze i (by omega))
    have hz_back : CL5^[a] z = y := by
      simpa [show p - a = a by omega] using hzp_eq
    rw [hz_back] at he
    exact he.symm
  have hmain : ((1 + X ^ 2) ^ a + X ^ (2 * a)) * Z (poly y) = X ^ a * (X ^ a + 1) := by
    have hZa : X ^ a * Z (poly z) = X ^ (2 * a) * Z (poly y) + X ^ (2 * a) + X ^ a := by
      rw [hpoly_z]
      unfold Z
      have h2a : (X ^ a : R) * X ^ a = X ^ (2 * a) := by
        rw [← pow_add, show a + a = 2 * a by omega]
      calc
        X ^ a * ((X ^ 2 + X + 1) * (X ^ a * poly y) + 1)
            = (X ^ a * X ^ a) * ((X ^ 2 + X + 1) * poly y) + X ^ a := by ring
        _ = X ^ (2 * a) * ((X ^ 2 + X + 1) * poly y) + (X ^ (2 * a) + X ^ (2 * a)) + X ^ a := by
            rw [h2a, char_two_add_self, add_zero]
        _ = X ^ (2 * a) * ((X ^ 2 + X + 1) * poly y + 1) + X ^ (2 * a) + X ^ a := by ring
    rw [hZa] at hZ_eq
    have hsum := congrArg (fun q : R => q + (X ^ (2 * a) * Z (poly y) + X ^ (2 * a) + X ^ a)) hZ_eq
    have h2a' : (X ^ (2 * a) : R) + X ^ a = X ^ a * (X ^ a + 1) := by
      rw [mul_add, mul_one, ← pow_add, show a + a = 2 * a by omega]
    calc
      ((1 + X ^ 2) ^ a + X ^ (2 * a)) * Z (poly y)
          = ((1 + X ^ 2) ^ a * Z (poly y) + X ^ (2 * a) * Z (poly y)) +
            ((X ^ (2 * a) + X ^ a) + (X ^ (2 * a) + X ^ a)) := by
            rw [char_two_add_self, add_zero]; ring
      _ = ((1 + X ^ 2) ^ a * Z (poly y) + (X ^ (2 * a) * Z (poly y) + X ^ (2 * a) + X ^ a)) +
            (X ^ (2 * a) + X ^ a) := by ring
      _ = ((X ^ (2 * a) * Z (poly y) + X ^ (2 * a) + X ^ a) +
            (X ^ (2 * a) * Z (poly y) + X ^ (2 * a) + X ^ a)) + (X ^ (2 * a) + X ^ a) := by
            rw [← hsum]
      _ = X ^ (2 * a) + X ^ a := by rw [char_two_add_self, zero_add]
      _ = X ^ a * (X ^ a + 1) := h2a'
  have hF0 : ((1 + X ^ 2 : R) ^ a).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]
    simp
  have hXa_dvd : X ^ a ∣ Z (poly y) :=
    pow_X_dvd_of_mul hF0 a (Z (poly y)) ⟨Z (poly z), hZ_eq.symm⟩
  obtain ⟨W, hW⟩ := hXa_dvd
  have hdiv : ((1 + X ^ 2) ^ a + X ^ (2 * a)) * W = X ^ a + 1 := by
    apply mul_left_cancel₀ (pow_ne_zero a (Polynomial.X_ne_zero (R := ZMod 2)))
    calc
      X ^ a * (((1 + X ^ 2) ^ a + X ^ (2 * a)) * W)
          = ((1 + X ^ 2) ^ a + X ^ (2 * a)) * (X ^ a * W) := by ring
      _ = ((1 + X ^ 2) ^ a + X ^ (2 * a)) * Z (poly y) := by rw [← hW]
      _ = X ^ a * (X ^ a + 1) := hmain
  -- Factor a = 2^j * u with u odd
  obtain ⟨j, u, hju, hu_odd⟩ := factor_two_pow a ha_pos
  have hu_eq : u = 1 := by
    by_contra hu_ne
    have hu3 : 3 ≤ u := by omega
    let Q : R := (1 + X ^ 2) ^ u + X ^ (2 * u)
    have hQ_coeff : Q.coeff (2 * u - 2) = 1 := by
      simp only [Q, coeff_add]
      have h1 := (one_add_X_sq_pow_coeffs u).2.2 (by omega)
      have h2 : (X ^ (2 * u) : R).coeff (2 * u - 2) = 0 := by
        rw [coeff_X_pow, ite_eq_right (by omega)]
      have hu_zmod : (u : ZMod 2) = 1 := bit_one hu_odd
      rw [h1, h2, hu_zmod, add_zero]
    have hQ_ne : Q ≠ 0 := by
      intro h0; rw [h0, Polynomial.coeff_zero] at hQ_coeff; exact one_ne_zero hQ_coeff.symm
    have hQ_deg : 2 * u - 2 ≤ Q.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hQ_coeff]; exact one_ne_zero)
    have hpow_eq : (1 + X ^ 2 : R) ^ a + X ^ (2 * a) = Q ^ (2 ^ j) := by
      rw [hju, add_pow_two_pow, ← pow_mul, ← pow_mul, mul_comm u (2 ^ j),
        show 2 * (2 ^ j * u) = 2 * u * 2 ^ j by ring]
    have hLHS_ne : (1 + X ^ 2 : R) ^ a + X ^ (2 * a) ≠ 0 := by
      rw [hpow_eq]; exact pow_ne_zero _ hQ_ne
    have hRHS_ne : (X ^ a + 1 : R) ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : R => q.coeff a) h0
      simp [coeff_X_pow, coeff_one, show a ≠ 0 by omega] at hc
    have hW_ne : W ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hdiv; exact hRHS_ne hdiv.symm
    have hdeg_div : ((1 + X ^ 2 : R) ^ a + X ^ (2 * a)).natDegree ≤ (X ^ a + 1 : R).natDegree := by
      have h := congrArg Polynomial.natDegree hdiv
      rw [Polynomial.natDegree_mul hLHS_ne hW_ne] at h
      omega
    have hRHS_deg : (X ^ a + 1 : R).natDegree ≤ a := by
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    have hLHS_deg : 2 ^ j * (2 * u - 2) ≤ ((1 + X ^ 2 : R) ^ a + X ^ (2 * a)).natDegree := by
      rw [hpow_eq, Polynomial.natDegree_pow]
      exact Nat.mul_le_mul_left (2 ^ j) hQ_deg
    have hbound : 2 ^ j * (2 * u - 2) ≤ 2 ^ j * u := by
      rw [← hju]; exact hLHS_deg.trans (hdeg_div.trans hRHS_deg)
    have h2j_pos : 0 < 2 ^ j := by positivity
    have hcancel : 2 * u - 2 ≤ u := Nat.le_of_mul_le_mul_left hbound h2j_pos
    omega
  refine ⟨j + 1, ?_⟩
  rw [hp_eq, hju, hu_eq, mul_one, pow_succ']
