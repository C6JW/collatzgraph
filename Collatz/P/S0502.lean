import Collatz.S.S0502
import Collatz.P.S0125
import Collatz.P.S0365

namespace Collatz.P.S0502Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux Collatz.P.S0365Aux

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma coeff_eq_one_iff_natDegree_eq {P : R} {p : ℕ} (hP : P ≠ 0) (hle : P.natDegree ≤ p) :
    P.natDegree = p ↔ P.coeff p = 1 := by
  constructor
  · intro hdeg
    have hne : P.coeff p ≠ 0 := by
      rw [← hdeg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP
    exact zmod2_eq_one_of_ne_zero hne
  · intro h1
    have hge : p ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [h1]; exact one_ne_zero)
    omega

private lemma coeff_eq_ite_of_le {P : R} {p : ℕ} (hP : P ≠ 0) (hle : P.natDegree ≤ p) :
    P.coeff p = if P.natDegree = p then (1 : ZMod 2) else 0 := by
  by_cases h : P.natDegree = p
  · rw [ite_eq_left h]
    exact (coeff_eq_one_iff_natDegree_eq hP hle).mp h
  · rw [ite_eq_right h]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma natCast_zmod2_eq_one_iff (c : ℕ) : (c : ZMod 2) = 1 ↔ c % 2 = 1 := by
  constructor
  · intro h
    have := parity_eq h
    simpa using this
  · intro h
    exact bit_one h

private lemma finset_sum_coeff' {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) (p : ℕ) :
    (∑ i ∈ s, f i).coeff p = ∑ i ∈ s, (f i).coeff p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

end Collatz.P.S0502Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux Collatz.P.S0365Aux Collatz.P.S0502Aux in
theorem Collatz.P.S0502 : Collatz.S.S0502 := by
  intro m n p j u hm hm5 hn hp hcyc hmin ha hu
  set d := Nat.log 2 m with hd_def
  have hd_eq : (poly m).natDegree = d := poly_natDegree_eq_log m (by omega)
  have hd_ge2 : 2 ≤ d := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ m)
  have ha' : oddCnt m n p = 2 ^ j * u := ha
  have hp_eq : p = d * (2 ^ j * u) := by
    have h := (CLG_iter_deg hm hm5 n hn p).2
    rw [hcyc, hd_eq, ha'] at h
    omega
  -- Cycle equation for Z m (poly n)
  have hZ_eq := iter_Z_eq hm n p
  rw [hcyc, ha'] at hZ_eq
  set E := (Finset.range p).filter (fun i => (CLG m)^[i] n % 2 = 0) with hE_def
  set T : ℕ → R := fun r => (poly m) ^ (2 ^ j * u - oddCnt m n r) * X ^ r * (X + 1) with hT_def
  have hmain : (X ^ p + (poly m) ^ (2 ^ j * u)) * Z m (poly n) = ∑ r ∈ E, T r := by
    calc
      (X ^ p + (poly m) ^ (2 ^ j * u)) * Z m (poly n)
          = X ^ p * Z m (poly n) + (poly m) ^ (2 ^ j * u) * Z m (poly n) := by ring
      _ = ((poly m) ^ (2 ^ j * u) * Z m (poly n) + ∑ r ∈ E, T r) +
            (poly m) ^ (2 ^ j * u) * Z m (poly n) := by rw [hZ_eq]
      _ = ((poly m) ^ (2 ^ j * u) * Z m (poly n) + (poly m) ^ (2 ^ j * u) * Z m (poly n)) +
            ∑ r ∈ E, T r := by ring
      _ = ∑ r ∈ E, T r := by rw [char_two_add_self, zero_add]
  -- Exact degree of each term T r for r ∈ E
  have hX1_deg : (X + 1 : R).natDegree = 1 := by
    have hlt : (1 : R).natDegree < (X : R).natDegree := by simp
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X]
  have hX1_ne : (X + 1 : R) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hX1_deg; omega
  have hm_ne : poly m ≠ 0 := poly_ne_zero_of_pos (by omega)
  have hT_info : ∀ r ∈ E, T r ≠ 0 ∧ (T r).natDegree ≤ p ∧
      ((T r).natDegree = p ↔ Nat.log 2 ((CLG m)^[r + 1] n) = Nat.log 2 n) := by
    intro r hr
    have hrl : r < p := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hre : (CLG m)^[r] n % 2 = 0 := (Finset.mem_filter.mp hr).2
    have hcnt_r1 : oddCnt m n (r + 1) = oddCnt m n r := by
      unfold oddCnt
      rw [Finset.range_add_one, Finset.filter_insert]
      have hne : ¬ ((CLG m)^[r] n % 2 = 1) := by omega
      simp [hne]
    have hcnt_le : oddCnt m n r ≤ 2 ^ j * u := by
      rw [← ha']
      unfold oddCnt
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
    obtain ⟨hpos_r1, hdeg_r1⟩ := CLG_iter_deg hm hm5 n hn (r + 1)
    rw [hd_eq, hcnt_r1, poly_natDegree_eq_log _ hpos_r1, poly_natDegree_eq_log n hn] at hdeg_r1
    have hmin_r1 : Nat.log 2 n ≤ Nat.log 2 ((CLG m)^[r + 1] n) := by
      by_cases hlt : r + 1 < p
      · exact hmin (r + 1) hlt
      · have heqp : r + 1 = p := by omega
        rw [heqp, hcyc]
    have hpow_ne : (poly m) ^ (2 ^ j * u - oddCnt m n r) ≠ 0 := pow_ne_zero _ hm_ne
    have hXr_ne : (X ^ r : R) ≠ 0 := pow_ne_zero _ (Polynomial.X_ne_zero (R := ZMod 2))
    have hT_ne : T r ≠ 0 := mul_ne_zero (mul_ne_zero hpow_ne hXr_ne) hX1_ne
    have hT_deg : (T r).natDegree = (2 ^ j * u - oddCnt m n r) * d + r + 1 := by
      simp only [T]
      rw [Polynomial.natDegree_mul (mul_ne_zero hpow_ne hXr_ne) hX1_ne,
        Polynomial.natDegree_mul hpow_ne hXr_ne,
        Polynomial.natDegree_pow, hd_eq, Polynomial.natDegree_X_pow, hX1_deg]
    have hsub : (2 ^ j * u - oddCnt m n r) * d = d * (2 ^ j * u) - d * oddCnt m n r := by
      rw [Nat.mul_comm, Nat.mul_sub]
    have hle_mul : d * oddCnt m n r ≤ d * (2 ^ j * u) := Nat.mul_le_mul_left d hcnt_le
    refine ⟨hT_ne, ?_, ?_⟩
    · rw [hT_deg, hsub, ← hp_eq]
      omega
    · rw [hT_deg, hsub, ← hp_eq]
      omega
  have hrhs_le : (∑ r ∈ E, T r).natDegree ≤ p :=
    Polynomial.natDegree_sum_le_of_forall_le E T (fun r hr => (hT_info r hr).2.1)
  -- Exact LHS degree
  set l := m - 2 ^ d with hl_def
  have h2d_le : 2 ^ d ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : m < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hl_pos : 0 < l := by
    have h2d_even : 2 ^ d % 2 = 0 := by
      have : d = (d - 1) + 1 := by omega
      rw [this, pow_succ]; omega
    omega
  have hl_lt : l < 2 ^ d := by rw [pow_succ'] at hm_lt; omega
  have hm_poly : poly m = X ^ d + poly l := by
    have hsum : m = 2 ^ d + l := by omega
    conv_lhs => rw [hsum]
    exact poly_two_pow_add d l hl_lt
  have hL_ne : poly l ≠ 0 := poly_ne_zero_of_pos hl_pos
  have hL_deg : (poly l).natDegree = Nat.log 2 l := poly_natDegree_eq_log l hl_pos
  have hL_lt : (poly l).natDegree < d := by
    rw [hL_deg]
    exact Nat.log_lt_of_lt_pow (by omega) hl_lt
  obtain ⟨hodd_ne, hodd_deg⟩ := deg_X_pow_add_M_pow_odd_clean hL_ne hL_lt hu
  have hden_eq : X ^ p + (poly m) ^ (2 ^ j * u) = ((X ^ d + poly l) ^ u + X ^ (d * u)) ^ (2 ^ j) := by
    rw [hp_eq, hm_poly, add_pow_two_pow, ← pow_mul, ← pow_mul, add_comm]
    congr 2 <;> ring
  have hden_ne : X ^ p + (poly m) ^ (2 ^ j * u) ≠ 0 := by
    rw [hden_eq]; exact pow_ne_zero _ hodd_ne
  have hden_deg : (X ^ p + (poly m) ^ (2 ^ j * u)).natDegree =
      2 ^ j * (d * (u - 1) + Nat.log 2 l) := by
    rw [hden_eq, Polynomial.natDegree_pow, hodd_deg, hL_deg]
  obtain ⟨hZ_ne, hZ_deg⟩ := deg_Z hm5 hn
  have hlhs_ne : (X ^ p + (poly m) ^ (2 ^ j * u)) * Z m (poly n) ≠ 0 :=
    mul_ne_zero hden_ne hZ_ne
  have hlhs_deg : ((X ^ p + (poly m) ^ (2 ^ j * u)) * Z m (poly n)).natDegree =
      2 ^ j * (d * (u - 1) + Nat.log 2 l) + (d + Nat.log 2 n) := by
    rw [Polynomial.natDegree_mul hden_ne hZ_ne, hden_deg, hZ_deg, hd_eq,
      poly_natDegree_eq_log n hn]
  have hstep : 2 ^ j * (d * (u - 1) + Nat.log 2 l) + 2 ^ j * (d - Nat.log 2 l) = p := by
    have hu1 : 1 ≤ u := by omega
    rw [hp_eq]
    calc
      2 ^ j * (d * (u - 1) + Nat.log 2 l) + 2 ^ j * (d - Nat.log 2 l)
          = 2 ^ j * (d * (u - 1) + Nat.log 2 l + (d - Nat.log 2 l)) := by rw [← Nat.mul_add]
      _ = 2 ^ j * (d * (u - 1) + d) := by congr 1; omega
      _ = 2 ^ j * (d * u) := by
            congr 1
            calc
              d * (u - 1) + d = d * (u - 1) + d * 1 := by ring
              _ = d * (u - 1 + 1) := by rw [← Nat.mul_add]
              _ = d * u := by rw [Nat.sub_add_cancel hu1]
      _ = d * (2 ^ j * u) := by ring
  -- Compute coefficient of X^p on RHS
  have hcoeff_rhs : (∑ r ∈ E, T r).coeff p =
      ((E.filter (fun r => Nat.log 2 ((CLG m)^[r + 1] n) = Nat.log 2 n)).card : ZMod 2) := by
    rw [finset_sum_coeff']
    have hterm : ∀ r ∈ E, (T r).coeff p =
        if Nat.log 2 ((CLG m)^[r + 1] n) = Nat.log 2 n then (1 : ZMod 2) else 0 := by
      intro r hr
      obtain ⟨hT_ne, hT_le, hT_iff⟩ := hT_info r hr
      rw [coeff_eq_ite_of_le hT_ne hT_le]
      by_cases h : (T r).natDegree = p
      · rw [ite_eq_left h, ite_eq_left (hT_iff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hT_iff.mpr h'))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  -- Bijection between E.filter (...) and (Finset.range p).filter (...)
  have hcard_eq : (E.filter (fun r => Nat.log 2 ((CLG m)^[r + 1] n) = Nat.log 2 n)).card =
      ((Finset.range p).filter (fun i => Nat.log 2 ((CLG m)^[i] n) = Nat.log 2 n)).card := by
    refine Finset.card_bij (fun r _ => (r + 1) % p) ?_ ?_ ?_
    · intro r hr
      simp only [E, Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨Nat.mod_lt _ hp, ?_⟩
      by_cases hlt : r + 1 < p
      · rw [Nat.mod_eq_of_lt hlt]; exact hr.2
      · have heqp : r + 1 = p := by omega
        rw [heqp, Nat.mod_self]
        simp [hcyc]
    · intro r1 hr1 r2 hr2 heq
      simp only [E, Finset.mem_filter, Finset.mem_range] at hr1 hr2
      have h1 : r1 < p := hr1.1.1
      have h2 : r2 < p := hr2.1.1
      by_cases h1p : r1 + 1 < p <;> by_cases h2p : r2 + 1 < p
      · rw [Nat.mod_eq_of_lt h1p, Nat.mod_eq_of_lt h2p] at heq; omega
      · have h2e : r2 + 1 = p := by omega
        rw [Nat.mod_eq_of_lt h1p, h2e, Nat.mod_self] at heq; omega
      · have h1e : r1 + 1 = p := by omega
        rw [h1e, Nat.mod_self, Nat.mod_eq_of_lt h2p] at heq; omega
      · omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      let r := if i = 0 then p - 1 else i - 1
      have hr_lt : r < p := by dsimp only [r]; split_ifs <;> omega
      have hmod : (r + 1) % p = i := by
        dsimp only [r]
        split_ifs with hi0
        · rw [show p - 1 + 1 = p by omega, Nat.mod_self, hi0]
        · rw [show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi.1]
      have hiter : (CLG m)^[r + 1] n = (CLG m)^[i] n := by
        dsimp only [r]
        split_ifs with hi0
        · rw [show p - 1 + 1 = p by omega, hcyc, hi0]; rfl
        · rw [show i - 1 + 1 = i by omega]
      have hre : (CLG m)^[r] n % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one ((CLG m)^[r] n) with he | ho
        · exact he
        · exfalso
          obtain ⟨hpos_r, hdeg_r⟩ := CLG_iter_deg hm hm5 n hn r
          obtain ⟨hpos_r1, hdeg_r1⟩ := CLG_iter_deg hm hm5 n hn (r + 1)
          have hcnt_r1 : oddCnt m n (r + 1) = oddCnt m n r + 1 := by
            unfold oddCnt
            rw [Finset.range_add_one, Finset.filter_insert]
            have hnotmem : r ∉ (Finset.range r).filter (fun k => (CLG m)^[k] n % 2 = 1) := by simp
            simp [ho, Finset.card_insert_of_notMem hnotmem]
          rw [hd_eq, poly_natDegree_eq_log _ hpos_r, poly_natDegree_eq_log n hn] at hdeg_r
          rw [hd_eq, hcnt_r1, poly_natDegree_eq_log _ hpos_r1, poly_natDegree_eq_log n hn] at hdeg_r1
          have hmin_r : Nat.log 2 n ≤ Nat.log 2 ((CLG m)^[r] n) := hmin r hr_lt
          rw [hiter, hi.2] at hdeg_r1
          rw [Nat.mul_succ] at hdeg_r1
          omega
      refine ⟨r, ?_, hmod⟩
      simp only [E, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨hr_lt, hre⟩, by rw [hiter]; exact hi.2⟩
  -- Put everything together
  have hrhs_ne : ∑ r ∈ E, T r ≠ 0 := by rw [← hmain]; exact hlhs_ne
  calc
    Nat.log 2 n + d = 2 ^ j * (d - Nat.log 2 l)
        ↔ ((X ^ p + (poly m) ^ (2 ^ j * u)) * Z m (poly n)).natDegree = p := by
          rw [hlhs_deg]; omega
    _ ↔ (∑ r ∈ E, T r).natDegree = p := by rw [hmain]
    _ ↔ (∑ r ∈ E, T r).coeff p = 1 := coeff_eq_one_iff_natDegree_eq hrhs_ne hrhs_le
    _ ↔ ((Finset.range p).filter (fun i => Nat.log 2 ((CLG m)^[i] n) = Nat.log 2 n)).card % 2 = 1 := by
          rw [hcoeff_rhs, hcard_eq, natCast_zmod2_eq_one_iff]
