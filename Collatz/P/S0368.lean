import Collatz.S.S0368
import Collatz.P.S0125
import Collatz.P.S0128

namespace Collatz.P.S0368Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.D.CarryLessFamily Collatz.P.S0125Aux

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
    intro h0; rw [h0, mul_zero] at hP; exact hne hP.symm
  have hpos : 0 < CL5 n := by
    by_contra h0
    have : CL5 n = 0 := by omega
    rw [this, poly_zero] at hne'; exact hne' rfl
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
    rw [this, poly_zero] at hne'; exact hne' rfl
  have hdeg := congrArg Polynomial.natDegree hP
  rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := ZMod 2)) hne',
    Polynomial.natDegree_X, hrhs_deg] at hdeg
  exact ⟨hpos, by omega⟩

lemma CL5_iter_deg (n : ℕ) (hn : 0 < n) :
    ∀ k : ℕ, 0 < CL5^[k] n ∧
      (poly (CL5^[k] n)).natDegree + k =
        (poly n).natDegree + 2 * ((Finset.range k).filter (fun i => CL5^[i] n % 2 = 1)).card
  | 0 => ⟨hn, by simp⟩
  | k + 1 => by
    obtain ⟨hpos, hdeg⟩ := CL5_iter_deg n hn k
    rw [Function.iterate_succ_apply', Finset.range_add_one, Finset.filter_insert]
    rcases Nat.mod_two_eq_zero_or_one (CL5^[k] n) with he | ho
    · obtain ⟨hpos', hdeg'⟩ := CL5_pos_and_deg_even hpos he
      have hne : ¬ (CL5^[k] n % 2 = 1) := by omega
      simp only [hne, ↓reduceIte]
      exact ⟨hpos', by omega⟩
    · obtain ⟨hpos', hdeg'⟩ := CL5_pos_and_deg_odd hpos ho
      have hmem : k ∉ (Finset.range k).filter (fun i => CL5^[i] n % 2 = 1) := by
        simp
      simp only [ho, ↓reduceIte, Finset.card_insert_of_notMem hmem]
      exact ⟨hpos', by omega⟩

lemma period_eq_two_mul_oddCount {n p : ℕ} (hn : 0 < n) (hcyc : CL5^[p] n = n) :
    p = 2 * ((Finset.range p).filter (fun i => CL5^[i] n % 2 = 1)).card := by
  have h := (CL5_iter_deg n hn p).2
  rw [hcyc] at h
  omega

lemma factor_two_pow : ∀ a : ℕ, 0 < a → ∃ j u : ℕ, a = 2 ^ j * u ∧ u % 2 = 1 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    rcases Nat.mod_two_eq_zero_or_one a with he | ho
    · have ha2 : 0 < a / 2 := by omega
      have hlt : a / 2 < a := by omega
      obtain ⟨j, u, hju, hu⟩ := ih (a / 2) hlt ha2
      refine ⟨j + 1, u, ?_, hu⟩
      rw [pow_succ', mul_assoc, ← hju]
      omega
    · exact ⟨0, a, by simp, ho⟩

private lemma iter_mod_period {f : ℕ → ℕ} {x P : ℕ} (_hP : 0 < P) (hcyc : f^[P] x = x) :
    ∀ m : ℕ, f^[m] x = f^[m % P] x := by
  intro m
  have hdiv : m = P * (m / P) + m % P := (Nat.div_add_mod m P).symm
  conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
  have hmul : ∀ q : ℕ, f^[P * q] x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hcyc, ih]
  rw [hmul]

private lemma not_periodic_of_hits_orbit {y : ℕ} (h17 : Collatz.S.S0017)
    {k r : ℕ} (hkr : CL5^[k] y = CL5^[r] 9) :
    ∀ p : ℕ, 0 < p → CL5^[p] y ≠ y := by
  intro p hp hcyc
  -- All iterates of y are bounded by max_{i < p} CL5^[i] y
  let B := ((Finset.range p).image (fun i => CL5^[i] y)).sup id
  have hbound : ∀ m : ℕ, CL5^[m] y ≤ B := by
    intro m
    rw [iter_mod_period hp hcyc m]
    have hmem : CL5^[m % p] y ∈ (Finset.range p).image (fun i => CL5^[i] y) :=
      Finset.mem_image.mpr ⟨m % p, Finset.mem_range.mpr (Nat.mod_lt m hp), rfl⟩
    exact Finset.le_sup (f := id) hmem
  -- Also all iterates of 9 up to r are bounded
  let B0 := ((Finset.range r).image (fun i => CL5^[i] 9)).sup id
  obtain ⟨m, hm⟩ := h17 (max B B0)
  by_cases hmr : m < r
  · have hmem : CL5^[m] 9 ∈ (Finset.range r).image (fun i => CL5^[i] 9) :=
      Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hmr, rfl⟩
    have hle : CL5^[m] 9 ≤ B0 := Finset.le_sup (f := id) hmem
    omega
  · have hge : r ≤ m := by omega
    have heq : CL5^[m] 9 = CL5^[m - r + k] y := by
      rw [Function.iterate_add_apply, hkr, ← Function.iterate_add_apply, Nat.sub_add_cancel hge]
    have hle : CL5^[m] 9 ≤ B := by rw [heq]; exact hbound (m - r + k)
    omega

private lemma not_periodic_of_enters_cycle_missing {y t P : ℕ} (hP : 0 < P)
    (hcycP : CL5^[P] (CL5^[t] y) = CL5^[t] y)
    (hmiss : ∀ j : ℕ, j < P → CL5^[j] (CL5^[t] y) ≠ y) :
    ∀ p : ℕ, 0 < p → CL5^[p] y ≠ y := by
  intro p hp hcycp
  have hmul : ∀ q : ℕ, CL5^[p * q] y = y := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hcycp, ih]
  have hge : t ≤ p * t := Nat.le_mul_of_pos_left t hp
  have h1 : CL5^[p * t - t] (CL5^[t] y) = y := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge, hmul t]
  rw [iter_mod_period hP hcycP] at h1
  exact hmiss ((p * t - t) % P) (Nat.mod_lt _ hP) h1

private def inOrb9 (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | r + 1, cur => (x == cur) || inOrb9 x r (CL5 cur)

private lemma inOrb9_sound (x : ℕ) :
    ∀ r cur, inOrb9 x r cur = true → ∃ i < r, x = CL5^[i] cur
  | 0, _, h => by simp [inOrb9] at h
  | r + 1, cur, h => by
    simp only [inOrb9, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨i, hi, heq⟩ := inOrb9_sound x r (CL5 cur) h
      refine ⟨i + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]
      exact heq

private def hitsOrb9Aux (cur : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => inOrb9 cur 10 9 || hitsOrb9Aux (CL5 cur) k

private lemma hitsOrb9Aux_sound :
    ∀ k cur, hitsOrb9Aux cur k = true → ∃ i < k, ∃ r < 10, CL5^[i] cur = CL5^[r] 9
  | 0, _, h => by simp [hitsOrb9Aux] at h
  | k + 1, cur, h => by
    simp only [hitsOrb9Aux, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨r, hr, heq⟩ := inOrb9_sound cur 10 9 h1
      exact ⟨0, by omega, r, hr, heq⟩
    · obtain ⟨i, hi, r, hr, heq⟩ := hitsOrb9Aux_sound k (CL5 cur) h2
      refine ⟨i + 1, by omega, r, hr, ?_⟩
      rw [Function.iterate_succ_apply]
      exact heq

private def loopNotHit (y target cur : ℕ) : ℕ → Bool
  | 0 => cur == target
  | k + 1 => (cur != y) && loopNotHit y target (CL5 cur) k

private lemma loopNotHit_sound (y target : ℕ) :
    ∀ k cur, loopNotHit y target cur k = true →
      CL5^[k] cur = target ∧ ∀ j < k, CL5^[j] cur ≠ y
  | 0, cur, h => by
    simp only [loopNotHit, beq_iff_eq] at h
    exact ⟨h, fun j hj => by omega⟩
  | k + 1, cur, h => by
    simp only [loopNotHit, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨h1, h2⟩ := loopNotHit_sound y target k (CL5 cur) h.2
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply]; exact h1
    · intro j hj
      cases j with
      | zero => exact h.1
      | succ j =>
        rw [Function.iterate_succ_apply]
        exact h2 j (by omega)

private def checkOne (y : ℕ) : Bool :=
  if CL5^[8] y == y then true
  else if hitsOrb9Aux y 9 then true
  else if loopNotHit y (CL5^[16] y) (CL5^[16] y) 8 then true
  else if loopNotHit y (CL5^[16] y) (CL5^[16] y) 16 then true
  else loopNotHit y (CL5^[68] y) (CL5^[68] y) 128

set_option maxRecDepth 20000 in
private lemma checkRange_true_0 : (List.range 32).all (fun i => checkOne (i + 1)) = true := by decide
set_option maxRecDepth 20000 in
private lemma checkRange_true_1 : (List.range 32).all (fun i => checkOne (i + 33)) = true := by decide
set_option maxRecDepth 20000 in
private lemma checkRange_true_2 : (List.range 32).all (fun i => checkOne (i + 65)) = true := by decide
set_option maxRecDepth 20000 in
private lemma checkRange_true_3 : (List.range 31).all (fun i => checkOne (i + 97)) = true := by decide

private lemma checkOne_of_lt {y : ℕ} (hy0 : 0 < y) (hy : y < 128) : checkOne y = true := by
  by_cases h1 : y < 33
  · have := List.all_eq_true.mp checkRange_true_0 (y - 1) (List.mem_range.mpr (by omega))
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ y)] using this
  · by_cases h2 : y < 65
    · have := List.all_eq_true.mp checkRange_true_1 (y - 33) (List.mem_range.mpr (by omega))
      simpa [Nat.sub_add_cancel (by omega : 33 ≤ y)] using this
    · by_cases h3 : y < 97
      · have := List.all_eq_true.mp checkRange_true_2 (y - 65) (List.mem_range.mpr (by omega))
        simpa [Nat.sub_add_cancel (by omega : 65 ≤ y)] using this
      · have := List.all_eq_true.mp checkRange_true_3 (y - 97) (List.mem_range.mpr (by omega))
        simpa [Nat.sub_add_cancel (by omega : 97 ≤ y)] using this

lemma small_periodic_implies_8 (h17 : Collatz.S.S0017) {y p : ℕ}
    (hy0 : 0 < y) (hy : y < 128) (hp : 0 < p) (hcyc : CL5^[p] y = y) :
    CL5^[8] y = y := by
  have hc := checkOne_of_lt hy0 hy
  unfold checkOne at hc
  split_ifs at hc with h8 h9 h16_8 h16_16
  · exact beq_iff_eq.mp h8
  · obtain ⟨k, _, r, _, hkr⟩ := hitsOrb9Aux_sound 9 y h9
    exact absurd hcyc (not_periodic_of_hits_orbit h17 hkr p hp)
  · obtain ⟨hP, hmiss⟩ := loopNotHit_sound y (CL5^[16] y) 8 (CL5^[16] y) h16_8
    exact absurd hcyc (not_periodic_of_enters_cycle_missing (by decide) hP hmiss p hp)
  · obtain ⟨hP, hmiss⟩ := loopNotHit_sound y (CL5^[16] y) 16 (CL5^[16] y) h16_16
    exact absurd hcyc (not_periodic_of_enters_cycle_missing (by decide) hP hmiss p hp)
  · obtain ⟨hP, hmiss⟩ := loopNotHit_sound y (CL5^[68] y) 128 (CL5^[68] y) hc
    exact absurd hcyc (not_periodic_of_enters_cycle_missing (by decide) hP hmiss p hp)

end Collatz.P.S0368Aux

open Collatz.D.CarryLessGeneral Collatz.D.CarryLessFamily Collatz.P.S0368Aux in
theorem Collatz.P.S0368 : Collatz.S.S0368 := by
  intro h365 h17 n p hn hp hcyc h16
  have ha_eq : p = 2 * ((Finset.range p).filter (fun i => CL5^[i] n % 2 = 1)).card :=
    period_eq_two_mul_oddCount hn hcyc
  set a := ((Finset.range p).filter (fun i => CL5^[i] n % 2 = 1)).card with ha_def
  have ha_pos : 0 < a := by omega
  obtain ⟨j, u, hju, hu⟩ := factor_two_pow a ha_pos
  have hj : j ≤ 2 := by
    by_contra hgt
    have hj3 : 3 ≤ j := by omega
    have hdvd : 16 ∣ p := by
      have h8 : 2 ^ 3 ∣ 2 ^ j := Nat.pow_dvd_pow 2 hj3
      obtain ⟨c, hc⟩ := h8
      refine ⟨c * u, ?_⟩
      rw [ha_eq, hju, hc]
      ring
    exact h16 hdvd
  have hcycG : (CLG 5)^[p] n = n := by simpa only [Collatz.P.S0128Aux.CLG_five] using hcyc
  have haG : ((Finset.range p).filter (fun i => (CLG 5)^[i] n % 2 = 1)).card = 2 ^ j * u := by
    simpa only [Collatz.P.S0128Aux.CLG_five] using hju
  obtain ⟨i, hi, hlog⟩ := h365 5 n p j u (by decide) (by decide) hn hp hcycG haG hu
  rw [Collatz.P.S0128Aux.CLG_five] at hlog
  have hlog5 : Nat.log 2 5 = 2 := by decide
  have hlog1 : Nat.log 2 (5 - 2 ^ 2) = 0 := by decide
  rw [hlog5, hlog1] at hlog
  set y := CL5^[i] n with hy_def
  have hy_pos : 0 < y := (CL5_iter_deg n hn i).1
  have h2j : 2 ^ j ≤ 4 := by
    have : 2 ^ j ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hj
    omega
  have hlogy : Nat.log 2 y ≤ 6 := by omega
  have hy_lt : y < 128 := by
    have h1 : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by decide) y
    have h2 : 2 ^ (Nat.log 2 y + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hy_cyc : CL5^[p] y = y := by
    rw [hy_def, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hcyc]
  have hy8 : CL5^[8] y = y := small_periodic_implies_8 h17 hy_pos hy_lt hp hy_cyc
  have hn_eq : CL5^[p - i] y = n := by
    rw [hy_def, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hcyc]
  calc
    CL5^[8] n = CL5^[8] (CL5^[p - i] y) := by rw [hn_eq]
    _ = CL5^[p - i] (CL5^[8] y) := by rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    _ = CL5^[p - i] y := by rw [hy8]
    _ = n := hn_eq
