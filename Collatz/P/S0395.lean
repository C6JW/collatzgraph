import Collatz.S.S0395
import Collatz.P.S0287
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Monks-type sufficiency for every modulus

For every `m > 0`, every residue `r`, and every `x > 0` not divisible by `3`,
there are arbitrarily large `n ≡ r (mod m)` whose `T`-orbit hits `x`.
-/

namespace Collatz.P.S0395Aux

open Collatz.Loop Collatz.P.S0287Aux

private theorem factor_2_3 (m : ℕ) (hm : 0 < m) :
    ∃ a b d : ℕ, m = 2 ^ a * 3 ^ b * d ∧ 0 < d ∧ Nat.Coprime d 2 ∧ Nat.Coprime d 3 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h2 : 2 ∣ m
    · obtain ⟨m', rfl⟩ := h2
      obtain ⟨a, b, d, heq, hd, hd2, hd3⟩ := ih m' (by omega) (by omega)
      refine ⟨a + 1, b, d, ?_, hd, hd2, hd3⟩
      rw [heq, pow_succ']; ring
    · by_cases h3 : 3 ∣ m
      · obtain ⟨m', rfl⟩ := h3
        obtain ⟨a, b, d, heq, hd, hd2, hd3⟩ := ih m' (by omega) (by omega)
        refine ⟨a, b + 1, d, ?_, hd, hd2, hd3⟩
        rw [heq, pow_succ']; ring
      · refine ⟨0, 0, m, by simp, hm, ?_, ?_⟩
        · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
        · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm

private theorem three_expansion (r : ℕ) :
    ∃ t : ℕ, 2 ^ (2 * 3 ^ r) = 1 + 3 ^ (r + 1) * (1 + 3 * t) := by
  induction r with
  | zero => exact ⟨0, by decide⟩
  | succ r ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 3 ^ r * (1 + 3 * t) ^ 2 + (3 ^ r) ^ 2 * (1 + 3 * t) ^ 3, ?_⟩
    rw [pow_succ 3 r, ← mul_assoc, pow_mul, ht]
    simp only [pow_succ]
    ring

private theorem three_shift (p d u j : ℕ) (hd : 3 ∣ d) (hp : p ≡ 1 + d [MOD d * 3]) :
    p ^ j * u ≡ u + d * (j * u) [MOD d * 3] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    refine (hp.mul ih).trans ?_
    rw [show (1 + d) * (u + d * (j * u)) =
        u + d * ((j + 1) * u) + d * (d * (j * u)) by ring]
    exact Nat.add_modEq_left_iff.mpr (Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left hd _))

private theorem two_pow_one_dvd (e D : ℕ) (h : 2 ^ D ≡ 1 [MOD 3 ^ (e + 1)]) :
    2 * 3 ^ e ∣ D := by
  induction e with
  | zero =>
    simp only [pow_zero, mul_one, zero_add, pow_one] at h ⊢
    by_contra hnd
    have hD : D = 2 * (D / 2) + 1 := by omega
    rw [hD, pow_add, pow_mul, pow_one] at h
    have h4 : (2 ^ 2) ^ (D / 2) * 2 ≡ 1 ^ (D / 2) * 2 [MOD 3] :=
      (Nat.ModEq.pow (D / 2) (show 2 ^ 2 ≡ 1 [MOD 3] by decide)).mul_right 2
    have h21 : 2 ≡ 1 [MOD 3] := by simpa using h4.symm.trans h
    exact absurd h21 (by decide)
  | succ e ih =>
    have hprev : 2 ^ D ≡ 1 [MOD 3 ^ (e + 1)] :=
      h.of_dvd (pow_dvd_pow 3 (by omega))
    obtain ⟨q, hq⟩ := ih hprev
    have hp : 2 ^ (2 * 3 ^ e) ≡ 1 + 3 ^ (e + 1) [MOD 3 ^ (e + 1) * 3] := by
      obtain ⟨t, ht⟩ := three_expansion e
      rw [ht, mul_add, mul_one, ← add_assoc, ← mul_assoc]
      exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
    have hd : 3 ∣ 3 ^ (e + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
    have hsh : (2 ^ (2 * 3 ^ e)) ^ q * 1 ≡ 1 + 3 ^ (e + 1) * (q * 1) [MOD 3 ^ (e + 1) * 3] :=
      three_shift _ _ 1 q hd hp
    rw [mul_one, ← pow_mul, ← hq, mul_one] at hsh
    have h1 : 1 + 3 ^ (e + 1) * q ≡ 1 [MOD 3 ^ (e + 1) * 3] := by
      have h' : 2 ^ D ≡ 1 [MOD 3 ^ (e + 1) * 3] := by simpa [pow_succ] using h
      exact hsh.symm.trans h'
    have hdvd : 3 ^ (e + 1) * 3 ∣ 3 ^ (e + 1) * q :=
      Nat.add_modEq_left_iff.mp h1
    have h3q : 3 ∣ q :=
      (mul_dvd_mul_iff_left (by positivity : 3 ^ (e + 1) ≠ 0)).mp hdvd
    obtain ⟨q', rfl⟩ := h3q
    refine ⟨q', ?_⟩
    rw [hq, pow_succ]
    ring

private theorem pow_two_modEq_imp_modEq (e B1 B0 : ℕ)
    (h : 2 ^ B1 ≡ 2 ^ B0 [MOD 3 ^ (e + 1)]) :
    B1 ≡ B0 [MOD 2 * 3 ^ e] := by
  rcases le_total B0 B1 with hle | hle
  · obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pow_add 2] at h
    have hcop : Nat.Coprime (2 ^ B0) (3 ^ (e + 1)) :=
      (show Nat.Coprime 2 3 by decide).pow B0 (e + 1)
    have hD : 2 ^ D ≡ 1 [MOD 3 ^ (e + 1)] := by
      have h' : 2 ^ B0 * 2 ^ D ≡ 2 ^ B0 * 1 [MOD 3 ^ (e + 1)] := by rw [mul_one]; exact h
      exact Nat.ModEq.cancel_left_of_coprime hcop.symm h'
    obtain ⟨q, hq⟩ := two_pow_one_dvd e D hD
    rw [hq]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  · obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pow_add 2] at h
    have hcop : Nat.Coprime (2 ^ B1) (3 ^ (e + 1)) :=
      (show Nat.Coprime 2 3 by decide).pow B1 (e + 1)
    have hD : 2 ^ D ≡ 1 [MOD 3 ^ (e + 1)] := by
      have h' : 2 ^ B1 * 2 ^ D ≡ 2 ^ B1 * 1 [MOD 3 ^ (e + 1)] := by rw [mul_one]; exact h.symm
      exact Nat.ModEq.cancel_left_of_coprime hcop.symm h'
    obtain ⟨q, hq⟩ := two_pow_one_dvd e D hD
    rw [hq]
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).symm

private theorem gcd_two_three_pow_dvd (A e φ : ℕ) (hφ : ¬ 3 ^ (e + 1) ∣ φ) :
    Nat.gcd (2 * 3 ^ A) φ ∣ 2 * 3 ^ e := by
  obtain ⟨a, b, ha, hb, hgab⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_left (2 * 3 ^ A) φ)
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hb
  have hj : j ≤ e := by
    by_contra hlt
    have h3 : 3 ^ (e + 1) ∣ 3 ^ j := pow_dvd_pow 3 (by omega)
    have h3g : 3 ^ j ∣ Nat.gcd (2 * 3 ^ A) φ := by rw [← hgab]; exact dvd_mul_left _ _
    exact hφ (h3.trans (h3g.trans (Nat.gcd_dvd_right _ _)))
  rw [← hgab]
  exact mul_dvd_mul ha (pow_dvd_pow 3 hj)

private theorem crt_noncoprime (m1 m2 a1 a2 : ℕ) (hm1 : 0 < m1)
    (h : a1 ≡ a2 [MOD Nat.gcd m1 m2]) :
    ∃ B : ℕ, B ≡ a1 [MOD m1] ∧ B ≡ a2 [MOD m2] := by
  set g := Nat.gcd m1 m2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m2 hm1
  have hm1_eq : g * (m1 / g) = m1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left m1 m2)
  have hm2_eq : g * (m2 / g) = m2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right m1 m2)
  have hcop : Nat.Coprime (m1 / g) (m2 / g) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨q, hq1, hq2⟩ := Nat.chineseRemainder hcop (a1 / g) (a2 / g)
  refine ⟨g * q + a1 % g, ?_, ?_⟩
  · have h1 : g * q + a1 % g ≡ g * (a1 / g) + a1 % g [MOD g * (m1 / g)] :=
      (hq1.mul_left' g).add_right (a1 % g)
    rw [hm1_eq, Nat.div_add_mod] at h1
    exact h1
  · have h2 : g * q + a1 % g ≡ g * (a2 / g) + a2 % g [MOD g * (m2 / g)] := by
      rw [show a1 % g = a2 % g from h]
      exact (hq2.mul_left' g).add_right (a2 % g)
    rw [hm2_eq, Nat.div_add_mod] at h2
    exact h2

private def stepZMod (d : ℕ) (inv2 : ZMod d) (b : Bool) (z : ZMod d) : ZMod d :=
  if b then inv2 * (3 * z + 1) else inv2 * z

private def runZMod (d : ℕ) (inv2 : ZMod d) (bs : List Bool) (z : ZMod d) : ZMod d :=
  bs.foldl (fun acc b => stepZMod d inv2 b acc) z

private theorem runZMod_append (d : ℕ) (inv2 : ZMod d) (bs1 bs2 : List Bool) (z : ZMod d) :
    runZMod d inv2 (bs1 ++ bs2) z = runZMod d inv2 bs2 (runZMod d inv2 bs1 z) := by
  simp [runZMod, List.foldl_append]

private theorem runZMod_replicate (d : ℕ) (inv2 : ZMod d) (bs : List Bool) (n : ℕ) (z : ZMod d) :
    runZMod d inv2 (List.replicate n bs).flatten z = (runZMod d inv2 bs)^[n] z := by
  induction n generalizing z with
  | zero => simp [runZMod]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, runZMod_append, ih, Function.iterate_succ_apply]

private theorem parity_steer (d : ℕ) (inv2 : ZMod d) (hinv2 : inv2 * 2 = 1)
    (v0 M : ℕ) (hM2 : M % 2 = 1) (hdM : d ∣ M) (bs : List Bool) :
    ∃ t : ℕ,
      (T^[bs.length] (v0 + M * t) : ZMod d) = runZMod d inv2 bs (v0 : ZMod d) ∧
      (∀ (i : ℕ) (hi : i < bs.length), T^[i] (v0 + M * t) % 2 = if bs[i] then 1 else 0) := by
  induction bs generalizing v0 M with
  | nil => exact ⟨0, by simp [runZMod], fun i hi => absurd hi (by simp)⟩
  | cons b rest ih =>
    let t0 : ℕ := if v0 % 2 = (if b then 1 else 0) then 0 else 1
    have hpar : (v0 + M * t0) % 2 = if b then 1 else 0 := by
      dsimp only [t0]; cases b <;> split_ifs <;> omega
    let v1 : ℕ := T (v0 + M * t0)
    let M1 : ℕ := if b then 3 * M else M
    have hM12 : M1 % 2 = 1 := by dsimp only [M1]; cases b <;> simp <;> omega
    have hdM1 : d ∣ M1 := by
      dsimp only [M1]; cases b
      · simpa using hdM
      · simpa using dvd_mul_of_dvd_right hdM 3
    have hstep : ∀ t' : ℕ, T (v0 + M * (t0 + 2 * t')) = v1 + M1 * t' := by
      intro t'
      have hsame : (v0 + M * (t0 + 2 * t')) % 2 = if b then 1 else 0 := by
        have : v0 + M * (t0 + 2 * t') = (v0 + M * t0) + 2 * (M * t') := by ring
        rw [this]; omega
      dsimp only [v1, M1, T]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hpar hsame ⊢
        rw [ite_eq_left hsame, ite_eq_left hpar]
        have : v0 + M * (t0 + 2 * t') = (v0 + M * t0) + 2 * (M * t') := by ring
        rw [this]; omega
      · simp only [↓reduceIte] at hpar hsame ⊢
        rw [ite_eq_right (by omega : ¬ (v0 + M * (t0 + 2 * t')) % 2 = 0),
            ite_eq_right (by omega : ¬ (v0 + M * t0) % 2 = 0)]
        have : 3 * (v0 + M * (t0 + 2 * t')) + 1 = (3 * (v0 + M * t0) + 1) + 2 * (3 * M * t') := by ring
        rw [this]; omega
    have hv1_zmod : (v1 : ZMod d) = stepZMod d inv2 b (v0 : ZMod d) := by
      have hM0 : (M : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff M d).mpr hdM
      have h2v1 : (2 : ZMod d) * (v1 : ZMod d) = if b then 3 * (v0 : ZMod d) + 1 else (v0 : ZMod d) := by
        dsimp only [v1, T]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hpar ⊢
          rw [ite_eq_left hpar]
          have h2eq : 2 * ((v0 + M * t0) / 2) = v0 + M * t0 := by omega
          have hcast : ((2 * ((v0 + M * t0) / 2) : ℕ) : ZMod d) = ((v0 + M * t0 : ℕ) : ZMod d) :=
            congrArg Nat.cast h2eq
          push_cast at hcast
          rw [hM0, zero_mul, add_zero] at hcast
          exact hcast
        · simp only [↓reduceIte] at hpar ⊢
          rw [ite_eq_right (by omega : ¬ (v0 + M * t0) % 2 = 0)]
          have h2eq : 2 * ((3 * (v0 + M * t0) + 1) / 2) = 3 * (v0 + M * t0) + 1 := by omega
          have hcast : ((2 * ((3 * (v0 + M * t0) + 1) / 2) : ℕ) : ZMod d) =
              ((3 * (v0 + M * t0) + 1 : ℕ) : ZMod d) := congrArg Nat.cast h2eq
          push_cast at hcast
          rw [hM0, zero_mul, add_zero] at hcast
          exact hcast
      have := congrArg (inv2 * ·) h2v1
      rw [← mul_assoc, hinv2, one_mul] at this
      rw [this]
      cases b <;> rfl
    obtain ⟨t', ht_zmod, ht_par⟩ := ih v1 M1 hM12 hdM1
    refine ⟨t0 + 2 * t', ?_, ?_⟩
    · simp only [List.length_cons, Function.iterate_succ_apply, hstep t', runZMod, List.foldl_cons]
      rw [ht_zmod, hv1_zmod]
      rfl
    · intro i hi
      cases i with
      | zero =>
        simp only [Function.iterate_zero_apply, List.getElem_cons_zero]
        have : v0 + M * (t0 + 2 * t') = (v0 + M * t0) + 2 * (M * t') := by ring
        rw [this]; omega
      | succ j =>
        simp only [Function.iterate_succ_apply, hstep t', List.getElem_cons_succ]
        exact ht_par j (by simp only [List.length_cons] at hi; omega)

private theorem runZMod_transitive (d : ℕ) (hd : 0 < d) (hd2 : Nat.Coprime d 2)
    (hd3 : Nat.Coprime d 3) (z0 z1 : ZMod d) :
    ∃ P : List Bool, runZMod d ((ZMod.unitOfCoprime 2 hd2.symm)⁻¹ : (ZMod d)ˣ).val P z0 = z1 := by
  have : NeZero d := ⟨hd.ne'⟩
  set u2 : (ZMod d)ˣ := ZMod.unitOfCoprime 2 hd2.symm
  set u3 : (ZMod d)ˣ := ZMod.unitOfCoprime 3 hd3.symm
  set inv2 : ZMod d := (u2⁻¹ : (ZMod d)ˣ).val
  have hu2_val : (u2 : ZMod d) = 2 := by simp [u2]
  have hu3_val : (u3 : ZMod d) = 3 := by simp [u3]
  have hinv2_mul : inv2 * 2 = 1 := by rw [← hu2_val]; exact u2.inv_mul
  have hmul_inv2 : 2 * inv2 = 1 := by rw [← hu2_val]; exact u2.mul_inv
  set φ := d.totient
  have hφ_pos : 1 ≤ φ := Nat.totient_pos.mpr hd
  have h3_pow : (3 : ZMod d) ^ φ = 1 := by
    have hval := congrArg Units.val (ZMod.pow_totient u3)
    rw [Units.val_pow_eq_pow_val, hu3_val, Units.val_one] at hval
    exact hval
  have hinv2_pow : inv2 ^ (φ - 1) = 2 := by
    have h1 : inv2 ^ φ = 1 := by
      have hval := congrArg Units.val (ZMod.pow_totient u2⁻¹)
      rw [Units.val_pow_eq_pow_val, Units.val_one] at hval
      exact hval
    have h2 : inv2 ^ (φ - 1) * inv2 = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hφ_pos, h1]
    calc inv2 ^ (φ - 1) = inv2 ^ (φ - 1) * (inv2 * 2) := by rw [hinv2_mul, mul_one]
      _ = (inv2 ^ (φ - 1) * inv2) * 2 := by rw [mul_assoc]
      _ = 2 := by rw [h2, one_mul]
  let E_inv : List Bool := List.replicate (φ - 1) false
  have hE_inv : ∀ z : ZMod d, runZMod d inv2 E_inv z = 2 * z := by
    intro z
    have hrep : ∀ n (w : ZMod d), runZMod d inv2 (List.replicate n false) w = inv2 ^ n * w := by
      intro n
      induction n with
      | zero => intro w; simp [runZMod]
      | succ n ih =>
        intro w
        rw [List.replicate_succ, show false :: List.replicate n false = [false] ++ List.replicate n false from rfl,
            runZMod_append, ih]
        simp only [runZMod, List.foldl_cons, List.foldl_nil, stepZMod, Bool.false_eq_true, ↓reduceIte]
        rw [pow_succ, mul_assoc]
    rw [hrep (φ - 1) z, hinv2_pow]
  let A_list : List Bool := true :: E_inv
  have hA : ∀ z : ZMod d, runZMod d inv2 A_list z = 3 * z + 1 := by
    intro z
    rw [show A_list = [true] ++ E_inv from rfl, runZMod_append, hE_inv]
    simp only [runZMod, List.foldl_cons, List.foldl_nil, stepZMod, ↓reduceIte]
    rw [← mul_assoc, hmul_inv2, one_mul]
  let f : ZMod d → ZMod d := fun z => 3 * z + 1
  have hf_iter : ∀ n (z : ZMod d), 2 * (f^[n] z) + 1 = 3 ^ n * (2 * z + 1) := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih z]
      dsimp only [f]
      ring
  have hf_phi : ∀ z : ZMod d, f^[φ] z = z := by
    intro z
    have h1 := hf_iter φ z
    rw [h3_pow, one_mul] at h1
    have h2 : 2 * f^[φ] z = 2 * z := add_right_cancel h1
    have h3 := congrArg (inv2 * ·) h2
    simpa [← mul_assoc, hinv2_mul] using h3
  let A_inv : List Bool := (List.replicate (φ - 1) A_list).flatten
  have hA_inv : ∀ z : ZMod d, runZMod d inv2 A_inv z = f^[φ - 1] z := by
    intro z
    rw [runZMod_replicate]
    have hfun : runZMod d inv2 A_list = f := funext hA
    rw [hfun]
  let B_list : List Bool := [false] ++ A_list ++ E_inv
  have hB : ∀ z : ZMod d, runZMod d inv2 B_list z = 3 * z + 2 := by
    intro z
    rw [runZMod_append, runZMod_append, hE_inv, hA]
    simp only [runZMod, List.foldl_cons, List.foldl_nil, stepZMod, Bool.false_eq_true, ↓reduceIte]
    calc 2 * (3 * (inv2 * z) + 1) = 3 * ((2 * inv2) * z) + 2 := by ring
      _ = 3 * z + 2 := by rw [hmul_inv2, one_mul]
  let S_list : List Bool := A_inv ++ B_list
  have hS : ∀ z : ZMod d, runZMod d inv2 S_list z = z + 1 := by
    intro z
    rw [runZMod_append, hB, hA_inv]
    have hf1 : 3 * f^[φ - 1] z + 1 = z := by
      change f (f^[φ - 1] z) = z
      rw [← Function.iterate_succ_apply' f (φ - 1), show (φ - 1).succ = φ by omega, hf_phi]
    calc 3 * f^[φ - 1] z + 2 = (3 * f^[φ - 1] z + 1) + 1 := by ring
      _ = z + 1 := by rw [hf1]
  let cnt : ℕ := (z1 - z0).val
  refine ⟨(List.replicate cnt S_list).flatten, ?_⟩
  rw [runZMod_replicate]
  have hS_iter : ∀ n (z : ZMod d), (runZMod d inv2 S_list)^[n] z = z + (n : ZMod d) := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', ih, hS]
      push_cast; ring
  rw [hS_iter cnt z0, ZMod.natCast_zmod_val (z1 - z0), add_sub_cancel]

private theorem odd_steps_pow (e w : ℕ)
    (hodd : ∀ i, i < e → T^[i] w % 2 = 1) :
    2 ^ e * (T^[e] w + 1) = 3 ^ e * (w + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hprev := ih (fun i hi => hodd i (by omega))
    have hlast := hodd e (by omega)
    have hstep : 2 * (T (T^[e] w) + 1) = 3 * (T^[e] w + 1) := by
      generalize T^[e] w = y at hlast ⊢
      unfold T
      rw [ite_eq_right (by omega)]
      omega
    rw [Function.iterate_succ_apply', pow_succ 2 e, pow_succ 3 e]
    calc 2 ^ e * 2 * (T (T^[e] w) + 1) = 2 ^ e * (2 * (T (T^[e] w) + 1)) := by ring
      _ = 2 ^ e * (3 * (T^[e] w + 1)) := by rw [hstep]
      _ = 3 * (2 ^ e * (T^[e] w + 1)) := by ring
      _ = 3 * (3 ^ e * (w + 1)) := by rw [hprev]
      _ = 3 ^ e * 3 * (w + 1) := by ring

end Collatz.P.S0395Aux

open Collatz.Loop Collatz.P.S0287Aux Collatz.P.S0395Aux in
theorem Collatz.P.S0395 : Collatz.S.S0395 := by
  intro m r x hm hx_pos hx3 L
  obtain ⟨a, b, d, hm_eq, hd_pos, hd2, hd3⟩ := factor_2_3 m hm
  by_cases hd1 : d = 1
  · subst hd1
    let k := max a b
    obtain ⟨u, huL, hreach⟩ := progression x k r L hx3
    refine ⟨r + 6 ^ k * u, ?_, ?_, hreach⟩
    · have h6 : 1 ≤ 6 ^ k := Nat.one_le_pow k 6 (by decide)
      calc L ≤ u := huL
        _ = 1 * u := (one_mul u).symm
        _ ≤ 6 ^ k * u := Nat.mul_le_mul_right u h6
        _ ≤ r + 6 ^ k * u := Nat.le_add_left _ _
    · have hmdvd : m ∣ 6 ^ k := by
        rw [hm_eq, mul_one, show (6 : ℕ) = 2 * 3 from rfl, mul_pow]
        exact mul_dvd_mul (pow_dvd_pow 2 (le_max_left a b)) (pow_dvd_pow 3 (le_max_right a b))
      obtain ⟨q, hq⟩ := hmdvd
      rw [hq, mul_assoc, Nat.add_mul_mod_self_left]
  · have : NeZero d := ⟨hd_pos.ne'⟩
    set φ := d.totient
    have hφ_pos : 0 < φ := Nat.totient_pos.mpr hd_pos
    set e := φ
    have hφ_ndvd : ¬ 3 ^ (e + 1) ∣ φ := by
      intro hdvd
      have hle : 3 ^ (e + 1) ≤ φ := Nat.le_of_dvd hφ_pos hdvd
      have hlt : e < 3 ^ (e + 1) := by
        have h1 : e < 3 ^ e := Nat.lt_pow_self (by decide : 1 < 3)
        have h2 : 3 ^ e ≤ 3 ^ (e + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
    have h3e_ge : 2 ≤ 3 ^ (e + 1) := by
      have : 3 ^ 1 ≤ 3 ^ (e + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have htarget3 : (3 ^ (e + 1) - 2) % 3 ≠ 0 := by
      have h3dvd : 3 ∣ 3 ^ (e + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
      omega
    obtain ⟨B0, _, _, hB0⟩ := align_three (e + 1) x (3 ^ (e + 1) - 2) 0 hx3 htarget3
    have hB0_add2 : 2 ^ B0 * x + 2 ≡ 0 [MOD 3 ^ (e + 1)] := by
      have h1 : 2 ^ B0 * x + 2 ≡ (3 ^ (e + 1) - 2) + 2 [MOD 3 ^ (e + 1)] := hB0.add_right 2
      rw [Nat.sub_add_cancel h3e_ge] at h1
      exact h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    set u2 : (ZMod d)ˣ := ZMod.unitOfCoprime 2 hd2.symm
    set u3 : (ZMod d)ˣ := ZMod.unitOfCoprime 3 hd3.symm
    set inv2 : ZMod d := (u2⁻¹ : (ZMod d)ˣ).val
    set inv3 : ZMod d := (u3⁻¹ : (ZMod d)ˣ).val
    have hinv2_mul : inv2 * 2 = 1 := by
      have hu2 : (u2 : ZMod d) = 2 := by simp [u2]
      rw [← hu2]; exact u2.inv_mul
    have hmul_inv3 : 3 * inv3 = 1 := by
      have hu3 : (u3 : ZMod d) = 3 := by simp [u3]
      rw [← hu3]; exact u3.mul_inv
    let k0 := max a b
    let v0 := T^[k0] r
    let M := 3 ^ (oddCount T r k0 + k0) * d
    have hM2 : M % 2 = 1 := by
      have h1 : Nat.Coprime (3 ^ (oddCount T r k0 + k0)) 2 :=
        (show Nat.Coprime 3 2 by decide).pow_left _
      have h2 : Nat.Coprime M 2 := h1.mul_left hd2
      have hnd : ¬ 2 ∣ M := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp h2.symm
      omega
    have hdM : d ∣ M := dvd_mul_left d _
    let v_target : ZMod d := inv3 * (((2 ^ B0 * x : ℕ) : ZMod d) - 1)
    let invO : ZMod d → ZMod d := fun w => inv3 * (2 * w - 1)
    let w_target : ZMod d := invO^[e] v_target
    have hinvO_step : ∀ w : ZMod d, stepZMod d inv2 true (invO w) = w := by
      intro w
      simp only [stepZMod, ↓reduceIte, invO]
      calc inv2 * (3 * (inv3 * (2 * w - 1)) + 1)
          = inv2 * ((3 * inv3) * (2 * w - 1) + 1) := by ring
        _ = inv2 * (2 * w) := by rw [hmul_inv3]; ring
        _ = (inv2 * 2) * w := by ring
        _ = w := by rw [hinv2_mul, one_mul]
    have hrep_true : runZMod d inv2 (List.replicate e true) w_target = v_target := by
      have hgen : ∀ n (z : ZMod d),
          runZMod d inv2 (List.replicate n true) (invO^[n] z) = z := by
        intro n
        induction n with
        | zero => intro z; simp [runZMod]
        | succ n ih =>
          intro z
          rw [List.replicate_succ, show true :: List.replicate n true = [true] ++ List.replicate n true from rfl,
              runZMod_append, Function.iterate_succ_apply']
          have h1 : runZMod d inv2 [true] (invO (invO^[n] z)) = invO^[n] z := by
            simp only [runZMod, List.foldl_cons, List.foldl_nil]
            exact hinvO_step (invO^[n] z)
          rw [h1, ih z]
      exact hgen e v_target
    obtain ⟨P, hP⟩ := runZMod_transitive d hd_pos hd2 hd3 (v0 : ZMod d) w_target
    let bs : List Bool := P ++ List.replicate e true
    obtain ⟨t, ht_zmod, ht_par⟩ := parity_steer d inv2 hinv2_mul v0 M hM2 hdM bs
    let r' := r + 6 ^ k0 * d * t
    let k := k0 + bs.length
    have hr'_step : T^[k0] r' = v0 + M * t := by
      dsimp only [r', v0, M]
      rw [show (6 : ℕ) = 2 * 3 from rfl, mul_pow, mul_assoc, mul_assoc, iter_add_pow, pow_add]
      ring
    have hv_eq : T^[k] r' = T^[bs.length] (v0 + M * t) := by
      dsimp only [k]
      rw [add_comm k0 bs.length, Function.iterate_add_apply, hr'_step]
    let v := T^[k] r'
    have hv_zmod : (v : ZMod d) = v_target := by
      dsimp only [v]
      rw [hv_eq, ht_zmod]
      dsimp only [bs]
      rw [runZMod_append, hP, hrep_true]
    have h3v1_d : 3 * v + 1 ≡ 2 ^ B0 * x [MOD d] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [hv_zmod]
      dsimp only [v_target]
      calc (3 : ZMod d) * (inv3 * (((2 ^ B0 * x : ℕ) : ZMod d) - 1)) + 1
          = (3 * inv3) * (((2 ^ B0 * x : ℕ) : ZMod d) - 1) + 1 := by ring
        _ = ((2 ^ B0 * x : ℕ) : ZMod d) := by rw [hmul_inv3]; ring
        _ = (2 : ZMod d) ^ B0 * (x : ZMod d) := by push_cast; rfl
    have hlast_odd : ∀ i, i < e → T^[i] (T^[P.length] (v0 + M * t)) % 2 = 1 := by
      intro i hi
      rw [← Function.iterate_add_apply, add_comm i P.length]
      have hidx : P.length + i < bs.length := by simp [bs]; omega
      have h1 := ht_par (P.length + i) hidx
      have hget : bs[P.length + i] = true := by
        simp [bs, List.getElem_append_right]
      rw [hget] at h1
      simpa using h1
    have hodd_pow := odd_steps_pow e (T^[P.length] (v0 + M * t)) hlast_odd
    have hv_from_P : T^[e] (T^[P.length] (v0 + M * t)) = v := by
      dsimp only [v]
      rw [hv_eq, ← Function.iterate_add_apply]
      have hlen : bs.length = e + P.length := by simp [bs]; omega
      rw [hlen]
    rw [hv_from_P] at hodd_pow
    have h3v1_3 : 3 * v + 1 ≡ 2 ^ B0 * x [MOD 3 ^ (e + 1)] := by
      have hmul : 2 ^ e * (3 * v + 1 + 2) = 3 ^ (e + 1) * (T^[P.length] (v0 + M * t) + 1) := by
        calc 2 ^ e * (3 * v + 1 + 2) = 3 * (2 ^ e * (v + 1)) := by ring
          _ = 3 * (3 ^ e * (T^[P.length] (v0 + M * t) + 1)) := by rw [hodd_pow]
          _ = 3 ^ (e + 1) * (T^[P.length] (v0 + M * t) + 1) := by rw [pow_succ']; ring
      have h0 : 2 ^ e * (3 * v + 1 + 2) ≡ 2 ^ e * 0 [MOD 3 ^ (e + 1)] := by
        rw [hmul, mul_zero]
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have hcop : Nat.Coprime (2 ^ e) (3 ^ (e + 1)) :=
        (show Nat.Coprime 2 3 by decide).pow e (e + 1)
      have h3v1_add2 : 3 * v + 1 + 2 ≡ 0 [MOD 3 ^ (e + 1)] :=
        Nat.ModEq.cancel_left_of_coprime hcop.symm h0
      have hboth : 3 * v + 1 + 2 ≡ 2 ^ B0 * x + 2 [MOD 3 ^ (e + 1)] :=
        h3v1_add2.trans hB0_add2.symm
      exact Nat.ModEq.add_right_cancel' 2 hboth
    let A := oddCount T r' k + k
    have heA : e ≤ A := by
      dsimp only [A, k, bs]
      simp only [List.length_append, List.length_replicate]
      omega
    obtain ⟨B1, _, _, hB1⟩ := align_three (A + 1) x (3 * v + 1) 0 hx3 (by omega)
    have hB1_e : 2 ^ B1 * x ≡ 2 ^ B0 * x [MOD 3 ^ (e + 1)] :=
      (hB1.of_dvd (pow_dvd_pow 3 (by omega))).trans h3v1_3
    have hx_cop : Nat.Coprime x (3 ^ (e + 1)) := by
      have h1 : Nat.Coprime x 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)).symm
      exact h1.pow_right (e + 1)
    have h2B1B0 : 2 ^ B1 ≡ 2 ^ B0 [MOD 3 ^ (e + 1)] :=
      Nat.ModEq.cancel_right_of_coprime hx_cop.symm hB1_e
    have hB1B0_mod : B1 ≡ B0 [MOD 2 * 3 ^ e] :=
      pow_two_modEq_imp_modEq e B1 B0 h2B1B0
    have hB1B0_gcd : B1 ≡ B0 [MOD Nat.gcd (2 * 3 ^ A) φ] :=
      hB1B0_mod.of_dvd (gcd_two_three_pow_dvd A e φ hφ_ndvd)
    obtain ⟨B_base, hB_base1, hB_base0⟩ :=
      crt_noncoprime (2 * 3 ^ A) φ B1 B0 (by positivity) hB1B0_gcd
    let Bmin := (3 * v + 1) + 3 ^ (A + 1) * d * L + 1
    let stepB := 2 * 3 ^ A * φ
    have hstepB_pos : 0 < stepB := by positivity
    let B := B_base + stepB * Bmin
    have hB_ge : Bmin ≤ B := by
      calc Bmin = 1 * Bmin := (one_mul Bmin).symm
        _ ≤ stepB * Bmin := Nat.mul_le_mul_right Bmin hstepB_pos
        _ ≤ B_base + stepB * Bmin := Nat.le_add_left _ _
    have hB_modA : B ≡ B1 [MOD 2 * 3 ^ A] := by
      have hadd : B_base + stepB * Bmin ≡ B_base [MOD 2 * 3 ^ A] := by
        dsimp only [stepB]; rw [mul_assoc]
        exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
      exact hadd.trans hB_base1
    have hB_modφ : B ≡ B0 [MOD φ] := by
      have hadd : B_base + stepB * Bmin ≡ B_base [MOD φ] := by
        dsimp only [stepB]
        rw [show 2 * 3 ^ A * φ * Bmin = φ * (2 * 3 ^ A * Bmin) by ring]
        exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
      exact hadd.trans hB_base0
    have h2B_3 : 2 ^ B ≡ 2 ^ B1 [MOD 3 ^ (A + 1)] := by
      have hren : 2 ^ (2 * 3 ^ A) ≡ 1 [MOD 3 ^ (A + 1)] := renew_three (A + 1) (by omega)
      rcases le_total B1 B with hle | hle
      · obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hle
        have hdvd : 2 * 3 ^ A ∣ D := by
          have : B1 + D ≡ B1 + 0 [MOD 2 * 3 ^ A] := by rw [← hD, add_zero]; exact hB_modA
          exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' B1 this)
        obtain ⟨q, rfl⟩ := hdvd
        rw [hD, pow_add 2, pow_mul 2]
        have hm := (hren.pow q).mul_left (2 ^ B1)
        rw [one_pow, mul_one] at hm
        exact hm
      · obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hle
        have hdvd : 2 * 3 ^ A ∣ D := by
          have : B + D ≡ B + 0 [MOD 2 * 3 ^ A] := by rw [← hD, add_zero]; exact hB_modA.symm
          exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' B this)
        obtain ⟨q, rfl⟩ := hdvd
        have hpow : 2 ^ B1 = 2 ^ B * (2 ^ (2 * 3 ^ A)) ^ q := by
          rw [hD, pow_add 2 B, pow_mul 2]
        rw [hpow]
        have hm := (hren.pow q).mul_left (2 ^ B)
        rw [one_pow, mul_one] at hm
        exact hm.symm
    have h2B_d : 2 ^ B ≡ 2 ^ B0 [MOD d] := by
      have htot : 2 ^ φ ≡ 1 [MOD d] := Nat.ModEq.pow_totient hd2.symm
      rcases le_total B0 B with hle | hle
      · obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hle
        have hdvd : φ ∣ D := by
          have : B0 + D ≡ B0 + 0 [MOD φ] := by rw [← hD, add_zero]; exact hB_modφ
          exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' B0 this)
        obtain ⟨q, rfl⟩ := hdvd
        rw [hD, pow_add 2, pow_mul 2]
        have hm := (htot.pow q).mul_left (2 ^ B0)
        rw [one_pow, mul_one] at hm
        exact hm
      · obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hle
        have hdvd : φ ∣ D := by
          have : B + D ≡ B + 0 [MOD φ] := by rw [← hD, add_zero]; exact hB_modφ.symm
          exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' B this)
        obtain ⟨q, rfl⟩ := hdvd
        have hpow : 2 ^ B0 = 2 ^ B * (2 ^ φ) ^ q := by
          rw [hD, pow_add 2 B, pow_mul 2]
        rw [hpow]
        have hm := (htot.pow q).mul_left (2 ^ B)
        rw [one_pow, mul_one] at hm
        exact hm.symm
    have h2Bx_3 : 2 ^ B * x ≡ 3 * v + 1 [MOD 3 ^ (A + 1)] :=
      (h2B_3.mul_right x).trans hB1
    have h2Bx_d : 2 ^ B * x ≡ 3 * v + 1 [MOD d] :=
      (h2B_d.mul_right x).trans h3v1_d.symm
    have hcop3d : Nat.Coprime (3 ^ (A + 1)) d := hd3.symm.pow_left (A + 1)
    have h2Bx_both : 2 ^ B * x ≡ 3 * v + 1 [MOD 3 ^ (A + 1) * d] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop3d).mp ⟨h2Bx_3, h2Bx_d⟩
    have hfar : (3 * v + 1) + 3 ^ (A + 1) * d * L ≤ 2 ^ B * x := by
      have h1 : (3 * v + 1) + 3 ^ (A + 1) * d * L ≤ B := by dsimp only [Bmin] at hB_ge; omega
      exact h1.trans ((Nat.lt_two_pow_self (n := B)).le.trans (Nat.le_mul_of_pos_right _ hx_pos))
    have hle_y : 3 * v + 1 ≤ 2 ^ B * x := le_trans (Nat.le_add_right _ _) hfar
    obtain ⟨u, hu_eq⟩ := (Nat.modEq_iff_exists_eq_add hle_y).mp h2Bx_both.symm
    have huL : L ≤ u := by
      rw [hu_eq] at hfar
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hfar) (by positivity)
    have hB_pos : 0 < B := by dsimp only [Bmin] at hB_ge; omega
    obtain ⟨B', hB'⟩ := Nat.exists_eq_succ_of_ne_zero hB_pos.ne'
    let n := r' + 6 ^ k * d * u
    refine ⟨n, ?_, ?_, ?_⟩
    · have h6d : 1 ≤ 6 ^ k * d := Nat.mul_pos (by positivity) hd_pos
      calc L ≤ u := huL
        _ = 1 * u := (one_mul u).symm
        _ ≤ 6 ^ k * d * u := Nat.mul_le_mul_right u h6d
        _ ≤ r' + 6 ^ k * d * u := Nat.le_add_left _ _
    · have hm_dvd_k0 : m ∣ 6 ^ k0 * d := by
        rw [hm_eq, show (6 : ℕ) = 2 * 3 from rfl, mul_pow]
        exact mul_dvd_mul_right
          (mul_dvd_mul (pow_dvd_pow 2 (le_max_left a b)) (pow_dvd_pow 3 (le_max_right a b))) d
      have hm_dvd_k : m ∣ 6 ^ k * d :=
        hm_dvd_k0.trans (mul_dvd_mul_right (pow_dvd_pow 6 (Nat.le_add_right k0 bs.length)) d)
      obtain ⟨q1, hq1⟩ := hm_dvd_k0
      obtain ⟨q2, hq2⟩ := hm_dvd_k
      dsimp only [n, r']
      rw [hq1, hq2, add_assoc]
      have : m * q1 * t + m * q2 * u = m * (q1 * t + q2 * u) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    · have heq : T^[k] n = v + 3 ^ A * d * u := by
        dsimp only [n, v, A]
        rw [show (6 : ℕ) = 2 * 3 from rfl, mul_pow, mul_assoc, mul_assoc, iter_add_pow, pow_add]
        ring
      have hp : 3 * (v + 3 ^ A * d * u) + 1 = 2 * (2 ^ B' * x) := by
        rw [hB', pow_succ' 2, pow_succ' 3] at hu_eq
        linarith only [hu_eq]
      have hstep : T (v + 3 ^ A * d * u) = 2 ^ B' * x := by
        unfold T
        rw [ite_eq_right (by omega)]
        omega
      refine ⟨B' + 1 + k, ?_⟩
      rw [Function.iterate_add_apply, heq, Function.iterate_succ_apply, hstep, iterate_T_two_pow]
