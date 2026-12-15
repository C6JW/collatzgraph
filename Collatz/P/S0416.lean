import Collatz.S.S0416
import Collatz.P.S0155
import Collatz.P.S0287
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic

namespace Collatz.P.S0416Aux

open Collatz Collatz.Loop Collatz.P.S0287Aux Collatz.P.S0155Aux

private lemma three_pow_odd : ∀ k : ℕ, 3 ^ k % 2 = 1
  | 0 => by decide
  | k + 1 => by rw [pow_succ, Nat.mul_mod, three_pow_odd k]

private def repWord : ℕ → List Bool → List Bool
  | 0, _ => []
  | k + 1, w => w ++ repWord k w

private lemma repWord_length (k : ℕ) (w : List Bool) :
    (repWord k w).length = k * w.length := by
  induction k with
  | zero => simp [repWord]
  | succ k ih =>
    simp only [repWord, List.length_append, ih, Nat.succ_mul]
    omega

private lemma T_add_one_le (z : ℕ) : T z + 1 ≤ 2 * (z + 1) := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_add_one_le (j z : ℕ) : T^[j] z + 1 ≤ 2 ^ j * (z + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have h1 := T_add_one_le (T^[j] z)
    omega

private lemma T_iter_zero (p : ℕ) : T^[p] 0 = 0 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih]
    decide

private lemma factor_pow (p : ℕ) (hp : 2 ≤ p) :
    ∀ n : ℕ, 0 < n → ∃ e d : ℕ, n = p ^ e * d ∧ ¬ (p ∣ d) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · obtain ⟨q, hq⟩ := hdvd
      have hq_pos : 0 < q := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hq; omega)
      have hq_lt : q < n := by
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp
        omega
      obtain ⟨e, d, hed, hnd⟩ := ih q hq_lt hq_pos
      refine ⟨e + 1, d, ?_, hnd⟩
      rw [hq, hed, pow_succ']; ring
    · exact ⟨0, n, by simp, hdvd⟩

private lemma factor_two_three (m : ℕ) (hm : 0 < m) :
    ∃ e f d : ℕ, m = 2 ^ e * 3 ^ f * d ∧ 0 < d ∧ d % 2 = 1 ∧ d % 3 ≠ 0 := by
  obtain ⟨e, m1, hm1, hnd2⟩ := factor_pow 2 (by decide) m hm
  have hm1_pos : 0 < m1 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hm1; omega)
  obtain ⟨f, d, hfd, hnd3⟩ := factor_pow 3 (by decide) m1 hm1_pos
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hfd; omega)
  have hnd2' : ¬ (2 ∣ d) := fun h => hnd2 (by rw [hfd]; exact dvd_mul_of_dvd_right h _)
  refine ⟨e, f, d, ?_, hd_pos, by omega, by omega⟩
  rw [hm1, hfd, mul_assoc]

private lemma exists_pow2_mod9 (x : ℕ) (hx : x % 3 ≠ 0) :
    ∃ b : ℕ, b < 6 ∧ 2 ^ b * x % 9 = 4 := by
  have hmod : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  rcases hmod with h | h | h | h | h | h
  · exact ⟨2, by decide, by rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨1, by decide, by rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨0, by decide, by rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨3, by decide, by rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨4, by decide, by rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨5, by decide, by rw [Nat.mul_mod, h]; decide⟩

private lemma three_expansion' (r : ℕ) :
    ∃ t : ℕ, 2 ^ (2 * 3 ^ r) = 1 + 3 ^ (r + 1) * (1 + 3 * t) := by
  induction r with
  | zero => exact ⟨0, by decide⟩
  | succ r ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 3 ^ r * (1 + 3 * t) ^ 2 + (3 ^ r) ^ 2 * (1 + 3 * t) ^ 3, ?_⟩
    rw [pow_succ 3 r, ← mul_assoc, pow_mul, ht]
    simp only [pow_succ]
    ring

private lemma pow_one_add_mul_modEq (d c : ℕ) (hd : 3 ∣ d) :
    ∀ k : ℕ, (1 + d * c) ^ k ≡ 1 + d * (k * c) [MOD d * 3]
  | 0 => by simp [Nat.ModEq]
  | k + 1 => by
    have ih := pow_one_add_mul_modEq d c hd k
    rw [pow_succ']
    refine (ih.mul_left (1 + d * c)).trans ?_
    rw [show (1 + d * c) * (1 + d * (k * c)) =
        1 + d * ((k + 1) * c) + d * (d * (c * (k * c))) by ring]
    exact Nat.add_modEq_left_iff.mpr (Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left hd _))

private lemma three_shift_gen (p d c u j : ℕ) (hd : 3 ∣ d) (hp : p ≡ 1 + d * c [MOD d * 3]) :
    p ^ j * u ≡ u + d * (j * (c * u)) [MOD d * 3] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    refine (hp.mul ih).trans ?_
    rw [show (1 + d * c) * (u + d * (j * (c * u))) =
        u + d * ((j + 1) * (c * u)) + d * (d * (c * (j * (c * u)))) by ring]
    exact Nat.add_modEq_left_iff.mpr (Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left hd _))

private lemma three_digit_gen (u y d c : ℕ) (h : u ≡ y [MOD d]) (hu : u % 3 ≠ 0) (hc : c % 3 ≠ 0) :
    ∃ j : ℕ, j < 3 ∧ u + d * (j * (c * u)) ≡ y [MOD d * 3] := by
  have hcu : (c * u) % 3 ≠ 0 := by
    rw [Nat.mul_mod]
    rcases (show c % 3 = 1 ∨ c % 3 = 2 by omega) with e1 | e1 <;>
      rcases (show u % 3 = 1 ∨ u % 3 = 2 by omega) with e2 | e2 <;>
      rw [e1, e2] <;> decide
  have digit (s t : ℕ) : ∃ j : ℕ, j < 3 ∧ s + j * (c * u) ≡ t [MOD 3] := by
    have hinv : (c * u) * (c * u) ≡ 1 [MOD 3] := by
      unfold Nat.ModEq
      rw [Nat.mul_mod]
      rcases (show (c * u) % 3 = 1 ∨ (c * u) % 3 = 2 by omega) with e | e <;> rw [e]
    let v := t + 3 - s % 3
    refine ⟨v * (c * u) % 3, Nat.mod_lt _ (by decide), ?_⟩
    calc
      s + v * (c * u) % 3 * (c * u) ≡ s + v * (c * u) * (c * u) [MOD 3] :=
        ((Nat.mod_modEq _ _).mul_right (c * u)).add_left s
      _ = s + v * ((c * u) * (c * u)) := by rw [mul_assoc]
      _ ≡ s % 3 + v * 1 [MOD 3] := (Nat.mod_modEq s 3).symm.add (hinv.mul_left v)
      _ = t + 3 := by rw [mul_one]; unfold v; omega
      _ ≡ t [MOD 3] := Nat.add_modEq_right
  obtain ⟨j, hj, he⟩ := digit (u / d) (y / d)
  refine ⟨j, hj, ?_⟩
  calc
    u + d * (j * (c * u)) = u % d + d * (u / d + j * (c * u)) := by
      rw [mul_add, ← add_assoc, Nat.mod_add_div]
    _ ≡ u % d + d * (y / d) [MOD d * 3] := (he.mul_left' d).add_left _
    _ = y := by rw [show u % d = y % d from h, Nat.mod_add_div]

private lemma align_three_pow_step (β A' x' y' L : ℕ) (hA' : A' % 3 ≠ 0) (hx' : x' % 3 ≠ 0)
    (hcong : x' ≡ y' [MOD 3 ^ (β + 1)]) :
    ∀ k : ℕ, ∃ t : ℕ, L ≤ t ∧ t ≤ L + 3 ^ k ∧
      (2 ^ (2 * 3 ^ β * A')) ^ t * x' ≡ y' [MOD 3 ^ (β + 1 + k)]
  | 0 => by
    refine ⟨L, le_rfl, by simp, ?_⟩
    have h1 : 2 ^ (2 * 3 ^ β) ≡ 1 [MOD 3 ^ (β + 1)] := by
      obtain ⟨u, hu⟩ := three_expansion' β
      rw [hu, Nat.add_modEq_left_iff]
      exact dvd_mul_right _ _
    have h2 : (2 ^ (2 * 3 ^ β * A')) ^ L ≡ 1 [MOD 3 ^ (β + 1)] := by
      rw [pow_mul, ← pow_mul]
      simpa using h1.pow (A' * L)
    simpa [Nat.add_zero] using (h2.mul_right x').trans (by simpa using hcong)
  | k + 1 => by
    obtain ⟨t, htL, htU, ht⟩ := align_three_pow_step β A' x' y' L hA' hx' hcong k
    have hd : 3 ∣ 3 ^ (β + 1 + k) := by
      have : β + 1 + k = (β + k) + 1 := by omega
      rw [this, pow_succ]
      exact dvd_mul_left _ _
    have hu : ((2 ^ (2 * 3 ^ β * A')) ^ t * x') % 3 ≠ 0 := by
      have hmod := ht.of_dvd hd
      have hy3 : y' % 3 ≠ 0 := by
        have h3' : 3 ∣ 3 ^ (β + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
        have := hcong.of_dvd h3'
        unfold Nat.ModEq at this
        omega
      unfold Nat.ModEq at hmod
      omega
    obtain ⟨j, hj, he⟩ := three_digit_gen _ y' (3 ^ (β + 1 + k)) A' ht hu hA'
    have hp : (2 ^ (2 * 3 ^ β * A')) ^ (3 ^ k) ≡ 1 + 3 ^ (β + 1 + k) * A' [MOD 3 ^ (β + 1 + k) * 3] := by
      have hexp : 2 * 3 ^ β * A' * 3 ^ k = (2 * 3 ^ (β + k)) * A' := by
        rw [pow_add]; ring
      rw [← pow_mul, hexp, pow_mul]
      obtain ⟨s, hs⟩ := three_expansion' (β + k)
      have hbase : 2 ^ (2 * 3 ^ (β + k)) ≡ 1 + 3 ^ (β + 1 + k) * 1 [MOD 3 ^ (β + 1 + k) * 3] := by
        have : β + k + 1 = β + 1 + k := by omega
        rw [hs, this, mul_add, mul_one, ← add_assoc, ← mul_assoc]
        exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
      refine (hbase.pow A').trans ?_
      have hshift := pow_one_add_mul_modEq (3 ^ (β + 1 + k)) 1 hd A'
      simpa [mul_one] using hshift
    refine ⟨t + 3 ^ k * j, by omega, ?_, ?_⟩
    · have hpow : 3 ^ (k + 1) = 3 ^ k + 3 ^ k * 2 := by rw [pow_succ]; ring
      have hmul : 3 ^ k * j ≤ 3 ^ k * 2 := Nat.mul_le_mul_left _ (by omega)
      omega
    · have hmod_eq : 3 ^ (β + 1 + (k + 1)) = 3 ^ (β + 1 + k) * 3 := by
        rw [show β + 1 + (k + 1) = (β + 1 + k) + 1 by omega, pow_succ]
      have hlhs : (2 ^ (2 * 3 ^ β * A')) ^ (t + 3 ^ k * j) * x' =
          ((2 ^ (2 * 3 ^ β * A')) ^ 3 ^ k) ^ j * ((2 ^ (2 * 3 ^ β * A')) ^ t * x') := by
        rw [add_comm t, pow_add, pow_mul, mul_assoc]
      rw [hmod_eq, hlhs]
      exact (three_shift_gen _ _ A' _ j hd hp).trans he

private def evalWord {M : ℕ} (inv2 : ZMod M) : List Bool → ZMod M → ZMod M
  | [], z => z
  | false :: rest, z => evalWord inv2 rest (inv2 * z)
  | true :: rest, z => evalWord inv2 rest (inv2 * (3 * z + 1))

private lemma evalWord_append {M : ℕ} (inv2 : ZMod M) (w1 w2 : List Bool) (z : ZMod M) :
    evalWord inv2 (w1 ++ w2) z = evalWord inv2 w2 (evalWord inv2 w1 z) := by
  induction w1 generalizing z with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp only [List.cons_append, evalWord, ih]

private lemma evalWord_affine {M : ℕ} (inv2 : ZMod M) (w : List Bool) (z : ZMod M) :
    evalWord inv2 w z = (3 : ZMod M) ^ (w.count true) * inv2 ^ w.length * z + evalWord inv2 w 0 := by
  induction w generalizing z with
  | nil => simp [evalWord]
  | cons b rest ih =>
    cases b
    · rw [evalWord, evalWord, List.count_cons_of_ne (by decide), List.length_cons,
        ih (inv2 * z), ih (inv2 * 0), mul_zero, mul_zero, zero_add, pow_succ']
      ring
    · rw [evalWord, evalWord, List.count_cons_self, List.length_cons,
        ih (inv2 * (3 * z + 1)), ih (inv2 * (3 * 0 + 1)), pow_succ', pow_succ']
      ring

private lemma evalWord_cast {M N : ℕ} (hNM : N ∣ M) (inv2M : ZMod M) (inv2N : ZMod N)
    (hinv : ZMod.castHom hNM (ZMod N) inv2M = inv2N) (w : List Bool) (z : ZMod M) :
    ZMod.castHom hNM (ZMod N) (evalWord inv2M w z) =
      evalWord inv2N w (ZMod.castHom hNM (ZMod N) z) := by
  induction w generalizing z with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · simp only [evalWord, ih, map_mul, hinv]
    · simp only [evalWord, ih, map_mul, map_add, map_ofNat, map_one, hinv]

private lemma realize_word (w : List Bool) :
    ∀ v c : ℕ, c % 2 = 1 →
      ∃ u₀ : ℕ, u₀ < 2 ^ w.length ∧
        (∀ u' : ℕ, T^[w.length] (v + c * (u₀ + 2 ^ w.length * u')) =
          T^[w.length] (v + c * u₀) + 3 ^ (w.count true) * c * u') ∧
        (∀ M : ℕ, ∀ inv2 : ZMod M, inv2 * 2 = 1 →
          ((T^[w.length] (v + c * u₀) : ℕ) : ZMod M) = evalWord inv2 w ((v + c * u₀ : ℕ) : ZMod M)) := by
  induction w with
  | nil =>
    intro v c _
    exact ⟨0, by simp, fun u' => by simp, fun M inv2 _ => by simp [evalWord]⟩
  | cons b rest ih =>
    intro v c hc
    let bit : ℕ := if b then (if v % 2 = 1 then 0 else 1) else (if v % 2 = 0 then 0 else 1)
    have hbit : bit ≤ 1 := by dsimp only [bit]; cases b <;> split_ifs <;> omega
    have hpar : (v + c * bit) % 2 = if b then 1 else 0 := by
      cases b <;> dsimp only [bit] <;> split_ifs <;> simp only [mul_zero, mul_one, add_zero] <;> omega
    cases b
    · let v' := (v + c * bit) / 2
      have h2v' : 2 * v' = v + c * bit := by
        dsimp only [v']; simp only [Bool.false_eq_true, ↓reduceIte] at hpar; omega
      obtain ⟨u1, hu1_lt, hu1_iter, hu1_eval⟩ := ih v' c hc
      refine ⟨bit + 2 * u1, ?_, ?_, ?_⟩
      · rw [List.length_cons, pow_succ']; omega
      · intro u'
        have hstep : ∀ w' : ℕ, T (v + c * (bit + 2 * w')) = v' + c * w' := by
          intro w'
          have heq : v + c * (bit + 2 * w') = 2 * (v' + c * w') := by linarith
          unfold T
          rw [heq, ite_eq_left (by omega)]
          omega
        rw [List.length_cons, List.count_cons_of_ne (by decide), Function.iterate_succ_apply,
          Function.iterate_succ_apply]
        have h1 : bit + 2 * u1 + 2 ^ (rest.length + 1) * u' =
            bit + 2 * (u1 + 2 ^ rest.length * u') := by rw [pow_succ']; ring
        rw [h1, hstep (u1 + 2 ^ rest.length * u'), hstep u1]
        exact hu1_iter u'
      · intro M inv2 hinv2
        have hstep0 : T (v + c * (bit + 2 * u1)) = v' + c * u1 := by
          have heq : v + c * (bit + 2 * u1) = 2 * (v' + c * u1) := by linarith
          unfold T
          rw [heq, ite_eq_left (by omega)]
          omega
        rw [List.length_cons, Function.iterate_succ_apply, evalWord, hstep0, hu1_eval M inv2 hinv2]
        congr 1
        have heq : v + c * (bit + 2 * u1) = 2 * (v' + c * u1) := by linarith
        have hcast : ((v + c * (bit + 2 * u1) : ℕ) : ZMod M) = 2 * ((v' + c * u1 : ℕ) : ZMod M) := by
          have h := congrArg (Nat.cast (R := ZMod M)) heq
          simpa [Nat.cast_mul] using h
        rw [hcast, ← mul_assoc, hinv2, one_mul]
    · let v' := (3 * (v + c * bit) + 1) / 2
      have h2v' : 2 * v' = 3 * (v + c * bit) + 1 := by
        dsimp only [v']; simp only [↓reduceIte] at hpar; omega
      have hc3 : (3 * c) % 2 = 1 := by omega
      obtain ⟨u1, hu1_lt, hu1_iter, hu1_eval⟩ := ih v' (3 * c) hc3
      refine ⟨bit + 2 * u1, ?_, ?_, ?_⟩
      · rw [List.length_cons, pow_succ']; omega
      · intro u'
        have hstep : ∀ w' : ℕ, T (v + c * (bit + 2 * w')) = v' + (3 * c) * w' := by
          intro w'
          have hodd : (v + c * (bit + 2 * w')) % 2 = 1 := by
            simp only [↓reduceIte] at hpar
            have : v + c * (bit + 2 * w') = (v + c * bit) + 2 * (c * w') := by ring
            omega
          unfold T
          rw [ite_eq_right (by omega)]
          have : 3 * (v + c * (bit + 2 * w')) + 1 = 2 * (v' + (3 * c) * w') := by linarith
          omega
        rw [List.length_cons, List.count_cons_self, Function.iterate_succ_apply,
          Function.iterate_succ_apply]
        have h1 : bit + 2 * u1 + 2 ^ (rest.length + 1) * u' =
            bit + 2 * (u1 + 2 ^ rest.length * u') := by rw [pow_succ']; ring
        rw [h1, hstep (u1 + 2 ^ rest.length * u'), hstep u1, hu1_iter u', pow_succ']
        ring
      · intro M inv2 hinv2
        have hstep0 : T (v + c * (bit + 2 * u1)) = v' + (3 * c) * u1 := by
          have hodd : (v + c * (bit + 2 * u1)) % 2 = 1 := by
            simp only [↓reduceIte] at hpar
            have : v + c * (bit + 2 * u1) = (v + c * bit) + 2 * (c * u1) := by ring
            omega
          unfold T
          rw [ite_eq_right (by omega)]
          have : 3 * (v + c * (bit + 2 * u1)) + 1 = 2 * (v' + (3 * c) * u1) := by linarith
          omega
        rw [List.length_cons, Function.iterate_succ_apply, evalWord, hstep0, hu1_eval M inv2 hinv2]
        congr 1
        have heq : 3 * (v + c * (bit + 2 * u1)) + 1 = 2 * (v' + (3 * c) * u1) := by linarith
        have hcast : 3 * ((v + c * (bit + 2 * u1) : ℕ) : ZMod M) + 1 =
            2 * ((v' + (3 * c) * u1 : ℕ) : ZMod M) := by
          have h := congrArg (Nat.cast (R := ZMod M)) heq
          simpa [Nat.cast_add, Nat.cast_mul] using h
        rw [hcast, ← mul_assoc, hinv2, one_mul]

private lemma exists_inv2 (M : ℕ) (hM : M % 2 = 1) : ∃ inv2 : ZMod M, inv2 * 2 = 1 := by
  refine ⟨((M + 1) / 2 : ℕ), ?_⟩
  have h1 : (M + 1) / 2 * 2 = M + 1 := by omega
  have h2 := congrArg (Nat.cast (R := ZMod M)) h1
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_self, zero_add,
    Nat.cast_one] at h2
  exact h2

private lemma exists_inv3 (d : ℕ) (hd : d % 3 ≠ 0) : ∃ inv3 : ZMod d, inv3 * 3 = 1 := by
  rcases (show d % 3 = 1 ∨ d % 3 = 2 by omega) with h | h
  · refine ⟨((2 * d + 1) / 3 : ℕ), ?_⟩
    have h1 : (2 * d + 1) / 3 * 3 = 2 * d + 1 := by omega
    have h2 := congrArg (Nat.cast (R := ZMod d)) h1
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_self, mul_zero,
      zero_add, Nat.cast_one] at h2
    exact h2
  · refine ⟨((d + 1) / 3 : ℕ), ?_⟩
    have h1 : (d + 1) / 3 * 3 = d + 1 := by omega
    have h2 := congrArg (Nat.cast (R := ZMod d)) h1
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_self,
      zero_add, Nat.cast_one] at h2
    exact h2

private lemma word_mod_three_pow :
    ∀ β : ℕ, ∀ t : ℕ, t % 3 ≠ 0 →
      ∃ w₁ : List Bool, w₁.length ≤ 7 * β ∧
        ∀ inv2 : ZMod (3 ^ β), inv2 * 2 = 1 →
          ∀ z : ZMod (3 ^ β), evalWord inv2 w₁ z = (t : ZMod (3 ^ β))
  | 0, _, _ => ⟨[], by simp, fun _ _ z => by
      change z = _
      have : Subsingleton (ZMod (3 ^ 0)) := by simpa using (inferInstance : Subsingleton (ZMod 1))
      exact Subsingleton.elim _ _⟩
  | β + 1, t, ht => by
    have h2t : (2 * t) % 3 ≠ 0 := by omega
    obtain ⟨c, hc_lt, hc⟩ := exists_pow2_mod9 (2 * t) h2t
    let t' := (2 ^ (c + 1) * t - 1) / 3
    have hpow_eq : 2 ^ (c + 1) * t = 2 ^ c * (2 * t) := by rw [pow_succ]; ring
    have hmod9 : 2 ^ (c + 1) * t % 9 = 4 := by rw [hpow_eq]; exact hc
    have ht'_eq : 3 * t' + 1 = 2 ^ (c + 1) * t := by dsimp only [t']; omega
    have ht'_mod3 : t' % 3 ≠ 0 := by dsimp only [t']; omega
    obtain ⟨w', hw'_len, hw'⟩ := word_mod_three_pow β t' ht'_mod3
    refine ⟨w' ++ [true] ++ List.replicate c false, ?_, fun inv2 hinv2 z => ?_⟩
    · simp only [List.length_append, List.length_singleton, List.length_replicate]
      omega
    · rw [evalWord_append, evalWord_append]
      have hdvd : 3 ^ β ∣ 3 ^ (β + 1) := by rw [pow_succ]; exact dvd_mul_right _ _
      let φ := ZMod.castHom hdvd (ZMod (3 ^ β))
      have hinv2' : φ inv2 * 2 = 1 := by
        have := congrArg φ hinv2
        simpa [map_mul, map_ofNat, map_one] using this
      have hproj : φ (evalWord inv2 w' z) = (t' : ZMod (3 ^ β)) := by
        rw [evalWord_cast hdvd inv2 (φ inv2) rfl w' z]
        exact hw' (φ inv2) hinv2' (φ z)
      have h3eq : (3 : ZMod (3 ^ (β + 1))) * evalWord inv2 w' z = 3 * (t' : ZMod (3 ^ (β + 1))) := by
        set diff : ZMod (3 ^ (β + 1)) := evalWord inv2 w' z - (t' : ZMod (3 ^ (β + 1)))
        have hsub : φ diff = 0 := by
          dsimp only [diff]
          rw [map_sub, hproj, map_natCast, sub_self]
        have hcast_diff : (diff.val : ZMod (3 ^ (β + 1))) = diff := ZMod.natCast_zmod_val diff
        have hcast_zero : (diff.val : ZMod (3 ^ β)) = 0 := by
          have := congrArg φ hcast_diff
          rw [map_natCast] at this
          exact this.trans hsub
        have hdvd_val : 3 ^ β ∣ diff.val := (ZMod.natCast_eq_zero_iff diff.val (3 ^ β)).mp hcast_zero
        obtain ⟨q, hq⟩ := hdvd_val
        have h3mul : (3 : ZMod (3 ^ (β + 1))) * diff = 0 := by
          rw [← hcast_diff, hq, Nat.cast_mul]
          have : (3 : ZMod (3 ^ (β + 1))) * (3 ^ β : ℕ) = ((3 ^ (β + 1) : ℕ) : ZMod (3 ^ (β + 1))) := by
            rw [pow_succ' 3 β]; push_cast; ring
          rw [← mul_assoc, this, ZMod.natCast_self, zero_mul]
        linear_combination h3mul
      have hrep : ∀ k : ℕ, ∀ y : ZMod (3 ^ (β + 1)),
          evalWord inv2 (List.replicate k false) y = inv2 ^ k * y := by
        intro k
        induction k with
        | zero => intro y; simp [evalWord]
        | succ k ihk =>
          intro y
          rw [List.replicate_succ, evalWord, ihk, pow_succ inv2 k]
          ring
      simp only [evalWord, hrep]
      have hcast_eq : (3 : ZMod (3 ^ (β + 1))) * (t' : ZMod (3 ^ (β + 1))) + 1 =
          (2 : ZMod (3 ^ (β + 1))) ^ (c + 1) * (t : ZMod (3 ^ (β + 1))) := by
        have h := congrArg (Nat.cast (R := ZMod (3 ^ (β + 1)))) ht'_eq
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h
      rw [h3eq, hcast_eq]
      have hcancel : ∀ k : ℕ, inv2 ^ k * (2 : ZMod (3 ^ (β + 1))) ^ k = 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          calc
            inv2 ^ (k + 1) * (2 : ZMod (3 ^ (β + 1))) ^ (k + 1)
                = (inv2 ^ k * 2 ^ k) * (inv2 * 2) := by
                  rw [pow_succ inv2 k, pow_succ (2 : ZMod (3 ^ (β + 1))) k]; ring
            _ = 1 := by rw [ihk, hinv2, mul_one]
      calc
        inv2 ^ c * (inv2 * ((2 : ZMod (3 ^ (β + 1))) ^ (c + 1) * (t : ZMod (3 ^ (β + 1)))))
            = (inv2 ^ (c + 1) * 2 ^ (c + 1)) * (t : ZMod (3 ^ (β + 1))) := by
              rw [pow_succ inv2 c]; ring
        _ = (t : ZMod (3 ^ (β + 1))) := by rw [hcancel (c + 1), one_mul]

private lemma word_mod_d_uniform (d : ℕ) (hd_pos : 0 < d) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    (inv2 : ZMod d) (hinv2 : inv2 * 2 = 1) :
    ∃ M₂ : ℕ, ∀ v0 zstar : ZMod d, ∃ w₂ : List Bool, w₂.length ≤ M₂ ∧ evalWord inv2 w₂ v0 = zstar := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨inv3, hinv3⟩ := exists_inv3 d hd3
  let φ := Nat.totient d
  have hφ_pos : 0 < φ := Nat.totient_pos.mpr hd_pos
  have hcop2 : Nat.Coprime 2 d :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun ⟨q, hq⟩ => by omega)
  have hcop3 : Nat.Coprime 3 d :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (fun ⟨q, hq⟩ => by omega)
  have h2φ : (2 : ZMod d) ^ φ = 1 := by
    have h := Nat.ModEq.pow_totient hcop2
    change (2 ^ φ : ℕ) ≡ (1 : ℕ) [MOD d] at h
    have := (ZMod.natCast_eq_natCast_iff _ _ d).mpr h
    simpa using this
  have h3φ : (3 : ZMod d) ^ φ = 1 := by
    have h := Nat.ModEq.pow_totient hcop3
    change (3 ^ φ : ℕ) ≡ (1 : ℕ) [MOD d] at h
    have := (ZMod.natCast_eq_natCast_iff _ _ d).mpr h
    simpa using this
  have hinv2_pow : inv2 ^ (φ - 1) = (2 : ZMod d) := by
    have h1 : inv2 ^ (φ - 1) * 2 ^ (φ - 1) = 1 := by
      have : ∀ k : ℕ, inv2 ^ k * (2 : ZMod d) ^ k = 1 := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          calc inv2 ^ (k + 1) * 2 ^ (k + 1) = (inv2 ^ k * 2 ^ k) * (inv2 * 2) := by
                rw [pow_succ inv2 k, pow_succ (2 : ZMod d) k]; ring
          _ = 1 := by rw [ihk, hinv2, mul_one]
      exact this (φ - 1)
    have h2φ' : (2 : ZMod d) ^ φ = (2 : ZMod d) ^ (φ - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hφ_pos]
    calc
      inv2 ^ (φ - 1) = inv2 ^ (φ - 1) * (2 : ZMod d) ^ φ := by rw [h2φ, mul_one]
      _ = (inv2 ^ (φ - 1) * 2 ^ (φ - 1)) * 2 := by rw [h2φ']; ring
      _ = 2 := by rw [h1, one_mul]
  let E_inv := List.replicate (φ - 1) false
  have hE_inv : ∀ z : ZMod d, evalWord inv2 E_inv z = 2 * z := by
    have hrep : ∀ k : ℕ, ∀ z : ZMod d, evalWord inv2 (List.replicate k false) z = inv2 ^ k * z := by
      intro k; induction k with
      | zero => intro z; simp [evalWord]
      | succ k ihk => intro z; rw [List.replicate_succ, evalWord, ihk, pow_succ inv2 k]; ring
    intro z
    rw [hrep (φ - 1) z, hinv2_pow]
  let f_word := [true] ++ E_inv
  have hf_word : ∀ z : ZMod d, evalWord inv2 f_word z = 3 * z + 1 := by
    intro z
    rw [evalWord_append, evalWord, evalWord, hE_inv]
    calc
      2 * (inv2 * (3 * z + 1)) = (inv2 * 2) * (3 * z + 1) := by ring
      _ = 3 * z + 1 := by rw [hinv2, one_mul]
  have hrep_f : ∀ k : ℕ, ∀ z : ZMod d,
      2 * evalWord inv2 (repWord k f_word) z + 1 = 3 ^ k * (2 * z + 1) := by
    intro k
    induction k with
    | zero => intro z; simp [repWord, evalWord]
    | succ k ihk =>
      intro z
      rw [repWord, evalWord_append, ihk, hf_word, pow_succ]
      ring
  let f_inv := repWord (φ - 1) f_word
  have hf_inv_cancel : ∀ z : ZMod d, evalWord inv2 f_inv (3 * z + 1) = z := by
    intro z
    have hstep := hrep_f φ z
    have h1 : evalWord inv2 (repWord φ f_word) z = evalWord inv2 f_inv (3 * z + 1) := by
      rw [← Nat.sub_add_cancel hφ_pos, repWord, evalWord_append, hf_word]
    rw [h1, h3φ, one_mul] at hstep
    have h2eq : 2 * evalWord inv2 f_inv (3 * z + 1) = 2 * z := by linear_combination hstep
    calc
      evalWord inv2 f_inv (3 * z + 1) = (inv2 * 2) * evalWord inv2 f_inv (3 * z + 1) := by
        rw [hinv2, one_mul]
      _ = inv2 * (2 * evalWord inv2 f_inv (3 * z + 1)) := by ring
      _ = inv2 * (2 * z) := by rw [h2eq]
      _ = (inv2 * 2) * z := by ring
      _ = z := by rw [hinv2, one_mul]
  let S := [false] ++ f_word ++ E_inv ++ f_inv
  have hS : ∀ z : ZMod d, evalWord inv2 S z = z + inv3 := by
    intro z
    dsimp only [S]
    rw [evalWord_append, evalWord_append, evalWord_append, evalWord, evalWord, hf_word, hE_inv]
    have heq : 2 * (3 * (inv2 * z) + 1) = 3 * (z + inv3) + 1 := by
      calc
        2 * (3 * (inv2 * z) + 1) = 3 * ((inv2 * 2) * z) + 2 := by ring
        _ = 3 * z + 1 + 1 := by rw [hinv2, one_mul]; ring
        _ = 3 * z + inv3 * 3 + 1 := by rw [hinv3]
        _ = 3 * (z + inv3) + 1 := by ring
    rw [heq, hf_inv_cancel]
  have hS_rep : ∀ j : ℕ, ∀ z : ZMod d, evalWord inv2 (repWord j S) z = z + (j : ZMod d) * inv3 := by
    intro j
    induction j with
    | zero => intro z; simp [repWord, evalWord]
    | succ j ihj =>
      intro z
      rw [repWord, evalWord_append, ihj, hS, Nat.cast_add, Nat.cast_one]
      ring
  refine ⟨d * S.length, fun v0 zstar => ?_⟩
  let j := (3 * (zstar - v0)).val
  have hj_lt : j < d := ZMod.val_lt _
  refine ⟨repWord j S, ?_, ?_⟩
  · rw [repWord_length]
    exact Nat.mul_le_mul_right S.length hj_lt.le
  · rw [hS_rep]
    have hj : (j : ZMod d) = 3 * (zstar - v0) := ZMod.natCast_zmod_val _
    rw [hj]
    calc
      v0 + 3 * (zstar - v0) * inv3 = v0 + (inv3 * 3) * (zstar - v0) := by ring
      _ = zstar := by rw [hinv3, one_mul]; ring

private lemma uniform_prefix (m r L : ℕ) (hm : 0 < m) :
    ∃ P : ℕ, ∀ x : ℕ, 0 < x → x % 3 ≠ 0 →
      ∃ n p : ℕ, L ≤ n ∧ n % m = r % m ∧ p ≤ P ∧ T^[p] n = x := by
  obtain ⟨e, f, d, hm_eq, hd_pos, hd2, hd3⟩ := factor_two_three m hm
  let k := max e f
  have hm_dvd : m ∣ 6 ^ k * d := by
    rw [hm_eq, show (6 : ℕ) = 2 * 3 from rfl, mul_pow]
    exact Nat.mul_dvd_mul_right
      (Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (le_max_left e f)) (Nat.pow_dvd_pow 3 (le_max_right e f))) d
  let φ := Nat.totient d
  have hφ_pos : 0 < φ := Nat.totient_pos.mpr hd_pos
  obtain ⟨β, A', hA'_eq, hA'_nd3⟩ := factor_pow 3 (by decide) φ hφ_pos
  have hA'_mod3 : A' % 3 ≠ 0 := by omega
  have hA'_pos : 0 < A' := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hA'_eq; omega)
  let A := 2 * 3 ^ β * A'
  have hA_eq : A = 2 * φ := by dsimp only [A]; rw [hA'_eq]; ring
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have h2A_mod_d : 2 ^ A ≡ 1 [MOD d] := by
    rw [hA_eq, mul_comm 2 φ, pow_mul]
    have hcop2 : Nat.Coprime 2 d :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (fun ⟨q, hq⟩ => by omega)
    simpa using (Nat.ModEq.pow_totient hcop2).pow 2
  obtain ⟨inv2_d, hinv2_d⟩ := exists_inv2 d hd2
  obtain ⟨inv3_d, hinv3_d⟩ := exists_inv3 d hd3
  obtain ⟨M2, hM2⟩ := word_mod_d_uniform d hd_pos hd2 hd3 inv2_d hinv2_d
  let v0 := T^[k] r
  let a0 := oddCount T r k + k
  let W := M2 + 7 * β
  let A1_max := a0 + W
  let V1_max := 2 ^ W * (v0 + 3 ^ a0 * d * 2 ^ W + 1)
  let Y1_max := 3 * V1_max + 1
  let B_max := max 1 (Y1_max + 3 ^ (A1_max + 1) * d * L)
  let N_max := max (A1_max + 1) (β + 1)
  let T_max := B_max + 3 ^ N_max
  refine ⟨5 + A * T_max + W + k, fun x hx hx3 => ?_⟩
  obtain ⟨b0, hb0_lt, hb0⟩ := exists_pow2_mod9 x hx3
  let X0 := 2 ^ b0 * x
  have hX0_pos : 0 < X0 := Nat.mul_pos (by positivity) hx
  have hX0_mod3 : X0 % 3 ≠ 0 := by dsimp only [X0]; omega
  let t3 := (X0 - 1) / 3
  have ht3_eq : 3 * t3 + 1 = X0 := by dsimp only [t3, X0]; omega
  have ht3_mod3 : t3 % 3 ≠ 0 := by dsimp only [t3, X0]; omega
  obtain ⟨w1, hw1_len, hw1⟩ := word_mod_three_pow β t3 ht3_mod3
  let c1 := (3 : ZMod d) ^ (w1.count true) * inv2_d ^ w1.length
  let c1_inv := inv3_d ^ (w1.count true) * (2 : ZMod d) ^ w1.length
  have hc1_mul : c1 * c1_inv = 1 := by
    have h2c : ∀ j : ℕ, inv2_d ^ j * (2 : ZMod d) ^ j = 1 := by
      intro j; induction j with
      | zero => simp
      | succ j ihj =>
        calc inv2_d ^ (j + 1) * 2 ^ (j + 1) = (inv2_d ^ j * 2 ^ j) * (inv2_d * 2) := by
              rw [pow_succ inv2_d j, pow_succ (2 : ZMod d) j]; ring
        _ = 1 := by rw [ihj, hinv2_d, mul_one]
    have h3c : ∀ j : ℕ, (3 : ZMod d) ^ j * inv3_d ^ j = 1 := by
      intro j; induction j with
      | zero => simp
      | succ j ihj =>
        calc (3 : ZMod d) ^ (j + 1) * inv3_d ^ (j + 1) = ((3 : ZMod d) ^ j * inv3_d ^ j) * (inv3_d * 3) := by
              rw [pow_succ (3 : ZMod d) j, pow_succ inv3_d j]; ring
        _ = 1 := by rw [ihj, hinv3_d, mul_one]
    dsimp only [c1, c1_inv]
    calc
      (3 : ZMod d) ^ w1.count true * inv2_d ^ w1.length * (inv3_d ^ w1.count true * 2 ^ w1.length)
          = ((3 : ZMod d) ^ w1.count true * inv3_d ^ w1.count true) * (inv2_d ^ w1.length * 2 ^ w1.length) := by ring
      _ = 1 := by rw [h3c, h2c, mul_one]
  let zstar : ZMod d := c1_inv * ((t3 : ZMod d) - evalWord inv2_d w1 0)
  have hzstar : evalWord inv2_d w1 zstar = (t3 : ZMod d) := by
    rw [evalWord_affine]
    change c1 * (c1_inv * ((t3 : ZMod d) - evalWord inv2_d w1 0)) + evalWord inv2_d w1 0 = (t3 : ZMod d)
    rw [← mul_assoc, hc1_mul, one_mul, sub_add_cancel]
  obtain ⟨w2, hw2_len, hw2⟩ := hM2 (v0 : ZMod d) zstar
  let w := w2 ++ w1
  have hw_len : w.length ≤ W := by
    dsimp only [w, W]
    rw [List.length_append]
    omega
  have hc_odd : (3 ^ a0 * d) % 2 = 1 := by
    rw [Nat.mul_mod, three_pow_odd a0, hd2]
  obtain ⟨u0, hu0_lt, hu0_iter, hu0_eval⟩ := realize_word w v0 (3 ^ a0 * d) hc_odd
  let v1 := T^[w.length] (v0 + 3 ^ a0 * d * u0)
  let a1 := a0 + w.count true
  let y1 := 3 * v1 + 1
  have ha1_le : a1 ≤ A1_max := by
    have hcnt : w.count true ≤ w.length := List.count_le_length
    dsimp only [a1, A1_max]
    omega
  have hu0_le : u0 ≤ 2 ^ W := le_trans hu0_lt.le (Nat.pow_le_pow_right (by decide) hw_len)
  have hv1_le : v1 ≤ V1_max := by
    have h1 := T_iter_add_one_le w.length (v0 + 3 ^ a0 * d * u0)
    have h2 : 2 ^ w.length ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hw_len
    have h3 : v0 + 3 ^ a0 * d * u0 + 1 ≤ v0 + 3 ^ a0 * d * 2 ^ W + 1 := by
      have := Nat.mul_le_mul_left (3 ^ a0 * d) hu0_le
      omega
    have h4 : 2 ^ w.length * (v0 + 3 ^ a0 * d * u0 + 1) ≤ V1_max :=
      Nat.mul_le_mul h2 h3
    dsimp only [v1] at h1 ⊢
    omega
  have hy1_le : y1 ≤ Y1_max := by dsimp only [y1, Y1_max]; omega
  have hv1_mod3 : v1 ≡ t3 [MOD 3 ^ β] := by
    obtain ⟨inv2_3, hinv2_3⟩ := exists_inv2 (3 ^ β) (three_pow_odd β)
    have he := hu0_eval (3 ^ β) inv2_3 hinv2_3
    change (v1 : ZMod (3 ^ β)) = evalWord inv2_3 (w2 ++ w1) _ at he
    rw [evalWord_append, hw1 inv2_3 hinv2_3] at he
    exact (ZMod.natCast_eq_natCast_iff v1 t3 (3 ^ β)).mp he
  have hv1_modd : v1 ≡ t3 [MOD d] := by
    have he := hu0_eval d inv2_d hinv2_d
    have hcast0 : ((v0 + 3 ^ a0 * d * u0 : ℕ) : ZMod d) = (v0 : ZMod d) := by
      push_cast
      rw [ZMod.natCast_self]
      ring
    change (v1 : ZMod d) = evalWord inv2_d (w2 ++ w1) _ at he
    rw [hcast0, evalWord_append, hw2, hzstar] at he
    exact (ZMod.natCast_eq_natCast_iff v1 t3 d).mp he
  have hX0_y1_3 : X0 ≡ y1 [MOD 3 ^ (β + 1)] := by
    rw [← ht3_eq, pow_succ']
    exact (hv1_mod3.symm.mul_left' 3).add_right 1
  have hX0_y1_d : X0 ≡ y1 [MOD d] := by
    rw [← ht3_eq]
    exact (hv1_modd.symm.mul_left 3).add_right 1
  let B := max 1 (y1 + 3 ^ (a1 + 1) * d * L)
  let N := max (a1 + 1) (β + 1)
  have hB_le : B ≤ B_max := by
    have hpow : 3 ^ (a1 + 1) ≤ 3 ^ (A1_max + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 ^ (a1 + 1) * d * L ≤ 3 ^ (A1_max + 1) * d * L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul_right d hpow)
    dsimp only [B, B_max]
    omega
  have hN_le : N ≤ N_max := by dsimp only [N, N_max]; omega
  obtain ⟨t, htB, htU, ht_mod3⟩ := align_three_pow_step β A' X0 y1 B hA'_mod3 hX0_mod3 hX0_y1_3 (N - (β + 1))
  have ht_le : t ≤ T_max := by
    have hpow : 3 ^ (N - (β + 1)) ≤ 3 ^ N_max := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [T_max]
    omega
  have hN_eq : β + 1 + (N - (β + 1)) = N := by dsimp only [N]; omega
  rw [hN_eq] at ht_mod3
  have ht_mod3' : (2 ^ A) ^ t * X0 ≡ y1 [MOD 3 ^ (a1 + 1)] :=
    ht_mod3.of_dvd (Nat.pow_dvd_pow 3 (by dsimp only [N]; omega))
  have ht_modd : (2 ^ A) ^ t * X0 ≡ y1 [MOD d] := by
    have h1 : (2 ^ A) ^ t ≡ 1 [MOD d] := by simpa using h2A_mod_d.pow t
    exact ((h1.mul_right X0).trans (by simpa using hX0_y1_d))
  have hcop3d : Nat.Coprime (3 ^ (a1 + 1)) d :=
    Nat.Coprime.pow_left _ (Nat.prime_three.coprime_iff_not_dvd.mpr (fun ⟨q, hq⟩ => by omega))
  have ht_mod : (2 ^ A) ^ t * X0 ≡ y1 [MOD 3 ^ (a1 + 1) * d] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop3d).mp ⟨ht_mod3', ht_modd⟩
  have hAt_ge_t : t ≤ A * t := Nat.le_mul_of_pos_left t hA_pos
  have hfar : y1 + 3 ^ (a1 + 1) * d * L ≤ 2 ^ (A * t) * X0 := by
    calc
      y1 + 3 ^ (a1 + 1) * d * L ≤ B := le_max_right _ _
      _ ≤ t := htB
      _ ≤ A * t := hAt_ge_t
      _ ≤ 2 ^ (A * t) := (Nat.lt_two_pow_self (n := A * t)).le
      _ ≤ 2 ^ (A * t) * X0 := Nat.le_mul_of_pos_right _ hX0_pos
  rw [← pow_mul] at ht_mod
  have hle : y1 ≤ 2 ^ (A * t) * X0 := le_trans (Nat.le_add_right _ _) hfar
  obtain ⟨u', hu'⟩ := (Nat.modEq_iff_exists_eq_add hle).mp ht_mod.symm
  have hu'_ge : L ≤ u' := by
    rw [hu'] at hfar
    have hpos_coef : 0 < 3 ^ (a1 + 1) * d := Nat.mul_pos (by positivity) hd_pos
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hfar) hpos_coef
  let n := r + 6 ^ k * d * (u0 + 2 ^ w.length * u')
  have hn_ge : L ≤ n := by
    dsimp only [n]
    have h1 : 0 < 6 ^ k * d := Nat.mul_pos (by positivity) hd_pos
    have h2 : 0 < 2 ^ w.length := by positivity
    have h3 : u' ≤ 2 ^ w.length * u' := Nat.le_mul_of_pos_left u' h2
    have h4 : u0 + 2 ^ w.length * u' ≤ 6 ^ k * d * (u0 + 2 ^ w.length * u') :=
      Nat.le_mul_of_pos_left _ h1
    omega
  have hn_mod : n % m = r % m := by
    obtain ⟨q, hq⟩ := hm_dvd
    have : n = r + m * (q * (u0 + 2 ^ w.length * u')) := by
      dsimp only [n]; rw [hq]; ring
    rw [this, Nat.add_mul_mod_self_left]
  have hstep1 : T^[k] n = v0 + 3 ^ a0 * d * (u0 + 2 ^ w.length * u') := by
    dsimp only [n]
    have h6 : 6 ^ k * d * (u0 + 2 ^ w.length * u') =
        2 ^ k * (3 ^ k * d * (u0 + 2 ^ w.length * u')) := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, mul_pow]; ring
    rw [h6, iter_add_pow]
    dsimp only [v0, a0]
    rw [pow_add]
    ring
  have hstep2 : T^[w.length] (T^[k] n) = v1 + 3 ^ a1 * d * u' := by
    rw [hstep1, hu0_iter u']
    dsimp only [v1, a1]
    rw [pow_add]
    ring
  have hAt_pos : 0 < A * t := by
    have : 1 ≤ t := le_trans (le_max_left _ _) htB
    exact Nat.mul_pos hA_pos this
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hAt_pos.ne'
  have hodd_eq : 3 * (v1 + 3 ^ a1 * d * u') + 1 = 2 * (2 ^ s * X0) := by
    have h1 : 3 * (v1 + 3 ^ a1 * d * u') + 1 = y1 + 3 ^ (a1 + 1) * d * u' := by
      dsimp only [y1]; rw [pow_succ']; ring
    rw [h1, ← hu', hs, pow_succ', mul_assoc]
  have hstep3 : T (v1 + 3 ^ a1 * d * u') = 2 ^ s * X0 := by
    unfold T
    rw [ite_eq_right (by omega)]
    omega
  have hreach_X0 : T^[s + 1 + (w.length + k)] n = X0 := by
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      hstep2, Function.iterate_succ_apply, hstep3, Function.iterate_zero_apply, iterate_T_two_pow]
  have hreach_x : T^[b0 + (s + 1 + (w.length + k))] n = x := by
    rw [Function.iterate_add_apply, hreach_X0]
    dsimp only [X0]
    exact iterate_T_two_pow x b0
  refine ⟨n, b0 + (s + 1 + (w.length + k)), hn_ge, hn_mod, ?_, hreach_x⟩
  have hAt_le : A * t ≤ A * T_max := Nat.mul_le_mul_left A ht_le
  omega

end Collatz.P.S0416Aux

open Collatz Collatz.P.S0155Aux Collatz.P.S0416Aux in
theorem Collatz.P.S0416 : Collatz.S.S0416 := by
  intro m r hm L
  obtain ⟨P, hP⟩ := uniform_prefix m r L hm
  obtain ⟨K, g⟩ := Collatz.P.S0155Aux.Ladder.positive_gain
  have hsurp := Collatz.P.S0155Aux.Ladder.unscale (Collatz.P.S0155Aux.source_gain g)
  obtain ⟨x, k, hx, hf, hbud, _⟩ := hsurp P
  have hx_pos : 0 < x := lt_of_lt_of_le (by decide) hx.1
  obtain ⟨n, p, hn_ge, hn_mod, hp_le, hreach⟩ := hP x hx_pos hx.2
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, T_iter_zero] at hreach
    omega
  have hf_n : First n (p + k) := hf.prepend hx.1 hreach
  have hbud_n : 14 * (p + k) ≤ 29 * oddCount T n (p + k) := by
    rw [Collatz.P.S0021Aux.ocAdd, hreach]
    omega
  have hslow : Slow 14 29 n := slow_of_first (by decide : 3 ^ 14 ≤ 2 ^ 29) hn_pos hf_n hbud_n
  exact ⟨n, hn_ge, hn_mod, hslow.2.1, hslow.2.2⟩
