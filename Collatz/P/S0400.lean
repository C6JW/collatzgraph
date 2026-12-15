import Collatz.S.S0400
import Mathlib.Data.Nat.Log

namespace Collatz.P.S0400Aux

open Collatz

lemma reaches_trans {a b c : ℕ} (h1 : Reaches T a b) (h2 : Reaches T b c) : Reaches T a c := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩

lemma iterate_T_two_pow (x : ℕ) : ∀ k : ℕ, T^[k] (2 ^ k * x) = x
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    have hstep : T (2 ^ (k + 1) * x) = 2 ^ k * x := by
      unfold T
      rw [pow_succ', mul_assoc]
      rw [ite_eq_left (by omega)]
      omega
    rw [hstep]
    exact iterate_T_two_pow x k

-- Step 1: Pigeonhole on 3^b / 2^(log2(3^b)) gives A, B with 1 ≤ B and ratio within 1 + 1/Q.
lemma exists_close_pow2_pow3 (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ A B : ℕ, 1 ≤ B ∧
      ((2 ^ A < 3 ^ B ∧ Q * 3 ^ B ≤ (Q + 1) * 2 ^ A) ∨
       (3 ^ B < 2 ^ A ∧ Q * 2 ^ A ≤ (Q + 1) * 3 ^ B)) := by
  let a : ℕ → ℕ := fun b => Nat.log 2 (3 ^ b)
  let bucket : ℕ → ℕ := fun b => Q * (3 ^ b - 2 ^ (a b)) / 2 ^ (a b)
  have hmaps : ∀ b ∈ Finset.range (Q + 1), bucket b ∈ Finset.range Q := by
    intro b _
    rw [Finset.mem_range]
    have hlt : 3 ^ b < 2 ^ (a b + 1) := Nat.lt_pow_succ_log_self (by decide) (3 ^ b)
    have hle : 2 ^ (a b) ≤ 3 ^ b := Nat.pow_log_le_self 2 (by positivity)
    have hdiff : 3 ^ b - 2 ^ (a b) < 2 ^ (a b) := by rw [pow_succ'] at hlt; omega
    have hpos : 0 < 2 ^ (a b) := by positivity
    rw [Nat.div_lt_iff_lt_mul hpos]
    exact Nat.mul_lt_mul_of_pos_left hdiff (by omega)
  have hcard : (Finset.range Q).card < (Finset.range (Q + 1)).card := by simp
  obtain ⟨b1, hb1, b2, hb2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  wlog hlt_b : b1 < b2 generalizing b1 b2
  · exact this b2 hb2 b1 hb1 hne.symm heq.symm (by omega)
  set k := bucket b1
  have hbounds : ∀ b, bucket b = k →
      (Q + k) * 2 ^ (a b) ≤ Q * 3 ^ b ∧ Q * 3 ^ b < (Q + k + 1) * 2 ^ (a b) := by
    intro b hb
    have hle : 2 ^ (a b) ≤ 3 ^ b := Nat.pow_log_le_self 2 (by positivity)
    have hpos : 0 < 2 ^ (a b) := by positivity
    have h1 : k * 2 ^ (a b) ≤ Q * (3 ^ b - 2 ^ (a b)) := by
      rw [← hb]; exact Nat.div_mul_le_self _ _
    have h2 : Q * (3 ^ b - 2 ^ (a b)) < (k + 1) * 2 ^ (a b) := by
      rw [← hb]
      have hdiv := Nat.lt_mul_div_succ (Q * (3 ^ b - 2 ^ (a b))) hpos
      dsimp only [bucket]
      nlinarith
    have hsub : Q * (3 ^ b - 2 ^ (a b)) + Q * 2 ^ (a b) = Q * 3 ^ b := by
      rw [← mul_add, Nat.sub_add_cancel hle]
    constructor <;> nlinarith
  obtain ⟨h1_lo, h1_hi⟩ := hbounds b1 rfl
  obtain ⟨h2_lo, h2_hi⟩ := hbounds b2 heq.symm
  have ha_le : a b1 ≤ a b2 :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by decide) (le_of_lt hlt_b))
  let A := a b2 - a b1
  let B := b2 - b1
  have hB : 1 ≤ B := by omega
  have hpow2 : 2 ^ (a b1) * 2 ^ A = 2 ^ (a b2) := by
    rw [← pow_add, Nat.add_sub_cancel' ha_le]
  have hpow3 : 3 ^ b1 * 3 ^ B = 3 ^ b2 := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt_b)]
  have hpos_common : 0 < Q * 3 ^ b1 * 2 ^ (a b1) := by positivity
  have hcross1 : (Q + k) * 3 ^ B < (Q + k + 1) * 2 ^ A := by
    have hmul : (Q + k) * 2 ^ (a b1) * (Q * 3 ^ b2) < (Q * 3 ^ b1) * ((Q + k + 1) * 2 ^ (a b2)) :=
      Nat.mul_lt_mul_of_le_of_lt h1_lo h2_hi (by positivity)
    rw [← hpow3, ← hpow2] at hmul
    have hrew1 : (Q + k) * 2 ^ a b1 * (Q * (3 ^ b1 * 3 ^ B)) =
        (Q * 3 ^ b1 * 2 ^ a b1) * ((Q + k) * 3 ^ B) := by ring
    have hrew2 : Q * 3 ^ b1 * ((Q + k + 1) * (2 ^ a b1 * 2 ^ A)) =
        (Q * 3 ^ b1 * 2 ^ a b1) * ((Q + k + 1) * 2 ^ A) := by ring
    rw [hrew1, hrew2] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hcross2 : (Q + k) * 2 ^ A < (Q + k + 1) * 3 ^ B := by
    have hmul : (Q + k) * 2 ^ (a b2) * (Q * 3 ^ b1) < (Q * 3 ^ b2) * ((Q + k + 1) * 2 ^ (a b1)) :=
      Nat.mul_lt_mul_of_le_of_lt h2_lo h1_hi (by positivity)
    rw [← hpow3, ← hpow2] at hmul
    have hrew1 : (Q + k) * (2 ^ a b1 * 2 ^ A) * (Q * 3 ^ b1) =
        (Q * 3 ^ b1 * 2 ^ a b1) * ((Q + k) * 2 ^ A) := by ring
    have hrew2 : Q * (3 ^ b1 * 3 ^ B) * ((Q + k + 1) * 2 ^ a b1) =
        (Q * 3 ^ b1 * 2 ^ a b1) * ((Q + k + 1) * 3 ^ B) := by ring
    rw [hrew1, hrew2] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hne_pow : 2 ^ A ≠ 3 ^ B := by
    intro h
    have hdvd3 : 3 ∣ 3 ^ B := by
      rw [← Nat.sub_add_cancel hB, pow_succ]
      exact dvd_mul_left _ _
    rw [← h] at hdvd3
    have hnot : ¬ (3 ∣ 2 ^ A) := by
      have hcop : Nat.Coprime 3 (2 ^ A) :=
        Nat.Coprime.pow_right A (by decide)
      intro hd
      have := Nat.dvd_gcd (dvd_refl 3) hd
      rw [hcop.gcd_eq_one] at this
      omega
    exact hnot hdvd3
  refine ⟨A, B, hB, ?_⟩
  rcases lt_or_gt_of_ne hne_pow with hlt | hgt
  · left
    refine ⟨hlt, ?_⟩
    nlinarith
  · right
    refine ⟨hgt, ?_⟩
    nlinarith

-- Find c ∈ {1..6} such that 2^c * z % 9 = 4 for z % 3 ≠ 0.
lemma exists_shift_mod9 (z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 6 ∧ 2 ^ c * z % 9 = 4 := by
  have hmod : z % 9 = 1 ∨ z % 9 = 2 ∨ z % 9 = 4 ∨ z % 9 = 5 ∨ z % 9 = 7 ∨ z % 9 = 8 := by omega
  rcases hmod with h | h | h | h | h | h
  · exact ⟨2, by decide, by decide, by rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨1, by decide, by decide, by rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨6, by decide, by decide, by rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨3, by decide, by decide, by rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨4, by decide, by decide, by rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨5, by decide, by decide, by rw [Nat.mul_mod, h]; decide⟩

-- Single backward odd step preserving z % 3 ≠ 0.
lemma backStep (z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ z' c : ℕ, 1 ≤ c ∧ c ≤ 6 ∧ z' % 3 ≠ 0 ∧ Reaches T z' z ∧ 3 * z' + 1 = 2 ^ c * z := by
  obtain ⟨c, hc1, hc6, hmod⟩ := exists_shift_mod9 z hz
  let z' := (2 ^ c * z - 1) / 3
  have heq : 3 * z' + 1 = 2 ^ c * z := by dsimp only [z']; omega
  have hz'3 : z' % 3 ≠ 0 := by dsimp only [z']; omega
  obtain ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  have hstep : T z' = 2 ^ c' * z := by
    have h2 : 3 * z' + 1 = 2 * (2 ^ c' * z) := by rw [heq, hc', pow_succ', mul_assoc]
    unfold T
    rw [ite_eq_right (by omega)]
    omega
  have hreach : Reaches T z' z := by
    refine ⟨c' + 1, ?_⟩
    rw [Function.iterate_succ_apply, hstep, iterate_T_two_pow]
  exact ⟨z', c, hc1, hc6, hz'3, hreach, heq⟩

-- B backward odd steps: 3^B * z' ≤ 2^S * z ≤ 3^B * z' + 3^B * 2^S.
lemma backStepB :
    ∀ B : ℕ, ∀ z : ℕ, z % 3 ≠ 0 →
      ∃ z' S : ℕ, z' % 3 ≠ 0 ∧ Reaches T z' z ∧
        3 ^ B * z' ≤ 2 ^ S * z ∧ 2 ^ S * z ≤ 3 ^ B * z' + 3 ^ B * 2 ^ S
  | 0, z, hz => ⟨z, 0, hz, ⟨0, rfl⟩, by simp, by simp⟩
  | B + 1, z, hz => by
    obtain ⟨z1, S1, hz1, hr1, hlo1, hhi1⟩ := backStepB B z hz
    obtain ⟨z2, c, _, _, hz2, hr2, heq⟩ := backStep z1 hz1
    refine ⟨z2, S1 + c, hz2, reaches_trans hr2 hr1, ?_, ?_⟩
    · calc
        3 ^ (B + 1) * z2 = 3 ^ B * (3 * z2) := by rw [pow_succ]; ring
        _ ≤ 3 ^ B * (3 * z2 + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 ^ B * (2 ^ c * z1) := by rw [heq]
        _ = 2 ^ c * (3 ^ B * z1) := by ring
        _ ≤ 2 ^ c * (2 ^ S1 * z) := Nat.mul_le_mul_left _ hlo1
        _ = 2 ^ (S1 + c) * z := by rw [pow_add]; ring
    · have h1 : 2 ^ (S1 + c) * z = 2 ^ c * (2 ^ S1 * z) := by rw [pow_add]; ring
      have h2 : 2 ^ c * (2 ^ S1 * z) ≤ 2 ^ c * (3 ^ B * z1 + 3 ^ B * 2 ^ S1) :=
        Nat.mul_le_mul_left _ hhi1
      have h3 : 2 ^ c * (3 ^ B * z1 + 3 ^ B * 2 ^ S1) =
          3 ^ B * (2 ^ c * z1) + 3 ^ B * 2 ^ (S1 + c) := by rw [pow_add]; ring
      have h4 : 3 ^ B * (2 ^ c * z1) = 3 ^ (B + 1) * z2 + 3 ^ B := by
        rw [← heq, pow_succ]; ring
      have h5 : 3 ^ B + 3 ^ B * 2 ^ (S1 + c) ≤ 3 ^ (B + 1) * 2 ^ (S1 + c) := by
        have hpos : 1 ≤ 2 ^ (S1 + c) := Nat.one_le_pow _ _ (by decide)
        calc
          3 ^ B + 3 ^ B * 2 ^ (S1 + c) = 3 ^ B * (1 + 2 ^ (S1 + c)) := by ring
          _ ≤ 3 ^ B * (3 * 2 ^ (S1 + c)) := Nat.mul_le_mul_left _ (by omega)
          _ = 3 ^ (B + 1) * 2 ^ (S1 + c) := by rw [pow_succ]; ring
      linarith

-- Bernoulli inequality: 2 * K^K ≤ (K + 1)^K for K ≥ 1.
lemma bernoulli_two (K : ℕ) (hK : 1 ≤ K) : 2 * K ^ K ≤ (K + 1) ^ K := by
  have h : ∀ n : ℕ, (K + n) * K ^ n ≤ (K + 1) ^ n * K := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        (K + (n + 1)) * K ^ (n + 1)
            = ((K + n) * K + K) * K ^ n := by rw [pow_succ]; ring
        _ ≤ ((K + 1) * (K + n)) * K ^ n := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (K + 1) * ((K + n) * K ^ n) := by ring
        _ ≤ (K + 1) * ((K + 1) ^ n * K) := Nat.mul_le_mul_left _ ih
        _ = (K + 1) ^ (n + 1) * K := by rw [pow_succ']; ring
  have hKK := h K
  have hrew : (K + K) * K ^ K = (2 * K ^ K) * K := by ring
  rw [hrew] at hKK
  exact Nat.le_of_mul_le_mul_right hKK (by omega)

-- Build a chain of length K of B-fold backward odd steps starting from z0.
lemma exists_chain (B : ℕ) :
    ∀ K L z0 : ℕ, 1 ≤ L → z0 % 3 ≠ 0 → (2 * 3 ^ B) ^ K * L ≤ z0 →
      ∃ z S : ℕ → ℕ,
        (∀ t ≤ K, L ≤ z t ∧ z t % 3 ≠ 0 ∧ Reaches T (z t) z0) ∧
        (∀ t < K, 3 ^ B * z (t + 1) ≤ 2 ^ (S t) * z t ∧
                  2 ^ (S t) * z t ≤ 3 ^ B * z (t + 1) + 3 ^ B * 2 ^ (S t))
  | 0, L, z0, hL, hz0_mod, hz0_ge => by
    refine ⟨fun _ => z0, fun _ => 0, ?_, ?_⟩
    · intro t ht
      have : L ≤ z0 := by simpa using hz0_ge
      exact ⟨this, hz0_mod, ⟨0, rfl⟩⟩
    · intro t ht; omega
  | K + 1, L, z0, hL, hz0_mod, hz0_ge => by
    have hL' : 1 ≤ 2 * 3 ^ B * L := by
      have : 1 ≤ 3 ^ B := Nat.one_le_pow _ _ (by decide)
      nlinarith
    have hz0_ge' : (2 * 3 ^ B) ^ K * (2 * 3 ^ B * L) ≤ z0 := by
      rw [pow_succ, mul_assoc] at hz0_ge
      exact hz0_ge
    obtain ⟨z, S, hz, hstep⟩ := exists_chain B K (2 * 3 ^ B * L) z0 hL' hz0_mod hz0_ge'
    obtain ⟨hzK_ge, hzK_mod, hzK_reach⟩ := hz K (le_refl K)
    obtain ⟨znext, Snext, hznext_mod, hznext_reach, hlo, hhi⟩ := backStepB B (z K) hzK_mod
    have hznext_ge : L ≤ znext := by
      have hpos3 : 0 < 3 ^ B := by positivity
      have hpos2 : 1 ≤ 2 ^ Snext := Nat.one_le_pow _ _ (by decide)
      have h1 : 3 ^ B * (2 * 2 ^ Snext * L) ≤ 3 ^ B * (znext + 2 ^ Snext) := by
        calc
          3 ^ B * (2 * 2 ^ Snext * L) = 2 ^ Snext * (2 * 3 ^ B * L) := by ring
          _ ≤ 2 ^ Snext * z K := Nat.mul_le_mul_left _ hzK_ge
          _ ≤ 3 ^ B * znext + 3 ^ B * 2 ^ Snext := hhi
          _ = 3 ^ B * (znext + 2 ^ Snext) := by ring
      have h2 : 2 * 2 ^ Snext * L ≤ znext + 2 ^ Snext := Nat.le_of_mul_le_mul_left h1 hpos3
      nlinarith
    let z' : ℕ → ℕ := fun t => if t = K + 1 then znext else z t
    let S' : ℕ → ℕ := fun t => if t = K then Snext else S t
    refine ⟨z', S', ?_, ?_⟩
    · intro t ht
      by_cases htk : t = K + 1
      · rw [htk]
        simp only [z', ite_true]
        exact ⟨hznext_ge, hznext_mod, reaches_trans hznext_reach hzK_reach⟩
      · have htle : t ≤ K := by omega
        simp only [z', ite_eq_right htk]
        obtain ⟨h1, h2, h3⟩ := hz t htle
        have h3B : 1 ≤ 3 ^ B := Nat.one_le_pow _ _ (by decide)
        exact ⟨by nlinarith, h2, h3⟩
    · intro t ht
      by_cases htk : t = K
      · rw [htk]
        have hne : K ≠ K + 1 := by omega
        simp only [z', S', ite_true, ite_eq_right hne]
        exact ⟨hlo, hhi⟩
      · have htlt : t < K := by omega
        have hne1 : t + 1 ≠ K + 1 := by omega
        have hne2 : t ≠ K + 1 := by omega
        simp only [z', S', ite_eq_right htk, ite_eq_right hne1, ite_eq_right hne2]
        exact hstep t htlt

-- For 0 < z ≤ x, there exists e with x ≤ 2^e * z < 2 * x.
lemma exists_dyadic_in_window (z x : ℕ) (hz : 0 < z) (hzx : z ≤ x) :
    ∃ e : ℕ, x ≤ 2 ^ e * z ∧ 2 ^ e * z < 2 * x := by
  have hdiv_pos : 0 < x / z := Nat.div_pos hzx hz
  let e0 := Nat.log 2 (x / z)
  have hle : 2 ^ e0 ≤ x / z := Nat.pow_log_le_self 2 (by omega)
  have hlt : x / z < 2 ^ (e0 + 1) := Nat.lt_pow_succ_log_self (by decide) (x / z)
  have hmul_le : 2 ^ e0 * z ≤ x := (Nat.le_div_iff_mul_le hz).mp hle
  have hmul_lt : x < 2 ^ (e0 + 1) * z := (Nat.div_lt_iff_lt_mul hz).mp hlt
  by_cases heq : 2 ^ e0 * z = x
  · exact ⟨e0, by omega, by omega⟩
  · refine ⟨e0 + 1, by omega, ?_⟩
    rw [pow_succ', mul_assoc]
    omega

-- Step inequality for geometric progression: (a * f t ≤ b * f (t+1)) → a^n * f 0 ≤ b^n * f n.
lemma geom_inc (a b : ℕ) (f : ℕ → ℕ) (n : ℕ)
    (hstep : ∀ t < n, a * f t ≤ b * f (t + 1)) :
    a ^ n * f 0 ≤ b ^ n * f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun t ht => hstep t (by omega))
    have hlast := hstep n (by omega)
    calc
      a ^ (n + 1) * f 0 = a * (a ^ n * f 0) := by rw [pow_succ']; ring
      _ ≤ a * (b ^ n * f n) := Nat.mul_le_mul_left _ ih'
      _ = b ^ n * (a * f n) := by ring
      _ ≤ b ^ n * (b * f (n + 1)) := Nat.mul_le_mul_left _ hlast
      _ = b ^ (n + 1) * f (n + 1) := by rw [pow_succ']; ring

-- Step inequality for decreasing geometric progression: (a * f (t+1) ≤ b * f t) → a^n * f n ≤ b^n * f 0.
lemma geom_dec (a b : ℕ) (f : ℕ → ℕ) (n : ℕ)
    (hstep : ∀ t < n, a * f (t + 1) ≤ b * f t) :
    a ^ n * f n ≤ b ^ n * f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun t ht => hstep t (by omega))
    have hlast := hstep n (by omega)
    calc
      a ^ (n + 1) * f (n + 1) = a ^ n * (a * f (n + 1)) := by rw [pow_succ]; ring
      _ ≤ a ^ n * (b * f n) := Nat.mul_le_mul_left _ hlast
      _ = b * (a ^ n * f n) := by ring
      _ ≤ b * (b ^ n * f 0) := Nat.mul_le_mul_left _ ih'
      _ = b ^ (n + 1) * f 0 := by rw [pow_succ']; ring

-- Case 1 contradiction: 2^A < 3^B and Q * 3^B ≤ (Q + 1) * 2^A.
lemma case1_contra (A B Q x : ℕ) (y z D : ℕ → ℕ)
    (h3B_ge3 : 3 ≤ 3 ^ B) (hQ4 : 4 ≤ Q)
    (h2lt3 : 2 ^ A < 3 ^ B) (hQ3 : Q * 3 ^ B ≤ (Q + 1) * 2 ^ A)
    (hz_ge : ∀ t ≤ 2 * 3 ^ B, 4 * 3 ^ B * (Q + 1) ≤ z t)
    (hy_bounds : ∀ t ≤ 2 * 3 ^ B, x ≤ y t ∧ y t < 2 * x)
    (hbad : ∀ t ≤ 2 * 3 ^ B, (Q + 4) * x < Q * y t)
    (hrel : ∀ t < 2 * 3 ^ B,
      3 ^ B * y (t + 1) ≤ 2 ^ (D t) * y t ∧
      2 ^ (D t) * y t * z t ≤ 3 ^ B * y (t + 1) * z t + 3 ^ B * 2 ^ (D t) * y t) :
    False := by
  have hdec : ∀ t < 3 ^ B - 1, 3 ^ B * y (t + 1) ≤ (3 ^ B - 1) * y t := by
    intro t ht
    obtain ⟨hrel1, hrel2⟩ := hrel t (by omega)
    have hzt_ge := hz_ge t (by omega)
    have hyt_lo := (hy_bounds t (by omega)).1
    have hyt_hi := (hy_bounds t (by omega)).2
    have hyt1_lo := (hy_bounds (t + 1) (by omega)).1
    have hyt1_hi := (hy_bounds (t + 1) (by omega)).2
    have hD_ge : A ≤ D t := by
      by_contra hlt
      push Not at hlt
      have hpow_le : 2 ^ (D t) * 2 ≤ 2 ^ A := by
        calc
          2 ^ (D t) * 2 = 2 ^ (D t + 1) := by rw [pow_succ]
          _ ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : 2 * (3 ^ B * y (t + 1)) ≤ 2 ^ A * y t := by
        calc
          2 * (3 ^ B * y (t + 1)) ≤ 2 * (2 ^ (D t) * y t) := Nat.mul_le_mul_left 2 hrel1
          _ = (2 ^ (D t) * 2) * y t := by ring
          _ ≤ 2 ^ A * y t := Nat.mul_le_mul_right _ hpow_le
      have h2 : 2 ^ A * y t < 3 ^ B * (2 * y (t + 1)) := by
        calc
          2 ^ A * y t < 3 ^ B * y t := Nat.mul_lt_mul_of_pos_right h2lt3 (by omega)
          _ < 3 ^ B * (2 * x) := Nat.mul_lt_mul_of_pos_left hyt_hi (by positivity)
          _ ≤ 3 ^ B * (2 * y (t + 1)) := Nat.mul_le_mul_left _ (by omega)
      linarith
    have hD_lt : D t < A + 1 := by
      by_contra hge
      push Not at hge
      have hpow_ge : 2 * 2 ^ A ≤ 2 ^ (D t) := by
        calc
          2 * 2 ^ A = 2 ^ (A + 1) := by rw [pow_succ']
          _ ≤ 2 ^ (D t) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3B_le_z : 3 ^ B ≤ z t := by nlinarith
      have h1 : 2 ^ (D t) * y t * (z t - 3 ^ B) ≤ 3 ^ B * y (t + 1) * z t := by
        have hsub : 2 ^ (D t) * y t * (z t - 3 ^ B) + 3 ^ B * 2 ^ (D t) * y t =
            2 ^ (D t) * y t * z t := by
          have : (z t - 3 ^ B) + 3 ^ B = z t := Nat.sub_add_cancel h3B_le_z
          calc
            2 ^ (D t) * y t * (z t - 3 ^ B) + 3 ^ B * 2 ^ (D t) * y t
                = 2 ^ (D t) * y t * ((z t - 3 ^ B) + 3 ^ B) := by ring
            _ = 2 ^ (D t) * y t * z t := by rw [this]
        omega
      have h2 : (4 * Q + 3) * z t ≤ (4 * Q + 4) * (z t - 3 ^ B) := by
        have hmul : (4 * Q + 4) * 3 ^ B ≤ z t := by nlinarith
        have hadd : (4 * Q + 4) * (z t - 3 ^ B) + (4 * Q + 4) * 3 ^ B = (4 * Q + 4) * z t := by
          rw [← mul_add, Nat.sub_add_cancel h3B_le_z]
        linarith
      have hpos_zt : 0 < z t := by nlinarith
      have hstep1 : (4 * Q + 3) * (2 ^ (D t) * y t) ≤ (4 * Q + 4) * (3 ^ B * y (t + 1)) := by
        have h3 : z t * ((4 * Q + 3) * (2 ^ (D t) * y t)) ≤
            z t * ((4 * Q + 4) * (3 ^ B * y (t + 1))) := by
          calc
            z t * ((4 * Q + 3) * (2 ^ (D t) * y t))
                = ((4 * Q + 3) * z t) * (2 ^ (D t) * y t) := by ring
            _ ≤ ((4 * Q + 4) * (z t - 3 ^ B)) * (2 ^ (D t) * y t) := Nat.mul_le_mul_right _ h2
            _ = (4 * Q + 4) * (2 ^ (D t) * y t * (z t - 3 ^ B)) := by ring
            _ ≤ (4 * Q + 4) * (3 ^ B * y (t + 1) * z t) := Nat.mul_le_mul_left _ h1
            _ = z t * ((4 * Q + 4) * (3 ^ B * y (t + 1))) := by ring
        exact Nat.le_of_mul_le_mul_left h3 hpos_zt
      have hmulQ : 2 * 2 ^ A * (Q * (4 * Q + 3) * y t) <
          2 * 2 ^ A * ((4 * Q + 4) * (Q + 1) * x) := by
        calc
          2 * 2 ^ A * (Q * (4 * Q + 3) * y t)
              = Q * ((4 * Q + 3) * ((2 * 2 ^ A) * y t)) := by ring
          _ ≤ Q * ((4 * Q + 3) * (2 ^ (D t) * y t)) :=
              Nat.mul_le_mul_left Q (Nat.mul_le_mul_left (4 * Q + 3) (Nat.mul_le_mul_right (y t) hpow_ge))
          _ ≤ Q * ((4 * Q + 4) * (3 ^ B * y (t + 1))) := Nat.mul_le_mul_left Q hstep1
          _ = (4 * Q + 4) * (Q * 3 ^ B) * y (t + 1) := by ring
          _ ≤ (4 * Q + 4) * ((Q + 1) * 2 ^ A) * y (t + 1) :=
              Nat.mul_le_mul_right (y (t + 1)) (Nat.mul_le_mul_left (4 * Q + 4) hQ3)
          _ < (4 * Q + 4) * ((Q + 1) * 2 ^ A) * (2 * x) :=
              Nat.mul_lt_mul_of_pos_left hyt1_hi (by positivity)
          _ = 2 * 2 ^ A * ((4 * Q + 4) * (Q + 1) * x) := by ring
      have hyt_upper : Q * (4 * Q + 3) * y t < (4 * Q + 4) * (Q + 1) * x :=
        Nat.lt_of_mul_lt_mul_left hmulQ
      have hbad_t := hbad t (by omega)
      nlinarith
    have hDA : D t = A := by omega
    rw [hDA] at hrel1
    exact le_trans hrel1 (Nat.mul_le_mul_right (y t) (by omega))
  set K' := 3 ^ B - 1
  have hK'_ge1 : 1 ≤ K' := by omega
  have hK'_succ : K' + 1 = 3 ^ B := by omega
  have hgeom := geom_dec (K' + 1) K' y K' (fun t ht => by rw [hK'_succ]; exact hdec t ht)
  have hbern := bernoulli_two K' hK'_ge1
  have hy0_hi := (hy_bounds 0 (by omega)).2
  have hyK'_lo := (hy_bounds K' (by omega)).1
  have hposK' : 0 < K' ^ K' := by positivity
  have hcontra : K' ^ K' * (2 * y K') ≤ K' ^ K' * y 0 := by
    calc
      K' ^ K' * (2 * y K') = (2 * K' ^ K') * y K' := by ring
      _ ≤ (K' + 1) ^ K' * y K' := Nat.mul_le_mul_right _ hbern
      _ ≤ K' ^ K' * y 0 := hgeom
  have : 2 * y K' ≤ y 0 := Nat.le_of_mul_le_mul_left hcontra hposK'
  omega

-- Case 2 contradiction: 3^B < 2^A and Q * 2^A ≤ (Q + 1) * 3^B.
lemma case2_contra (A B Q x : ℕ) (y z D : ℕ → ℕ)
    (h3B_ge3 : 3 ≤ 3 ^ B) (hQ4 : 4 ≤ Q)
    (h3lt2 : 3 ^ B < 2 ^ A) (hQ2 : Q * 2 ^ A ≤ (Q + 1) * 3 ^ B)
    (hz_ge : ∀ t ≤ 2 * 3 ^ B, (2 * 3 ^ B + 2) * 3 ^ B ≤ z t)
    (hy_bounds : ∀ t ≤ 2 * 3 ^ B, x ≤ y t ∧ y t < 2 * x)
    (hbad : ∀ t ≤ 2 * 3 ^ B, (Q + 4) * x < Q * y t)
    (hrel : ∀ t < 2 * 3 ^ B,
      3 ^ B * y (t + 1) ≤ 2 ^ (D t) * y t ∧
      2 ^ (D t) * y t * z t ≤ 3 ^ B * y (t + 1) * z t + 3 ^ B * 2 ^ (D t) * y t) :
    False := by
  set K := 2 * 3 ^ B
  have hinc : ∀ t < K, (K + 1) * y t ≤ K * y (t + 1) := by
    intro t ht
    obtain ⟨hrel1, hrel2⟩ := hrel t ht
    have hzt_ge := hz_ge t (by omega)
    have hyt_lo := (hy_bounds t (by omega)).1
    have hyt_hi := (hy_bounds t (by omega)).2
    have hyt1_lo := (hy_bounds (t + 1) (by omega)).1
    have hyt1_hi := (hy_bounds (t + 1) (by omega)).2
    have h3B_le_z : 3 ^ B ≤ z t := by nlinarith
    have hrel2_sub : 2 ^ (D t) * y t * (z t - 3 ^ B) ≤ 3 ^ B * y (t + 1) * z t := by
      have hsub : 2 ^ (D t) * y t * (z t - 3 ^ B) + 3 ^ B * 2 ^ (D t) * y t =
          2 ^ (D t) * y t * z t := by
        have : (z t - 3 ^ B) + 3 ^ B = z t := Nat.sub_add_cancel h3B_le_z
        calc
          2 ^ (D t) * y t * (z t - 3 ^ B) + 3 ^ B * 2 ^ (D t) * y t
              = 2 ^ (D t) * y t * ((z t - 3 ^ B) + 3 ^ B) := by ring
          _ = 2 ^ (D t) * y t * z t := by rw [this]
      omega
    have hD_le : D t ≤ A := by
      by_contra hgt
      push Not at hgt
      have hpow_ge : 2 * 2 ^ A ≤ 2 ^ (D t) := by
        calc
          2 * 2 ^ A = 2 ^ (A + 1) := by rw [pow_succ']
          _ ≤ 2 ^ (D t) := Nat.pow_le_pow_right (by decide) (by omega)
      have hstep_z : 3 ^ B * z t ≤ 2 ^ A * (z t - 3 ^ B) := by
        have hadd : (3 ^ B + 1) * (z t - 3 ^ B) + (3 ^ B + 1) * 3 ^ B = (3 ^ B + 1) * z t := by
          rw [← mul_add, Nat.sub_add_cancel h3B_le_z]
        have h1 : 3 ^ B * z t ≤ (3 ^ B + 1) * (z t - 3 ^ B) := by dsimp only [K] at hzt_ge; nlinarith
        exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
      have h2yt : 3 ^ B * z t * (2 * y t) ≤ 3 ^ B * z t * y (t + 1) := by
        calc
          3 ^ B * z t * (2 * y t) ≤ (2 ^ A * (z t - 3 ^ B)) * (2 * y t) :=
              Nat.mul_le_mul_right _ hstep_z
          _ = (2 * 2 ^ A) * y t * (z t - 3 ^ B) := by ring
          _ ≤ 2 ^ (D t) * y t * (z t - 3 ^ B) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow_ge)
          _ ≤ 3 ^ B * y (t + 1) * z t := hrel2_sub
          _ = 3 ^ B * z t * y (t + 1) := by ring
      have hpos_3z : 0 < 3 ^ B * z t := by nlinarith
      have : 2 * y t ≤ y (t + 1) := Nat.le_of_mul_le_mul_left h2yt hpos_3z
      omega
    have hD_ge : A ≤ D t := by
      by_contra hlt
      push Not at hlt
      have hpow_le : 2 * 2 ^ (D t) ≤ 2 ^ A := by
        calc
          2 * 2 ^ (D t) = 2 ^ (D t + 1) := by rw [pow_succ']
          _ ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) (by omega)
      have hmulQ : 2 * 3 ^ B * (Q * y (t + 1)) < 2 * 3 ^ B * ((Q + 1) * x) := by
        calc
          2 * 3 ^ B * (Q * y (t + 1)) = Q * (2 * (3 ^ B * y (t + 1))) := by ring
          _ ≤ Q * (2 * (2 ^ (D t) * y t)) := Nat.mul_le_mul_left Q (Nat.mul_le_mul_left 2 hrel1)
          _ = (Q * (2 * 2 ^ (D t))) * y t := by ring
          _ ≤ (Q * 2 ^ A) * y t := Nat.mul_le_mul_right (y t) (Nat.mul_le_mul_left Q hpow_le)
          _ ≤ ((Q + 1) * 3 ^ B) * y t := Nat.mul_le_mul_right (y t) hQ2
          _ < ((Q + 1) * 3 ^ B) * (2 * x) := Nat.mul_lt_mul_of_pos_left hyt_hi (by positivity)
          _ = 2 * 3 ^ B * ((Q + 1) * x) := by ring
      have hlt_Q : Q * y (t + 1) < (Q + 1) * x := Nat.lt_of_mul_lt_mul_left hmulQ
      have hbad_t1 := hbad (t + 1) (by omega)
      nlinarith
    have hDA : D t = A := by omega
    rw [hDA] at hrel2_sub
    have hstep_z2 : (K + 1) * z t ≤ 2 * 2 ^ A * (z t - 3 ^ B) := by
      have hadd : (2 * 3 ^ B + 2) * (z t - 3 ^ B) + (2 * 3 ^ B + 2) * 3 ^ B =
          (2 * 3 ^ B + 2) * z t := by
        rw [← mul_add, Nat.sub_add_cancel h3B_le_z]
      have h1 : (2 * 3 ^ B + 1) * z t ≤ (2 * 3 ^ B + 2) * (z t - 3 ^ B) := by dsimp only [K] at hzt_ge; nlinarith
      exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
    have hmul_z : z t * ((K + 1) * y t) ≤ z t * (K * y (t + 1)) := by
      calc
        z t * ((K + 1) * y t) = ((K + 1) * z t) * y t := by ring
        _ ≤ (2 * 2 ^ A * (z t - 3 ^ B)) * y t := Nat.mul_le_mul_right _ hstep_z2
        _ = 2 * (2 ^ A * y t * (z t - 3 ^ B)) := by ring
        _ ≤ 2 * (3 ^ B * y (t + 1) * z t) := Nat.mul_le_mul_left 2 hrel2_sub
        _ = z t * (K * y (t + 1)) := by ring
    have hpos_zt : 0 < z t := by nlinarith
    exact Nat.le_of_mul_le_mul_left hmul_z hpos_zt
  have hgeom := geom_inc (K + 1) K y K hinc
  have hbern := bernoulli_two K (by omega)
  have hy0_lo := (hy_bounds 0 (by omega)).1
  have hyK_hi := (hy_bounds K (by omega)).2
  have hposK : 0 < K ^ K := by positivity
  have hcontra : K ^ K * (2 * y 0) ≤ K ^ K * y K := by
    calc
      K ^ K * (2 * y 0) = (2 * K ^ K) * y 0 := by ring
      _ ≤ (K + 1) ^ K * y 0 := Nat.mul_le_mul_right _ hbern
      _ ≤ K ^ K * y K := hgeom
  have : 2 * y 0 ≤ y K := Nat.le_of_mul_le_mul_left hcontra hposK
  omega

end Collatz.P.S0400Aux

open Collatz Collatz.P.S0400Aux

theorem Collatz.P.S0400 : Collatz.S.S0400 := by
  intro m hm hm3 q hq
  let Q := 4 * q
  have hQ4 : 4 ≤ Q := by dsimp only [Q]; omega
  obtain ⟨A, B, hB, hAB⟩ := exists_close_pow2_pow3 Q (by omega)
  have h3B_ge3 : 3 ≤ 3 ^ B := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ B := Nat.pow_le_pow_right (by decide) hB
  let K := 2 * 3 ^ B
  let L := 4 * 3 ^ B * (3 ^ B + 1) + 4 * 3 ^ B * (Q + 1)
  have hL_ge1 : 1 ≤ L := by dsimp only [L]; nlinarith
  let M := (2 * 3 ^ B) ^ K * L
  let z0 := 2 ^ M * m
  have hz0_ge : (2 * 3 ^ B) ^ K * L ≤ z0 := by
    calc
      (2 * 3 ^ B) ^ K * L = M := rfl
      _ ≤ 2 ^ M := le_of_lt Nat.lt_two_pow_self
      _ = 2 ^ M * 1 := (mul_one _).symm
      _ ≤ 2 ^ M * m := Nat.mul_le_mul_left _ hm
  have hz0_mod : z0 % 3 ≠ 0 := by
    intro h
    have hdvd : 3 ∣ 2 ^ M * m := Nat.dvd_of_mod_eq_zero h
    have hcop : Nat.Coprime 3 (2 ^ M) := Nat.Coprime.pow_right M (by decide)
    exact hm3 (hcop.dvd_of_dvd_mul_left hdvd)
  have hz0_reach : Reaches T z0 m := ⟨M, iterate_T_two_pow m M⟩
  obtain ⟨z, S, hz, hstep⟩ := exists_chain B K L z0 hL_ge1 hz0_mod hz0_ge
  let X := ((Finset.range (K + 1)).sup z) + 1
  refine ⟨X, ?_⟩
  intro x hx
  have hzx : ∀ t ≤ K, z t ≤ x := by
    intro t ht
    have hmem : t ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
    have hle : z t ≤ (Finset.range (K + 1)).sup z := Finset.le_sup (f := z) hmem
    dsimp only [X] at hx
    omega
  have hex : ∀ t : ℕ, ∃ e : ℕ, t ≤ K → x ≤ 2 ^ e * z t ∧ 2 ^ e * z t < 2 * x := by
    intro t
    by_cases ht : t ≤ K
    · obtain ⟨hzt_ge, _, _⟩ := hz t ht
      obtain ⟨e, he1, he2⟩ := exists_dyadic_in_window (z t) x (by omega) (hzx t ht)
      exact ⟨e, fun _ => ⟨he1, he2⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose e he using hex
  let y : ℕ → ℕ := fun t => 2 ^ (e t) * z t
  let D : ℕ → ℕ := fun t => e (t + 1) + S t - e t
  have hy_bounds : ∀ t ≤ K, x ≤ y t ∧ y t < 2 * x := fun t ht => he t ht
  have hy_reach : ∀ t ≤ K, Reaches T (y t) m := by
    intro t ht
    obtain ⟨_, _, hrz⟩ := hz t ht
    exact reaches_trans ⟨e t, iterate_T_two_pow (z t) (e t)⟩ (reaches_trans hrz hz0_reach)
  by_contra hnone
  push Not at hnone
  have hbad : ∀ t ≤ K, (Q + 4) * x < Q * y t := by
    intro t ht
    by_contra hle
    have hle_q : q * y t ≤ (q + 1) * x := by dsimp only [Q] at hle; nlinarith
    exact hnone (y t) (hy_bounds t ht).1 hle_q (hy_reach t ht)
  have hrel : ∀ t < K,
      3 ^ B * y (t + 1) ≤ 2 ^ (D t) * y t ∧
      2 ^ (D t) * y t * z t ≤ 3 ^ B * y (t + 1) * z t + 3 ^ B * 2 ^ (D t) * y t := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := hstep t ht
    have hyt_hi := (hy_bounds t (by omega)).2
    have hyt1_lo := (hy_bounds (t + 1) (by omega)).1
    have hmul_lo : 3 ^ B * 2 ^ (e t) * y (t + 1) ≤ 2 ^ (e (t + 1) + S t) * y t := by
      calc
        3 ^ B * 2 ^ (e t) * y (t + 1)
            = 2 ^ (e t + e (t + 1)) * (3 ^ B * z (t + 1)) := by dsimp only [y]; rw [pow_add]; ring
        _ ≤ 2 ^ (e t + e (t + 1)) * (2 ^ (S t) * z t) := Nat.mul_le_mul_left _ hlo
        _ = 2 ^ (e (t + 1) + S t) * y t := by dsimp only [y]; rw [pow_add, pow_add]; ring
    have he_le : e t ≤ e (t + 1) + S t := by
      by_contra hlt
      push Not at hlt
      have hpow_le : 2 ^ (e (t + 1) + S t) * 2 ≤ 2 ^ (e t) := by
        calc
          2 ^ (e (t + 1) + S t) * 2 = 2 ^ (e (t + 1) + S t + 1) := by rw [pow_succ]
          _ ≤ 2 ^ (e t) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos_e : 0 < 2 ^ (e (t + 1) + S t) := by positivity
      have hcontra : 2 ^ (e (t + 1) + S t) * y t < 3 ^ B * 2 ^ (e t) * y (t + 1) := by
        calc
          2 ^ (e (t + 1) + S t) * y t < 2 ^ (e (t + 1) + S t) * (2 * x) :=
              Nat.mul_lt_mul_of_pos_left hyt_hi hpos_e
          _ = (2 ^ (e (t + 1) + S t) * 2) * x := by ring
          _ ≤ 2 ^ (e t) * y (t + 1) := Nat.mul_le_mul hpow_le hyt1_lo
          _ ≤ 3 ^ B * (2 ^ (e t) * y (t + 1)) := Nat.le_mul_of_pos_left _ (by positivity)
          _ = 3 ^ B * 2 ^ (e t) * y (t + 1) := by ring
      omega
    have hpowD : 2 ^ (D t) * 2 ^ (e t) = 2 ^ (e (t + 1) + S t) := by
      dsimp only [D]
      rw [← pow_add, Nat.sub_add_cancel he_le]
    have hpos_et : 0 < 2 ^ (e t) := by positivity
    have hrel1 : 3 ^ B * y (t + 1) ≤ 2 ^ (D t) * y t := by
      have : 2 ^ (e t) * (3 ^ B * y (t + 1)) ≤ 2 ^ (e t) * (2 ^ (D t) * y t) := by
        calc
          2 ^ (e t) * (3 ^ B * y (t + 1)) = 3 ^ B * 2 ^ (e t) * y (t + 1) := by ring
          _ ≤ 2 ^ (e (t + 1) + S t) * y t := hmul_lo
          _ = 2 ^ (e t) * (2 ^ (D t) * y t) := by rw [← hpowD]; ring
      exact Nat.le_of_mul_le_mul_left this hpos_et
    have hrel2 : 2 ^ (D t) * y t * z t ≤ 3 ^ B * y (t + 1) * z t + 3 ^ B * 2 ^ (D t) * y t := by
      have hmul_hi : 2 ^ (e (t + 1) + S t) * y t ≤
          3 ^ B * 2 ^ (e t) * y (t + 1) + 3 ^ B * 2 ^ (e (t + 1) + S t) * 2 ^ (e t) := by
        calc
          2 ^ (e (t + 1) + S t) * y t
              = 2 ^ (e t + e (t + 1)) * (2 ^ (S t) * z t) := by dsimp only [y]; rw [pow_add, pow_add]; ring
          _ ≤ 2 ^ (e t + e (t + 1)) * (3 ^ B * z (t + 1) + 3 ^ B * 2 ^ (S t)) :=
              Nat.mul_le_mul_left _ hhi
          _ = 3 ^ B * 2 ^ (e t) * y (t + 1) + 3 ^ B * 2 ^ (e (t + 1) + S t) * 2 ^ (e t) := by
              dsimp only [y]; rw [pow_add, pow_add]; ring
      have hdiv_hi : 2 ^ (D t) * y t ≤ 3 ^ B * y (t + 1) + 3 ^ B * 2 ^ (D t) * 2 ^ (e t) := by
        have : 2 ^ (e t) * (2 ^ (D t) * y t) ≤
            2 ^ (e t) * (3 ^ B * y (t + 1) + 3 ^ B * 2 ^ (D t) * 2 ^ (e t)) := by
          calc
            2 ^ (e t) * (2 ^ (D t) * y t) = 2 ^ (e (t + 1) + S t) * y t := by rw [← hpowD]; ring
            _ ≤ 3 ^ B * 2 ^ (e t) * y (t + 1) + 3 ^ B * 2 ^ (e (t + 1) + S t) * 2 ^ (e t) := hmul_hi
            _ = 2 ^ (e t) * (3 ^ B * y (t + 1) + 3 ^ B * 2 ^ (D t) * 2 ^ (e t)) := by rw [← hpowD]; ring
        exact Nat.le_of_mul_le_mul_left this hpos_et
      calc
        2 ^ (D t) * y t * z t ≤ (3 ^ B * y (t + 1) + 3 ^ B * 2 ^ (D t) * 2 ^ (e t)) * z t :=
          Nat.mul_le_mul_right _ hdiv_hi
        _ = 3 ^ B * y (t + 1) * z t + 3 ^ B * 2 ^ (D t) * y t := by dsimp only [y]; ring
    exact ⟨hrel1, hrel2⟩
  rcases hAB with ⟨h2lt3, hQ3⟩ | ⟨h3lt2, hQ2⟩
  · exact case1_contra A B Q x y z D h3B_ge3 hQ4 h2lt3 hQ3
      (fun t ht => by have := (hz t ht).1; dsimp only [L] at this; omega)
      hy_bounds hbad hrel
  · exact case2_contra A B Q x y z D h3B_ge3 hQ4 h3lt2 hQ2
      (fun t ht => by have := (hz t ht).1; dsimp only [L] at this; nlinarith)
      hy_bounds hbad hrel
