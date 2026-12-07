import Collatz.S.S0039

namespace Collatz.P.S0039Aux

open Collatz

theorem T_even {x : ℕ} (h : x % 2 = 0) : T x = x / 2 := by
  unfold T; rw [if_pos h]

theorem T_odd {x : ℕ} (h : x % 2 ≠ 0) : T x = (3 * x + 1) / 2 := by
  unfold T; rw [if_neg h]

def dropsB (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    if x < n then true
    else if x % 2 = 0 then dropsB n fuel (x / 2)
    else dropsB n fuel ((3 * x + 1) / 2)

theorem dropsB_sound (n : ℕ) : ∀ fuel j,
    dropsB n fuel (T^[j] n) = true → ∃ i, T^[i] n < n
  | 0, _, h => by simp [dropsB] at h
  | fuel + 1, j, h => by
    unfold dropsB at h
    by_cases hlt : T^[j] n < n
    · exact ⟨j, hlt⟩
    · rw [if_neg hlt] at h
      have hiter : T^[j + 1] n = T (T^[j] n) := Function.iterate_succ_apply' T j n
      by_cases hev : T^[j] n % 2 = 0
      · rw [if_pos hev] at h
        have hT : T (T^[j] n) = T^[j] n / 2 := T_even hev
        exact dropsB_sound n fuel (j + 1) (by rw [hiter, hT]; exact h)
      · rw [if_neg hev] at h
        have hT : T (T^[j] n) = (3 * T^[j] n + 1) / 2 := T_odd hev
        exact dropsB_sound n fuel (j + 1) (by rw [hiter, hT]; exact h)

def drops3Mod4 (fuel : ℕ) : ℕ → Bool
  | 0 => dropsB 3 fuel 3
  | q + 1 => drops3Mod4 fuel q && dropsB (4 * (q + 1) + 3) fuel (4 * (q + 1) + 3)

theorem drops3Mod4_sound (fuel : ℕ) : ∀ Q, drops3Mod4 fuel Q = true →
    ∀ q, q ≤ Q → ∃ i, T^[i] (4 * q + 3) < 4 * q + 3
  | 0, h, q, hq => by
    have : q = 0 := by omega
    subst this
    exact dropsB_sound 3 fuel 0 (by simpa [drops3Mod4] using h)
  | Q + 1, h, q, hq => by
    simp only [drops3Mod4, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge q (Q + 1) with hlt | hge
    · exact drops3Mod4_sound fuel Q h.1 q (by omega)
    · have : q = Q + 1 := by omega
      subst this
      exact dropsB_sound (4 * (Q + 1) + 3) fuel 0 (by simpa using h.2)

theorem drops_mod4_3_le_4614 :
    ∀ q, q ≤ 1152 → ∃ i, T^[i] (4 * q + 3) < 4 * q + 3 :=
  drops3Mod4_sound 84 1152 (by decide +kernel)

theorem T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs <;> omega

theorem iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos ih

theorem drops_le_4614 {n : ℕ} (hn : 2 ≤ n) (hle : n ≤ 4614) : ∃ i, T^[i] n < n := by
  by_cases hev : n % 2 = 0
  · refine ⟨1, ?_⟩
    simp only [Function.iterate_one]
    unfold T
    rw [if_pos hev]
    omega
  · by_cases hmod4 : n % 4 = 1
    · refine ⟨2, ?_⟩
      have hT1 : T n = (3 * n + 1) / 2 := T_odd hev
      have hT1ev : ((3 * n + 1) / 2) % 2 = 0 := by omega
      have hT2 : T^[2] n = ((3 * n + 1) / 2) / 2 := by
        change T (T n) = _
        rw [hT1, T_even hT1ev]
      rw [hT2]
      omega
    · have hq : n = 4 * (n / 4) + 3 := by omega
      rw [hq]
      exact drops_mod4_3_le_4614 (n / 4) (by omega)

theorem verified_4614 : VerifiedUpTo 4614 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hle
    by_cases hn1 : n = 1
    · exact ⟨0, by simp [hn1]⟩
    · obtain ⟨i, hi⟩ := drops_le_4614 (by omega) hle
      obtain ⟨j, hj⟩ := ih (T^[i] n) hi (iter_pos hn i) (by omega)
      refine ⟨j + i, ?_⟩
      rw [Function.iterate_add_apply]
      exact hj

theorem odd_lower_bound {m : ℕ} (hodd : m % 2 = 1) : ∀ k, 1 ≤ k →
    (3 * m + 1) * 3 ^ oddCount T m k ≤ 3 * (2 ^ k * T^[k] m) := by
  intro k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction k' with
  | zero =>
    have hT : 2 * T m = 3 * m + 1 := by
      unfold T
      rw [if_neg (by omega)]
      omega
    have hodd1 : oddCount T m 1 = 1 := by simp [oddCount, hodd]
    simp only [Nat.zero_add, Function.iterate_one, pow_one, hodd1]
    rw [hT]
    omega
  | succ k' ih =>
    have hiter : T^[k' + 1 + 1] m = T (T^[k' + 1] m) :=
      Function.iterate_succ_apply' T (k' + 1) m
    set x := T^[k' + 1] m with hx_def
    rw [hiter]
    simp only [oddCount]
    rw [← hx_def]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [h, Nat.add_zero]
      have h2T : 2 * T x = x := by unfold T; rw [if_pos h]; omega
      calc (3 * m + 1) * 3 ^ oddCount T m (k' + 1)
          ≤ 3 * (2 ^ (k' + 1) * x) := ih
        _ = 3 * (2 ^ (k' + 1) * (2 * T x)) := by rw [h2T]
        _ = 3 * (2 ^ (k' + 1 + 1) * T x) := by ring
    · rw [h]
      have h2T : 2 * T x = 3 * x + 1 := by unfold T; rw [if_neg (by omega)]; omega
      calc (3 * m + 1) * 3 ^ (oddCount T m (k' + 1) + 1)
          = 3 * ((3 * m + 1) * 3 ^ oddCount T m (k' + 1)) := by ring
        _ ≤ 3 * (3 * (2 ^ (k' + 1) * x)) := Nat.mul_le_mul_left 3 ih
        _ ≤ 3 * (2 ^ (k' + 1) * (3 * x + 1)) := by
            have : 3 * (2 ^ (k' + 1) * x) ≤ 2 ^ (k' + 1) * (3 * x + 1) := by
              have hle : 3 * x ≤ 3 * x + 1 := by omega
              calc 3 * (2 ^ (k' + 1) * x) = 2 ^ (k' + 1) * (3 * x) := by ring
                _ ≤ 2 ^ (k' + 1) * (3 * x + 1) := Nat.mul_le_mul_left _ hle
            exact Nat.mul_le_mul_left 3 this
        _ = 3 * (2 ^ (k' + 1) * (2 * T x)) := by rw [h2T]
        _ = 3 * (2 ^ (k' + 1 + 1) * T x) := by ring

theorem oddCount_surj_of_ge {m : ℕ} (hge : ∀ k, 2 ^ k ≤ 3 ^ oddCount T m k) :
    ∀ a : ℕ, ∃ k, oddCount T m k = a := by
  have hstep : ∀ k a, a ≤ oddCount T m k → ∃ j, j ≤ k ∧ oddCount T m j = a := by
    intro k
    induction k with
    | zero =>
      intro a ha
      simp [oddCount] at ha
      exact ⟨0, le_rfl, by simp [oddCount, ha]⟩
    | succ k ih =>
      intro a ha
      by_cases hale : a ≤ oddCount T m k
      · obtain ⟨j, hj, hjeq⟩ := ih a hale
        exact ⟨j, by omega, hjeq⟩
      · simp only [oddCount] at ha
        have hmod : T^[k] m % 2 ≤ 1 := by omega
        exact ⟨k + 1, le_rfl, by simp only [oddCount]; omega⟩
  intro a
  have h3lt2 : 3 ^ a < 2 ^ (2 * a + 1) := by
    have h1 : 3 ^ a ≤ 4 ^ a := Nat.pow_le_pow_left (by omega) a
    have h2 : 4 ^ a = 2 ^ (2 * a) := by
      calc 4 ^ a = (2 ^ 2) ^ a := by norm_num
        _ = 2 ^ (2 * a) := by rw [← pow_mul]
    have h3 : 2 ^ (2 * a) < 2 ^ (2 * a + 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hpow := hge (2 * a + 1)
  have halt : a ≤ oddCount T m (2 * a + 1) := by
    by_contra hgt
    have hlt : oddCount T m (2 * a + 1) < a := by omega
    have : 3 ^ oddCount T m (2 * a + 1) ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) hlt.le
    omega
  obtain ⟨j, _, hj⟩ := hstep (2 * a + 1) a halt
  exact ⟨j, hj⟩

theorem iter_two_pow_mul (m : ℕ) : ∀ e : ℕ,
    T^[e] (2 ^ e * m) = m ∧ oddCount T (2 ^ e * m) e = 0 := by
  intro e
  induction e with
  | zero => simp [oddCount]
  | succ e ih =>
    have hev : (2 ^ (e + 1) * m) % 2 = 0 := by
      have hmul : 2 ^ (e + 1) * m = 2 * (2 ^ e * m) := by rw [pow_succ]; ring
      rw [hmul]; omega
    have hT : T (2 ^ (e + 1) * m) = 2 ^ e * m := by
      unfold T
      rw [if_pos hev]
      have hmul : 2 ^ (e + 1) * m = 2 * (2 ^ e * m) := by rw [pow_succ]; ring
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    constructor
    · rw [Function.iterate_succ_apply, hT]
      exact ih.1
    · have hadd : ∀ n a b, oddCount T n (a + b) = oddCount T n a + oddCount T (T^[a] n) b := by
        intro n a b
        induction b with
        | zero => simp [oddCount]
        | succ b ihb =>
          rw [← Nat.add_assoc]
          simp only [oddCount]
          rw [ihb, Nat.add_comm a b, Function.iterate_add_apply]
          omega
      have hcomm : oddCount T (2 ^ (e + 1) * m) (e + 1) =
          oddCount T (2 ^ (e + 1) * m) (1 + e) := by rw [Nat.add_comm]
      rw [hcomm, hadd, Function.iterate_one, hT, ih.2]
      simp [oddCount, hev]

theorem oddCount_add (n K : ℕ) : ∀ t,
    oddCount T n (K + t) = oddCount T n K + oddCount T (T^[K] n) t := by
  intro t
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    rw [← Nat.add_assoc]
    simp only [oddCount]
    rw [ih, Nat.add_comm K t, Function.iterate_add_apply]
    omega

def bitLen (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else 1 + bitLen (n / 2)
termination_by n
decreasing_by omega

theorem bitLen_spec (n : ℕ) (hn : 1 ≤ n) :
    2 ^ bitLen n ≤ n ∧ n < 2 ^ (bitLen n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n ≤ 1
    · have : n = 1 := by omega
      subst this
      unfold bitLen
      simp
    · conv_lhs => unfold bitLen
      conv_rhs => unfold bitLen
      rw [if_neg hn1]
      have hhalf := ih (n / 2) (by omega) (by omega)
      have hp1 : 2 ^ (1 + bitLen (n / 2)) = 2 * 2 ^ bitLen (n / 2) := by
        rw [Nat.add_comm, pow_succ]; ring
      have hp2 : 2 ^ (1 + bitLen (n / 2) + 1) = 2 * 2 ^ (bitLen (n / 2) + 1) := by
        have : 1 + bitLen (n / 2) + 1 = (bitLen (n / 2) + 1) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [hp1, hp2]
      omega

theorem three_pow_ne_two_pow {a b : ℕ} (ha : 1 ≤ a) : 3 ^ a ≠ 2 ^ b := by
  intro h
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have : 3 ≤ 3 ^ a := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) ha
    omega
  · have ho : Odd (3 ^ a) := Odd.pow (by decide)
    have he : Even (2 ^ b) := Nat.even_pow.mpr ⟨even_two, hb.ne'⟩
    rw [h] at ho
    exact (Nat.not_even_iff_odd.mpr ho) he

theorem bern_nat (x : ℕ) : ∀ s, (x + s) * x ^ s ≤ x * (x + 1) ^ s := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have hle : x ^ s ≤ (x + 1) ^ s := Nat.pow_le_pow_left (by omega) s
    calc (x + (s + 1)) * x ^ (s + 1)
        = x * ((x + s) * x ^ s) + x * x ^ s := by ring
      _ ≤ x * (x * (x + 1) ^ s) + x * (x + 1) ^ s := by gcongr
      _ = x * (x + 1) ^ (s + 1) := by ring

theorem exists_approx_two_over_three (M : ℕ) (hM : 1 ≤ M) :
    ∃ a b : ℕ, 1 ≤ a ∧ 3 ^ a < 2 ^ b ∧ M * 2 ^ b ≤ (M + 1) * 3 ^ a := by
  let f : ℕ → ℕ := fun i => bitLen (3 ^ i)
  let bucket : ℕ → ℕ := fun i => (M * (3 ^ i - 2 ^ f i)) / 2 ^ f i
  have hf : ∀ i, 2 ^ f i ≤ 3 ^ i ∧ 3 ^ i < 2 ^ (f i + 1) :=
    fun i => bitLen_spec (3 ^ i) (Nat.one_le_pow i 3 (by omega))
  have hmaps : ∀ i ∈ Finset.range (M + 1), bucket i ∈ Finset.range M := by
    intro i _
    rw [Finset.mem_range]
    have hfi := hf i
    have hpos : 0 < 2 ^ f i := by positivity
    have hlt : M * (3 ^ i - 2 ^ f i) < M * 2 ^ f i := by
      have : 3 ^ i - 2 ^ f i < 2 ^ f i := by
        have : 2 ^ (f i + 1) = 2 * 2 ^ f i := by rw [pow_succ]; ring
        omega
      exact Nat.mul_lt_mul_of_pos_left this hM
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2 ^ f i) M]; exact hlt)
  have hcard : (Finset.range M).card < (Finset.range (M + 1)).card := by simp
  obtain ⟨i1, _, i2, _, hne, heq_b⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hij : ∃ i j, i < j ∧ bucket i = bucket j := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨i1, i2, h, heq_b⟩
    · exact ⟨i2, i1, h, heq_b.symm⟩
  obtain ⟨i, j, hlt_ij, hbeq⟩ := hij
  set t := bucket i
  have hbounds : ∀ u, bucket u = t →
      (M + t) * 2 ^ f u ≤ M * 3 ^ u ∧ M * 3 ^ u < (M + t + 1) * 2 ^ f u := by
    intro u hu
    have hfu := hf u
    have hpos : 0 < 2 ^ f u := by positivity
    have hdiv_le : t * 2 ^ f u ≤ M * (3 ^ u - 2 ^ f u) := by
      rw [← hu]
      exact Nat.div_mul_le_self _ _
    have hdiv_lt : M * (3 ^ u - 2 ^ f u) < (t + 1) * 2 ^ f u := by
      have hdm := Nat.div_add_mod (M * (3 ^ u - 2 ^ f u)) (2 ^ f u)
      have hmod := Nat.mod_lt (M * (3 ^ u - 2 ^ f u)) hpos
      have hqu : M * (3 ^ u - 2 ^ f u) / 2 ^ f u = t := hu
      rw [hqu] at hdm
      nlinarith
    have hsub : M * (3 ^ u - 2 ^ f u) + M * 2 ^ f u = M * 3 ^ u := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hfu.1]
    constructor <;> nlinarith
  have hi_b := hbounds i rfl
  have hj_b := hbounds j hbeq.symm
  have hfi_le_fj : f i ≤ f j := by
    have h3lt : 3 ^ i < 3 ^ j := Nat.pow_lt_pow_right (by omega) hlt_ij
    have h1 := (hf i).1
    have h2 := (hf j).2
    have hpowlt : 2 ^ f i < 2 ^ (f j + 1) := by omega
    by_contra hgt
    have hle : f j + 1 ≤ f i := by omega
    have : 2 ^ (f j + 1) ≤ 2 ^ f i := Nat.pow_le_pow_right (by omega) hle
    omega
  set a0 := j - i
  set b0 := f j - f i
  have ha0 : 1 ≤ a0 := by omega
  have hj_eq : j = i + a0 := by omega
  have hfj_eq : f j = f i + b0 := by omega
  have hne_pow := three_pow_ne_two_pow (a := a0) (b := b0) ha0
  rcases Nat.lt_or_gt_of_ne hne_pow with h3lt2 | h2lt3
  · refine ⟨a0, b0, ha0, h3lt2, ?_⟩
    have hmul : (M + t) * 2 ^ f j * (M * 3 ^ i) < M * 3 ^ j * ((M + t + 1) * 2 ^ f i) :=
      Nat.mul_lt_mul_of_le_of_lt hj_b.1 hi_b.2 (by positivity)
    rw [hfj_eq, hj_eq, pow_add, pow_add] at hmul
    have hcancel : (M + t) * 2 ^ b0 * (M * 3 ^ i * 2 ^ f i) <
        (M + t + 1) * 3 ^ a0 * (M * 3 ^ i * 2 ^ f i) := by
      linarith
    have hred : (M + t) * 2 ^ b0 < (M + t + 1) * 3 ^ a0 :=
      Nat.lt_of_mul_lt_mul_right hcancel
    nlinarith
  · have hmul : (M + t) * 2 ^ f i * (M * 3 ^ j) < M * 3 ^ i * ((M + t + 1) * 2 ^ f j) :=
      Nat.mul_lt_mul_of_le_of_lt hi_b.1 hj_b.2 (by positivity)
    rw [hfj_eq, hj_eq, pow_add, pow_add] at hmul
    have hcancel : (M + t) * 3 ^ a0 * (M * 3 ^ i * 2 ^ f i) <
        (M + t + 1) * 2 ^ b0 * (M * 3 ^ i * 2 ^ f i) := by
      linarith
    have hred : (M + t) * 3 ^ a0 < (M + t + 1) * 2 ^ b0 :=
      Nat.lt_of_mul_lt_mul_right hcancel
    have hM3 : M * 3 ^ a0 < (M + 1) * 2 ^ b0 := by nlinarith
    have hex : ∃ s, 2 * (2 ^ b0) ^ s < (3 ^ a0) ^ s := by
      set x := 2 ^ b0
      have hx : 1 ≤ x := Nat.one_le_pow b0 2 (by omega)
      refine ⟨x + 1, ?_⟩
      have hbern := bern_nat x (x + 1)
      have hpow_le : (x + 1) ^ (x + 1) ≤ (3 ^ a0) ^ (x + 1) :=
        Nat.pow_le_pow_left (by omega) (x + 1)
      have hstrict : x * (2 * x ^ (x + 1)) < x * (3 ^ a0) ^ (x + 1) := by
        calc x * (2 * x ^ (x + 1))
            < (x + (x + 1)) * x ^ (x + 1) := by nlinarith [Nat.one_le_pow (x + 1) x hx]
          _ ≤ x * (x + 1) ^ (x + 1) := hbern
          _ ≤ x * (3 ^ a0) ^ (x + 1) := Nat.mul_le_mul_left x hpow_le
      exact Nat.lt_of_mul_lt_mul_left hstrict
    classical
    set s := Nat.find hex
    have hs_spec : 2 * (2 ^ b0) ^ s < (3 ^ a0) ^ s := Nat.find_spec hex
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0] at hs_spec
      simp at hs_spec
    have hs1 : s ≠ 1 := by
      intro h1
      rw [h1] at hs_spec
      simp only [pow_one] at hs_spec
      have hm1 : M * (2 * 2 ^ b0) < M * 3 ^ a0 := Nat.mul_lt_mul_of_pos_left hs_spec hM
      have hm2 : (M + 1) * 2 ^ b0 ≤ (2 * M) * 2 ^ b0 :=
        Nat.mul_le_mul_right (2 ^ b0) (by omega)
      have hm3 : M * (2 * 2 ^ b0) = (2 * M) * 2 ^ b0 := by ring
      omega
    set r := s - 1
    have hr : 1 ≤ r := by omega
    have hs_eq : s = r + 1 := by omega
    have hr_le : (3 ^ a0) ^ r ≤ 2 * (2 ^ b0) ^ r := by
      have hmin := Nat.find_min hex (show r < s by omega)
      omega
    refine ⟨a0 * r, b0 * r + 1, Nat.mul_pos ha0 hr, ?_, ?_⟩
    · have hne2 := three_pow_ne_two_pow (a := a0 * r) (b := b0 * r + 1) (Nat.mul_pos ha0 hr)
      have hle2 : 3 ^ (a0 * r) ≤ 2 ^ (b0 * r + 1) := by
        rw [pow_mul, pow_succ, pow_mul, mul_comm]
        exact hr_le
      omega
    · rw [hs_eq] at hs_spec
      have h1 : M * (2 ^ (b0 * r + 1) * 2 ^ b0) = M * (2 * (2 ^ b0) ^ (r + 1)) := by
        rw [pow_succ (2 ^ b0) r, pow_succ 2 (b0 * r), pow_mul]
        ring
      have h2 : (3 ^ a0) ^ (r + 1) = 3 ^ (a0 * r) * 3 ^ a0 := by
        rw [pow_succ, pow_mul]
      have hlt_all : M * 2 ^ (b0 * r + 1) * 2 ^ b0 < (M + 1) * 3 ^ (a0 * r) * 2 ^ b0 := by
        calc M * 2 ^ (b0 * r + 1) * 2 ^ b0
            = M * (2 * (2 ^ b0) ^ (r + 1)) := by rw [mul_assoc, h1]
          _ < M * (3 ^ a0) ^ (r + 1) := Nat.mul_lt_mul_of_pos_left hs_spec hM
          _ = 3 ^ (a0 * r) * (M * 3 ^ a0) := by rw [h2]; ring
          _ < 3 ^ (a0 * r) * ((M + 1) * 2 ^ b0) := Nat.mul_lt_mul_of_pos_left hM3 (by positivity)
          _ = (M + 1) * 3 ^ (a0 * r) * 2 ^ b0 := by ring
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hlt_all)

end Collatz.P.S0039Aux

open Collatz Collatz.P.S0039Aux in
theorem Collatz.P.S0039 : Collatz.S.S0039 := by
  intro h36 x hx
  by_contra hnoreach
  have hgt4614 : ∀ t, 4614 < T^[t] x := by
    intro t
    by_contra hle
    have hpos := iter_pos hx t
    obtain ⟨j, hj⟩ := verified_4614 (T^[t] x) hpos (by omega)
    apply hnoreach
    refine ⟨j + t, ?_⟩
    rw [Function.iterate_add_apply]
    exact hj
  classical
  have hex_orb : ∃ v, ∃ t, T^[t] x = v := ⟨T^[0] x, 0, rfl⟩
  set m := Nat.find hex_orb
  obtain ⟨t0, ht0⟩ := Nat.find_spec hex_orb
  have hm_gt : 4614 < m := by
    change 4614 < Nat.find hex_orb
    rw [← ht0]
    exact hgt4614 t0
  have hm_min : ∀ k, m ≤ T^[k] m := by
    intro k
    apply Nat.find_min' hex_orb
    refine ⟨k + t0, ?_⟩
    rw [Function.iterate_add_apply, ht0]
  have hm_odd : m % 2 = 1 := by
    by_contra hnot
    have hev : m % 2 = 0 := by omega
    have h1 := hm_min 1
    simp only [Function.iterate_one] at h1
    unfold T at h1
    rw [if_pos hev] at h1
    omega
  have hge_pow : ∀ k, 2 ^ k ≤ 3 ^ oddCount T m k := by
    intro k
    by_contra hlt
    have hle := h36 m k (by omega) (by omega) (hm_min k)
    omega
  obtain ⟨a, b, ha, h3lt2, happrox⟩ := exists_approx_two_over_three (3 * m) (by omega)
  obtain ⟨k, hk_eq⟩ := oddCount_surj_of_ge hge_pow a
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    simp [oddCount] at hk_eq
    omega
  have hkb : k < b := by
    have h2k : 2 ^ k ≤ 3 ^ a := hk_eq ▸ hge_pow k
    have h2lt : 2 ^ k < 2 ^ b := by omega
    by_contra hge
    have : 2 ^ b ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set e := b - k
  have heb : e + k = b := by omega
  set n := 2 ^ e * m
  have hn_gt : 4614 < n := by
    have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
    dsimp only [n]
    nlinarith
  have h2e := iter_two_pow_mul m e
  have hTn : T^[b] n = T^[k] m := by
    rw [← heb, Nat.add_comm e k, Function.iterate_add_apply, h2e.1]
  have hodd_n : oddCount T n b = a := by
    rw [← heb, oddCount_add, h2e.2, h2e.1, Nat.zero_add, hk_eq]
  have hn_le_T : n ≤ T^[b] n := by
    rw [hTn]
    have hlow := odd_lower_bound hm_odd k hk_pos
    rw [hk_eq] at hlow
    have hmul : 3 * 2 ^ k * n ≤ 3 * 2 ^ k * T^[k] m := by
      calc 3 * 2 ^ k * n = 3 * m * 2 ^ (e + k) := by
            dsimp only [n]; rw [pow_add]; ring
        _ = 3 * m * 2 ^ b := by rw [heb]
        _ ≤ (3 * m + 1) * 3 ^ a := happrox
        _ ≤ 3 * (2 ^ k * T^[k] m) := hlow
        _ = 3 * 2 ^ k * T^[k] m := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hcontr := h36 n b (by omega) (by rw [hodd_n]; exact h3lt2) hn_le_T
  omega
