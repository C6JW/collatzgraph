import Collatz.S.S0451

open Collatz Collatz.D

namespace Collatz.P.S0451Aux

private theorem T3d_iter_add_period {d x p : ℕ} (hper : (T3d d)^[p] x = x) (i : ℕ) :
    (T3d d)^[i + p] x = (T3d d)^[i] x := by
  rw [Function.iterate_add_apply, hper]

private theorem T3d_iter_mod {d x p : ℕ} (hp : 0 < p) (hper : (T3d d)^[p] x = x) :
    ∀ k, (T3d d)^[k] x = (T3d d)^[k % p] x := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hlt : k < p
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : p ≤ k := Nat.le_of_not_lt hlt
      have hsub : k - p + p = k := Nat.sub_add_cancel hge
      have hlt' : k - p < k := by omega
      calc
        (T3d d)^[k] x = (T3d d)^[k - p + p] x := by rw [hsub]
        _ = (T3d d)^[k - p] x := T3d_iter_add_period hper (k - p)
        _ = (T3d d)^[(k - p) % p] x := ih (k - p) hlt'
        _ = (T3d d)^[k % p] x := by
          have hmod : k % p = (k - p) % p := by
            conv_lhs => rw [← hsub]
            exact Nat.add_mod_right (k - p) p
          rw [hmod]

private theorem oddCount_le (f : ℕ → ℕ) (x : ℕ) : ∀ k, oddCount f x k ≤ k
  | 0 => le_rfl
  | k + 1 => by
    rw [oddCount]
    have := oddCount_le f x k
    have : f^[k] x % 2 ≤ 1 := by omega
    omega

private theorem oddCount_eq_card (f : ℕ → ℕ) (x : ℕ) :
    ∀ k, oddCount f x k = ((Finset.range k).filter (fun i => f^[i] x % 2 = 1)).card
  | 0 => by simp [oddCount]
  | k + 1 => by
    rw [oddCount, Finset.range_add_one, Finset.filter_insert, oddCount_eq_card f x k]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem, h]
      intro hm
      have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      omega
    · have h0 : f^[k] x % 2 = 0 := by omega
      rw [h0, Nat.add_zero]

private theorem card_filter_shift_one {p : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hP : P p ↔ P 0) :
    ((Finset.range p).filter (fun i => P (i + 1))).card =
      ((Finset.range p).filter P).card := by
  have h1 : ((Finset.range (p + 1)).filter P).card =
      ((Finset.range p).filter P).card + if P p then 1 else 0 := by
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem]
      intro hm
      have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      omega
    · omega
  have h2 : ((Finset.range (p + 1)).filter P).card =
      ((Finset.range p).filter (fun i => P (i + 1))).card + if P 0 then 1 else 0 := by
    have hrange : Finset.range (p + 1) =
        insert 0 ((Finset.range p).map ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro ha
        cases a with
        | zero => exact Or.inl rfl
        | succ b => exact Or.inr ⟨b, by omega, rfl⟩
      · rintro (rfl | ⟨b, hb, rfl⟩) <;> omega
    rw [hrange, Finset.filter_insert]
    have hmap : (((Finset.range p).map ⟨Nat.succ, Nat.succ_injective⟩).filter P).card =
        ((Finset.range p).filter (fun i => P (i + 1))).card := by
      rw [Finset.filter_map]
      exact Finset.card_map _
    split_ifs with h0
    · rw [Finset.card_insert_of_notMem, hmap]
      intro hm
      have hm' := (Finset.mem_filter.mp hm).1
      rcases Finset.mem_map.mp hm' with ⟨b, _, hb⟩
      exact Nat.succ_ne_zero b hb
    · rw [hmap, Nat.add_zero]
  have hif : (if P p then 1 else 0) = (if P 0 then 1 else 0) := by
    by_cases hp : P p
    · simp [hp, hP.mp hp]
    · simp [hp, show ¬ P 0 from fun h0 => hp (hP.mpr h0)]
  omega

private theorem card_filter_shift {p : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hper : ∀ i, P (i + p) ↔ P i) :
    ∀ s, ((Finset.range p).filter (fun i => P (i + s))).card =
      ((Finset.range p).filter P).card
  | 0 => by simp
  | s + 1 => by
    have hstep := card_filter_shift_one (p := p) (fun i => P (i + s)) (by
      rw [add_comm p s, Nat.zero_add]; exact hper s)
    have hfilt : (Finset.range p).filter (fun i => P (i + (s + 1))) =
        (Finset.range p).filter (fun i => P ((i + 1) + s)) := by
      apply Finset.filter_congr
      intro i _
      have : i + (s + 1) = (i + 1) + s := by omega
      rw [this]
    rw [hfilt, hstep, card_filter_shift P hper s]

private theorem two_mul_T3d_even {d u : ℕ} (hu : u % 2 = 0) : 2 * T3d d u = u := by
  unfold T3d; simp [hu]; omega

private theorem two_mul_T3d_odd {d u : ℕ} (hd : d % 2 = 1) (hu : u % 2 = 1) :
    2 * T3d d u = 3 * u + d := by
  unfold T3d
  have hne : u % 2 ≠ 0 := by omega
  simp [hne]
  omega

private theorem orbit_lower {d : ℕ} (hd : d % 2 = 1) (n : ℕ) :
    ∀ k, 3 ^ oddCount (T3d d) n k * n ≤ 2 ^ k * (T3d d)^[k] n ∧
      (0 < oddCount (T3d d) n k → 3 ^ oddCount (T3d d) n k * n < 2 ^ k * (T3d d)^[k] n)
  | 0 => ⟨by simp [oddCount], by simp [oddCount]⟩
  | k + 1 => by
    obtain ⟨hle, hlt⟩ := orbit_lower hd n k
    rw [oddCount, Function.iterate_succ_apply']
    by_cases hev : (T3d d)^[k] n % 2 = 0
    · rw [hev, Nat.add_zero]
      have hmul : 2 ^ (k + 1) * T3d d ((T3d d)^[k] n) = 2 ^ k * (T3d d)^[k] n := by
        rw [pow_succ, mul_assoc, two_mul_T3d_even hev]
      rw [hmul]
      exact ⟨hle, hlt⟩
    · have hmod : (T3d d)^[k] n % 2 = 1 := by omega
      rw [hmod, pow_succ]
      have hmul : 2 ^ (k + 1) * T3d d ((T3d d)^[k] n) =
          3 * (2 ^ k * (T3d d)^[k] n) + 2 ^ k * d := by
        calc
          2 ^ (k + 1) * T3d d ((T3d d)^[k] n)
              = 2 ^ k * (2 * T3d d ((T3d d)^[k] n)) := by ring
          _ = 2 ^ k * (3 * (T3d d)^[k] n + d) := by rw [two_mul_T3d_odd hd hmod]
          _ = 3 * (2 ^ k * (T3d d)^[k] n) + 2 ^ k * d := by ring
      have hdpos : 0 < d := by omega
      have hpos : 0 < 2 ^ k * d := Nat.mul_pos (by positivity) hdpos
      have hstrict : 3 ^ oddCount (T3d d) n k * 3 * n <
          2 ^ (k + 1) * T3d d ((T3d d)^[k] n) := by
        rw [hmul]
        nlinarith
      exact ⟨hstrict.le, fun _ => hstrict⟩

private theorem orbit_upper_real {d n : ℕ} (hd : d % 2 = 1) (hn : 0 < n) :
    ∀ k, (∀ i, i < k → n ≤ (T3d d)^[i] n) →
      (2 : ℝ) ^ k * ((T3d d)^[k] n : ℝ) ≤
        ((3 : ℝ) * (1 + (d : ℝ) / (3 * (n : ℝ)))) ^ (oddCount (T3d d) n k) * (n : ℝ)
  | 0, _ => by simp [oddCount]
  | k + 1, hmin => by
    have ih := orbit_upper_real hd hn k (fun i hi => hmin i (Nat.lt_succ_of_lt hi))
    have hge : n ≤ (T3d d)^[k] n := hmin k (Nat.lt_succ_self k)
    rw [oddCount, Function.iterate_succ_apply']
    by_cases hev : (T3d d)^[k] n % 2 = 0
    · rw [hev, Nat.add_zero]
      have hmul : (2 : ℝ) ^ (k + 1) * (T3d d ((T3d d)^[k] n) : ℝ) =
          (2 : ℝ) ^ k * ((T3d d)^[k] n : ℝ) := by
        have hnat : 2 * T3d d ((T3d d)^[k] n) = (T3d d)^[k] n := two_mul_T3d_even hev
        have hreal : (2 : ℝ) * (T3d d ((T3d d)^[k] n) : ℝ) = ((T3d d)^[k] n : ℝ) := by
          exact_mod_cast hnat
        calc
          (2 : ℝ) ^ (k + 1) * (T3d d ((T3d d)^[k] n) : ℝ)
              = (2 : ℝ) ^ k * ((2 : ℝ) * (T3d d ((T3d d)^[k] n) : ℝ)) := by ring
          _ = (2 : ℝ) ^ k * ((T3d d)^[k] n : ℝ) := by rw [hreal]
      rw [hmul]
      exact ih
    · have hmod : (T3d d)^[k] n % 2 = 1 := by omega
      rw [hmod, pow_succ]
      have hnat : 2 * T3d d ((T3d d)^[k] n) = 3 * (T3d d)^[k] n + d := two_mul_T3d_odd hd hmod
      have hreal : (2 : ℝ) * (T3d d ((T3d d)^[k] n) : ℝ) =
          3 * ((T3d d)^[k] n : ℝ) + (d : ℝ) := by
        exact_mod_cast hnat
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hgeR : (n : ℝ) ≤ ((T3d d)^[k] n : ℝ) := by exact_mod_cast hge
      have hstep : (2 : ℝ) * (T3d d ((T3d d)^[k] n) : ℝ) ≤
          (3 : ℝ) * (1 + (d : ℝ) / (3 * (n : ℝ))) * ((T3d d)^[k] n : ℝ) := by
        rw [hreal]
        have hsimp : (3 : ℝ) * (1 + (d : ℝ) / (3 * (n : ℝ))) * ((T3d d)^[k] n : ℝ) =
            3 * ((T3d d)^[k] n : ℝ) + (d : ℝ) * (((T3d d)^[k] n : ℝ) / (n : ℝ)) := by
          field_simp [hnR.ne']
        rw [hsimp]
        have hratio : (1 : ℝ) ≤ ((T3d d)^[k] n : ℝ) / (n : ℝ) :=
          (one_le_div hnR).mpr hgeR
        have hdR : (0 : ℝ) ≤ (d : ℝ) := by positivity
        nlinarith
      have hfac_nonneg : (0 : ℝ) ≤ (3 : ℝ) * (1 + (d : ℝ) / (3 * (n : ℝ))) := by positivity
      calc
        (2 : ℝ) ^ (k + 1) * (T3d d ((T3d d)^[k] n) : ℝ)
            = (2 : ℝ) ^ k * ((2 : ℝ) * (T3d d ((T3d d)^[k] n) : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ k * ((3 : ℝ) * (1 + (d : ℝ) / (3 * (n : ℝ))) * ((T3d d)^[k] n : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (3 : ℝ) * (1 + (d : ℝ) / (3 * (n : ℝ))) * ((2 : ℝ) ^ k * ((T3d d)^[k] n : ℝ)) := by
            ring
        _ ≤ (3 : ℝ) * (1 + (d : ℝ) / (3 * (n : ℝ))) *
              (((3 : ℝ) * (1 + (d : ℝ) / (3 * (n : ℝ)))) ^ (oddCount (T3d d) n k) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left ih hfac_nonneg
        _ = ((3 : ℝ) * (1 + (d : ℝ) / (3 * (n : ℝ)))) ^ (oddCount (T3d d) n k) *
              ((3 : ℝ) * (1 + (d : ℝ) / (3 * (n : ℝ)))) * (n : ℝ) := by ring

private theorem T3d_zero_iter (d : ℕ) : ∀ k, (T3d d)^[k] 0 = 0
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', T3d_zero_iter d k]
    unfold T3d
    simp

end Collatz.P.S0451Aux

theorem Collatz.P.S0451 : Collatz.S.S0451 := by
  intro h327 h035
  refine ⟨34, ?_⟩
  intro d x p hd2 hd3 hp hper
  set m := ((Finset.range p).filter
    (fun i => (T3d d)^[i] x % 2 = 0 ∧ (T3d d)^[i + 1] x % 2 = 1)).card
  set K := oddCount (T3d d) x p
  by_cases hK0 : K = 0
  · rw [hK0]; exact Nat.zero_le _
  by_cases hp1 : p ≤ 1
  · have hKle : K ≤ p := Collatz.P.S0451Aux.oddCount_le (T3d d) x p
    have hK1 : K ≤ 1 := le_trans hKle hp1
    have hpos1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hpos2 : 1 ≤ Nat.log 2 d + Nat.log 2 p + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hprod : 1 ≤ (m + 1) * (Nat.log 2 d + Nat.log 2 p + 1) := Nat.mul_pos hpos1 hpos2
    nlinarith
  have hp2 : 2 ≤ p := by omega
  obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image (Finset.range p)
    (fun i => (T3d d)^[i] x) ⟨0, Finset.mem_range.mpr hp⟩
  set n := (T3d d)^[i0] x
  have hper_n : (T3d d)^[p] n = n := by
    dsimp only [n]
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hK_eq : oddCount (T3d d) n p = K := by
    dsimp only [K]
    rw [Collatz.P.S0451Aux.oddCount_eq_card, Collatz.P.S0451Aux.oddCount_eq_card]
    have hfilt : (Finset.range p).filter (fun i => (T3d d)^[i] n % 2 = 1) =
        (Finset.range p).filter (fun i => (T3d d)^[i + i0] x % 2 = 1) := by
      apply Finset.filter_congr
      intro i _
      dsimp only [n]
      rw [← Function.iterate_add_apply]
    rw [hfilt]
    exact Collatz.P.S0451Aux.card_filter_shift (fun i => (T3d d)^[i] x % 2 = 1)
      (fun i => by rw [Collatz.P.S0451Aux.T3d_iter_add_period hper]) i0
  have hm_eq : ((Finset.range p).filter
      (fun i => (T3d d)^[i] n % 2 = 0 ∧ (T3d d)^[i + 1] n % 2 = 1)).card = m := by
    have hfilt : (Finset.range p).filter
          (fun i => (T3d d)^[i] n % 2 = 0 ∧ (T3d d)^[i + 1] n % 2 = 1) =
        (Finset.range p).filter
          (fun i => (T3d d)^[i + i0] x % 2 = 0 ∧ (T3d d)^[(i + i0) + 1] x % 2 = 1) := by
      apply Finset.filter_congr
      intro i _
      dsimp only [n]
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_right_comm]
    rw [hfilt]
    exact Collatz.P.S0451Aux.card_filter_shift
      (fun i => (T3d d)^[i] x % 2 = 0 ∧ (T3d d)^[i + 1] x % 2 = 1)
      (fun i => by
        rw [Collatz.P.S0451Aux.T3d_iter_add_period hper,
          Nat.add_right_comm, Collatz.P.S0451Aux.T3d_iter_add_period hper]) i0
  have hn_pos : 0 < n := by
    by_contra hn0
    have hz : n = 0 := by omega
    have hKzero : oddCount (T3d d) n p = 0 := by
      rw [Collatz.P.S0451Aux.oddCount_eq_card]
      have : (Finset.range p).filter (fun i => (T3d d)^[i] n % 2 = 1) = ∅ := by
        ext i
        simp [hz, Collatz.P.S0451Aux.T3d_zero_iter]
      rw [this, Finset.card_empty]
    rw [hK_eq] at hKzero
    exact hK0 hKzero
  have hn_min : ∀ i, i < p → n ≤ (T3d d)^[i] n := by
    intro i _
    have hrew : (T3d d)^[i] n = (T3d d)^[(i + i0) % p] x := by
      dsimp only [n]
      rw [← Function.iterate_add_apply, Collatz.P.S0451Aux.T3d_iter_mod hp hper]
    rw [hrew]
    exact hi0_min ((i + i0) % p) (Finset.mem_range.mpr (Nat.mod_lt _ hp))
  have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
  have hpow_lt : 3 ^ K < 2 ^ p := by
    have hlt := (Collatz.P.S0451Aux.orbit_lower hd2 n p).2 (by rw [hK_eq]; exact hKpos)
    rw [hK_eq, hper_n] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hlog_pos : 0 < (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have hpowR : (3 : ℝ) ^ K < (2 : ℝ) ^ p := by exact_mod_cast hpow_lt
    have h1 := Real.log_lt_log (by positivity) hpowR
    simp only [Real.log_pow] at h1
    linarith
  have hup := Collatz.P.S0451Aux.orbit_upper_real hd2 hn_pos p hn_min
  rw [hper_n, hK_eq] at hup
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hup_div : (2 : ℝ) ^ p ≤ ((3 : ℝ) * (1 + (d : ℝ) / (3 * (n : ℝ)))) ^ K :=
    le_of_mul_le_mul_right hup hnR
  have hlog_le : (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≤
      (K : ℝ) * ((d : ℝ) / (3 * (n : ℝ))) := by
    have h1 := Real.log_le_log (by positivity) hup_div
    rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity)] at h1
    have hlog1 : Real.log (1 + (d : ℝ) / (3 * (n : ℝ))) ≤ (d : ℝ) / (3 * (n : ℝ)) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (d : ℝ) / (3 * (n : ℝ)))
      linarith
    have hKR : (0 : ℝ) ≤ (K : ℝ) := by positivity
    nlinarith
  have hKle_p : K ≤ p := Collatz.P.S0451Aux.oddCount_le (T3d d) x p
  have hmax : max |(p : ℤ)| |(-(K : ℤ))| = (p : ℤ) := by
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg p), abs_of_nonneg (Int.natCast_nonneg K)]
    exact max_eq_left (Int.ofNat_le.mpr hKle_p)
  have hrhin := h035 0 (p : ℤ) (-(K : ℤ)) (by rw [hmax]; exact_mod_cast hp2)
  rw [hmax] at hrhin
  simp only [Int.cast_zero, Int.cast_natCast, Int.cast_neg, zero_add, neg_mul] at hrhin
  rw [← sub_eq_add_neg, abs_of_pos hlog_pos] at hrhin
  have hpR1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hrpow_le : (p : ℝ) ^ (-14 : ℝ) ≤ (p : ℝ) ^ (-(133 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hpR1 (by norm_num)
  have hrpow_eq : (p : ℝ) ^ (-14 : ℝ) = ((p : ℝ) ^ (14 : ℕ))⁻¹ := by
    rw [show (-14 : ℝ) = -((14 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  have hcomb : ((p : ℝ) ^ (14 : ℕ))⁻¹ ≤ (p : ℝ) * (d : ℝ) / (n : ℝ) := by
    have hKRp : (K : ℝ) ≤ (p : ℝ) := by exact_mod_cast hKle_p
    have hdR : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have hkd : (K : ℝ) * ((d : ℝ) / (3 * (n : ℝ))) ≤ (p : ℝ) * (d : ℝ) / (n : ℝ) := by
      rw [← mul_div_assoc]
      have h1 : (K : ℝ) * (d : ℝ) ≤ (p : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right hKRp hdR
      have h2 : (K : ℝ) * (d : ℝ) / (3 * (n : ℝ)) ≤ (p : ℝ) * (d : ℝ) / (3 * (n : ℝ)) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      have h3 : (p : ℝ) * (d : ℝ) / (3 * (n : ℝ)) ≤ (p : ℝ) * (d : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hnR (by linarith)
      exact h2.trans h3
    linarith
  have hn_le_R : (n : ℝ) ≤ (d : ℝ) * (p : ℝ) ^ (15 : ℕ) := by
    have hp14 : (0 : ℝ) < (p : ℝ) ^ (14 : ℕ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcomb (mul_pos hp14 hnR).le
    have hlhs : (p : ℝ) ^ (14 : ℕ) * (n : ℝ) * ((p : ℝ) ^ (14 : ℕ))⁻¹ = (n : ℝ) := by
      field_simp [hp14.ne']
    have hrhs : (p : ℝ) ^ (14 : ℕ) * (n : ℝ) * ((p : ℝ) * (d : ℝ) / (n : ℝ)) =
        (d : ℝ) * (p : ℝ) ^ (15 : ℕ) := by
      field_simp [hnR.ne']
    linarith
  have hn_le : n ≤ d * p ^ 15 := by exact_mod_cast hn_le_R
  have hnd_le : n + d ≤ 2 * d * p ^ 15 := by
    have hp15 : 1 ≤ p ^ 15 := Nat.one_le_pow 15 p hp
    nlinarith
  have hd_lt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by decide) d
  have hp_lt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide) p
  have hnd_pow : n + d ≤ 2 ^ (17 * (Nat.log 2 d + Nat.log 2 p + 1)) := by
    have hp15_le : p ^ 15 ≤ (2 ^ (Nat.log 2 p + 1)) ^ 15 := Nat.pow_le_pow_left hp_lt.le 15
    have hmul : 2 * d * p ^ 15 ≤ 2 * 2 ^ (Nat.log 2 d + 1) * (2 ^ (Nat.log 2 p + 1)) ^ 15 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd_lt.le) hp15_le
    have hpow_eq : 2 * 2 ^ (Nat.log 2 d + 1) * (2 ^ (Nat.log 2 p + 1)) ^ 15 =
        2 ^ (Nat.log 2 d + 15 * Nat.log 2 p + 17) := by
      rw [← pow_mul, ← pow_succ', ← pow_add]
      congr 1
      omega
    have hexp : Nat.log 2 d + 15 * Nat.log 2 p + 17 ≤ 17 * (Nat.log 2 d + Nat.log 2 p + 1) := by
      omega
    calc
      n + d ≤ 2 * d * p ^ 15 := hnd_le
      _ ≤ 2 * 2 ^ (Nat.log 2 d + 1) * (2 ^ (Nat.log 2 p + 1)) ^ 15 := hmul
      _ = 2 ^ (Nat.log 2 d + 15 * Nat.log 2 p + 17) := hpow_eq
      _ ≤ 2 ^ (17 * (Nat.log 2 d + Nat.log 2 p + 1)) :=
          Nat.pow_le_pow_right (by decide) hexp
  have h327_app := h327 d n p hd2 hd3
  rw [hK_eq, hm_eq] at h327_app
  have h2K : 2 ^ K ≤ 2 ^ (34 * (m + 1) * (Nat.log 2 d + Nat.log 2 p + 1)) := by
    calc
      2 ^ K ≤ (n + d) ^ (2 * (m + 1)) := h327_app
      _ ≤ (2 ^ (17 * (Nat.log 2 d + Nat.log 2 p + 1))) ^ (2 * (m + 1)) :=
          Nat.pow_le_pow_left hnd_pow _
      _ = 2 ^ (17 * (Nat.log 2 d + Nat.log 2 p + 1) * (2 * (m + 1))) := by rw [← pow_mul]
      _ = 2 ^ (34 * (m + 1) * (Nat.log 2 d + Nat.log 2 p + 1)) := by congr 1; ring
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2K
