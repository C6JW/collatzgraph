import Collatz.S.S0365
import Collatz.P.S0125

namespace Collatz.P.S0365Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux

lemma char_two_add_self (p : R) : p + p = 0 := by
  have h : (2 : R) = 0 := by
    change ((2 : ℕ) : R) = 0
    rw [← map_natCast C 2]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, map_zero]
  calc
    p + p = (2 : R) * p := by ring
    _ = 0 := by rw [h, zero_mul]

lemma add_pow_two_pow (a b : R) : ∀ j : ℕ, (a + b) ^ (2 ^ j) = a ^ (2 ^ j) + b ^ (2 ^ j)
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_two_pow a b j, add_pow_char (p := 2)]

lemma poly_ne_zero_of_pos {n : ℕ} (hn : 0 < n) : poly n ≠ 0 := by
  intro h
  have := poly_inj (h.trans poly_zero.symm)
  omega

private lemma poly_expand (n : ℕ) : poly n = C ((n % 2 : ℕ) : ZMod 2) + X * poly (n / 2) := by
  rw [expand n, cast_bit n]

lemma poly_natDegree_eq_log : ∀ n : ℕ, 0 < n → (poly n).natDegree = Nat.log 2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      have hp1 : poly 1 = 1 := by
        rw [poly_expand 1]; simp [poly_zero]
      rw [hp1]; simp
    · have h2 : 2 ≤ n := by omega
      have hdiv_pos : 0 < n / 2 := by omega
      have hdiv_lt : n / 2 < n := by omega
      have ih' := ih (n / 2) hdiv_lt hdiv_pos
      have hne : poly (n / 2) ≠ 0 := poly_ne_zero_of_pos hdiv_pos
      have hXmul : (X * poly (n / 2)).natDegree = 1 + (poly (n / 2)).natDegree := by
        rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := ZMod 2)) hne,
          Polynomial.natDegree_X]
      have hlt : (C ((n % 2 : ℕ) : ZMod 2)).natDegree < (X * poly (n / 2)).natDegree := by
        rw [Polynomial.natDegree_C, hXmul]; omega
      rw [poly_expand n, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
        hXmul, ih', Nat.log_of_one_lt_of_le (by decide) h2]
      omega

lemma poly_two_pow_add : ∀ d l : ℕ, l < 2 ^ d → poly (2 ^ d + l) = X ^ d + poly l
  | 0, l, hl => by
    have hl0 : l = 0 := by omega
    subst hl0
    rw [pow_zero, pow_zero, add_zero, poly_zero, add_zero, poly_expand 1]
    simp [poly_zero]
  | d + 1, l, hl => by
    have hdiv : (2 ^ (d + 1) + l) / 2 = 2 ^ d + l / 2 := by
      rw [pow_succ']; omega
    have hmod : (2 ^ (d + 1) + l) % 2 = l % 2 := by
      rw [pow_succ']; omega
    have hl' : l / 2 < 2 ^ d := by rw [pow_succ'] at hl; omega
    rw [poly_expand (2 ^ (d + 1) + l), hdiv, hmod, poly_two_pow_add d (l / 2) hl',
      poly_expand l, pow_succ']
    ring

private lemma CLG_pos_and_deg_even {m n : ℕ} (hn : 0 < n) (he : n % 2 = 0) :
    0 < CLG m n ∧ (poly (CLG m n)).natDegree + 1 = (poly n).natDegree := by
  have hP : X * poly (CLG m n) = poly n := step_even he
  have hne : poly n ≠ 0 := poly_ne_zero_of_pos hn
  have hne' : poly (CLG m n) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hP; exact hne hP.symm
  have hpos : 0 < CLG m n := by
    by_contra h0
    have : CLG m n = 0 := by omega
    rw [this, poly_zero] at hne'; exact hne' rfl
  have hdeg := congrArg Polynomial.natDegree hP
  rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := ZMod 2)) hne',
    Polynomial.natDegree_X] at hdeg
  exact ⟨hpos, by omega⟩

private lemma CLG_pos_and_deg_odd {m n : ℕ} (hm : m % 2 = 1) (hm5 : 5 ≤ m)
    (hn : 0 < n) (ho : n % 2 = 1) :
    0 < CLG m n ∧ (poly (CLG m n)).natDegree + 1 = (poly n).natDegree + (poly m).natDegree := by
  have hP : X * poly (CLG m n) = poly m * poly n + 1 := step_odd hm ho
  have hne_n : poly n ≠ 0 := poly_ne_zero_of_pos hn
  have hne_m : poly m ≠ 0 := poly_ne_zero_of_pos (by omega)
  have hd_ge : 2 ≤ (poly m).natDegree := by
    rw [poly_natDegree_eq_log m (by omega)]
    exact Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ m)
  have hmul_deg : (poly m * poly n).natDegree = (poly m).natDegree + (poly n).natDegree :=
    Polynomial.natDegree_mul hne_m hne_n
  have hlt1 : (1 : R).natDegree < (poly m * poly n).natDegree := by
    rw [Polynomial.natDegree_one, hmul_deg]; omega
  have hrhs_deg : (poly m * poly n + 1).natDegree = (poly m).natDegree + (poly n).natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt1, hmul_deg]
  have hrhs_ne : poly m * poly n + 1 ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hrhs_deg; omega
  have hne' : poly (CLG m n) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hP; exact hrhs_ne hP.symm
  have hpos : 0 < CLG m n := by
    by_contra h0
    have : CLG m n = 0 := by omega
    rw [this, poly_zero] at hne'; exact hne' rfl
  have hdeg := congrArg Polynomial.natDegree hP
  rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := ZMod 2)) hne',
    Polynomial.natDegree_X, hrhs_deg] at hdeg
  exact ⟨hpos, by omega⟩

def oddCnt (m y k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => (CLG m)^[i] y % 2 = 1)).card

lemma CLG_iter_deg {m : ℕ} (hm : m % 2 = 1) (hm5 : 5 ≤ m) (y : ℕ) (hy : 0 < y) :
    ∀ k : ℕ, 0 < (CLG m)^[k] y ∧
      (poly ((CLG m)^[k] y)).natDegree + k =
        (poly y).natDegree + (poly m).natDegree * oddCnt m y k
  | 0 => ⟨hy, by simp [oddCnt]⟩
  | k + 1 => by
    obtain ⟨hpos, hdeg⟩ := CLG_iter_deg hm hm5 y hy k
    rw [Function.iterate_succ_apply']
    unfold oddCnt at hdeg ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    rcases Nat.mod_two_eq_zero_or_one ((CLG m)^[k] y) with he | ho
    · obtain ⟨hpos', hdeg'⟩ := CLG_pos_and_deg_even (m := m) hpos he
      have hne : ¬ ((CLG m)^[k] y % 2 = 1) := by omega
      simp only [hne, ↓reduceIte]
      exact ⟨hpos', by omega⟩
    · obtain ⟨hpos', hdeg'⟩ := CLG_pos_and_deg_odd hm hm5 hpos ho
      have hmem : k ∉ (Finset.range k).filter (fun i => (CLG m)^[i] y % 2 = 1) := by simp
      simp only [ho, ↓reduceIte, Finset.card_insert_of_notMem hmem]
      refine ⟨hpos', ?_⟩
      rw [Nat.mul_succ]
      omega

noncomputable def Z (m : ℕ) (P : R) : R := (poly m + X) * P + 1

private lemma step_Z_odd {m n : ℕ} (hm : m % 2 = 1) (ho : n % 2 = 1) :
    X * Z m (poly (CLG m n)) = poly m * Z m (poly n) := by
  unfold Z
  calc
    X * ((poly m + X) * poly (CLG m n) + 1)
        = (poly m + X) * (X * poly (CLG m n)) + X := by ring
    _ = (poly m + X) * (poly m * poly n + 1) + X := by rw [step_odd hm ho]
    _ = poly m * ((poly m + X) * poly n + 1) + (X + X) := by ring
    _ = poly m * ((poly m + X) * poly n + 1) := by rw [char_two_add_self, add_zero]

private lemma step_Z_even {m n : ℕ} (he : n % 2 = 0) :
    X * Z m (poly (CLG m n)) = Z m (poly n) + (X + 1) := by
  unfold Z
  calc
    X * ((poly m + X) * poly (CLG m n) + 1)
        = (poly m + X) * (X * poly (CLG m n)) + X := by ring
    _ = (poly m + X) * poly n + X := by rw [step_even he]
    _ = ((poly m + X) * poly n + 1) + (X + 1) + (1 + 1) := by
          have h2 : (1 : R) + 1 = 0 := char_two_add_self 1
          calc
            (poly m + X) * poly n + X
                = (poly m + X) * poly n + X + (1 + 1) + (1 + 1) := by rw [h2, add_zero, add_zero]
            _ = ((poly m + X) * poly n + 1) + (X + 1) + (1 + 1) := by ring
    _ = ((poly m + X) * poly n + 1) + (X + 1) := by rw [char_two_add_self, add_zero]

lemma iter_Z_eq {m : ℕ} (hm : m % 2 = 1) (y : ℕ) :
    ∀ k : ℕ, X ^ k * Z m (poly ((CLG m)^[k] y)) =
      (poly m) ^ (oddCnt m y k) * Z m (poly y) +
        ∑ r ∈ (Finset.range k).filter (fun i => (CLG m)^[i] y % 2 = 0),
          (poly m) ^ (oddCnt m y k - oddCnt m y r) * X ^ r * (X + 1)
  | 0 => by simp [oddCnt]
  | k + 1 => by
    have ih := iter_Z_eq hm y k
    have hodd_step : ∀ r ∈ (Finset.range k).filter (fun i => (CLG m)^[i] y % 2 = 0),
        oddCnt m y r ≤ oddCnt m y k := by
      intro r hr
      have hlt : r < k := (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
      unfold oddCnt
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
    rw [Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one ((CLG m)^[k] y) with he | ho
    · have hcnt : oddCnt m y (k + 1) = oddCnt m y k := by
        unfold oddCnt
        rw [Finset.range_add_one, Finset.filter_insert]
        have hne : ¬ ((CLG m)^[k] y % 2 = 1) := by omega
        simp [hne]
      have hfil : (Finset.range (k + 1)).filter (fun i => (CLG m)^[i] y % 2 = 0) =
          insert k ((Finset.range k).filter (fun i => (CLG m)^[i] y % 2 = 0)) := by
        rw [Finset.range_add_one, Finset.filter_insert]
        simp [he]
      have hnotmem : k ∉ (Finset.range k).filter (fun i => (CLG m)^[i] y % 2 = 0) := by simp
      rw [hcnt, hfil, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, one_mul]
      calc
        X ^ (k + 1) * Z m (poly (CLG m ((CLG m)^[k] y)))
            = X ^ k * (X * Z m (poly (CLG m ((CLG m)^[k] y)))) := by rw [pow_succ]; ring
        _ = X ^ k * (Z m (poly ((CLG m)^[k] y)) + (X + 1)) := by rw [step_Z_even he]
        _ = X ^ k * Z m (poly ((CLG m)^[k] y)) + X ^ k * (X + 1) := by ring
        _ = (poly m) ^ (oddCnt m y k) * Z m (poly y) +
              (∑ r ∈ (Finset.range k).filter (fun i => (CLG m)^[i] y % 2 = 0),
                (poly m) ^ (oddCnt m y k - oddCnt m y r) * X ^ r * (X + 1)) +
              X ^ k * (X + 1) := by rw [ih]
        _ = (poly m) ^ (oddCnt m y k) * Z m (poly y) +
              (X ^ k * (X + 1) +
                ∑ r ∈ (Finset.range k).filter (fun i => (CLG m)^[i] y % 2 = 0),
                  (poly m) ^ (oddCnt m y k - oddCnt m y r) * X ^ r * (X + 1)) := by ring
    · have hcnt : oddCnt m y (k + 1) = oddCnt m y k + 1 := by
        unfold oddCnt
        rw [Finset.range_add_one, Finset.filter_insert]
        have hnotmem : k ∉ (Finset.range k).filter (fun i => (CLG m)^[i] y % 2 = 1) := by simp
        simp [ho, Finset.card_insert_of_notMem hnotmem]
      have hfil : (Finset.range (k + 1)).filter (fun i => (CLG m)^[i] y % 2 = 0) =
          (Finset.range k).filter (fun i => (CLG m)^[i] y % 2 = 0) := by
        rw [Finset.range_add_one, Finset.filter_insert]
        have hne : ¬ ((CLG m)^[k] y % 2 = 0) := by omega
        simp [hne]
      rw [hcnt, hfil]
      calc
        X ^ (k + 1) * Z m (poly (CLG m ((CLG m)^[k] y)))
            = X ^ k * (X * Z m (poly (CLG m ((CLG m)^[k] y)))) := by rw [pow_succ]; ring
        _ = X ^ k * (poly m * Z m (poly ((CLG m)^[k] y))) := by rw [step_Z_odd hm ho]
        _ = poly m * (X ^ k * Z m (poly ((CLG m)^[k] y))) := by ring
        _ = poly m * ((poly m) ^ (oddCnt m y k) * Z m (poly y) +
              ∑ r ∈ (Finset.range k).filter (fun i => (CLG m)^[i] y % 2 = 0),
                (poly m) ^ (oddCnt m y k - oddCnt m y r) * X ^ r * (X + 1)) := by rw [ih]
        _ = (poly m) ^ (oddCnt m y k + 1) * Z m (poly y) +
              ∑ r ∈ (Finset.range k).filter (fun i => (CLG m)^[i] y % 2 = 0),
                poly m * ((poly m) ^ (oddCnt m y k - oddCnt m y r) * X ^ r * (X + 1)) := by
              rw [mul_add, Finset.mul_sum, pow_succ']; ring
        _ = (poly m) ^ (oddCnt m y k + 1) * Z m (poly y) +
              ∑ r ∈ (Finset.range k).filter (fun i => (CLG m)^[i] y % 2 = 0),
                (poly m) ^ (oddCnt m y k + 1 - oddCnt m y r) * X ^ r * (X + 1) := by
              congr 1
              apply Finset.sum_congr rfl
              intro r hr
              have hle := hodd_step r hr
              rw [Nat.sub_add_comm hle, pow_succ']
              ring

lemma deg_Z {m y : ℕ} (hm5 : 5 ≤ m) (hy : 0 < y) :
    Z m (poly y) ≠ 0 ∧ (Z m (poly y)).natDegree = (poly m).natDegree + (poly y).natDegree := by
  have hne_y : poly y ≠ 0 := poly_ne_zero_of_pos hy
  have hd_ge : 2 ≤ (poly m).natDegree := by
    rw [poly_natDegree_eq_log m (by omega)]
    exact Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ m)
  have hMX_deg : (poly m + X).natDegree = (poly m).natDegree := by
    have hlt : (X : R).natDegree < (poly m).natDegree := by rw [Polynomial.natDegree_X]; omega
    exact Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
  have hMX_ne : (poly m + X : R) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hMX_deg; omega
  have hmul_deg : ((poly m + X) * poly y).natDegree = (poly m).natDegree + (poly y).natDegree := by
    rw [Polynomial.natDegree_mul hMX_ne hne_y, hMX_deg]
  have hlt1 : (1 : R).natDegree < ((poly m + X) * poly y).natDegree := by
    rw [Polynomial.natDegree_one, hmul_deg]; omega
  have hZ_deg : (Z m (poly y)).natDegree = (poly m).natDegree + (poly y).natDegree := by
    unfold Z
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt1, hmul_deg]
  have hZ_ne : Z m (poly y) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hZ_deg; omega
  exact ⟨hZ_ne, hZ_deg⟩

private lemma deg_X_pow_add_M_pow_odd {d : ℕ} {L : R} (hL_ne : L ≠ 0) (hL_lt : L.natDegree < d)
    {u : ℕ} (hu : u % 2 = 1) (hu3 : 3 ≤ u) :
    (X ^ d + L) ^ u + X ^ (d * u) ≠ 0 ∧
      ((X ^ d + L) ^ u + X ^ (d * u)).natDegree = d * (u - 1) + L.natDegree := by
  have hu_pos : 1 ≤ u := by omega
  have hbin : (X ^ d + L) ^ u = ∑ t ∈ Finset.range (u + 1), (u.choose t : R) * (X ^ d) ^ (u - t) * L ^ t := by
    rw [add_comm (X ^ d) L, add_pow]
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hsplit0 : (X ^ d + L) ^ u + X ^ (d * u) =
      ∑ t ∈ Finset.Ico 1 (u + 1), (u.choose t : R) * (X ^ d) ^ (u - t) * L ^ t := by
    rw [hbin]
    have h0 : Finset.range (u + 1) = insert 0 (Finset.Ico 1 (u + 1)) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h0, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
    have ht0 : (u.choose 0 : R) * (X ^ d) ^ (u - 0) * L ^ 0 = X ^ (d * u) := by
      rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one, ← pow_mul]
    rw [ht0]
    set S := ∑ t ∈ Finset.Ico 1 (u + 1), (u.choose t : R) * (X ^ d) ^ (u - t) * L ^ t
    calc
      X ^ (d * u) + S + X ^ (d * u) = (X ^ (d * u) + X ^ (d * u)) + S := by ring
      _ = S := by rw [char_two_add_self, zero_add]
  have hsplit1 : Finset.Ico 1 (u + 1) = insert 1 (Finset.Ico 2 (u + 1)) := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit0, hsplit1, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
  have hu_cast : ((u.choose 1 : ℕ) : R) = 1 := by
    rw [Nat.choose_one_right]
    change ((u : ℕ) : R) = 1
    rw [← map_natCast C u]
    have hmod : ((u : ℕ) : ZMod 2) = 1 := bit_one hu
    rw [hmod, map_one]
  rw [hu_cast, one_mul, pow_one, ← pow_mul]
  have hlead_ne : X ^ (d * (u - 1)) * L ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Polynomial.X_ne_zero (R := ZMod 2))) hL_ne
  have hlead_deg : (X ^ (d * (u - 1)) * L).natDegree = d * (u - 1) + L.natDegree := by
    rw [Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_ne_zero (R := ZMod 2))) hL_ne,
      Polynomial.natDegree_X_pow]
  -- Every term with t >= 2 has strictly smaller degree than d*(u-1) + L.natDegree
  have hrest_lt : ∀ t ∈ Finset.Ico 2 (u + 1),
      ((u.choose t : R) * (X ^ d) ^ (u - t) * L ^ t).natDegree < d * (u - 1) + L.natDegree := by
    intro t ht
    have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
    have htu : t ≤ u := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp ht).2
    calc
      ((u.choose t : R) * (X ^ d) ^ (u - t) * L ^ t).natDegree
          ≤ ((u.choose t : R) * (X ^ d) ^ (u - t)).natDegree + (L ^ t).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ (u.choose t : R).natDegree + ((X ^ d) ^ (u - t)).natDegree + t * L.natDegree := by
            have h1 : ((u.choose t : R) * (X ^ d) ^ (u - t)).natDegree ≤
                (u.choose t : R).natDegree + ((X ^ d) ^ (u - t)).natDegree :=
              Polynomial.natDegree_mul_le
            have h2 : (L ^ t).natDegree ≤ t * L.natDegree := Polynomial.natDegree_pow_le
            omega
      _ ≤ 0 + d * (u - t) + t * L.natDegree := by
            have hc : (u.choose t : R).natDegree = 0 := Polynomial.natDegree_natCast (u.choose t)
            have hx : ((X ^ d : R) ^ (u - t)).natDegree = d * (u - t) := by
              rw [← pow_mul]; exact Polynomial.natDegree_X_pow (R := ZMod 2) (d * (u - t))
            rw [hc, hx]
      _ < d * (u - 1) + L.natDegree := by
            have hstep : d * (u - t) + d * (t - 1) = d * (u - 1) := by
              rw [← Nat.mul_add]; congr 1; omega
            have hstep2 : L.natDegree + (t - 1) * L.natDegree = t * L.natDegree := by
              calc
                L.natDegree + (t - 1) * L.natDegree
                    = 1 * L.natDegree + (t - 1) * L.natDegree := by ring
                _ = (1 + (t - 1)) * L.natDegree := by rw [← Nat.add_mul]
                _ = t * L.natDegree := by congr 1; omega
            have hstrict : (t - 1) * L.natDegree < (t - 1) * d :=
              Nat.mul_lt_mul_of_pos_left hL_lt (by omega)
            have hcomm : (t - 1) * d = d * (t - 1) := Nat.mul_comm _ _
            omega
  have hpos_deg : 0 < d * (u - 1) + L.natDegree := by
    have : 0 < d * (u - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hsum_lt : (∑ t ∈ Finset.Ico 2 (u + 1),
      (u.choose t : R) * (X ^ d) ^ (u - t) * L ^ t).natDegree < d * (u - 1) + L.natDegree := by
    have hle : (∑ t ∈ Finset.Ico 2 (u + 1),
        (u.choose t : R) * (X ^ d) ^ (u - t) * L ^ t).natDegree ≤ d * (u - 1) + L.natDegree - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le (Finset.Ico 2 (u + 1))
        (fun t => (u.choose t : R) * (X ^ d) ^ (u - t) * L ^ t)
        (fun t ht => by have := hrest_lt t ht; omega)
    omega
  have hdeg : (X ^ (d * (u - 1)) * L +
      ∑ t ∈ Finset.Ico 2 (u + 1), (u.choose t : R) * (X ^ d) ^ (u - t) * L ^ t).natDegree =
      d * (u - 1) + L.natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hlead_deg]; exact hsum_lt), hlead_deg]
  have hne : X ^ (d * (u - 1)) * L +
      ∑ t ∈ Finset.Ico 2 (u + 1), (u.choose t : R) * (X ^ d) ^ (u - t) * L ^ t ≠ 0 := by
    intro heq
    have hneg : ∑ t ∈ Finset.Ico 2 (u + 1), (u.choose t : R) * (X ^ d) ^ (u - t) * L ^ t =
        X ^ (d * (u - 1)) * L := by
      calc
        ∑ t ∈ Finset.Ico 2 (u + 1), (u.choose t : R) * (X ^ d) ^ (u - t) * L ^ t
            = X ^ (d * (u - 1)) * L + (X ^ (d * (u - 1)) * L +
                ∑ t ∈ Finset.Ico 2 (u + 1), (u.choose t : R) * (X ^ d) ^ (u - t) * L ^ t) := by
              rw [← add_assoc, char_two_add_self, zero_add]
        _ = X ^ (d * (u - 1)) * L := by rw [heq, add_zero]
    rw [hneg, hlead_deg] at hsum_lt
    omega
  exact ⟨hne, hdeg⟩

lemma deg_X_pow_add_M_pow_odd_clean {d : ℕ} {L : R} (hL_ne : L ≠ 0) (hL_lt : L.natDegree < d)
    {u : ℕ} (hu : u % 2 = 1) :
    (X ^ d + L) ^ u + X ^ (d * u) ≠ 0 ∧
      ((X ^ d + L) ^ u + X ^ (d * u)).natDegree = d * (u - 1) + L.natDegree := by
  by_cases hu1 : u = 1
  · subst hu1
    simp only [pow_one, mul_one, Nat.sub_self, mul_zero, zero_add]
    have heq : X ^ d + L + X ^ d = L := by
      calc
        X ^ d + L + X ^ d = (X ^ d + X ^ d) + L := by ring
        _ = L := by rw [char_two_add_self, zero_add]
    rw [heq]
    exact ⟨hL_ne, rfl⟩
  · -- Here u >= 3, so d*(u-1) + L.natDegree > 0!
    exact deg_X_pow_add_M_pow_odd hL_ne hL_lt hu (by omega)

lemma oddCnt_shift_cycle {m n p : ℕ} (hp : 0 < p) (hcyc : (CLG m)^[p] n = n) (i0 : ℕ) :
    oddCnt m ((CLG m)^[i0] n) p = oddCnt m n p := by
  unfold oddCnt
  -- Bijection on ZMod p / Finset.range p via r ↦ (r + i0) % p
  refine Finset.card_bij (fun r _ => (r + i0) % p) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨Nat.mod_lt _ hp, ?_⟩
    have hmod : ∀ t, (CLG m)^[t] n = (CLG m)^[t % p] n := by
      intro t
      have hdiv : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
      conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
      have hmul : ∀ q, (CLG m)^[p * q] n = n := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hcyc, ih]
      rw [hmul]
    rw [← hmod (r + i0), Function.iterate_add_apply]
    exact hr.2
  · intro r1 hr1 r2 hr2 heq
    have h1 : r1 < p := (Finset.mem_range.mp (Finset.mem_filter.mp hr1).1)
    have h2 : r2 < p := (Finset.mem_range.mp (Finset.mem_filter.mp hr2).1)
    have hme : r1 + i0 ≡ r2 + i0 [MOD p] := heq
    have hme' : r1 ≡ r2 [MOD p] := Nat.ModEq.add_right_cancel' i0 hme
    change r1 % p = r2 % p at hme'
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hme'
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    let r := (b + p - i0 % p) % p
    have hri : (r + i0) % p = b := by
      dsimp only [r]
      have hi : i0 % p < p := Nat.mod_lt i0 hp
      calc
        ((b + p - i0 % p) % p + i0) % p = ((b + p - i0 % p) % p + i0 % p) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (b + p - i0 % p + i0 % p) % p := by rw [Nat.mod_add_mod]
        _ = (b + p) % p := by rw [Nat.sub_add_cancel (by omega)]
        _ = b % p := Nat.add_mod_right b p
        _ = b := Nat.mod_eq_of_lt hb.1
    refine ⟨r, ?_, hri⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hp, ?_⟩
    have hmod : ∀ t, (CLG m)^[t] n = (CLG m)^[t % p] n := by
      intro t
      have hdiv : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
      conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
      have hmul : ∀ q, (CLG m)^[p * q] n = n := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hcyc, ih]
      rw [hmul]
    rw [← Function.iterate_add_apply, hmod (r + i0), hri]
    exact hb.2

end Collatz.P.S0365Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux Collatz.P.S0365Aux in
theorem Collatz.P.S0365 : Collatz.S.S0365 := by
  intro m n p j u hm hm5 hn hp hcyc ha hu
  -- Pick i0 < p minimizing Nat.log 2 ((CLG m)^[i] n)
  have hne_range : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
  obtain ⟨i0, hi0_mem, hi0_min⟩ :=
    Finset.exists_min_image (Finset.range p) (fun i => (poly ((CLG m)^[i] n)).natDegree) hne_range
  have hi0 : i0 < p := Finset.mem_range.mp hi0_mem
  set y := (CLG m)^[i0] n with hy_def
  have hy_pos : 0 < y := (CLG_iter_deg hm hm5 n hn i0).1
  have hy_cyc : (CLG m)^[p] y = y := by
    rw [hy_def, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hcyc]
  have hy_min : ∀ t : ℕ, (poly y).natDegree ≤ (poly ((CLG m)^[t] y)).natDegree := by
    intro t
    have hmod : ∀ s, (CLG m)^[s] n = (CLG m)^[s % p] n := by
      intro s
      have hdiv : s = p * (s / p) + s % p := (Nat.div_add_mod s p).symm
      conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
      have hmul : ∀ q, (CLG m)^[p * q] n = n := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hcyc, ih]
      rw [hmul]
    rw [hy_def, ← Function.iterate_add_apply, hmod (t + i0)]
    exact hi0_min ((t + i0) % p) (Finset.mem_range.mpr (Nat.mod_lt _ hp))
  have ha_y : oddCnt m y p = 2 ^ j * u := by
    rw [hy_def, oddCnt_shift_cycle hp hcyc i0]
    exact ha
  set d := Nat.log 2 m with hd_def
  have hd_eq : (poly m).natDegree = d := poly_natDegree_eq_log m (by omega)
  have hp_eq : p = d * (2 ^ j * u) := by
    have h := (CLG_iter_deg hm hm5 y hy_pos p).2
    rw [hy_cyc, hd_eq, ha_y] at h
    omega
  -- Cycle equation for Z m (poly y)
  have hZ_eq := iter_Z_eq hm y p
  rw [hy_cyc, ha_y] at hZ_eq
  -- Rearrange to (X^p + M^a) * Z = sum
  have hmain : (X ^ p + (poly m) ^ (2 ^ j * u)) * Z m (poly y) =
      ∑ r ∈ (Finset.range p).filter (fun i => (CLG m)^[i] y % 2 = 0),
        (poly m) ^ (2 ^ j * u - oddCnt m y r) * X ^ r * (X + 1) := by
    calc
      (X ^ p + (poly m) ^ (2 ^ j * u)) * Z m (poly y)
          = X ^ p * Z m (poly y) + (poly m) ^ (2 ^ j * u) * Z m (poly y) := by ring
      _ = ((poly m) ^ (2 ^ j * u) * Z m (poly y) +
            ∑ r ∈ (Finset.range p).filter (fun i => (CLG m)^[i] y % 2 = 0),
              (poly m) ^ (2 ^ j * u - oddCnt m y r) * X ^ r * (X + 1)) +
            (poly m) ^ (2 ^ j * u) * Z m (poly y) := by rw [hZ_eq]
      _ = ((poly m) ^ (2 ^ j * u) * Z m (poly y) + (poly m) ^ (2 ^ j * u) * Z m (poly y)) +
            ∑ r ∈ (Finset.range p).filter (fun i => (CLG m)^[i] y % 2 = 0),
              (poly m) ^ (2 ^ j * u - oddCnt m y r) * X ^ r * (X + 1) := by ring
      _ = ∑ r ∈ (Finset.range p).filter (fun i => (CLG m)^[i] y % 2 = 0),
            (poly m) ^ (2 ^ j * u - oddCnt m y r) * X ^ r * (X + 1) := by
            rw [char_two_add_self, zero_add]
  -- Bound RHS degree by p
  have hrhs_le : (∑ r ∈ (Finset.range p).filter (fun i => (CLG m)^[i] y % 2 = 0),
      (poly m) ^ (2 ^ j * u - oddCnt m y r) * X ^ r * (X + 1)).natDegree ≤ p := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro r hr
    have hre : (CLG m)^[r] y % 2 = 0 := (Finset.mem_filter.mp hr).2
    have hcnt_r1 : oddCnt m y (r + 1) = oddCnt m y r := by
      unfold oddCnt
      rw [Finset.range_add_one, Finset.filter_insert]
      have hne : ¬ ((CLG m)^[r] y % 2 = 1) := by omega
      simp [hne]
    have hdeg_r1 := (CLG_iter_deg hm hm5 y hy_pos (r + 1)).2
    have hmin_r1 := hy_min (r + 1)
    rw [hd_eq, hcnt_r1] at hdeg_r1
    have hr1_le : r + 1 ≤ d * oddCnt m y r := by omega
    have hcnt_le : oddCnt m y r ≤ 2 ^ j * u := by
      rw [← ha_y]
      have hrl : r < p := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      unfold oddCnt
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
    have hX1 : (X + 1 : R).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le (X : R) 1).trans (by simp)
    calc
      ((poly m) ^ (2 ^ j * u - oddCnt m y r) * X ^ r * (X + 1)).natDegree
          ≤ ((poly m) ^ (2 ^ j * u - oddCnt m y r) * X ^ r).natDegree + (X + 1 : R).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ ((poly m) ^ (2 ^ j * u - oddCnt m y r)).natDegree + (X ^ r : R).natDegree + 1 := by
            have := Polynomial.natDegree_mul_le (p := (poly m) ^ (2 ^ j * u - oddCnt m y r)) (q := (X ^ r : R))
            omega
      _ ≤ (2 ^ j * u - oddCnt m y r) * d + r + 1 := by
            have h1 : ((poly m) ^ (2 ^ j * u - oddCnt m y r)).natDegree ≤
                (2 ^ j * u - oddCnt m y r) * (poly m).natDegree := Polynomial.natDegree_pow_le
            rw [hd_eq] at h1
            rw [Polynomial.natDegree_X_pow]
            omega
      _ = d * (2 ^ j * u) - d * oddCnt m y r + r + 1 := by
            rw [Nat.mul_comm, Nat.mul_sub]
      _ ≤ p := by
            rw [hp_eq]
            have : d * oddCnt m y r ≤ d * (2 ^ j * u) := Nat.mul_le_mul_left d hcnt_le
            omega
  -- Compute LHS degree exactly!
  set l := m - 2 ^ d with hl_def
  have h2d_le : 2 ^ d ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : m < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hd_ge2 : 2 ≤ d := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ m)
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
    rw [hp_eq, hm_poly, add_pow_two_pow, ← pow_mul, ← pow_mul]
    rw [add_comm]
    congr 2 <;> ring
  have hden_ne : X ^ p + (poly m) ^ (2 ^ j * u) ≠ 0 := by
    rw [hden_eq]; exact pow_ne_zero _ hodd_ne
  have hden_deg : (X ^ p + (poly m) ^ (2 ^ j * u)).natDegree =
      2 ^ j * (d * (u - 1) + Nat.log 2 l) := by
    rw [hden_eq, Polynomial.natDegree_pow, hodd_deg, hL_deg]
  obtain ⟨hZ_ne, hZ_deg⟩ := deg_Z hm5 hy_pos
  have hlhs_deg : ((X ^ p + (poly m) ^ (2 ^ j * u)) * Z m (poly y)).natDegree =
      2 ^ j * (d * (u - 1) + Nat.log 2 l) + (d + Nat.log 2 y) := by
    rw [Polynomial.natDegree_mul hden_ne hZ_ne, hden_deg, hZ_deg, hd_eq,
      poly_natDegree_eq_log y hy_pos]
  rw [← hmain, hlhs_deg] at hrhs_le
  -- Now algebra: 2^j * (d*(u-1) + log l) + (d + log y) <= d * (2^j * u)
  -- implies log y + d <= 2^j * (d - log l)
  refine ⟨i0, hi0, ?_⟩
  change Nat.log 2 y + d ≤ 2 ^ j * (d - Nat.log 2 l)
  rw [hp_eq] at hrhs_le
  have hlogl_le : Nat.log 2 l ≤ d := by omega
  have hstep : 2 ^ j * (d * (u - 1) + Nat.log 2 l) + 2 ^ j * (d - Nat.log 2 l) = d * (2 ^ j * u) := by
    have hu1 : 1 ≤ u := by omega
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
  omega
