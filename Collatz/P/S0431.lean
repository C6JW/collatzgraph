import Collatz.S.S0431

namespace Collatz.P.S0431Aux

open Collatz Collatz.D

private lemma exists_pow_gt (a b : ℕ) (ha : 2 ≤ a) : ∃ n : ℕ, b < a ^ n := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [pow_succ]
    have h1 : 1 ≤ a ^ n := Nat.one_le_pow _ _ (by omega)
    nlinarith

private lemma nine_pow_bracket (u : ℕ) : ∃ v : ℕ, 9 ^ v ≤ 4 ^ u ∧ 4 ^ u < 9 ^ (v + 1) := by
  have hex : ∃ w : ℕ, 4 ^ u < 9 ^ w := exists_pow_gt 9 (4 ^ u) (by decide)
  classical
  let w := Nat.find hex
  have hw : 4 ^ u < 9 ^ w := Nat.find_spec hex
  have hw_pos : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    rw [hw0, pow_zero] at hw
    have : 1 ≤ 4 ^ u := Nat.one_le_pow _ _ (by decide)
    omega
  refine ⟨w - 1, ?_, ?_⟩
  · have hlt : w - 1 < w := by omega
    have hnot : ¬ (4 ^ u < 9 ^ (w - 1)) := Nat.find_min hex hlt
    omega
  · have : w - 1 + 1 = w := by omega
    rw [this]
    exact hw

private lemma exists_pow_ratio_lt {a b : ℕ} (_ha : 0 < a) (h : a < b) (K : ℕ) :
    ∃ t : ℕ, K * a ^ t ≤ b ^ t := by
  have hstep : ∀ t : ℕ, a ^ t + t * a ^ (t - 1) ≤ (a + 1) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      cases t with
      | zero => simp
      | succ t =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        rw [pow_succ (a + 1), pow_succ a]
        have h1 : (a ^ (t + 1) + (t + 1) * a ^ t) * (a + 1) ≤ (a + 1) ^ (t + 1) * (a + 1) :=
          Nat.mul_le_mul_right (a + 1) ih
        have hring : (a ^ (t + 1) + (t + 1) * a ^ t) * (a + 1) =
            a ^ (t + 1) * a + (t + 1 + 1) * a ^ (t + 1) + (t + 1) * a ^ t := by
          rw [pow_succ a t]; ring
        omega
  refine ⟨K * a + 1, ?_⟩
  have hle : a + 1 ≤ b := h
  have hpow : (a + 1) ^ (K * a + 1) ≤ b ^ (K * a + 1) := Nat.pow_le_pow_left hle _
  have hs := hstep (K * a + 1)
  simp only [Nat.add_sub_cancel] at hs
  have hmul : K * a ^ (K * a + 1) ≤ a ^ (K * a + 1) + (K * a + 1) * a ^ (K * a) := by
    have h1 : K * a ^ (K * a + 1) = (K * a) * a ^ (K * a) := by rw [pow_succ]; ring
    have h2 : (K * a) * a ^ (K * a) ≤ (K * a + 1) * a ^ (K * a) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  exact le_trans hmul (le_trans hs hpow)

private lemma four_pow_ne_nine_pow (x y : ℕ) (hx : 0 < x) : 4 ^ x ≠ 9 ^ y := by
  intro heq
  have heven : 4 ^ x % 2 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
    rw [pow_succ]; omega
  have hodd : 9 ^ y % 2 = 1 := by
    clear heq heven hx
    induction y with
    | zero => decide
    | succ y ih => rw [pow_succ, Nat.mul_mod, ih]
  omega

private lemma pigeonhole_4_9 (M : ℕ) (hM : 640 ≤ M) :
    ∃ u0 v0 : ℕ, 0 < u0 ∧
      M * 4 ^ u0 ≤ (M + 8) * 9 ^ v0 ∧
      (M - 8) * 9 ^ v0 ≤ M * 4 ^ u0 := by
  classical
  let v : ℕ → ℕ := fun u => Classical.choose (nine_pow_bracket u)
  have hv_lo : ∀ u, 9 ^ (v u) ≤ 4 ^ u := fun u => (Classical.choose_spec (nine_pow_bracket u)).1
  have hv_hi : ∀ u, 4 ^ u < 9 ^ (v u + 1) := fun u => (Classical.choose_spec (nine_pow_bracket u)).2
  let bucket : ℕ → ℕ := fun u => (M * (4 ^ u - 9 ^ (v u))) / (8 * 9 ^ (v u))
  have hbucket_lt : ∀ u ∈ Finset.range (M + 1), bucket u ∈ Finset.range M := by
    intro u _
    rw [Finset.mem_range]
    dsimp only [bucket]
    apply Nat.div_lt_of_lt_mul
    have hhi := hv_hi u
    have hlo := hv_lo u
    rw [pow_succ] at hhi
    have hdiff : 4 ^ u - 9 ^ (v u) < 8 * 9 ^ (v u) := by omega
    have hmul : M * (4 ^ u - 9 ^ (v u)) < M * (8 * 9 ^ (v u)) :=
      Nat.mul_lt_mul_of_pos_left hdiff (by omega)
    calc
      M * (4 ^ u - 9 ^ (v u)) < M * (8 * 9 ^ (v u)) := hmul
      _ = 8 * 9 ^ (v u) * M := by ring
  have hcard : (Finset.range M).card < (Finset.range (M + 1)).card := by simp
  obtain ⟨u1, hu1, u2, hu2, hne, hbeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hbucket_lt
  have hpair : ∃ a b : ℕ, a < b ∧ bucket a = bucket b := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨u1, u2, hlt, hbeq⟩
    · exact ⟨u2, u1, hgt, hbeq.symm⟩
  obtain ⟨a, b, hab, hbe⟩ := hpair
  have hdiv_bound : ∀ u,
      bucket u * (8 * 9 ^ (v u)) ≤ M * (4 ^ u - 9 ^ (v u)) ∧
      M * (4 ^ u - 9 ^ (v u)) < (bucket u + 1) * (8 * 9 ^ (v u)) := by
    intro u
    have hpos : 0 < 8 * 9 ^ (v u) := by positivity
    refine ⟨?_, ?_⟩
    · rw [mul_comm]
      exact Nat.mul_div_le _ _
    · have hlt := Nat.lt_mul_div_succ (M * (4 ^ u - 9 ^ (v u))) hpos
      calc
        M * (4 ^ u - 9 ^ (v u)) < (8 * 9 ^ (v u)) * (bucket u + 1) := hlt
        _ = (bucket u + 1) * (8 * 9 ^ (v u)) := by ring
  have hba := hdiv_bound a
  have hbb := hdiv_bound b
  rw [hbe] at hba
  set D := bucket b
  have hlo_a := hv_lo a
  have hlo_b := hv_lo b
  have hva_le_vb : v a ≤ v b := by
    by_contra hlt
    push Not at hlt
    have h1 : 9 ^ (v b + 1) ≤ 9 ^ (v a) := Nat.pow_le_pow_right (by decide) hlt
    have h2 : 4 ^ a ≤ 4 ^ b := Nat.pow_le_pow_right (by decide) (le_of_lt hab)
    have h3 := hv_hi b
    omega
  set u0 := b - a
  set v0 := v b - v a
  have hu0_pos : 0 < u0 := by omega
  have hb_eq : b = a + u0 := by omega
  have hvb_eq : v b = v a + v0 := by omega
  refine ⟨u0, v0, hu0_pos, ?_, ?_⟩
  · have hmul_b : M * (4 ^ b - 9 ^ (v b)) * 9 ^ (v a) <
        (D + 1) * (8 * 9 ^ (v b)) * 9 ^ (v a) :=
      Nat.mul_lt_mul_of_pos_right hbb.2 (by positivity)
    have hmul_a : D * (8 * 9 ^ (v a)) * 9 ^ (v b) ≤
        M * (4 ^ a - 9 ^ (v a)) * 9 ^ (v b) :=
      Nat.mul_le_mul_right _ hba.1
    have hcomb : M * (4 ^ b * 9 ^ (v a)) ≤
        M * (4 ^ a * 9 ^ (v b)) + 8 * (9 ^ (v b) * 9 ^ (v a)) := by
      have heq1 : (D + 1) * (8 * 9 ^ (v b)) * 9 ^ (v a) =
          D * (8 * 9 ^ (v a)) * 9 ^ (v b) + 8 * (9 ^ (v b) * 9 ^ (v a)) := by ring
      have heq2 : M * (4 ^ b - 9 ^ (v b)) * 9 ^ (v a) + M * (9 ^ (v b) * 9 ^ (v a)) =
          M * (4 ^ b * 9 ^ (v a)) := by zify [hlo_b]; ring
      have heq3 : M * (4 ^ a - 9 ^ (v a)) * 9 ^ (v b) + M * (9 ^ (v b) * 9 ^ (v a)) =
          M * (4 ^ a * 9 ^ (v b)) := by zify [hlo_a]; ring
      omega
    have hcomb2 : M * 4 ^ u0 * (4 ^ a * 9 ^ (v a)) ≤
        (M + 8) * 9 ^ v0 * (4 ^ a * 9 ^ (v a)) := by
      have hl : M * 4 ^ u0 * (4 ^ a * 9 ^ (v a)) = M * (4 ^ b * 9 ^ (v a)) := by
        rw [hb_eq, pow_add]; ring
      have hr : (M + 8) * 9 ^ v0 * (4 ^ a * 9 ^ (v a)) =
          M * (4 ^ a * 9 ^ (v b)) + 8 * (4 ^ a * 9 ^ (v b)) := by
        rw [hvb_eq, pow_add]; ring
      have h8le : 8 * (9 ^ (v b) * 9 ^ (v a)) ≤ 8 * (4 ^ a * 9 ^ (v b)) := by
        have : 9 ^ (v b) * 9 ^ (v a) ≤ 4 ^ a * 9 ^ (v b) := by
          rw [mul_comm (9 ^ (v b))]
          exact Nat.mul_le_mul_right _ hlo_a
        omega
      rw [hl, hr]
      omega
    exact Nat.le_of_mul_le_mul_right hcomb2 (by positivity)
  · have hmul_a : M * (4 ^ a - 9 ^ (v a)) * 9 ^ (v b) <
        (D + 1) * (8 * 9 ^ (v a)) * 9 ^ (v b) :=
      Nat.mul_lt_mul_of_pos_right hba.2 (by positivity)
    have hmul_b : D * (8 * 9 ^ (v b)) * 9 ^ (v a) ≤
        M * (4 ^ b - 9 ^ (v b)) * 9 ^ (v a) :=
      Nat.mul_le_mul_right _ hbb.1
    have hcomb : M * (4 ^ a * 9 ^ (v b)) ≤
        M * (4 ^ b * 9 ^ (v a)) + 8 * (9 ^ (v a) * 9 ^ (v b)) := by
      have heq1 : (D + 1) * (8 * 9 ^ (v a)) * 9 ^ (v b) =
          D * (8 * 9 ^ (v b)) * 9 ^ (v a) + 8 * (9 ^ (v a) * 9 ^ (v b)) := by ring
      have heq2 : M * (4 ^ b - 9 ^ (v b)) * 9 ^ (v a) + M * (9 ^ (v b) * 9 ^ (v a)) =
          M * (4 ^ b * 9 ^ (v a)) := by zify [hlo_b]; ring
      have heq3 : M * (4 ^ a - 9 ^ (v a)) * 9 ^ (v b) + M * (9 ^ (v b) * 9 ^ (v a)) =
          M * (4 ^ a * 9 ^ (v b)) := by zify [hlo_a]; ring
      omega
    have hcomb2 : M * 9 ^ v0 * (4 ^ a * 9 ^ (v a)) ≤
        (M * 4 ^ u0 + 8 * 9 ^ v0) * (4 ^ a * 9 ^ (v a)) := by
      have hl : M * 9 ^ v0 * (4 ^ a * 9 ^ (v a)) = M * (4 ^ a * 9 ^ (v b)) := by
        rw [hvb_eq, pow_add]; ring
      have hr : (M * 4 ^ u0 + 8 * 9 ^ v0) * (4 ^ a * 9 ^ (v a)) =
          M * (4 ^ b * 9 ^ (v a)) + 8 * (4 ^ a * 9 ^ (v b)) := by
        rw [hvb_eq, hb_eq, pow_add, pow_add]; ring
      have h8le : 8 * (9 ^ (v a) * 9 ^ (v b)) ≤ 8 * (4 ^ a * 9 ^ (v b)) := by
        have : 9 ^ (v a) * 9 ^ (v b) ≤ 4 ^ a * 9 ^ (v b) :=
          Nat.mul_le_mul_right _ hlo_a
        omega
      rw [hl, hr]
      omega
    have hdiff2 : M * 9 ^ v0 ≤ M * 4 ^ u0 + 8 * 9 ^ v0 :=
      Nat.le_of_mul_le_mul_right hcomb2 (by positivity)
    have hsub : (M - 8) * 9 ^ v0 + 8 * 9 ^ v0 = M * 9 ^ v0 := by
      zify [show 8 ≤ M by omega]; ring
    omega

private lemma extract_UV (M : ℕ) (hM : 640 ≤ M) :
    ∃ U V : ℕ, 1 ≤ U ∧ 1 ≤ V ∧ 9 ^ V < 4 ^ U ∧ (M - 8) * 4 ^ U ≤ M * 9 ^ V := by
  classical
  obtain ⟨u0, v0, hu0_pos, hdiff1, hstep1⟩ := pigeonhole_4_9 M hM
  rcases lt_or_gt_of_ne (four_pow_ne_nine_pow u0 v0 hu0_pos) with hlt | hgt
  · -- Case 4^u0 < 9^v0
    have hv0_ge2 : 2 ≤ v0 := by
      by_contra hle
      have hv01 : v0 = 0 ∨ v0 = 1 := by omega
      rcases hv01 with hv0z | hv01
      · rw [hv0z, pow_zero] at hlt
        have : 4 ≤ 4 ^ u0 := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu0_pos.ne'
          rw [pow_succ]; have : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by decide); omega
        omega
      · rw [hv01, pow_one] at hlt
        have hu1' : u0 = 1 := by
          by_contra hne1
          have h2 : 2 ≤ u0 := by omega
          have : 16 ≤ 4 ^ u0 := le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_right (by decide) h2)
          omega
        rw [hv01, hu1', pow_one, pow_one] at hstep1
        omega
    have hex_t : ∃ t : ℕ, 9 * (4 ^ u0) ^ t ≤ (9 ^ v0) ^ t :=
      exists_pow_ratio_lt (by positivity) hlt 9
    let t := Nat.find hex_t
    have ht_spec : 9 * (4 ^ u0) ^ t ≤ (9 ^ v0) ^ t := Nat.find_spec hex_t
    have ht_ge2 : 2 ≤ t := by
      by_contra hlt2
      have ht01 : t = 0 ∨ t = 1 := by omega
      rcases ht01 with ht0 | ht1
      · rw [ht0, pow_zero, pow_zero] at ht_spec; omega
      · rw [ht1, pow_one, pow_one] at ht_spec
        have h2 : 9 * (M - 8) * 9 ^ v0 ≤ M * (9 * 4 ^ u0) := by
          calc
            9 * (M - 8) * 9 ^ v0 = 9 * ((M - 8) * 9 ^ v0) := by ring
            _ ≤ 9 * (M * 4 ^ u0) := Nat.mul_le_mul_left 9 hstep1
            _ = M * (9 * 4 ^ u0) := by ring
        have h3 : M * (9 * 4 ^ u0) ≤ M * 9 ^ v0 := Nat.mul_le_mul_left M ht_spec
        have h4 : 9 * (M - 8) ≤ M := Nat.le_of_mul_le_mul_right (le_trans h2 h3) (by positivity)
        omega
    set s := t - 1
    have hs_pos : 1 ≤ s := by omega
    have hs_gt : (9 ^ v0) ^ s < 9 * (4 ^ u0) ^ s := by
      have hnot := Nat.find_min hex_t (show s < t by omega)
      omega
    have ht_eq : t = s + 1 := by omega
    rw [ht_eq, pow_succ, pow_succ] at ht_spec
    have hsv_ge2 : 2 ≤ s * v0 := by nlinarith
    set W := s * v0 - 1
    have hW_eq : s * v0 = W + 1 := by omega
    refine ⟨s * u0, W, Nat.mul_pos hs_pos hu0_pos, by omega, ?_, ?_⟩
    · rw [← pow_mul, ← pow_mul, mul_comm u0 s, mul_comm v0 s] at hs_gt
      have hs_gt' : 9 * 9 ^ W < 9 * 4 ^ (s * u0) := by
        have : 9 * 9 ^ W = 9 ^ (s * v0) := by rw [hW_eq, pow_succ, mul_comm]
        rw [this]; exact hs_gt
      exact Nat.lt_of_mul_lt_mul_left hs_gt'
    · rw [← pow_mul, ← pow_mul, mul_comm u0 s, mul_comm v0 s] at ht_spec
      have hstep3 : 4 ^ (s * u0) * 4 ^ u0 ≤ 9 ^ W * 9 ^ v0 := by
        have h9 : 9 * (4 ^ (s * u0) * 4 ^ u0) ≤ 9 * (9 ^ W * 9 ^ v0) := by
          have h9eq : 9 * (9 ^ W * 9 ^ v0) = 9 ^ (s * v0) * 9 ^ v0 := by
            rw [hW_eq, pow_succ]; ring
          rw [h9eq]
          exact ht_spec
        exact Nat.le_of_mul_le_mul_left h9 (by decide)
      have hstep4 : (M - 8) * 4 ^ (s * u0) * 9 ^ v0 ≤ M * 9 ^ W * 9 ^ v0 := by
        calc
          (M - 8) * 4 ^ (s * u0) * 9 ^ v0 = 4 ^ (s * u0) * ((M - 8) * 9 ^ v0) := by ring
          _ ≤ 4 ^ (s * u0) * (M * 4 ^ u0) := Nat.mul_le_mul_left _ hstep1
          _ = M * (4 ^ (s * u0) * 4 ^ u0) := by ring
          _ ≤ M * (9 ^ W * 9 ^ v0) := Nat.mul_le_mul_left M hstep3
          _ = M * 9 ^ W * 9 ^ v0 := by ring
      exact Nat.le_of_mul_le_mul_right hstep4 (by positivity)
  · -- Case 9^v0 < 4^u0
    have hv0_pos : 1 ≤ v0 := by
      by_contra h0
      have hvz : v0 = 0 := by omega
      rw [hvz, pow_zero, mul_one] at hdiff1
      have h4 : 4 ≤ 4 ^ u0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu0_pos.ne'
        rw [pow_succ]; have : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by decide); omega
      have hM4 : M * 4 ≤ M * 4 ^ u0 := Nat.mul_le_mul_left M h4
      omega
    refine ⟨u0, v0, hu0_pos, hv0_pos, hgt, ?_⟩
    have h1 : (M - 8) * (M + 8) ≤ M * M := by
      zify [show 8 ≤ M by omega]; nlinarith
    have h2 : (M - 8) * (M * 4 ^ u0) ≤ M * (M * 9 ^ v0) := by
      calc
        (M - 8) * (M * 4 ^ u0) ≤ (M - 8) * ((M + 8) * 9 ^ v0) := Nat.mul_le_mul_left _ hdiff1
        _ = ((M - 8) * (M + 8)) * 9 ^ v0 := by ring
        _ ≤ (M * M) * 9 ^ v0 := Nat.mul_le_mul_right _ h1
        _ = M * (M * 9 ^ v0) := by ring
    have h3 : M * ((M - 8) * 4 ^ u0) ≤ M * (M * 9 ^ v0) := by
      have : M * ((M - 8) * 4 ^ u0) = (M - 8) * (M * 4 ^ u0) := by ring
      rw [this]; exact h2
    exact Nat.le_of_mul_le_mul_left h3 (by omega)

private lemma exists_close_even_exponents (C : ℕ) (hC : 10 ≤ C) :
    ∃ p q : ℕ, 6 ≤ p ∧ 6 ≤ q ∧ p % 2 = 0 ∧ q % 2 = 0 ∧
      3 ^ q < 2 ^ p ∧ C * (2 ^ p - 3 ^ q) < 3 ^ q := by
  set M := 64 * C
  obtain ⟨U, V, hU, hV, hltUV, hbdUV⟩ := extract_UV M (by omega)
  have hL : 3 ^ (6 * V) = (9 ^ V) ^ 3 := by
    rw [← pow_mul, show 9 = 3 ^ 2 by decide, ← pow_mul]; ring_nf
  have hR : 2 ^ (6 * U) = (4 ^ U) ^ 3 := by
    rw [← pow_mul, show 4 = 2 ^ 2 by decide, ← pow_mul]; ring_nf
  have h36 : 3 ^ (6 * V) < 2 ^ (6 * U) := by
    rw [hL, hR]
    exact Nat.pow_lt_pow_left hltUV (by decide)
  refine ⟨6 * U, 6 * V, by omega, by omega, by omega, by omega, h36, ?_⟩
  set K := M - 8
  have hM_eq : M = K + 8 := by omega
  have hK_ge : 63 * C ≤ K := by omega
  have hcube : K ^ 3 * 2 ^ (6 * U) ≤ M ^ 3 * 3 ^ (6 * V) := by
    have h1 : (K * 4 ^ U) ^ 3 ≤ (M * 9 ^ V) ^ 3 := Nat.pow_le_pow_left hbdUV 3
    rw [mul_pow, mul_pow, ← hL, ← hR] at h1
    exact h1
  have hsub : M ^ 3 - K ^ 3 = 24 * K ^ 2 + 192 * K + 512 := by
    rw [hM_eq]
    have : (K + 8) ^ 3 = K ^ 3 + (24 * K ^ 2 + 192 * K + 512) := by ring
    omega
  have hMc : C * (M ^ 3 - K ^ 3) < K ^ 3 := by
    rw [hsub]
    nlinarith
  have hmul_sub : K ^ 3 * (2 ^ (6 * U) - 3 ^ (6 * V)) ≤
      (M ^ 3 - K ^ 3) * 3 ^ (6 * V) := by
    have hle2 : K ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left (by omega) 3
    zify [le_of_lt h36, hle2]
    nlinarith
  have hstrict : K ^ 3 * (C * (2 ^ (6 * U) - 3 ^ (6 * V))) <
      K ^ 3 * 3 ^ (6 * V) := by
    calc
      K ^ 3 * (C * (2 ^ (6 * U) - 3 ^ (6 * V)))
          = C * (K ^ 3 * (2 ^ (6 * U) - 3 ^ (6 * V))) := by ring
      _ ≤ C * ((M ^ 3 - K ^ 3) * 3 ^ (6 * V)) := Nat.mul_le_mul_left C hmul_sub
      _ = (C * (M ^ 3 - K ^ 3)) * 3 ^ (6 * V) := by ring
      _ < K ^ 3 * 3 ^ (6 * V) := Nat.mul_lt_mul_of_pos_right hMc (by positivity)
  exact Nat.lt_of_mul_lt_mul_left hstrict

private lemma pow4_mod3 (n : ℕ) : 4 ^ n % 3 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma gap11 (q : ℕ) (h : 6 ≤ q) : 11 * 2 ^ q < 3 ^ q := by
  induction q, h using Nat.le_induction with
  | base => decide
  | succ q _ ih => rw [pow_succ, pow_succ]; omega

private lemma denominator {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (h : 3 ^ q < 2 ^ p) :
    (2 ^ p - 3 ^ q) % 2 = 1 ∧ (2 ^ p - 3 ^ q) % 3 ≠ 0 := by
  have a : 3 ^ q % 2 = 1 := by
    clear h hq
    induction q with
    | zero => decide
    | succ q ih => rw [pow_succ, Nat.mul_mod, ih]
  have b : 2 ^ p % 3 ≠ 0 := by
    clear h hp
    induction p with
    | zero => decide
    | succ p ih =>
      rw [pow_succ, Nat.mul_mod]
      have h12 : 2 ^ p % 3 = 1 ∨ 2 ^ p % 3 = 2 := by omega
      rcases h12 with h1 | h2
      · rw [h1]; decide
      · rw [h2]; decide
  have c : 2 ^ p % 2 = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_succ]; omega
  have e : 3 ^ q % 3 = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [pow_succ]; omega
  omega

private lemma rising {x d q c : ℕ} (hd : d % 2 = 1) (h : x + d = 2 ^ q * c)
    (i : ℕ) (hi : i ≤ q) :
    (T3d d)^[i] x + d = 2 ^ (q - i) * (3 ^ i * c) ∧
    oddCount (T3d d) x i = i := by
  induction i with
  | zero => simp [h, oddCount]
  | succ i ih =>
    obtain ⟨eq, oc⟩ := ih (by omega)
    rw [show q - i = q - (i + 1) + 1 by omega, pow_succ', mul_assoc] at eq
    have ho : (T3d d)^[i] x % 2 = 1 := by omega
    have step : 2 * ((T3d d)^[i + 1] x + d) = 3 * ((T3d d)^[i] x + d) := by
      rw [Function.iterate_succ_apply']
      generalize (T3d d)^[i] x = y at ho ⊢
      unfold T3d
      rw [ite_eq_right (by omega)]
      omega
    refine ⟨?_, by rw [oddCount, oc, ho]⟩
    rw [eq] at step
    have hring : 2 * (2 ^ (q - (i + 1)) * (3 ^ (i + 1) * c)) =
        3 * (2 * (2 ^ (q - (i + 1)) * (3 ^ i * c))) := by
      rw [pow_succ]; ring
    omega

private lemma falling {d y s : ℕ} (j : ℕ) (hj : j ≤ s) :
    (T3d d)^[j] (2 ^ s * y) = 2 ^ (s - j) * y ∧
    oddCount (T3d d) (2 ^ s * y) j = 0 := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    obtain ⟨eq, oc⟩ := ih (by omega)
    rw [show s - j = s - (j + 1) + 1 by omega, pow_succ', mul_assoc] at eq
    have hev : (T3d d)^[j] (2 ^ s * y) % 2 = 0 := by omega
    have step : (T3d d)^[j + 1] (2 ^ s * y) = 2 ^ (s - (j + 1)) * y := by
      rw [Function.iterate_succ_apply', eq]
      unfold T3d
      rw [ite_eq_left (by omega)]
      omega
    exact ⟨step, by rw [oddCount, oc, hev]⟩

private lemma oddCount_add (f : ℕ → ℕ) (x i j : ℕ) :
    oddCount f x (i + j) = oddCount f x i + oddCount f (f^[i] x) j := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih, Nat.add_assoc, Nat.add_comm i j,
      Function.iterate_add_apply]

private lemma bern_gen (A d m : ℕ) (hm : m * d ≤ A) :
    (A + d) ^ m * (A - m * d) ≤ A ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (by nlinarith)
    have hstep : (A + d) * (A - (m + 1) * d) ≤ A * (A - m * d) := by
      have h1 : A - m * d = (A - (m + 1) * d) + d := by
        have : (m + 1) * d = m * d + d := by ring
        omega
      have hle : A - (m + 1) * d ≤ A := Nat.sub_le _ _
      rw [h1]
      calc
        (A + d) * (A - (m + 1) * d) = A * (A - (m + 1) * d) + d * (A - (m + 1) * d) := by ring
        _ ≤ A * (A - (m + 1) * d) + d * A := Nat.add_le_add_left (Nat.mul_le_mul_left d hle) _
        _ = A * ((A - (m + 1) * d) + d) := by ring
    calc
      (A + d) ^ (m + 1) * (A - (m + 1) * d)
          = (A + d) ^ m * ((A + d) * (A - (m + 1) * d)) := by rw [pow_succ]; ring
      _ ≤ (A + d) ^ m * (A * (A - m * d)) := Nat.mul_le_mul_left _ hstep
      _ = A * ((A + d) ^ m * (A - m * d)) := by ring
      _ ≤ A * A ^ (m + 1) := Nat.mul_le_mul_left A ih'
      _ = A ^ (m + 2) := by rw [pow_succ]; ring

private lemma bern_three_halves (A d m : ℕ) (hA : 0 < A) (hm : 3 * m * d ≤ A) :
    2 * (A + d) ^ m ≤ 3 * A ^ m := by
  have h1 := bern_gen A d m (by nlinarith)
  have h2 : 2 * A ≤ 3 * (A - m * d) := by
    have : 3 * (m * d) ≤ A := by linarith
    omega
  have hmul : 2 * (A + d) ^ m * A ≤ 3 * A ^ m * A := by
    calc
      2 * (A + d) ^ m * A = (A + d) ^ m * (2 * A) := by ring
      _ ≤ (A + d) ^ m * (3 * (A - m * d)) := Nat.mul_le_mul_left _ h2
      _ = 3 * ((A + d) ^ m * (A - m * d)) := by ring
      _ ≤ 3 * A ^ (m + 1) := Nat.mul_le_mul_left 3 h1
      _ = 3 * A ^ m * A := by rw [pow_succ]; ring
  exact Nat.le_of_mul_le_mul_right hmul hA

end Collatz.P.S0431Aux

open Collatz Collatz.D Collatz.P.S0431Aux in
theorem Collatz.P.S0431 : Collatz.S.S0431 := by
  classical
  intro B
  set C := 3 * B + 10
  obtain ⟨p, q, hp6, hq6, hp_even, hq_even, h3q_lt_2p, hCd⟩ :=
    exists_close_even_exponents C (by omega)
  have hq_lt_p : q < p := by
    by_contra hle
    push Not at hle
    have h1 : 2 ^ p ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hle
    have h2 : 2 ^ q < 3 ^ q := Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
    omega
  set d := 2 ^ p - 3 ^ q
  have hd_pos : 0 < d := by omega
  have h10d : 10 * d < 3 ^ q := by
    have : 10 * d ≤ C * d := Nat.mul_le_mul_right d (by omega)
    exact lt_of_le_of_lt this hCd
  obtain ⟨hd_odd, hd_mod3⟩ := denominator (by omega) (by omega) h3q_lt_2p
  set x0 := 3 ^ q - 2 ^ q
  have hgap := gap11 q hq6
  have hx0_pos : 0 < x0 := by omega
  have hd_le_2x0 : d ≤ 2 * x0 := by omega
  have hdiv3 : (2 * x0 - d) % 3 = 0 := by
    obtain ⟨u, hu⟩ : ∃ u, p = 2 * u := ⟨p / 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, q = 2 * v := ⟨q / 2, by omega⟩
    have h2p : 2 ^ p % 3 = 1 := by
      rw [hu, pow_mul, show 2 ^ 2 = 4 by decide]; exact pow4_mod3 u
    have h2q : 2 ^ q % 3 = 1 := by
      rw [hv, pow_mul, show 2 ^ 2 = 4 by decide]; exact pow4_mod3 v
    have h3q : 3 ^ q % 3 = 0 := by
      obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
      rw [hl, pow_succ]; omega
    omega
  set x := (2 * x0 - d) / 3
  have h3x : 3 * x = 2 * x0 - d := by omega
  have hx_odd : x % 2 = 1 := by omega
  have hx_lt_x0 : x < x0 := by omega
  have h2d_le_x : 2 * d ≤ x := by omega
  have hx_lt_3q : x < 3 ^ q := by omega
  have hstep0 : T3d d x = x0 := by
    unfold T3d
    rw [ite_eq_right (by omega)]
    omega
  -- One-run cycle properties of x0 under T3d d
  have h2p_split : 2 ^ p = 2 ^ q * 2 ^ (p - q) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hq_lt_p)]
  have h2pq_ge1 : 1 ≤ 2 ^ (p - q) := Nat.one_le_pow _ _ (by decide)
  have hstart : x0 + d = 2 ^ q * (2 ^ (p - q) - 1) := by
    dsimp only [x0, d]
    zify [show 2 ^ q ≤ 3 ^ q by omega, le_of_lt h3q_lt_2p, h2pq_ge1]
    rw [show (2 ^ p : ℤ) = (2 ^ q : ℤ) * (2 ^ (p - q) : ℤ) by exact_mod_cast h2p_split]
    ring
  have hrise := rising hd_odd hstart
  have hpeak : (T3d d)^[q] x0 = 2 ^ (p - q) * x0 := by
    have hq_eq := (hrise q le_rfl).1
    simp only [Nat.sub_self, pow_zero, one_mul] at hq_eq
    have hq_eq' : ((T3d d)^[q] x0 : ℤ) + ((2 ^ p : ℤ) - (3 ^ q : ℤ)) =
        (3 ^ q : ℤ) * ((2 ^ (p - q) : ℤ) - 1) := by
      zify [le_of_lt h3q_lt_2p, h2pq_ge1] at hq_eq
      exact hq_eq
    have h2p_z : (2 ^ p : ℤ) = (2 ^ q : ℤ) * (2 ^ (p - q) : ℤ) := by exact_mod_cast h2p_split
    have hx0_z : (x0 : ℤ) = (3 ^ q : ℤ) - (2 ^ q : ℤ) := by
      dsimp only [x0]; zify [show 2 ^ q ≤ 3 ^ q by omega]
    have hgoal_z : ((T3d d)^[q] x0 : ℤ) = (2 ^ (p - q) : ℤ) * (x0 : ℤ) := by
      rw [hx0_z]
      linarith [hq_eq', h2p_z]
    exact_mod_cast hgoal_z
  have hcyc_step : ∀ r, r < p →
      x0 ≤ (T3d d)^[r] x0 ∧ oddCount (T3d d) x0 r = min r q := by
    intro r hr
    by_cases hrq : r ≤ q
    · obtain ⟨heq, hoc⟩ := hrise r hrq
      refine ⟨?_, by rw [hoc, min_eq_left hrq]⟩
      have h23 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
      have hge : 2 ^ q ≤ 2 ^ (q - r) * 3 ^ r := by
        calc
          2 ^ q = 2 ^ (q - r) * 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel hrq]
          _ ≤ 2 ^ (q - r) * 3 ^ r := Nat.mul_le_mul_left _ h23
      have hmul : x0 + d ≤ (T3d d)^[r] x0 + d := by
        rw [hstart, heq, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hge
      omega
    · have hqr : q ≤ r := by omega
      set s := r - q
      have hs : s ≤ p - q := by omega
      have hiter : (T3d d)^[r] x0 = (T3d d)^[s] (2 ^ (p - q) * x0) := by
        rw [← hpeak, ← Function.iterate_add_apply, show s + q = r by omega]
      obtain ⟨hfall, hfoc⟩ := falling (d := d) (y := x0) (s := p - q) s hs
      have hoc : oddCount (T3d d) x0 r = q := by
        rw [show r = q + s by omega, oddCount_add, (hrise q le_rfl).2, hpeak, hfoc, Nat.add_zero]
      refine ⟨?_, by rw [hoc, min_eq_right hqr]⟩
      rw [hiter, hfall]
      have hpow_pos : 1 ≤ 2 ^ (p - q - s) := Nat.one_le_pow _ _ (by decide)
      calc
        x0 = 1 * x0 := (one_mul x0).symm
        _ ≤ 2 ^ (p - q - s) * x0 := Nat.mul_le_mul_right x0 hpow_pos
  have hcyc_p : (T3d d)^[p] x0 = x0 ∧ oddCount (T3d d) x0 p = q := by
    have hiter : (T3d d)^[p] x0 = (T3d d)^[p - q] (2 ^ (p - q) * x0) := by
      rw [← hpeak, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hq_lt_p)]
    obtain ⟨hfall, hfoc⟩ := falling (d := d) (y := x0) (s := p - q) (p - q) le_rfl
    simp only [Nat.sub_self, pow_zero, one_mul] at hfall
    refine ⟨by rw [hiter, hfall], ?_⟩
    rw [show p = q + (p - q) by omega, oddCount_add, (hrise q le_rfl).2, hpeak, hfoc, Nat.add_zero]
  have hcyc_mult : ∀ m : ℕ, (T3d d)^[m * p] x0 = x0 ∧ oddCount (T3d d) x0 (m * p) = m * q := by
    intro m
    induction m with
    | zero => simp [oddCount]
    | succ m ih =>
      rw [Nat.succ_mul]
      refine ⟨?_, ?_⟩
      · rw [Nat.add_comm, Function.iterate_add_apply, ih.1, hcyc_p.1]
      · rw [oddCount_add, ih.1, ih.2, hcyc_p.2, Nat.succ_mul]
  have horbit_all : ∀ j : ℕ, x ≤ (T3d d)^[j] x := by
    intro j
    cases j with
    | zero => exact le_rfl
    | succ j =>
      have h1 : (T3d d)^[j + 1] x = (T3d d)^[j] x0 := by
        rw [Function.iterate_succ_apply, hstep0]
      rw [h1]
      set m := j / p
      set r := j % p
      have hj_eq : j = m * p + r := by
        rw [mul_comm m p]
        exact (Nat.div_add_mod j p).symm
      have hr : r < p := Nat.mod_lt j (by omega)
      rw [hj_eq, Nat.add_comm, Function.iterate_add_apply, (hcyc_mult m).1]
      exact le_of_lt (lt_of_lt_of_le hx_lt_x0 (hcyc_step r hr).1)
  have hoc_x : ∀ m r : ℕ, r < p →
      oddCount (T3d d) x (1 + (m * p + r)) = 1 + m * q + min r q := by
    intro m r hr
    rw [oddCount_add, show oddCount (T3d d) x 1 = 1 by simp [oddCount, hx_odd]]
    rw [Function.iterate_one, hstep0, oddCount_add, (hcyc_mult m).1, (hcyc_mult m).2,
      (hcyc_step r hr).2]
    ring
  -- Existence of CST k
  have hex_k : ∃ k : ℕ, 3 ^ oddCount (T3d d) x k < 2 ^ k := by
    obtain ⟨m, hm⟩ := exists_pow_ratio_lt (by positivity : 0 < 3 ^ q) h3q_lt_2p 3
    refine ⟨1 + m * p, ?_⟩
    have hoc := hoc_x m 0 (by omega)
    rw [Nat.add_zero, Nat.zero_min, Nat.add_zero] at hoc
    rw [hoc, mul_comm m q, mul_comm m p, pow_add, pow_one, pow_add, pow_one, pow_mul, pow_mul]
    have hpos : 0 < (2 ^ p) ^ m := by positivity
    omega
  let k := Nat.find hex_k
  have hk_lt : 3 ^ oddCount (T3d d) x k < 2 ^ k := Nat.find_spec hex_k
  have hk_min : ∀ j, j < k → 2 ^ j ≤ 3 ^ oddCount (T3d d) x j := by
    intro j hj
    have hnot := Nat.find_min hex_k hj
    omega
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_lt
    simp [oddCount] at hk_lt
  set j0 := k - 1
  set m := j0 / p
  set r := j0 % p
  have hr : r < p := Nat.mod_lt j0 (by omega)
  have hj0_eq : j0 = m * p + r := by
    rw [mul_comm m p]
    exact (Nat.div_add_mod j0 p).symm
  have hk_eq : k = 1 + (m * p + r) := by omega
  have hoc_k : oddCount (T3d d) x k = 1 + m * q + min r q := by
    rw [hk_eq]
    exact hoc_x m r hr
  -- Lower bound: 3 * (m + 1) * d > 3 ^ q
  have hm_lb : 3 ^ q < 3 * (m + 1) * d := by
    by_contra hle
    push Not at hle
    have hbern := bern_three_halves (3 ^ q) d (m + 1) (by positivity) hle
    have hsum : 3 ^ q + d = 2 ^ p := by omega
    rw [hsum] at hbern
    have h2r : 2 ^ r * 3 ^ q ≤ 2 ^ p * 3 ^ min r q := by
      by_cases hrq : r ≤ q
      · rw [min_eq_left hrq]
        have h23 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
        calc
          2 ^ r * 3 ^ q ≤ 3 ^ r * 3 ^ q := Nat.mul_le_mul_right _ h23
          _ ≤ 3 ^ r * 2 ^ p := Nat.mul_le_mul_left _ (le_of_lt h3q_lt_2p)
          _ = 2 ^ p * 3 ^ r := by ring
      · rw [min_eq_right (by omega : q ≤ r)]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (le_of_lt hr))
    have hcontr : 3 * (3 ^ q) ^ (m + 1) * 3 ^ min r q < 2 * (2 ^ p) ^ (m + 1) * 3 ^ min r q := by
      have h1 : 3 ^ oddCount (T3d d) x k * 3 ^ q < 2 ^ k * 3 ^ q :=
        Nat.mul_lt_mul_of_pos_right hk_lt (by positivity)
      have hL : 3 ^ oddCount (T3d d) x k * 3 ^ q = 3 * (3 ^ q) ^ (m + 1) * 3 ^ min r q := by
        rw [hoc_k, pow_add, pow_add, pow_one, pow_mul, pow_succ]; ring
      have hR : 2 ^ k * 3 ^ q ≤ 2 * (2 ^ p) ^ (m + 1) * 3 ^ min r q := by
        calc
          2 ^ k * 3 ^ q = 2 * (2 ^ p) ^ m * (2 ^ r * 3 ^ q) := by
            rw [hk_eq, pow_add, pow_add, pow_one, pow_mul]; ring
          _ ≤ 2 * (2 ^ p) ^ m * (2 ^ p * 3 ^ min r q) := Nat.mul_le_mul_left _ h2r
          _ = 2 * (2 ^ p) ^ (m + 1) * 3 ^ min r q := by rw [pow_succ]; ring
      rw [hL] at h1
      exact lt_of_lt_of_le h1 hR
    have hcontr' : 3 * (3 ^ q) ^ (m + 1) < 2 * (2 ^ p) ^ (m + 1) :=
      Nat.lt_of_mul_lt_mul_right hcontr
    omega
  have hm_ge : B + 3 ≤ m := by
    have : (3 * B + 10) * d < 3 * (m + 1) * d := lt_trans hCd hm_lb
    have : 3 * B + 10 < 3 * (m + 1) := Nat.lt_of_mul_lt_mul_right this
    omega
  have hk_ge_Bp : B * p + 1 ≤ k := by
    have h1 : (B + 3) * p ≤ m * p := Nat.mul_le_mul_right p hm_ge
    have h2 : B * p + 3 * p = (B + 3) * p := by ring
    omega
  have hk_ge_3m : 3 * (m + 1) ≤ k := by
    have h1 : 6 * m ≤ p * m := Nat.mul_le_mul_right m hp6
    have h2 : p * m = m * p := Nat.mul_comm p m
    omega
  have hB_lt_k : B < k := by
    have : B ≤ B * p := Nat.le_mul_of_pos_right B (by omega)
    omega
  refine ⟨d, x, k, hd_odd, hd_mod3, hB_lt_k, h2d_le_x, ?_, hk_lt, hk_min, fun j _ => horbit_all j, ?_⟩
  · have hk1 : k ≤ k ^ 15 := by
      calc
        k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 15 := Nat.pow_le_pow_right hk_pos (by decide)
    have hdk : 3 ^ q < d * k := by
      calc
        3 ^ q < 3 * (m + 1) * d := hm_lb
        _ ≤ k * d := Nat.mul_le_mul_right d hk_ge_3m
        _ = d * k := by ring
    have : d * k ≤ d * k ^ 15 := Nat.mul_le_mul_left d hk1
    omega
  · have hx2p : x < 2 ^ p := lt_trans hx_lt_3q h3q_lt_2p
    have hpB_le_k : p * B ≤ k := by
      rw [Nat.mul_comm p B]
      omega
    rcases Nat.eq_zero_or_pos B with rfl | hB_pos
    · simp only [pow_zero]
      exact Nat.one_lt_two_pow (by omega)
    · calc
        x ^ B < (2 ^ p) ^ B := Nat.pow_lt_pow_left hx2p hB_pos.ne'
        _ = 2 ^ (p * B) := (pow_mul 2 p B).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hpB_le_k
