import Collatz.S.S0410

namespace Collatz.P.S0410Aux

private lemma pow_split {b r k : ℕ} (h : k ≤ r) : b ^ r = b ^ k * b ^ (r - k) := by
  rw [← pow_add, Nat.add_sub_cancel' h]

private def oddPart : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then oddPart ((n + 1) / 2) else n + 1

private lemma oddPart_even {n : ℕ} (h : n % 2 = 0) : oddPart n = oddPart (n / 2) := by
  cases n with
  | zero => simp [oddPart]
  | succ m =>
    rw [oddPart]
    simp [h]

private lemma oddPart_of_odd {n : ℕ} (h : n % 2 = 1) : oddPart n = n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [oddPart]
    have h0 : ¬ (m + 1) % 2 = 0 := by omega
    simp [h0]

private lemma oddPart_le (n : ℕ) : oddPart n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [oddPart]
    | succ m =>
      rw [oddPart]
      split_ifs with h
      · exact (ih ((m + 1) / 2) (by omega)).trans (by omega)
      · exact le_rfl

private lemma oddPart_odd {n : ℕ} (hn : 0 < n) : oddPart n % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [oddPart]
      split_ifs with h
      · exact ih ((m + 1) / 2) (by omega) (by omega)
      · omega

private lemma oddPart_two_mul (n : ℕ) : oddPart (2 * n) = oddPart n := by
  rw [oddPart_even (by omega), show 2 * n / 2 = n by omega]

private lemma oddPart_two_pow_mul (r u : ℕ) (hu : u % 2 = 1) : oddPart (2 ^ r * u) = u := by
  induction r with
  | zero => simpa using oddPart_of_odd hu
  | succ r ih =>
    rw [pow_succ', mul_assoc, oddPart_two_mul, ih]

private lemma eq_two_pow_mul_oddPart {n : ℕ} (hn : 0 < n) : ∃ r, n = 2 ^ r * oddPart n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n % 2 = 0
    · obtain ⟨r, hr⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨r + 1, ?_⟩
      rw [oddPart_even h, pow_succ', mul_assoc, ← hr]
      omega
    · refine ⟨0, ?_⟩
      rw [pow_zero, one_mul, oddPart_of_odd (by omega)]

private def eNext (y : ℕ) : ℕ :=
  if ((3 * y + 1) / 2) % 2 = 0 then (3 * y + 1) / 2 else (3 * y + 3) / 2

private def oNext (y : ℕ) : ℕ :=
  if ((3 * y + 1) / 2) % 2 = 1 then (3 * y + 1) / 2 else (3 * y + 3) / 2

private lemma eNext_even {y : ℕ} (hy : y % 2 = 1) : eNext y % 2 = 0 := by
  unfold eNext; split_ifs <;> omega

private lemma oNext_odd {y : ℕ} (hy : y % 2 = 1) : oNext y % 2 = 1 := by
  unfold oNext; split_ifs <;> omega

private lemma eNext_step {y : ℕ} (hy : y % 2 = 1) :
    2 * eNext y = 3 * y + 1 ∨ 2 * eNext y = 3 * y + 3 := by
  unfold eNext; split_ifs <;> omega

private lemma oNext_step {y : ℕ} (hy : y % 2 = 1) :
    2 * oNext y = 3 * y + 1 ∨ 2 * oNext y = 3 * y + 3 := by
  unfold oNext; split_ifs <;> omega

private lemma eNext_mod4_eq1 {y : ℕ} (hy : y % 4 = 1) :
    eNext y = (3 * y + 1) / 2 ∧ oNext y = eNext y + 1 := by
  unfold eNext oNext; split_ifs <;> omega

private lemma eNext_mod4_eq3 {y : ℕ} (hy : y % 4 = 3) :
    eNext y = (3 * y + 3) / 2 ∧ oNext y = eNext y - 1 := by
  unfold eNext oNext; split_ifs <;> omega

private lemma oNext_gt {y : ℕ} (hy : y % 2 = 1) : y < oNext y := by
  unfold oNext; split_ifs <;> omega

private def gstep (y0 y : ℕ) : ℕ :=
  if y % 2 = 0 then y / 2
  else if y0 ≤ oddPart (eNext y) then eNext y
  else oNext y

private lemma gstep_even {y0 y : ℕ} (h : y % 2 = 0) : gstep y0 y = y / 2 := by
  unfold gstep; simp [h]

private lemma gstep_valid (y0 y : ℕ) :
    (y % 2 = 0 ∧ gstep y0 y = y / 2) ∨
      (y % 2 = 1 ∧ (2 * gstep y0 y = 3 * y + 1 ∨ 2 * gstep y0 y = 3 * y + 3)) := by
  unfold gstep
  split_ifs with h1 h2
  · exact Or.inl ⟨h1, rfl⟩
  · have hy : y % 2 = 1 := by omega
    exact Or.inr ⟨hy, eNext_step hy⟩
  · have hy : y % 2 = 1 := by omega
    exact Or.inr ⟨hy, oNext_step hy⟩

private lemma gstep_oddPart_ge {y0 y : ℕ} (h : y0 ≤ oddPart y) : y0 ≤ oddPart (gstep y0 y) := by
  unfold gstep
  split_ifs with h1 h2
  · rwa [← oddPart_even h1]
  · exact h2
  · have hy : y % 2 = 1 := by omega
    rw [oddPart_of_odd (oNext_odd hy)]
    have := oddPart_le y
    have := oNext_gt hy
    omega

private lemma gstep_iter_oddPart_ge {y0 y : ℕ} (h : y0 ≤ oddPart y) (i : ℕ) :
    y0 ≤ oddPart ((gstep y0)^[i] y) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact gstep_oddPart_ge ih

private lemma gstep_two_pow_mul (y0 r u : ℕ) :
    ∀ j, j ≤ r → (gstep y0)^[j] (2 ^ r * u) = 2 ^ (r - j) * u := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hsplit : 2 ^ (r - j) = 2 * 2 ^ (r - j - 1) := by
      simpa using pow_split (b := 2) (r := r - j) (k := 1) (by omega)
    rw [hsplit, mul_assoc, gstep_even (by omega), Nat.mul_div_cancel_left _ (by omega),
      show r - j - 1 = r - (j + 1) by omega]

private lemma pow3_odd (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ']; omega

private lemma pow3_ge_self (n : ℕ) : n ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    have : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by omega)
    omega

private lemma gstep_mod4_eq3_chain {y0 r u : ℕ} (hu : u % 2 = 1) (t : ℕ)
    (hrt : t + 2 ≤ r) (hlt : ∀ s, s ≤ t → 3 ^ s * u < y0) :
    ∀ s, s ≤ t →
      (gstep y0)^[s] (2 ^ r * u - 1) = 3 ^ s * 2 ^ (r - s) * u - 1 := by
  intro s hs
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h4 : 2 ^ (r - s) = 4 * 2 ^ (r - s - 2) := by
      simpa [show (2 : ℕ) ^ 2 = 4 by decide] using
        pow_split (b := 2) (r := r - s) (k := 2) (by omega)
    have h2 : 2 ^ (r - s) = 2 * 2 ^ (r - (s + 1)) := by
      have := pow_split (b := 2) (r := r - s) (k := 1) (by omega)
      simpa [show r - s - 1 = r - (s + 1) by omega] using this
    have hpos : 1 ≤ 3 ^ s * 2 ^ (r - s) * u := by
      have h1 : 1 ≤ 3 ^ s := Nat.one_le_pow _ _ (by omega)
      have h2' : 1 ≤ 2 ^ (r - s) := Nat.one_le_pow _ _ (by omega)
      have h12 : 1 ≤ 3 ^ s * 2 ^ (r - s) := Nat.mul_pos h1 h2'
      exact Nat.mul_pos h12 (by omega)
    have hmod4 : (3 ^ s * 2 ^ (r - s) * u - 1) % 4 = 3 := by
      have hmul : 3 ^ s * 2 ^ (r - s) * u = 4 * (3 ^ s * 2 ^ (r - s - 2) * u) := by
        rw [h4]; ring
      rw [hmul] at hpos ⊢
      omega
    obtain ⟨he, ho⟩ := eNext_mod4_eq3 hmod4
    have he_val : eNext (3 ^ s * 2 ^ (r - s) * u - 1) = 3 ^ (s + 1) * 2 ^ (r - (s + 1)) * u := by
      rw [he]
      have hmul : 3 ^ s * 2 ^ (r - s) * u = 2 * (3 ^ s * 2 ^ (r - (s + 1)) * u) := by
        rw [h2]; ring
      have h3 : 3 * (3 ^ s * 2 ^ (r - s) * u - 1) + 3 =
          2 * (3 ^ (s + 1) * 2 ^ (r - (s + 1)) * u) := by
        have hpos' : 1 ≤ 3 ^ s * 2 ^ (r - s) * u := hpos
        rw [pow_succ']
        have : 3 * (3 ^ s * 2 ^ (r - s) * u - 1) + 3 = 3 * (3 ^ s * 2 ^ (r - s) * u) := by omega
        rw [this, hmul]; ring
      rw [h3, Nat.mul_div_cancel_left _ (by omega)]
    have hop : oddPart (eNext (3 ^ s * 2 ^ (r - s) * u - 1)) = 3 ^ (s + 1) * u := by
      rw [he_val, show 3 ^ (s + 1) * 2 ^ (r - (s + 1)) * u =
          2 ^ (r - (s + 1)) * (3 ^ (s + 1) * u) by ring]
      apply oddPart_two_pow_mul
      have := pow3_odd (s + 1)
      rw [Nat.mul_mod, this, hu]
    have hlt' : ¬ y0 ≤ oddPart (eNext (3 ^ s * 2 ^ (r - s) * u - 1)) := by
      rw [hop]; exact not_le.mpr (hlt (s + 1) hs)
    unfold gstep
    simp only [show ¬ (3 ^ s * 2 ^ (r - s) * u - 1) % 2 = 0 by omega, ↓reduceIte, hlt']
    rw [ho, he_val]

private lemma exists_min_pow3_ge {y0 u : ℕ} (hu : 0 < u) (hlt : u < y0) :
    ∃ t, 1 ≤ t ∧ t ≤ y0 ∧ y0 ≤ 3 ^ t * u ∧ ∀ s, s < t → 3 ^ s * u < y0 := by
  have hex : ∃ n, y0 ≤ 3 ^ n * u := ⟨y0, by have := pow3_ge_self y0; nlinarith⟩
  classical
  let t := Nat.find hex
  have ht : y0 ≤ 3 ^ t * u := Nat.find_spec hex
  have hmin : ∀ s, s < t → 3 ^ s * u < y0 := fun s hs => not_le.mp (Nat.find_min hex hs)
  have ht1 : 1 ≤ t := by
    by_contra h0
    have : t = 0 := by omega
    rw [this, pow_zero, one_mul] at ht
    omega
  have htle : t ≤ y0 := Nat.find_min' hex (by have := pow3_ge_self y0; nlinarith)
  exact ⟨t, ht1, htle, ht, hmin⟩

private lemma block_return_mod4_eq1 {y0 y r u : ℕ} (hy0 : 16 ≤ y0)
    (_hlo : y0 ≤ y) (hhi : y ≤ 16 * y0) (hmod4 : y % 4 = 1)
    (hr : eNext y = 2 ^ r * u) (hu_lt : u < y0)
    (hbig : 16 * y0 ≤ 2 ^ r * u) (hg1 : gstep y0 y = oNext y) :
    ∃ d, 1 ≤ d ∧ ((gstep y0)^[d] y) % 2 = 1 ∧
      y0 ≤ (gstep y0)^[d] y ∧ (gstep y0)^[d] y ≤ 16 * y0 ∧
      ∀ j, j < d → (gstep y0)^[j] y ≤ 64 * 3 ^ y0 * y0 := by
  have hM : 64 * y0 ≤ 64 * 3 ^ y0 * y0 := by
    have : 1 ≤ 3 ^ y0 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  obtain ⟨he1, ho1⟩ := eNext_mod4_eq1 hmod4
  have hr5 : 5 ≤ r := by
    by_contra hlt5
    have hpow : 2 ^ r ≤ 16 :=
      (Nat.pow_le_pow_right (by omega) (show r ≤ 4 by omega)).trans (by decide)
    nlinarith
  set w := 2 ^ (r - 4) * u
  have h16w : 2 ^ r * u = 16 * w := by
    have h16 := pow_split (b := 2) (r := r) (k := 4) (by omega)
    change 2 ^ r * u = 16 * (2 ^ (r - 4) * u)
    rw [h16]; ring
  have hw_ev : w % 2 = 0 := by
    have h2 := pow_split (b := 2) (r := r - 4) (k := 1) (by omega)
    change (2 ^ (r - 4) * u) % 2 = 0
    rw [h2, pow_one, mul_assoc]; omega
  have hw_ge : y0 ≤ w := by rw [h16w] at hbig; omega
  have h2ru_eq : 2 * (16 * w) = 3 * y + 1 := by rw [← h16w, ← hr, he1]; omega
  have hw_le : 32 * w ≤ 48 * y0 + 1 := by omega
  -- Step 1: y1 = 16 * w + 1
  have hy1 : gstep y0 y = 16 * w + 1 := by rw [hg1, ho1, hr, h16w]
  -- Step 2: eNext (16*w + 1) = 2 * (12*w + 1)
  have he2 : eNext (16 * w + 1) = 2 * (12 * w + 1) := by
    have := (eNext_mod4_eq1 (y := 16 * w + 1) (by omega)).1
    omega
  have hop2 : oddPart (eNext (16 * w + 1)) = 12 * w + 1 := by
    rw [he2, oddPart_two_mul, oddPart_of_odd (by omega)]
  have hy2 : (gstep y0)^[2] y = 2 * (12 * w + 1) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply', Function.iterate_one, hy1]
    unfold gstep
    simp only [show ¬ (16 * w + 1) % 2 = 0 by omega, ↓reduceIte, hop2,
      show y0 ≤ 12 * w + 1 by omega]
    exact he2
  -- Step 3: y3 = 12 * w + 1
  have hy3 : (gstep y0)^[3] y = 12 * w + 1 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, Function.iterate_succ_apply', hy2, gstep_even (by omega)]
    omega
  -- Step 4: eNext (12*w + 1) = 2 * (9*w + 1)
  have he4 : eNext (12 * w + 1) = 2 * (9 * w + 1) := by
    have := (eNext_mod4_eq1 (y := 12 * w + 1) (by omega)).1
    omega
  have hop4 : oddPart (eNext (12 * w + 1)) = 9 * w + 1 := by
    rw [he4, oddPart_two_mul, oddPart_of_odd (by omega)]
  have hy4 : (gstep y0)^[4] y = 2 * (9 * w + 1) := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, Function.iterate_succ_apply', hy3]
    unfold gstep
    simp only [show ¬ (12 * w + 1) % 2 = 0 by omega, ↓reduceIte, hop4,
      show y0 ≤ 9 * w + 1 by omega]
    exact he4
  -- Step 5: y5 = 9 * w + 1
  have hy5 : (gstep y0)^[5] y = 9 * w + 1 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, Function.iterate_succ_apply', hy4, gstep_even (by omega)]
    omega
  refine ⟨5, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hy5]; omega
  · rw [hy5]; omega
  · rw [hy5]; omega
  · intro j hj
    interval_cases j
    · simp; omega
    · rw [Function.iterate_one, hy1]; omega
    · rw [hy2]; omega
    · rw [hy3]; omega
    · rw [hy4]; omega

private lemma block_return_mod4_eq3 {y0 y r u : ℕ} (hy0 : 16 ≤ y0)
    (_hlo : y0 ≤ y) (hhi : y ≤ 16 * y0) (hmod3 : y % 4 = 3)
    (hr : eNext y = 2 ^ r * u) (hu_odd : u % 2 = 1) (hu_lt : u < y0)
    (hbig : 16 * y0 ≤ 2 ^ r * u) (hg1 : gstep y0 y = oNext y) :
    ∃ d, 1 ≤ d ∧ ((gstep y0)^[d] y) % 2 = 1 ∧
      y0 ≤ (gstep y0)^[d] y ∧ (gstep y0)^[d] y ≤ 16 * y0 ∧
      ∀ j, j < d → (gstep y0)^[j] y ≤ 64 * 3 ^ y0 * y0 := by
  have hM : 64 * y0 ≤ 64 * 3 ^ y0 * y0 := by
    have : 1 ≤ 3 ^ y0 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  obtain ⟨he3, ho3⟩ := eNext_mod4_eq3 hmod3
  have hy1 : gstep y0 y = 2 ^ r * u - 1 := by rw [hg1, ho3, hr]
  obtain ⟨t, ht1, htle, htge, htmin⟩ := exists_min_pow3_ge (by omega) hu_lt
  have h3t_lt : 3 ^ t * u < 3 * y0 := by
    have hprev := htmin (t - 1) (by omega)
    have hpow : 3 ^ t = 3 * 3 ^ (t - 1) := by
      simpa using pow_split (b := 3) (r := t) (k := 1) ht1
    rw [hpow]; nlinarith
  have hrt : t + 2 ≤ r := by
    by_contra hlt
    have hpow1 : 2 ^ r ≤ 2 * 2 ^ t :=
      (Nat.pow_le_pow_right (by omega) (show r ≤ t + 1 by omega)).trans (by rw [pow_succ'])
    have hpow2 : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by omega) t
    have : 2 ^ r * u ≤ 2 * (3 ^ t * u) := by nlinarith
    omega
  have hchain : ∀ s, s ≤ t - 1 →
      (gstep y0)^[s] (2 ^ r * u - 1) = 3 ^ s * 2 ^ (r - s) * u - 1 :=
    gstep_mod4_eq3_chain hu_odd (t - 1) (by omega) (fun s hs => htmin s (by omega))
  have hyt : (gstep y0)^[t] y = 3 ^ (t - 1) * 2 ^ (r - (t - 1)) * u - 1 := by
    rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply, hy1]
    exact hchain (t - 1) le_rfl
  have hyt1 : (gstep y0)^[t + 1] y = 2 ^ (r - t) * (3 ^ t * u) := by
    rw [Function.iterate_succ_apply', hyt]
    have h4 : 2 ^ (r - (t - 1)) = 4 * 2 ^ (r - (t - 1) - 2) := by
      simpa [show (2 : ℕ) ^ 2 = 4 by decide] using
        pow_split (b := 2) (r := r - (t - 1)) (k := 2) (by omega)
    have h2 : 2 ^ (r - (t - 1)) = 2 * 2 ^ (r - t) := by
      have := pow_split (b := 2) (r := r - (t - 1)) (k := 1) (by omega)
      simpa [show r - (t - 1) - 1 = r - t by omega] using this
    have hpos : 1 ≤ 3 ^ (t - 1) * 2 ^ (r - (t - 1)) * u := by
      have h1 : 1 ≤ 3 ^ (t - 1) := Nat.one_le_pow _ _ (by omega)
      have h2' : 1 ≤ 2 ^ (r - (t - 1)) := Nat.one_le_pow _ _ (by omega)
      exact Nat.mul_pos (Nat.mul_pos h1 h2') (by omega)
    have hm4 : (3 ^ (t - 1) * 2 ^ (r - (t - 1)) * u - 1) % 4 = 3 := by
      have hmul : 3 ^ (t - 1) * 2 ^ (r - (t - 1)) * u =
          4 * (3 ^ (t - 1) * 2 ^ (r - (t - 1) - 2) * u) := by rw [h4]; ring
      rw [hmul] at hpos ⊢; omega
    obtain ⟨he_t, _⟩ := eNext_mod4_eq3 hm4
    have he_t_val : eNext (3 ^ (t - 1) * 2 ^ (r - (t - 1)) * u - 1) =
        2 ^ (r - t) * (3 ^ t * u) := by
      rw [he_t]
      have h3 : 3 ^ t = 3 * 3 ^ (t - 1) := by
        simpa using pow_split (b := 3) (r := t) (k := 1) ht1
      have hnum : 3 * (3 ^ (t - 1) * 2 ^ (r - (t - 1)) * u - 1) + 3 =
          2 * (2 ^ (r - t) * (3 ^ t * u)) := by
        have : 3 * (3 ^ (t - 1) * 2 ^ (r - (t - 1)) * u - 1) + 3 =
            3 * (3 ^ (t - 1) * 2 ^ (r - (t - 1)) * u) := by omega
        rw [this, h2, h3]; ring
      rw [hnum, Nat.mul_div_cancel_left _ (by omega)]
    have h3t_odd : (3 ^ t * u) % 2 = 1 := by
      rw [Nat.mul_mod, pow3_odd t, hu_odd]
    have hop_t : oddPart (eNext (3 ^ (t - 1) * 2 ^ (r - (t - 1)) * u - 1)) = 3 ^ t * u := by
      rw [he_t_val, oddPart_two_pow_mul (r - t) (3 ^ t * u) h3t_odd]
    unfold gstep
    simp only [show ¬ (3 ^ (t - 1) * 2 ^ (r - (t - 1)) * u - 1) % 2 = 0 by omega,
      ↓reduceIte, hop_t, htge]
    exact he_t_val
  refine ⟨r + 1, by omega, ?_, ?_, ?_, ?_⟩
  · rw [show r + 1 = (r - t) + (t + 1) by omega, Function.iterate_add_apply, hyt1,
      gstep_two_pow_mul y0 (r - t) (3 ^ t * u) (r - t) le_rfl]
    simp only [Nat.sub_self, pow_zero, one_mul]
    rw [Nat.mul_mod, pow3_odd t, hu_odd]
  · rw [show r + 1 = (r - t) + (t + 1) by omega, Function.iterate_add_apply, hyt1,
      gstep_two_pow_mul y0 (r - t) (3 ^ t * u) (r - t) le_rfl]
    simpa using htge
  · rw [show r + 1 = (r - t) + (t + 1) by omega, Function.iterate_add_apply, hyt1,
      gstep_two_pow_mul y0 (r - t) (3 ^ t * u) (r - t) le_rfl]
    simp only [Nat.sub_self, pow_zero, one_mul]; omega
  · intro j hj
    have h2ru_le : 2 ^ r * u ≤ 32 * y0 := by rw [← hr, he3]; omega
    by_cases hj0 : j = 0
    · subst hj0; simp; omega
    by_cases hjt : j ≤ t
    · rw [show j = (j - 1) + 1 by omega, Function.iterate_succ_apply, hy1,
        hchain (j - 1) (by omega)]
      have h3le : 3 ^ (j - 1) ≤ 3 ^ y0 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2le : 2 ^ (r - (j - 1)) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      calc 3 ^ (j - 1) * 2 ^ (r - (j - 1)) * u - 1
          ≤ 3 ^ (j - 1) * (2 ^ (r - (j - 1)) * u) := by
            rw [← mul_assoc]; exact Nat.sub_le _ _
        _ ≤ 3 ^ y0 * (2 ^ r * u) := Nat.mul_le_mul h3le (Nat.mul_le_mul_right u h2le)
        _ ≤ 3 ^ y0 * (32 * y0) := Nat.mul_le_mul_left _ h2ru_le
        _ ≤ 64 * 3 ^ y0 * y0 := by nlinarith
    · rw [show j = (j - (t + 1)) + (t + 1) by omega, Function.iterate_add_apply, hyt1,
        gstep_two_pow_mul y0 (r - t) (3 ^ t * u) (j - (t + 1)) (by omega)]
      have h3le : 3 ^ t ≤ 3 ^ y0 := Nat.pow_le_pow_right (by omega) htle
      have h2le : 2 ^ (r - t - (j - (t + 1))) ≤ 2 ^ r :=
        Nat.pow_le_pow_right (by omega) (by omega)
      calc 2 ^ (r - t - (j - (t + 1))) * (3 ^ t * u)
          = 3 ^ t * (2 ^ (r - t - (j - (t + 1))) * u) := by ring
        _ ≤ 3 ^ y0 * (2 ^ r * u) := Nat.mul_le_mul h3le (Nat.mul_le_mul_right u h2le)
        _ ≤ 3 ^ y0 * (32 * y0) := Nat.mul_le_mul_left _ h2ru_le
        _ ≤ 64 * 3 ^ y0 * y0 := by nlinarith

private lemma block_return {y0 y : ℕ} (hy0 : 16 ≤ y0) (hyodd : y % 2 = 1)
    (hlo : y0 ≤ y) (hhi : y ≤ 16 * y0) :
    ∃ d, 1 ≤ d ∧ ((gstep y0)^[d] y) % 2 = 1 ∧
      y0 ≤ (gstep y0)^[d] y ∧ (gstep y0)^[d] y ≤ 16 * y0 ∧
      ∀ j, j < d → (gstep y0)^[j] y ≤ 64 * 3 ^ y0 * y0 := by
  have hM : 64 * y0 ≤ 64 * 3 ^ y0 * y0 := by
    have : 1 ≤ 3 ^ y0 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have he_step := eNext_step hyodd
  have he_pos : 0 < eNext y := by omega
  obtain ⟨r, hr⟩ := eq_two_pow_mul_oddPart he_pos
  set u := oddPart (eNext y) with hu_def
  have hu_odd : u % 2 = 1 := oddPart_odd he_pos
  have hr1 : 1 ≤ r := by
    by_contra h0
    have : r = 0 := by omega
    rw [this, pow_zero, one_mul] at hr
    have := eNext_even hyodd
    omega
  by_cases hcase1 : y0 ≤ u
  · have hg1 : gstep y0 y = 2 ^ r * u := by
      unfold gstep
      simp only [show ¬ y % 2 = 0 by omega, ↓reduceIte, ← hu_def, hcase1]
      exact hr
    refine ⟨r + 1, by omega, ?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hg1, gstep_two_pow_mul y0 r u r le_rfl]
      simpa using hu_odd
    · rw [Function.iterate_succ_apply, hg1, gstep_two_pow_mul y0 r u r le_rfl]
      simpa using hcase1
    · rw [Function.iterate_succ_apply, hg1, gstep_two_pow_mul y0 r u r le_rfl]
      simp only [Nat.sub_self, pow_zero, one_mul]
      have h2 : 2 * u ≤ eNext y := by
        have hsp := pow_split (b := 2) (r := r) (k := 1) hr1
        rw [hr, hsp, pow_one, mul_assoc]
        have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      omega
    · intro j hj
      cases j with
      | zero => simp; omega
      | succ j =>
        rw [Function.iterate_succ_apply, hg1, gstep_two_pow_mul y0 r u j (by omega)]
        have hle : 2 ^ (r - j) * u ≤ 2 ^ r * u :=
          Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by omega) (by omega))
        rw [← hr] at hle
        omega
  · have hu_lt : u < y0 := not_le.mp hcase1
    have hg1 : gstep y0 y = oNext y := by
      unfold gstep
      simp only [show ¬ y % 2 = 0 by omega, ↓reduceIte, ← hu_def, hcase1]
    by_cases hsmall : eNext y < 16 * y0
    · refine ⟨1, le_rfl, ?_, ?_, ?_, ?_⟩
      · simpa [hg1] using oNext_odd hyodd
      · rw [Function.iterate_one, hg1]; have := oNext_gt hyodd; omega
      · rw [Function.iterate_one, hg1]; have := oNext_step hyodd; omega
      · intro j hj
        have hj0 : j = 0 := by omega
        rw [hj0]; simp; omega
    · have hbig : 16 * y0 ≤ 2 ^ r * u := by rw [← hr]; omega
      by_cases hmod4 : y % 4 = 1
      · exact block_return_mod4_eq1 hy0 hlo hhi hmod4 hr hu_lt hbig hg1
      · exact block_return_mod4_eq3 hy0 hlo hhi (by omega) hr hu_odd hu_lt hbig hg1

private lemma orbit_bounded {y0 : ℕ} (hy0 : 16 ≤ y0) (hyodd : y0 % 2 = 1) :
    ∀ i, (gstep y0)^[i] y0 ≤ 64 * 3 ^ y0 * y0 := by
  suffices h : ∀ n y, y % 2 = 1 → y0 ≤ y → y ≤ 16 * y0 →
      (gstep y0)^[n] y ≤ 64 * 3 ^ y0 * y0 by
    intro i; exact h i y0 hyodd le_rfl (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hyodd hlo hhi
    obtain ⟨d, hd1, hdodd, hdlo, hdhi, hdbnd⟩ := block_return hy0 hyodd hlo hhi
    by_cases hnd : n < d
    · exact hdbnd n hnd
    · rw [show n = (n - d) + d by omega, Function.iterate_add_apply]
      exact ih (n - d) (by omega) ((gstep y0)^[d] y) hdodd hdlo hdhi

private lemma pow_succ_bernoulli (m a : ℕ) : m ^ a + a * m ^ (a - 1) ≤ (m + 1) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    cases a with
    | zero => simp
    | succ a =>
      have h1 : (m + 1) ^ (a + 1 + 1) = (m + 1) * (m + 1) ^ (a + 1) := by rw [pow_succ']
      have h2 : m ^ (a + 1 + 1) = m * m ^ (a + 1) := by rw [pow_succ']
      have h3 : m ^ (a + 1) = m * m ^ a := by rw [pow_succ']
      have h4 : (m + 1) * (m ^ (a + 1) + (a + 1) * m ^ a) ≤ (m + 1) * (m + 1) ^ (a + 1) :=
        Nat.mul_le_mul_left (m + 1) ih
      simp only [Nat.add_sub_cancel] at h4 ⊢
      rw [h1, h2]
      have h5 : m * m ^ (a + 1) + (a + 1 + 1) * m ^ (a + 1) ≤
          (m + 1) * (m ^ (a + 1) + (a + 1) * m ^ a) := by
        have hdist : (m + 1) * (m ^ (a + 1) + (a + 1) * m ^ a) =
            m * m ^ (a + 1) + (a + 1) * (m * m ^ a) + m ^ (a + 1) + (a + 1) * m ^ a := by ring
        rw [hdist, ← h3]
        have hstep : m * m ^ (a + 1) + (a + 1 + 1) * m ^ (a + 1) =
            m * m ^ (a + 1) + (a + 1) * m ^ (a + 1) + m ^ (a + 1) := by ring
        omega
      exact h5.trans h4

private lemma bernoulli_growth {y0 M : ℕ}
    (hbnd : ∀ i, (gstep y0)^[i] y0 ≤ M) (k : ℕ) :
    (3 * M + 1) ^ ((Finset.range k).filter (fun i => (gstep y0)^[i] y0 % 2 = 1)).card * y0 ≤
      2 ^ k * M ^ ((Finset.range k).filter (fun i => (gstep y0)^[i] y0 % 2 = 1)).card *
        (gstep y0)^[k] y0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    set z := fun i => (gstep y0)^[i] y0
    set a := ((Finset.range k).filter (fun i => z i % 2 = 1)).card
    have hcard : ((Finset.range (k + 1)).filter (fun i => z i % 2 = 1)).card =
        if z k % 2 = 1 then a + 1 else a := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem]
        simp
      · rfl
    have hstep := gstep_valid y0 (z k)
    have hzk1 : gstep y0 (z k) = z (k + 1) := by
      simp only [z, Function.iterate_succ_apply']
    rw [hzk1] at hstep
    rw [hcard]
    split_ifs with hodd
    · rcases hstep with ⟨hev, _⟩ | ⟨_, h2⟩
      · omega
      · have hge : (3 * M + 1) * z k ≤ 2 * M * z (k + 1) := by
          have hzkM : z k ≤ M := hbnd k
          rcases h2 with h2 | h2 <;> nlinarith
        rw [pow_succ', pow_succ', pow_succ']
        calc (3 * M + 1) * (3 * M + 1) ^ a * y0
            = (3 * M + 1) * ((3 * M + 1) ^ a * y0) := by ring
          _ ≤ (3 * M + 1) * (2 ^ k * M ^ a * z k) := Nat.mul_le_mul_left _ ih
          _ = 2 ^ k * M ^ a * ((3 * M + 1) * z k) := by ring
          _ ≤ 2 ^ k * M ^ a * (2 * M * z (k + 1)) := Nat.mul_le_mul_left _ hge
          _ = 2 * 2 ^ k * (M * M ^ a) * z (k + 1) := by ring
    · rcases hstep with ⟨_, hdiv⟩ | ⟨hodd', _⟩
      · have h2 : 2 * z (k + 1) = z k := by omega
        rw [pow_succ']
        calc (3 * M + 1) ^ a * y0
            ≤ 2 ^ k * M ^ a * z k := ih
          _ = 2 ^ k * M ^ a * (2 * z (k + 1)) := by rw [← h2]
          _ = 2 * 2 ^ k * M ^ a * z (k + 1) := by ring
      · omega

private lemma exists_odd_in_window {y0 M : ℕ} (hy0 : 1 ≤ y0)
    (hlo : ∀ i, y0 ≤ (gstep y0)^[i] y0) (hbnd : ∀ i, (gstep y0)^[i] y0 ≤ M) (s : ℕ) :
    ∃ j, j < M ∧ (gstep y0)^[s + j] y0 % 2 = 1 := by
  by_contra hall
  push Not at hall
  have hev : ∀ j, j ≤ M → (gstep y0)^[s + j] y0 = (gstep y0)^[s] y0 / 2 ^ j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show s + (j + 1) = (s + j) + 1 by omega, Function.iterate_succ_apply']
      have h0 : (gstep y0)^[s + j] y0 % 2 = 0 := by
        have := hall j (by omega)
        omega
      rw [gstep_even h0, ih (by omega), Nat.div_div_eq_div_mul, ← pow_succ]
  have hM0 := hev M le_rfl
  have hlt : (gstep y0)^[s] y0 < 2 ^ M := (hbnd s).trans_lt Nat.lt_two_pow_self
  have hzero : (gstep y0)^[s + M] y0 = 0 := by rw [hM0, Nat.div_eq_of_lt hlt]
  have := hlo (s + M)
  omega

private lemma odd_count_ge_blocks {y0 M : ℕ} (hy0 : 1 ≤ y0)
    (hlo : ∀ i, y0 ≤ (gstep y0)^[i] y0) (hbnd : ∀ i, (gstep y0)^[i] y0 ≤ M) (m : ℕ) :
    m ≤ ((Finset.range (m * M)).filter (fun i => (gstep y0)^[i] y0 % 2 = 1)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨j, hjM, hjodd⟩ := exists_odd_in_window hy0 hlo hbnd (m * M)
    have hsub : insert (m * M + j)
        ((Finset.range (m * M)).filter (fun i => (gstep y0)^[i] y0 % 2 = 1)) ⊆
        (Finset.range ((m + 1) * M)).filter (fun i => (gstep y0)^[i] y0 % 2 = 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hx ⊢
      rcases hx with rfl | ⟨hx1, hx2⟩
      · exact ⟨by nlinarith, hjodd⟩
      · exact ⟨by nlinarith, hx2⟩
    have hnot : m * M + j ∉
        (Finset.range (m * M)).filter (fun i => (gstep y0)^[i] y0 % 2 = 1) := by
      simp only [Finset.mem_filter, Finset.mem_range, not_and]
      intro hlt; omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hcard
    omega

private def tailStep (y : ℕ) : ℕ :=
  if y % 2 = 0 then y / 2 else oNext y

private lemma tailStep_even {y : ℕ} (h : y % 2 = 0) : tailStep y = y / 2 := by
  unfold tailStep; simp [h]

private lemma tailStep_odd {y : ℕ} (h : y % 2 = 1) : tailStep y = oNext y := by
  unfold tailStep; simp [show ¬ y % 2 = 0 by omega]

private lemma tailStep_valid (y : ℕ) :
    (y % 2 = 0 ∧ tailStep y = y / 2) ∨
      (y % 2 = 1 ∧ (2 * tailStep y = 3 * y + 1 ∨ 2 * tailStep y = 3 * y + 3)) := by
  unfold tailStep
  split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · have hy : y % 2 = 1 := by omega
    exact Or.inr ⟨hy, oNext_step hy⟩

private lemma tailStep_oddPart_ge {y0 y : ℕ} (h : y0 ≤ oddPart y) : y0 ≤ oddPart (tailStep y) := by
  unfold tailStep
  split_ifs with h1
  · rwa [← oddPart_even h1]
  · have hy : y % 2 = 1 := by omega
    rw [oddPart_of_odd (oNext_odd hy)]
    have := oddPart_le y
    have := oNext_gt hy
    omega

private lemma tailStep_iter_oddPart_ge {y0 y : ℕ} (h : y0 ≤ oddPart y) (t : ℕ) :
    y0 ≤ oddPart (tailStep^[t] y) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact tailStep_oddPart_ge ih

private lemma tailStep_of_odd_iter {y : ℕ} (hy : y % 2 = 1) (t : ℕ) :
    tailStep^[t] y % 2 = 1 ∧ y + t ≤ tailStep^[t] y := by
  induction t with
  | zero => simpa using hy
  | succ t ih =>
    rw [Function.iterate_succ_apply', tailStep_odd ih.1]
    exact ⟨oNext_odd ih.1, by have := oNext_gt ih.1; omega⟩

private lemma tailStep_reaches_odd {y : ℕ} (hy : 0 < y) :
    ∃ r, tailStep^[r] y % 2 = 1 := by
  obtain ⟨r, hr⟩ := eq_two_pow_mul_oddPart hy
  refine ⟨r, ?_⟩
  have hdiv : ∀ j, j ≤ r → tailStep^[j] (2 ^ r * oddPart y) = 2 ^ (r - j) * oddPart y := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hsplit : 2 ^ (r - j) = 2 * 2 ^ (r - j - 1) := by
        simpa using pow_split (b := 2) (r := r - j) (k := 1) (by omega)
      rw [hsplit, mul_assoc, tailStep_even (by omega), Nat.mul_div_cancel_left _ (by omega),
        show r - j - 1 = r - (j + 1) by omega]
  rw [hr, hdiv r le_rfl]
  simpa using oddPart_odd hy

end Collatz.P.S0410Aux

theorem Collatz.P.S0410 : Collatz.S.S0410 := by
  open Collatz.P.S0410Aux in
  intro N
  let y0 := 2 * max N 16 + 1
  have hy0_geN : N ≤ y0 := by omega
  have hy0_ge16 : 16 ≤ y0 := by omega
  have hy0_odd : y0 % 2 = 1 := by omega
  have hy0_op : y0 ≤ oddPart y0 := by rw [oddPart_of_odd hy0_odd]
  let M := 64 * 3 ^ y0 * y0
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ 3 ^ y0 := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 64 * 3 ^ y0 := by omega
    exact Nat.mul_pos h2 (by omega)
  have hz_op : ∀ i, y0 ≤ oddPart ((gstep y0)^[i] y0) := gstep_iter_oddPart_ge hy0_op
  have hz_lo : ∀ i, y0 ≤ (gstep y0)^[i] y0 := fun i => (hz_op i).trans (oddPart_le _)
  have hz_hi : ∀ i, (gstep y0)^[i] y0 ≤ M := orbit_bounded hy0_ge16 hy0_odd
  let k := (3 * M * M + 1) * M
  let a := ((Finset.range k).filter (fun i => (gstep y0)^[i] y0 % 2 = 1)).card
  have ha_ge : 3 * M * M + 1 ≤ a := odd_count_ge_blocks (by omega) hz_lo hz_hi (3 * M * M + 1)
  have hgap : 3 ^ a < 2 ^ k := by
    have hbern : (3 * M + 1) ^ a * y0 ≤ 2 ^ k * M ^ a * (gstep y0)^[k] y0 :=
      bernoulli_growth hz_hi k
    have hzk : (gstep y0)^[k] y0 ≤ M := hz_hi k
    have h1 : (3 * M + 1) ^ a ≤ 2 ^ k * M ^ a * M := by
      have ha1 : (3 * M + 1) ^ a ≤ (3 * M + 1) ^ a * y0 := by
        simpa using Nat.mul_le_mul_left ((3 * M + 1) ^ a) (show 1 ≤ y0 by omega)
      have hb1 : 2 ^ k * M ^ a * (gstep y0)^[k] y0 ≤ 2 ^ k * M ^ a * M :=
        Nat.mul_le_mul_left (2 ^ k * M ^ a) hzk
      exact (ha1.trans hbern).trans hb1
    have h2 : (3 * M) ^ a + a * (3 * M) ^ (a - 1) ≤ (3 * M + 1) ^ a :=
      pow_succ_bernoulli (3 * M) a
    have h3 : 3 ^ a * M ^ a * M < (3 * M + 1) ^ a := by
      have hpos : 0 < (3 * M) ^ (a - 1) := Nat.pos_of_ne_zero (by positivity)
      have hpow : (3 * M) ^ a = 3 ^ a * M ^ a := mul_pow 3 M a
      have hsplit : (3 * M) ^ a = (3 * M) * (3 * M) ^ (a - 1) := by
        simpa using pow_split (b := 3 * M) (r := a) (k := 1) (by omega)
      have hmul : 3 * M * M * (3 * M) ^ (a - 1) < a * (3 * M) ^ (a - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpos
      have heq : 3 * M * M * (3 * M) ^ (a - 1) = 3 ^ a * M ^ a * M := by
        calc 3 * M * M * (3 * M) ^ (a - 1)
            = M * ((3 * M) * (3 * M) ^ (a - 1)) := by ring
          _ = M * (3 * M) ^ a := by rw [← hsplit]
          _ = M * (3 ^ a * M ^ a) := by rw [hpow]
          _ = 3 ^ a * M ^ a * M := by ring
      rw [heq] at hmul
      omega
    have h4 : 3 ^ a * (M ^ a * M) < 2 ^ k * (M ^ a * M) := by
      have hlt : 3 ^ a * M ^ a * M < 2 ^ k * M ^ a * M := h3.trans_le h1
      simpa [mul_assoc] using hlt
    exact Nat.lt_of_mul_lt_mul_right h4
  let y : ℕ → ℕ := fun i =>
    if i ≤ k then (gstep y0)^[i] y0 else tailStep^[i - k] ((gstep y0)^[k] y0)
  refine ⟨y, by simpa [y] using hy0_geN, ?_, ?_, ?_, k, ?_⟩
  · intro i
    by_cases hi : i < k
    · have h1 : y i = (gstep y0)^[i] y0 := by simp [y, le_of_lt hi]
      have h2 : y (i + 1) = gstep y0 (y i) := by
        simp only [y, show i + 1 ≤ k by omega, ↓reduceIte, h1, Function.iterate_succ_apply']
      rw [h2]
      exact gstep_valid y0 (y i)
    · have h1 : y i = tailStep^[i - k] ((gstep y0)^[k] y0) := by
        by_cases heq : i = k
        · subst heq; simp [y]
        · simp [y, show ¬ i ≤ k by omega]
      have h2 : y (i + 1) = tailStep (y i) := by
        simp only [y, show ¬ i + 1 ≤ k by omega, ↓reduceIte, h1,
          show i + 1 - k = (i - k) + 1 by omega, Function.iterate_succ_apply']
      rw [h2]
      exact tailStep_valid (y i)
  · intro i
    have hy0_eq : y 0 = y0 := by simp [y]
    rw [hy0_eq]
    by_cases hi : i ≤ k
    · simp only [y, hi, ↓reduceIte]; exact hz_lo i
    · simp only [y, hi, ↓reduceIte]
      exact (tailStep_iter_oddPart_ge (hz_op k) (i - k)).trans (oddPart_le _)
  · intro B
    have hzk_pos : 0 < (gstep y0)^[k] y0 := by have := hz_lo k; omega
    obtain ⟨r, hr⟩ := tailStep_reaches_odd hzk_pos
    refine ⟨k + r + B + 1, fun i hi => ?_⟩
    have hyi : y i = tailStep^[i - k - r] (tailStep^[r] ((gstep y0)^[k] y0)) := by
      simp only [y, show ¬ i ≤ k by omega, ↓reduceIte]
      rw [← Function.iterate_add_apply, show i - k - r + r = i - k by omega]
    rw [hyi]
    have htail := (tailStep_of_odd_iter hr (i - k - r)).2
    omega
  · have hfilt : (Finset.range k).filter (fun i => y i % 2 = 1) =
        (Finset.range k).filter (fun i => (gstep y0)^[i] y0 % 2 = 1) := by
      apply Finset.filter_congr
      intro i hi
      simp only [Finset.mem_range] at hi
      simp [y, le_of_lt hi]
    rw [hfilt]
    exact hgap
