import Collatz.Known.Tasks.T013
import Collatz.Known.Sol.T007

namespace Collatz.Loop

/-- The covering count from T007, as a standalone lemma: for `k ≥ 1`,
`#{2 ≤ n ≤ x : NoStop n} ≤ 6^k + 1 + #coeffBad k · (x / 2^k + 1)`. -/
theorem noStop_count_le (k x : ℕ) (hk : 1 ≤ k) :
    Set.ncard {n : ℕ | 2 ≤ n ∧ n ≤ x ∧ NoStop n} ≤
      6 ^ k + 1 + (coeffBad k).card * (x / 2 ^ k + 1) := by
  set q := x / 2 ^ k with hq
  let F : Finset ℕ := Finset.range (6 ^ k + 1) ∪
    ((coeffBad k ×ˢ Finset.range (q + 1)).image (fun p => p.1 + 2 ^ k * p.2))
  have hsub : {n : ℕ | 2 ≤ n ∧ n ≤ x ∧ NoStop n} ⊆ (F : Set ℕ) := by
    rintro n ⟨_, hnx, hN⟩
    simp only [F, Finset.coe_union, Finset.coe_range, Finset.coe_image, Set.mem_union,
      Set.mem_Iio, Set.mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    by_cases hsmall : n ≤ 6 ^ k
    · left; omega
    · right
      refine ⟨(n % 2 ^ k, n / 2 ^ k), ⟨mem_coeffBad_of_noStop hk hN (by omega), ?_⟩,
        Nat.mod_add_div n (2 ^ k)⟩
      have := Nat.div_le_div_right (c := 2 ^ k) hnx
      simp only
      omega
  have hcardF : F.card ≤ 6 ^ k + 1 + (coeffBad k).card * (q + 1) := by
    calc F.card ≤ (Finset.range (6 ^ k + 1)).card +
          ((coeffBad k ×ˢ Finset.range (q + 1)).image (fun p => p.1 + 2 ^ k * p.2)).card :=
          Finset.card_union_le _ _
      _ ≤ (6 ^ k + 1) + (coeffBad k ×ˢ Finset.range (q + 1)).card := by
          rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_image_le _
      _ = 6 ^ k + 1 + (coeffBad k).card * (q + 1) := by
          rw [Finset.card_product, Finset.card_range]
  calc Set.ncard {n : ℕ | 2 ≤ n ∧ n ≤ x ∧ NoStop n} ≤ Set.ncard (F : Set ℕ) :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet F)
    _ = F.card := Set.ncard_coe_finset F
    _ ≤ _ := hcardF

theorem coeffBad_card_le (k : ℕ) : (coeffBad k).card ≤ 2 ^ k := by
  unfold coeffBad
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

/-- The tail term: `(B q)^200 ≤ 119 x^198` when `1296^k ≤ x^3 < 1296^(k+1)`,
`4^k B^2 ≤ 15^k`, `2^k q ≤ x`. -/
theorem tail_bound (k x B q : ℕ) (hx3 : x ^ 3 < 1296 ^ (k + 1))
    (hB : 4 ^ k * B ^ 2 ≤ 15 ^ k) (hq : 2 ^ k * q ≤ x) :
    (B * q) ^ 200 ≤ 119 * x ^ 198 := by
  set u := 15 ^ k with hu
  set v := 16 ^ k with hv
  set w := 1296 ^ k with hw
  -- step 1
  have s1 : (B * q) ^ 2 * v ≤ u * x ^ 2 := by
    have e16 : (16 : ℕ) ^ k = 4 ^ k * (2 ^ k) ^ 2 := by
      rw [pow_right_comm (2 : ℕ) k 2, ← mul_pow]; norm_num
    have e : (B * q) ^ 2 * v = (4 ^ k * B ^ 2) * (2 ^ k * q) ^ 2 := by
      rw [hv, e16]; ring
    rw [e]
    exact Nat.mul_le_mul hB (Nat.pow_le_pow_left hq 2)
  -- step 2
  have s2 : (B * q) ^ 200 * v ^ 100 ≤ u ^ 100 * x ^ 200 := by
    have := Nat.pow_le_pow_left s1 100
    calc (B * q) ^ 200 * v ^ 100 = ((B * q) ^ 2 * v) ^ 100 := by ring
      _ ≤ (u * x ^ 2) ^ 100 := this
      _ = u ^ 100 * x ^ 200 := by ring
  -- step 3
  have hnum : (1296 : ℕ) ^ 2 * 15 ^ 300 ≤ 16 ^ 300 := by decide +kernel
  have hk : w ^ 2 * u ^ 300 ≤ v ^ 300 := by
    have := Nat.pow_le_pow_left hnum k
    rw [mul_pow, pow_right_comm (1296 : ℕ) 2 k, pow_right_comm (15 : ℕ) 300 k,
      pow_right_comm (16 : ℕ) 300 k] at this
    exact this
  have s3 : x ^ 2 * u ^ 100 ≤ 119 * v ^ 100 := by
    have hx3' : x ^ 3 ≤ 1296 * w := by rw [hw, ← pow_succ']; omega
    have c : (x ^ 2 * u ^ 100) ^ 3 ≤ (119 * v ^ 100) ^ 3 := by
      calc (x ^ 2 * u ^ 100) ^ 3 = (x ^ 3) ^ 2 * u ^ 300 := by ring
        _ ≤ (1296 * w) ^ 2 * u ^ 300 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx3' 2)
        _ = 1296 ^ 2 * (w ^ 2 * u ^ 300) := by ring
        _ ≤ 1296 ^ 2 * v ^ 300 := Nat.mul_le_mul_left _ hk
        _ ≤ 119 ^ 3 * v ^ 300 := Nat.mul_le_mul_right _ (by norm_num)
        _ = (119 * v ^ 100) ^ 3 := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp c
  -- step 4
  have hv0 : 0 < v ^ 100 := by positivity
  have s4 : (B * q) ^ 200 * v ^ 100 ≤ (119 * x ^ 198) * v ^ 100 := by
    calc (B * q) ^ 200 * v ^ 100 ≤ u ^ 100 * x ^ 200 := s2
      _ = (x ^ 2 * u ^ 100) * x ^ 198 := by ring
      _ ≤ (119 * v ^ 100) * x ^ 198 := Nat.mul_le_mul_right _ s3
      _ = (119 * x ^ 198) * v ^ 100 := by ring
  exact Nat.le_of_mul_le_mul_right s4 hv0

theorem T013_proved : T013_statement := by
  refine ⟨44 ^ 100 * 11, fun x => ?_⟩
  set S := Set.ncard {n : ℕ | 2 ≤ n ∧ n ≤ x ∧ NoStop n} with hS
  have hSx : S ≤ x + 1 := by
    calc S ≤ Set.ncard (Finset.range (x + 1) : Set ℕ) :=
          Set.ncard_le_ncard (fun n hn => by
            simp only [Finset.coe_range, Set.mem_Iio]; exact Nat.lt_succ_of_le hn.2.1)
            (Finset.finite_toSet _)
      _ = x + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]
  rcases Nat.lt_or_ge x 1 with hx0 | hx1
  · -- x = 0: the set is empty
    have hx : x = 0 := by omega
    have hempty : {n : ℕ | 2 ≤ n ∧ n ≤ x ∧ NoStop n} = ∅ := by
      ext n; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩; omega
    rw [hS, hempty, Set.ncard_empty]; simp
  set k := Nat.log 1296 (x ^ 3) with hkdef
  have hx3pos : x ^ 3 ≠ 0 := by positivity
  have hlo : 1296 ^ k ≤ x ^ 3 := Nat.pow_log_le_self 1296 hx3pos
  have hhi : x ^ 3 < 1296 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hxpow : 1 ≤ x ^ 99 := Nat.one_le_pow _ _ hx1
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · -- small x: x ≤ 10
    rw [hk0, zero_add, pow_one] at hhi
    have hx10 : x ≤ 10 := by
      by_contra h
      have : 1331 ≤ x ^ 3 := by
        calc (1331 : ℕ) = 11 ^ 3 := by norm_num
          _ ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have : S ^ 100 ≤ 11 ^ 100 := Nat.pow_le_pow_left (by omega) 100
    calc S ^ 100 ≤ 11 ^ 100 := this
      _ ≤ 44 ^ 100 * 11 * 1 := by norm_num
      _ ≤ 44 ^ 100 * 11 * x ^ 99 := Nat.mul_le_mul_left _ hxpow
  -- main case
  set B := (coeffBad k).card with hBdef
  set q := x / 2 ^ k with hq
  have hcount := noStop_count_le k x hkpos
  rw [← hS, ← hBdef, ← hq] at hcount
  have hB2 : B ≤ 2 ^ k := coeffBad_card_le k
  have h26 : 2 ^ k ≤ 6 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h16 : 1 ≤ 6 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hqx : 2 ^ k * q ≤ x := by
    have := Nat.div_mul_le_self x (2 ^ k)
    rw [hq, Nat.mul_comm]; exact this
  have hS' : S ≤ 3 * 6 ^ k + B * q := by
    have : B * (q + 1) = B * q + B := by ring
    omega
  -- claim A
  have hA : (6 ^ k) ^ 100 ≤ 11 * x ^ 99 := by
    have e : (6 ^ k) ^ 4 = 1296 ^ k := by
      rw [pow_right_comm]; norm_num
    have h1 : (6 ^ k) ^ 100 ≤ x ^ 75 := by
      calc (6 ^ k) ^ 100 = ((6 ^ k) ^ 4) ^ 25 := by ring
        _ ≤ (x ^ 3) ^ 25 := by rw [e]; exact Nat.pow_le_pow_left hlo 25
        _ = x ^ 75 := by ring
    have h2 : x ^ 75 ≤ x ^ 99 := Nat.pow_le_pow_right hx1 (by norm_num)
    omega
  -- claim C
  have hC : (B * q) ^ 100 ≤ 11 * x ^ 99 := by
    have t := tail_bound k x B q hhi (T006_proved k) hqx
    have : ((B * q) ^ 100) ^ 2 ≤ (11 * x ^ 99) ^ 2 := by
      calc ((B * q) ^ 100) ^ 2 = (B * q) ^ 200 := by ring
        _ ≤ 119 * x ^ 198 := t
        _ ≤ 121 * x ^ 198 := Nat.mul_le_mul_right _ (by norm_num)
        _ = (11 * x ^ 99) ^ 2 := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
  set M := max (6 ^ k) (B * q) with hM
  have hM100 : M ^ 100 ≤ 11 * x ^ 99 := by
    rcases le_total (6 ^ k) (B * q) with h | h
    · rw [hM, max_eq_right h]; exact hC
    · rw [hM, max_eq_left h]; exact hA
  have hSM : S ≤ 4 * M := by
    have := le_max_left (6 ^ k) (B * q)
    have := le_max_right (6 ^ k) (B * q)
    omega
  calc S ^ 100 ≤ (4 * M) ^ 100 := Nat.pow_le_pow_left hSM 100
    _ = 4 ^ 100 * M ^ 100 := by ring
    _ ≤ 4 ^ 100 * (11 * x ^ 99) := Nat.mul_le_mul_left _ hM100
    _ ≤ 44 ^ 100 * 11 * x ^ 99 := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))

end Collatz.Loop
