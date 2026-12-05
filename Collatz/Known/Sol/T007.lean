import Collatz.Known.Tasks.T007
import Collatz.Known.Sol.T006
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T004

namespace Collatz.Loop

theorem corr_le_six_pow (n : ℕ) : ∀ k, corr n k ≤ 6 ^ k := by
  intro k
  induction k with
  | zero => simp [corr]
  | succ k ih =>
    have h26 : 2 ^ k ≤ 6 ^ k := Nat.pow_le_pow_left (by norm_num) k
    show (if T^[k] n % 2 = 1 then 3 * corr n k + 2 ^ k else corr n k) ≤ 6 ^ (k + 1)
    rw [pow_succ]
    split_ifs <;> omega

/-- A large `n` that never drops below itself has its residue mod `2^k` in `coeffBad k`. -/
theorem mem_coeffBad_of_noStop {n k : ℕ} (hk : 1 ≤ k) (hN : NoStop n) (hn : 6 ^ k < n) :
    n % 2 ^ k ∈ coeffBad k := by
  simp only [coeffBad, Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
  by_contra hlt
  push_neg at hlt
  have ha : oddCount T (n % 2 ^ k) k = oddCount T n k :=
    oddCount_congr k ((T002_part1 k _ _).mpr (Nat.mod_mod _ _))
  rw [ha] at hlt
  have hA := T003_affine n k
  have hc := corr_le_six_pow n k
  have hst := hN k hk
  have h1 : 3 ^ oddCount T n k * n + n ≤ 2 ^ k * n := by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
    rwa [Nat.succ_mul] at this
  have h2 : 2 ^ k * n ≤ 2 ^ k * T^[k] n := Nat.mul_le_mul_left _ hst
  linarith

theorem T007_proved : T007_statement := by
  intro h6 m hm
  obtain ⟨T0, hT0⟩ := geom_beats 15 16 (4 * m ^ 2) (by norm_num)
  have hkdef : ∃ k, k = T0 + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := hkdef
  obtain ⟨B, hBdef⟩ : ∃ B, B = (coeffBad k).card := ⟨_, rfl⟩
  have hB : 2 * m * B < 2 ^ k := by
    have e1 := h6 k
    have e2 := hT0 k (by omega)
    rw [← hBdef] at e1
    have e3 : (2 ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e4 : (16 : ℕ) ^ k = 4 ^ k * 4 ^ k := by rw [← mul_pow]; norm_num
    have : (2 * m * B) ^ 2 * 4 ^ k < (2 ^ k) ^ 2 * 4 ^ k := by
      calc (2 * m * B) ^ 2 * 4 ^ k = 4 * m ^ 2 * (4 ^ k * B ^ 2) := by ring
        _ ≤ 4 * m ^ 2 * 15 ^ k := Nat.mul_le_mul_left _ e1
        _ < 16 ^ k := e2
        _ = (2 ^ k) ^ 2 * 4 ^ k := by rw [e3, e4]
    have := Nat.lt_of_mul_lt_mul_right this
    exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp this
  refine ⟨2 * (m * (6 ^ k + 1 + B)), fun x hx => ?_⟩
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
      refine ⟨(n % 2 ^ k, n / 2 ^ k), ⟨mem_coeffBad_of_noStop (by omega) hN (by omega), ?_⟩,
        Nat.mod_add_div n (2 ^ k)⟩
      have := Nat.div_le_div_right (c := 2 ^ k) hnx
      simp only
      omega
  have hcardF : F.card ≤ 6 ^ k + 1 + B * (q + 1) := by
    calc F.card ≤ (Finset.range (6 ^ k + 1)).card +
          ((coeffBad k ×ˢ Finset.range (q + 1)).image (fun p => p.1 + 2 ^ k * p.2)).card :=
          Finset.card_union_le _ _
      _ ≤ (6 ^ k + 1) + (coeffBad k ×ˢ Finset.range (q + 1)).card := by
          rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_image_le _
      _ = 6 ^ k + 1 + B * (q + 1) := by rw [Finset.card_product, Finset.card_range, hBdef]
  have hc : Set.ncard {n : ℕ | 2 ≤ n ∧ n ≤ x ∧ NoStop n} ≤ 6 ^ k + 1 + B * (q + 1) := by
    calc Set.ncard {n : ℕ | 2 ≤ n ∧ n ≤ x ∧ NoStop n} ≤ Set.ncard (F : Set ℕ) :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet F)
      _ = F.card := Set.ncard_coe_finset F
      _ ≤ _ := hcardF
  have hqx : 2 ^ k * q ≤ x := by
    have := Nat.div_mul_le_self x (2 ^ k)
    rw [hq, Nat.mul_comm]; exact this
  have h1 : 2 * m * B * q ≤ 2 ^ k * q := Nat.mul_le_mul_right q hB.le
  have h2 := Nat.mul_le_mul_left m hc
  have e : m * (6 ^ k + 1 + B * (q + 1)) = m * (6 ^ k + 1 + B) + m * B * q := by ring
  have e' : 2 * m * B * q = 2 * (m * B * q) := by ring
  rw [e] at h2
  rw [e'] at h1
  omega

end Collatz.Loop
