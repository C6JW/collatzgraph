import Collatz.S.S0311

namespace Collatz.P.S0311Aux

open Collatz

private lemma T_iter_succ (n k : ℕ) : T^[k + 1] n = T (T^[k] n) :=
  Function.iterate_succ_apply' T k n

private lemma odd_run_eq (n a L : ℕ) (hodd : ∀ j, j < L → T^[a + j] n % 2 = 1) :
    2 ^ L * (T^[a + L] n + 1) = 3 ^ L * (T^[a] n + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ih' := ih (fun j hj => hodd j (by omega))
    have hL : T^[a + L] n % 2 = 1 := hodd L (by omega)
    have hstep : T^[a + L + 1] n = (3 * T^[a + L] n + 1) / 2 := by
      rw [T_iter_succ]; generalize T^[a + L] n = x at hL ⊢; unfold T; simp [hL]
    have h2 : 2 * (T^[a + L + 1] n + 1) = 3 * (T^[a + L] n + 1) := by omega
    calc 2 ^ (L + 1) * (T^[a + (L + 1)] n + 1)
        = 2 ^ L * (2 * (T^[a + L + 1] n + 1)) := by rw [← add_assoc]; ring
      _ = 2 ^ L * (3 * (T^[a + L] n + 1)) := by rw [h2]
      _ = 3 * (2 ^ L * (T^[a + L] n + 1)) := by ring
      _ = 3 * (3 ^ L * (T^[a] n + 1)) := by rw [ih']
      _ = 3 ^ (L + 1) * (T^[a] n + 1) := by ring

private lemma odd_run_pow_le (n a L : ℕ) (hodd : ∀ j, j < L → T^[a + j] n % 2 = 1) :
    2 ^ L ≤ T^[a] n + 1 := by
  have heq := odd_run_eq n a L hodd
  have hdvd : 2 ^ L ∣ 3 ^ L * (T^[a] n + 1) := ⟨T^[a + L] n + 1, heq.symm⟩
  have hcop : Nat.Coprime (2 ^ L) (3 ^ L) := (by decide : Nat.Coprime 2 3).pow L L
  exact Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdvd)

private lemma even_run_eq (n a L : ℕ) (heven : ∀ j, j < L → T^[a + j] n % 2 = 0) :
    2 ^ L * T^[a + L] n = T^[a] n := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ih' := ih (fun j hj => heven j (by omega))
    have hL : T^[a + L] n % 2 = 0 := heven L (by omega)
    have hstep : T^[a + L + 1] n = T^[a + L] n / 2 := by
      rw [T_iter_succ]; generalize T^[a + L] n = x at hL ⊢; unfold T; simp [hL]
    have h2 : 2 * T^[a + L + 1] n = T^[a + L] n := by omega
    calc 2 ^ (L + 1) * T^[a + (L + 1)] n
        = 2 ^ L * (2 * T^[a + L + 1] n) := by rw [← add_assoc]; ring
      _ = 2 ^ L * T^[a + L] n := by rw [h2]
      _ = T^[a] n := ih'

private lemma no_switch_len (n k B : ℕ)
    (hodd_le : ∀ a L, a + L ≤ k → (∀ j, j < L → T^[a + j] n % 2 = 1) → L ≤ B)
    (heven_le : ∀ a L, a + L ≤ k → (∀ j, j < L → T^[a + j] n % 2 = 0) → L ≤ B)
    (a b : ℕ) (hab : a ≤ b) (hbk : b ≤ k)
    (hnosw : ∀ i, a ≤ i → i + 1 < b → ¬(T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)) :
    b - a ≤ 2 * B := by
  classical
  by_cases hex : ∃ j, a ≤ j ∧ j < b ∧ T^[j] n % 2 = 0
  · let c := Nat.find hex
    have hc : a ≤ c ∧ c < b ∧ T^[c] n % 2 = 0 := Nat.find_spec hex
    have hc_min : ∀ j, j < c → ¬(a ≤ j ∧ j < b ∧ T^[j] n % 2 = 0) :=
      fun j hj => Nat.find_min hex hj
    have h1 : c - a ≤ B := by
      apply hodd_le a (c - a) (by omega)
      intro j hj
      have hnot := hc_min (a + j) (by omega)
      have hne : T^[a + j] n % 2 ≠ 0 := fun h0 => hnot ⟨by omega, by omega, h0⟩
      omega
    have h2 : b - c ≤ B := by
      apply heven_le c (b - c) (by omega)
      intro j hj
      induction j with
      | zero => simpa using hc.2.2
      | succ j ihj =>
        have hprev : T^[c + j] n % 2 = 0 := ihj (by omega)
        have hns := hnosw (c + j) (by omega) (by omega)
        have hne1 : T^[c + j + 1] n % 2 ≠ 1 := fun h1 => hns ⟨hprev, h1⟩
        have : c + (j + 1) = c + j + 1 := by omega
        rw [this]
        omega
    omega
  · have h1 : b - a ≤ B := by
      apply hodd_le a (b - a) (by omega)
      intro j hj
      have hne : T^[a + j] n % 2 ≠ 0 := fun h0 => hex ⟨a + j, by omega, by omega, h0⟩
      omega
    omega

private lemma partition_bound (n k B : ℕ)
    (hodd_le : ∀ a L, a + L ≤ k → (∀ j, j < L → T^[a + j] n % 2 = 1) → L ≤ B)
    (heven_le : ∀ a L, a + L ≤ k → (∀ j, j < L → T^[a + j] n % 2 = 0) → L ≤ B) :
    ∀ m a b : ℕ, a ≤ b → b ≤ k →
      ((Finset.Ico a b).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card ≤ m →
      b - a ≤ 2 * B * (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro a b hab hbk hcard
    have hempty : (Finset.Ico a b).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hlen : b - a ≤ 2 * B := by
      apply no_switch_len n k B hodd_le heven_le a b hab hbk
      intro i hai hib hsw
      have hmem : i ∈ (Finset.Ico a b).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hai, by omega⟩, hsw⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty i hmem
    omega
  | succ m ih =>
    intro a b hab hbk hcard
    set S := (Finset.Ico a b).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)
    by_cases hne : S.Nonempty
    · let s := S.min' hne
      have hs_mem : s ∈ S := Finset.min'_mem S hne
      have hs_ico : a ≤ s ∧ s < b := Finset.mem_Ico.mp (Finset.mem_filter.mp hs_mem).1
      have hfirst : (s + 1) - a ≤ 2 * B := by
        apply no_switch_len n k B hodd_le heven_le a (s + 1) (by omega) (by omega)
        intro i hai his hsw
        have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hai, by omega⟩, hsw⟩
        have hs_le : s ≤ i := Finset.min'_le S i hi_mem
        omega
      have hsub : (Finset.Ico (s + 1) b).filter
          (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1) ⊆ S.erase s := by
        intro i hi
        have hi' := Finset.mem_filter.mp hi
        have hi_ico := Finset.mem_Ico.mp hi'.1
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, hi_ico.2⟩, hi'.2⟩⟩
      have hcard_rest : ((Finset.Ico (s + 1) b).filter
          (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card ≤ m := by
        have hle1 := Finset.card_le_card hsub
        have hle2 : (S.erase s).card + 1 = S.card := Finset.card_erase_add_one hs_mem
        omega
      have hrest := ih (s + 1) b (by omega) hbk hcard_rest
      have : b - a = ((s + 1) - a) + (b - (s + 1)) := by omega
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hlen : b - a ≤ 2 * B := by
        apply no_switch_len n k B hodd_le heven_le a b hab hbk
        intro i hai hib hsw
        have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hai, by omega⟩, hsw⟩
        rw [hne] at hmem
        exact Finset.notMem_empty i hmem
      nlinarith

end Collatz.P.S0311Aux

theorem Collatz.P.S0311 : Collatz.S.S0311 := by
  intro h310 h008 _h007
  refine ⟨98, ?_⟩
  intro n k hn hcross hstay
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    simp [Collatz.oddCount] at hcross
  have hn_lt : n < k ^ 15 := by
    by_contra hge
    obtain ⟨j, hjk, hjlt⟩ := h008 n k hn hk_pos (by omega) hcross
    have := hstay j hjk
    omega
  set B := 49 * (Nat.log 2 k + 1)
  have hval_bound : ∀ i, i ≤ k → Collatz.T^[i] n + 1 < 2 ^ B := by
    intro i hi
    have h310_i : Collatz.T^[i] n ≤ (n + i) ^ 3 :=
      h310 n i hn (fun j hj => hstay j (by omega))
    have hk_le : k ≤ k ^ 15 := Nat.le_self_pow (by omega) k
    have hni : n + i ≤ 2 * k ^ 15 := by omega
    have hcube : (n + i) ^ 3 ≤ (2 * k ^ 15) ^ 3 := Nat.pow_le_pow_left hni 3
    have h16 : Collatz.T^[i] n + 1 ≤ 16 * k ^ 45 := by
      have hk45 : 1 ≤ k ^ 45 := Nat.one_le_pow 45 k (by omega)
      calc Collatz.T^[i] n + 1 ≤ (n + i) ^ 3 + 1 := by omega
        _ ≤ (2 * k ^ 15) ^ 3 + 1 := by omega
        _ = 8 * k ^ 45 + 1 := by ring
        _ ≤ 16 * k ^ 45 := by nlinarith
    have hk_log : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by omega) k
    have hk45_lt : k ^ 45 < (2 ^ (Nat.log 2 k + 1)) ^ 45 :=
      Nat.pow_lt_pow_left hk_log (by omega)
    have hpow_le : 2 ^ (4 + 45 * (Nat.log 2 k + 1)) ≤ 2 ^ B :=
      Nat.pow_le_pow_right (by omega) (by dsimp [B]; omega)
    calc Collatz.T^[i] n + 1 ≤ 16 * k ^ 45 := h16
      _ < 16 * (2 ^ (Nat.log 2 k + 1)) ^ 45 := by nlinarith
      _ = 2 ^ (4 + 45 * (Nat.log 2 k + 1)) := by
          rw [← pow_mul, pow_add, mul_comm 45]; norm_num
      _ ≤ 2 ^ B := hpow_le
  have hodd_le : ∀ a L, a + L ≤ k → (∀ j, j < L → Collatz.T^[a + j] n % 2 = 1) → L ≤ B := by
    intro a L haL hodd
    have h2L : 2 ^ L ≤ Collatz.T^[a] n + 1 := Collatz.P.S0311Aux.odd_run_pow_le n a L hodd
    have hlt : 2 ^ L < 2 ^ B := lt_of_le_of_lt h2L (hval_bound a (by omega))
    by_contra hgt
    have : 2 ^ B ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have heven_le : ∀ a L, a + L ≤ k → (∀ j, j < L → Collatz.T^[a + j] n % 2 = 0) → L ≤ B := by
    intro a L haL heven
    have heq : 2 ^ L * Collatz.T^[a + L] n = Collatz.T^[a] n :=
      Collatz.P.S0311Aux.even_run_eq n a L heven
    have hge : 1 ≤ Collatz.T^[a + L] n := by have := hstay (a + L) haL; omega
    have h2L : 2 ^ L ≤ Collatz.T^[a] n := by nlinarith
    have hlt : 2 ^ L < 2 ^ B := lt_of_le_of_lt (by omega) (hval_bound a (by omega))
    by_contra hgt
    have : 2 ^ B ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpart := Collatz.P.S0311Aux.partition_bound n k B hodd_le heven_le
    ((Finset.range k).filter (fun i => Collatz.T^[i] n % 2 = 0 ∧ Collatz.T^[i + 1] n % 2 = 1)).card
    0 k (by omega) (le_refl _) (by rw [Nat.Ico_zero_eq_range])
  simp only [Nat.sub_zero] at hpart
  have h2B : 2 * B = 98 * (Nat.log 2 k + 1) := by dsimp [B]; ring
  rw [h2B] at hpart
  calc k ≤ 98 * (Nat.log 2 k + 1) *
        (((Finset.range k).filter
          (fun i => Collatz.T^[i] n % 2 = 0 ∧ Collatz.T^[i + 1] n % 2 = 1)).card + 1) := hpart
    _ = 98 * (((Finset.range k).filter
          (fun i => Collatz.T^[i] n % 2 = 0 ∧ Collatz.T^[i + 1] n % 2 = 1)).card + 1) *
        (Nat.log 2 k + 1) := by ring
