import Collatz.S.S0004
import Collatz.S.S0007
namespace Collatz.P.S0004AuxA

open Collatz

theorem two_T_even {y : ℕ} (h : y % 2 = 0) : 2 * T y = y := by
  unfold T; rw [if_pos h]; omega

theorem two_T_odd {y : ℕ} (h : y % 2 = 1) : 2 * T y = 3 * y + 1 := by
  unfold T; rw [if_neg (by omega)]; omega

theorem inv (m k : ℕ) (hm : ∀ j, j ≤ k → m ≤ T^[j] m) : ∀ j, j ≤ k →
    2 ^ j * T^[j] m * m ^ (oddCount T m j) ≤ m * (3 * m + 1) ^ (oddCount T m j) := by
  intro j
  induction j with
  | zero => intro _; simp [oddCount]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hx := hm j (by omega)
    set x := T^[j] m with hxdef
    have hs : T^[j + 1] m = T x := Function.iterate_succ_apply' T j m
    simp only [oddCount]
    rw [hs, ← hxdef]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [h, Nat.add_zero]
      have := two_T_even h
      calc 2 ^ (j + 1) * T x * m ^ oddCount T m j
          = 2 ^ j * (2 * T x) * m ^ oddCount T m j := by ring
        _ = 2 ^ j * x * m ^ oddCount T m j := by rw [this]
        _ ≤ _ := ih'
    · rw [h]
      have h2 := two_T_odd h
      have key : (3 * x + 1) * m ≤ x * (3 * m + 1) := by nlinarith
      calc 2 ^ (j + 1) * T x * m ^ (oddCount T m j + 1)
          = 2 ^ j * (2 * T x) * m ^ oddCount T m j * m := by ring
        _ = 2 ^ j * m ^ oddCount T m j * ((3 * x + 1) * m) := by rw [h2]; ring
        _ ≤ 2 ^ j * m ^ oddCount T m j * (x * (3 * m + 1)) :=
            Nat.mul_le_mul_left _ key
        _ = (2 ^ j * x * m ^ oddCount T m j) * (3 * m + 1) := by ring
        _ ≤ (m * (3 * m + 1) ^ oddCount T m j) * (3 * m + 1) := Nat.mul_le_mul_right _ ih'
        _ = m * (3 * m + 1) ^ (oddCount T m j + 1) := by ring

end Collatz.P.S0004AuxA

theorem Collatz.P.S0004Aux.S0007 : Collatz.S.S0007 := by
  intro m k hm hk
  have h := Collatz.P.S0004AuxA.inv m k hk k le_rfl
  have hx := hk k le_rfl
  have h2 : m * (2 ^ k * m ^ Collatz.oddCount Collatz.T m k)
      ≤ m * (3 * m + 1) ^ Collatz.oddCount Collatz.T m k := by
    calc m * (2 ^ k * m ^ Collatz.oddCount Collatz.T m k)
        = 2 ^ k * m * m ^ Collatz.oddCount Collatz.T m k := by ring
      _ ≤ 2 ^ k * Collatz.T^[k] m * m ^ Collatz.oddCount Collatz.T m k := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hx
      _ ≤ _ := h
  exact Nat.le_of_mul_le_mul_left h2 hm

namespace Collatz.P.S0004AuxB

open Collatz

theorem small_reach : ∀ m, m < 32 → 0 < m → T^[70] m = 1 ∨ T^[70] m = 2 := by
  intro m hm hpos
  interval_cases m <;> decide +kernel

theorem oddCount_add' (n K : ℕ) : ∀ t,
    oddCount T n (K + t) = oddCount T n K + oddCount T (T^[K] n) t := by
  intro t
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    rw [← Nat.add_assoc]
    simp only [oddCount]
    rw [ih, Nat.add_comm K t, Function.iterate_add_apply]
    ring

theorem iter_period' {x p : ℕ} (h : T^[p] x = x) : ∀ t, T^[p * t] x = x := by
  intro t
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]

theorem iter_one' (j : ℕ) : T^[j] 1 = 1 ∨ T^[j] 1 = 2 := by
  induction j with
  | zero => left; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · right; decide
    · left; decide

theorem iter_pos' {n : ℕ} (h : 0 < n) : ∀ i, 0 < T^[i] n := by
  intro i
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize T^[i] n = x at ih ⊢
    unfold T; split_ifs <;> omega

theorem big_bound (m : ℕ) (hm : 32 ≤ m) : (3 * m + 1) ^ 5 < 256 * m ^ 5 := by
  have h1 : 32 * (3 * m + 1) ≤ 97 * m := by omega
  have h2 : (32 * (3 * m + 1)) ^ 5 ≤ (97 * m) ^ 5 := Nat.pow_le_pow_left h1 5
  have hpos : 0 < m ^ 5 := by positivity
  rw [mul_pow, mul_pow] at h2
  norm_num at h2
  nlinarith

theorem main (H : Collatz.S.S0007) : Collatz.S.S0004 := by
  intro n p hn hp hcyc hodd
  have hper : ∀ j, T^[j] n = T^[j % p] n := by
    intro j
    conv_lhs => rw [← Nat.mod_add_div j p, Function.iterate_add_apply, iter_period' hcyc]
  have hne : (Finset.image (fun i => T^[i] n) (Finset.range p)).Nonempty :=
    ⟨n, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩⟩
  set m := (Finset.image (fun i => T^[i] n) (Finset.range p)).min' hne with hmdef
  have hmem := Finset.min'_mem _ hne
  rw [← hmdef, Finset.mem_image] at hmem
  obtain ⟨i0, hi0, hi0m⟩ := hmem
  rw [Finset.mem_range] at hi0
  have hmin : ∀ j, m ≤ T^[j] n := by
    intro j
    rw [hper j]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), rfl⟩)
  have horb : ∀ j, T^[j] m = T^[j + i0] n := by
    intro j; rw [← hi0m, Function.iterate_add_apply]
  have hmcyc : T^[p] m = m := by
    rw [horb, Nat.add_comm, Function.iterate_add_apply, hcyc, hi0m]
  have hodd_eq : oddCount T m p = oddCount T n p := by
    have e1 := oddCount_add' n i0 p
    have e2 := oddCount_add' n p i0
    rw [hcyc] at e2
    rw [hi0m] at e1
    rw [Nat.add_comm i0 p] at e1
    omega
  have hmpos : 0 < m := by rw [← hi0m]; exact iter_pos' hn i0
  have hH := H m p hmpos (fun j _ => by rw [horb]; exact hmin _)
  rw [hodd_eq] at hH
  set a := oddCount T n p
  have hm31 : m < 32 := by
    by_contra hc
    rw [Nat.not_lt] at hc
    rcases Nat.eq_zero_or_pos a with ha | ha
    · rw [ha] at hH
      simp at hH
      have : 2 ≤ 2 ^ p := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
      omega
    · have h5 : (2 ^ p * m ^ a) ^ 5 ≤ ((3 * m + 1) ^ a) ^ 5 := Nat.pow_le_pow_left hH 5
      have h8 : 2 ^ (8 * a) ≤ 2 ^ (5 * p) := Nat.pow_le_pow_right (by norm_num) hodd
      have hL : (256 * m ^ 5) ^ a ≤ ((3 * m + 1) ^ 5) ^ a := by
        calc (256 * m ^ 5) ^ a = 2 ^ (8 * a) * m ^ (5 * a) := by
              rw [pow_mul, pow_mul, mul_pow]; norm_num
          _ ≤ 2 ^ (5 * p) * m ^ (5 * a) := Nat.mul_le_mul_right _ h8
          _ = (2 ^ p * m ^ a) ^ 5 := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
          _ ≤ ((3 * m + 1) ^ a) ^ 5 := h5
          _ = ((3 * m + 1) ^ 5) ^ a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a 5]
      have hlt : ((3 * m + 1) ^ 5) ^ a < (256 * m ^ 5) ^ a :=
        Nat.pow_lt_pow_left (big_bound m hc) (by omega)
      omega
  have hreach : ∃ K, T^[K] m = 1 := by
    rcases small_reach m hm31 hmpos with h | h
    · exact ⟨70, h⟩
    · exact ⟨71, by rw [Function.iterate_succ_apply', h]; decide⟩
  obtain ⟨K, hK⟩ := hreach
  have hall : ∀ j, T^[j] m = 1 ∨ T^[j] m = 2 := by
    intro j
    have hge : K ≤ p * K := Nat.le_mul_of_pos_left K hp
    have : T^[j] m = T^[j + (p * K - K)] (T^[K] m) := by
      rw [← Function.iterate_add_apply, show j + (p * K - K) + K = j + p * K by omega,
        Function.iterate_add_apply, iter_period' hmcyc]
    rw [this, hK]
    exact iter_one' _
  have hn : T^[p - i0] m = n := by
    rw [horb, Nat.sub_add_cancel hi0.le, hcyc]
  rw [← hn]
  exact hall _

end Collatz.P.S0004AuxB

theorem Collatz.P.S0004 : Collatz.S.S0004 := Collatz.P.S0004AuxB.main Collatz.P.S0004Aux.S0007
