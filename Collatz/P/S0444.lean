import Collatz.S.S0444

namespace Collatz.P

open Collatz Collatz.D

private def S : ℕ := 10 ^ 18

private def Valid (iv : ℕ × ℕ) (p q : ℕ) : Prop :=
  iv.1 * 3 ^ q ≤ S * 2 ^ p ∧ S * 2 ^ p ≤ iv.2 * 3 ^ q

private lemma S_pos : 0 < S := by norm_num [S]

private lemma step_mul {L1 U1 L2 U2 L3 U3 p1 q1 p2 q2 p3 q3 : ℕ}
    (h1 : Valid (L1, U1) p1 q1) (h2 : Valid (L2, U2) p2 q2)
    (hL : L3 * S ≤ L1 * L2) (hU : U1 * U2 ≤ U3 * S)
    (hp : p1 + p2 = p3) (hq : q1 + q2 = q3) :
    Valid (L3, U3) p3 q3 := by
  subst hp; subst hq
  rcases h1 with ⟨h1l, h1u⟩
  rcases h2 with ⟨h2l, h2u⟩
  have hS : 0 < S := S_pos
  constructor
  · have hmul : (L1 * L2) * 3 ^ (q1 + q2) ≤ S * (S * 2 ^ (p1 + p2)) := by
      have : (L1 * 3 ^ q1) * (L2 * 3 ^ q2) ≤ (S * 2 ^ p1) * (S * 2 ^ p2) :=
        Nat.mul_le_mul h1l h2l
      simpa [pow_add, mul_assoc, mul_left_comm, mul_comm] using this
    have hstep : S * (L3 * 3 ^ (q1 + q2)) ≤ S * (S * 2 ^ (p1 + p2)) := by
      calc S * (L3 * 3 ^ (q1 + q2)) = (L3 * S) * 3 ^ (q1 + q2) := by ring
        _ ≤ (L1 * L2) * 3 ^ (q1 + q2) := Nat.mul_le_mul_right _ hL
        _ ≤ S * (S * 2 ^ (p1 + p2)) := hmul
    exact Nat.le_of_mul_le_mul_left hstep hS
  · have hmul : S * (S * 2 ^ (p1 + p2)) ≤ (U1 * U2) * 3 ^ (q1 + q2) := by
      have : (S * 2 ^ p1) * (S * 2 ^ p2) ≤ (U1 * 3 ^ q1) * (U2 * 3 ^ q2) :=
        Nat.mul_le_mul h1u h2u
      simpa [pow_add, mul_assoc, mul_left_comm, mul_comm] using this
    have hstep : S * (S * 2 ^ (p1 + p2)) ≤ S * (U3 * 3 ^ (q1 + q2)) := by
      calc S * (S * 2 ^ (p1 + p2)) ≤ (U1 * U2) * 3 ^ (q1 + q2) := hmul
        _ ≤ (U3 * S) * 3 ^ (q1 + q2) := Nat.mul_le_mul_right _ hU
        _ = S * (U3 * 3 ^ (q1 + q2)) := by ring
    exact Nat.le_of_mul_le_mul_left hstep hS

private lemma target_valid : Valid (1000000064507268693, 1000000064507677041) 301994 190537 := by
  have iv_init0 : Valid (666666666666666666, 666666666666666667) 1 1 := ⟨by norm_num [S], by norm_num [S]⟩
  have iv_init1 : Valid (1333333333333333333, 1333333333333333334) 2 1 := ⟨by norm_num [S], by norm_num [S]⟩
  have iv1 : Valid (888888888888888887, 888888888888888890) 3 2 :=
    step_mul iv_init0 iv_init1 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv2 : Valid (790123456790123453, 790123456790123459) 6 4 :=
    step_mul iv1 iv1 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv3 : Valid (1053497942386831270, 1053497942386831280) 8 5 :=
    step_mul iv_init1 iv2 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv4 : Valid (1109857914613287257, 1109857914613287279) 16 10 :=
    step_mul iv3 iv3 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv5 : Valid (986540368545144226, 986540368545144250) 19 12 :=
    step_mul iv1 iv4 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv6 : Valid (973261898769188994, 973261898769189043) 38 24 :=
    step_mul iv5 iv5 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv7 : Valid (960162152302702561, 960162152302702634) 57 36 :=
    step_mul iv6 iv5 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv8 : Valid (1011528851808608453, 1011528851808608541) 65 41 :=
    step_mul iv3 iv7 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv9 : Valid (997914046257311161, 997914046257311273) 84 53 :=
    step_mul iv5 iv8 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv10 : Valid (995832443717638959, 995832443717639184) 168 106 :=
    step_mul iv9 iv9 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv11 : Valid (991682255960644564, 991682255960645014) 336 212 :=
    step_mul iv10 iv10 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv12 : Valid (989613652647265346, 989613652647265907) 420 265 :=
    step_mul iv11 iv9 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv13 : Valid (1001022761796411388, 1001022761796412044) 485 306 :=
    step_mul iv8 iv12 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv14 : Valid (1002046569634514974, 1002046569634516288) 970 612 :=
    step_mul iv13 iv13 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv15 : Valid (999956346842237345, 999956346842238769) 1054 665 :=
    step_mul iv9 iv14 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv16 : Valid (999912695590072872, 999912695590075721) 2108 1330 :=
    step_mul iv15 iv15 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv17 : Valid (999825398802205736, 999825398802211435) 4216 2660 :=
    step_mul iv16 iv16 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv18 : Valid (999781753266336713, 999781753266343837) 5270 3325 :=
    step_mul iv17 iv15 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv19 : Valid (999563554164310180, 999563554164324426) 10540 6650 :=
    step_mul iv18 iv18 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv20 : Valid (999519920058786445, 999519920058802114) 11594 7315 :=
    step_mul iv19 iv15 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv21 : Valid (999040070594322845, 999040070594354169) 23188 14630 :=
    step_mul iv20 iv20 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv22 : Valid (998996459340509977, 998996459340542723) 24242 15295 :=
    step_mul iv21 iv15 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv23 : Valid (1000018194753873693, 1000018194753907128) 24727 15601 :=
    step_mul iv13 iv22 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv24 : Valid (1000036389838796454, 1000036389838863326) 49454 31202 :=
    step_mul iv23 iv23 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv25 : Valid (999992735092502425, 999992735092570719) 50508 31867 :=
    step_mul iv15 iv24 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv26 : Valid (999985470237783730, 999985470237920318) 101016 63734 :=
    step_mul iv25 iv25 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv27 : Valid (1000003664727291975, 1000003664727462001) 125743 79335 :=
    step_mul iv23 iv26 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv28 : Valid (999996399793170495, 999996399793408815) 176251 111202 :=
    step_mul iv25 iv27 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  have iv29 : Valid (1000000064507268693, 1000000064507677041) 301994 190537 :=
    step_mul iv27 iv28 (by norm_num [S]) (by norm_num [S]) (by norm_num) (by norm_num)
  exact iv29

private lemma two_pow_le_half_three_pow {q : ℕ} (hq : 2 ≤ q) : 2 * 2 ^ q ≤ 3 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    calc 2 * 2 ^ (k + 1) = 2 * (2 * 2 ^ k) := by ring
      _ ≤ 2 * 3 ^ k := Nat.mul_le_mul_left 2 ih
      _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_right _ (by norm_num)
      _ = 3 ^ (k + 1) := by ring

private lemma d_coprime_23 {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (h : 3 ^ q < 2 ^ p) :
    (2 ^ p - 3 ^ q) % 2 = 1 ∧ (2 ^ p - 3 ^ q) % 3 ≠ 0 := by
  have a : 3 ^ q % 2 = 1 := by
    clear h hq
    induction q with
    | zero => norm_num
    | succ q ih => rw [pow_succ, Nat.mul_mod, ih]
  have b : 2 ^ p % 3 ≠ 0 := by
    clear h hp
    induction p with
    | zero => norm_num
    | succ p ih =>
      rw [pow_succ, Nat.mul_mod]
      have h12 : 2 ^ p % 3 = 1 ∨ 2 ^ p % 3 = 2 := by omega
      rcases h12 with h1 | h2
      · rw [h1]; norm_num
      · rw [h2]; norm_num
  have c : 2 ^ p % 2 = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_succ]; omega
  have e : 3 ^ q % 3 = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [pow_succ]; omega
  omega

private lemma oddCount_succ_eq (f : ℕ → ℕ) (x k : ℕ) :
    oddCount f x (k + 1) = oddCount f x k + if f^[k] x % 2 = 1 then 1 else 0 := by
  show oddCount f x k + f^[k] x % 2 = _
  split_ifs <;> omega

private lemma oddCount_add_eq (f : ℕ → ℕ) (x a b : ℕ) :
    oddCount f x (a + b) = oddCount f x a + oddCount f (f^[a] x) b := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount_succ_eq, oddCount_succ_eq, ih, Nat.add_assoc]
    rw [Nat.add_comm a b, Function.iterate_add_apply]

private lemma rising {n d q c : ℕ} (hd : d % 2 = 1) (h : n + d = 2 ^ q * c)
    (i : ℕ) (hi : i ≤ q) :
    (T3d d)^[i] n + d = 2 ^ (q - i) * (3 ^ i * c) ∧
    oddCount (T3d d) n i = i := by
  induction i with
  | zero =>
    simp [oddCount, h]
  | succ i ih =>
    obtain ⟨hval, hcnt⟩ := ih (by omega)
    have hqi : q - i = (q - (i + 1)) + 1 := by omega
    have hsum_even : ((T3d d)^[i] n + d) % 2 = 0 := by
      have hfac : (T3d d)^[i] n + d = 2 * (2 ^ (q - (i + 1)) * (3 ^ i * c)) := by
        rw [hval, hqi, pow_succ]; ring
      omega
    have hodd : (T3d d)^[i] n % 2 = 1 := by omega
    have hstep : T3d d ((T3d d)^[i] n) + d = 2 ^ (q - (i + 1)) * (3 ^ (i + 1) * c) := by
      have hT : T3d d ((T3d d)^[i] n) = (3 * (T3d d)^[i] n + d) / 2 := by
        show (if (T3d d)^[i] n % 2 = 0 then _ else _) = _
        simp [hodd]
      have h2 : 2 * T3d d ((T3d d)^[i] n) = 3 * (T3d d)^[i] n + d := by
        rw [hT]
        have : (3 * (T3d d)^[i] n + d) % 2 = 0 := by omega
        omega
      have h2add : 2 * (T3d d ((T3d d)^[i] n) + d) = 3 * ((T3d d)^[i] n + d) := by omega
      rw [hval, hqi, pow_succ] at h2add
      have hring : 3 * (2 ^ (q - (i + 1)) * 2 * (3 ^ i * c)) =
          2 * (2 ^ (q - (i + 1)) * (3 ^ (i + 1) * c)) := by ring
      omega
    constructor
    · rw [Function.iterate_succ_apply']
      exact hstep
    · rw [oddCount_succ_eq, hcnt, hodd]
      simp

private lemma falling {m d r : ℕ} (k : ℕ) (hk : k ≤ r) :
    (T3d d)^[k] (2 ^ r * m) = 2 ^ (r - k) * m ∧
    oddCount (T3d d) (2 ^ r * m) k = 0 := by
  induction k with
  | zero =>
    simp [oddCount]
  | succ k ih =>
    obtain ⟨hval, hcnt⟩ := ih (by omega)
    have hrk : r - k = (r - (k + 1)) + 1 := by omega
    have heven : (T3d d)^[k] (2 ^ r * m) % 2 = 0 := by
      have hfac : (T3d d)^[k] (2 ^ r * m) = 2 * (2 ^ (r - (k + 1)) * m) := by
        rw [hval, hrk, pow_succ]; ring
      omega
    have hstep : T3d d ((T3d d)^[k] (2 ^ r * m)) = 2 ^ (r - (k + 1)) * m := by
      have hT : T3d d ((T3d d)^[k] (2 ^ r * m)) = (T3d d)^[k] (2 ^ r * m) / 2 := by
        show (if (T3d d)^[k] (2 ^ r * m) % 2 = 0 then _ else _) = _
        simp [heven]
      rw [hT, hval, hrk, pow_succ]
      have hfac : 2 ^ (r - (k + 1)) * 2 * m = 2 * (2 ^ (r - (k + 1)) * m) := by ring
      omega
    constructor
    · rw [Function.iterate_succ_apply']
      exact hstep
    · rw [oddCount_succ_eq, hcnt, heven]
      simp

private lemma one_run_witness {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    (h3q_lt_2p : 3 ^ q < 2 ^ p)
    (h6qd_le_n : 6 * q * (2 ^ p - 3 ^ q) ≤ 3 ^ q - 2 ^ q) :
    Collatz.S.S0444 := by
  let d : ℕ := 2 ^ p - 3 ^ q
  let n : ℕ := 3 ^ q - 2 ^ q
  have h2q_half : 2 * 2 ^ q ≤ 3 ^ q := two_pow_le_half_three_pow hq
  have h2q_lt_3q : 2 ^ q < 3 ^ q := by
    have : 0 < 2 ^ q := Nat.pow_pos (by norm_num)
    omega
  have hn_pos : 0 < n := by omega
  have hd_cop : d % 2 = 1 ∧ d % 3 ≠ 0 := d_coprime_23 (by omega) (by omega) h3q_lt_2p
  let c : ℕ := 2 ^ (p - q) - 1
  have hnd : n + d = 2 ^ q * c := by
    have h1 : n + d = 2 ^ p - 2 ^ q := by omega
    have h2 : 2 ^ p = 2 ^ q * 2 ^ (p - q) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1, h2]
    calc 2 ^ q * 2 ^ (p - q) - 2 ^ q = 2 ^ q * 2 ^ (p - q) - 2 ^ q * 1 := by ring
      _ = 2 ^ q * (2 ^ (p - q) - 1) := (Nat.mul_sub_left_distrib _ _ _).symm
  have hAtQ : (T3d d)^[q] n = 2 ^ (p - q) * n := by
    have hr := (rising hd_cop.1 hnd q le_rfl).1
    simp only [Nat.sub_self, pow_zero, one_mul] at hr
    have h2p : 2 ^ p = 2 ^ q * 2 ^ (p - q) := by
      rw [← pow_add]; congr 1; omega
    have h3 : 3 ^ q * c = 2 ^ (p - q) * 3 ^ q - 3 ^ q := by
      simp only [c]
      rw [Nat.mul_sub_left_distrib, mul_one, mul_comm]
    have h4 : 2 ^ (p - q) * n + d = 2 ^ (p - q) * 3 ^ q - 3 ^ q := by
      have h5 : 2 ^ (p - q) * n = 2 ^ (p - q) * 3 ^ q - 2 ^ p := by
        simp only [n]
        rw [Nat.mul_sub_left_distrib, h2p, mul_comm (2 ^ q) (2 ^ (p - q))]
      have h6 : 2 ^ p ≤ 2 ^ (p - q) * 3 ^ q := by
        rw [h2p, mul_comm (2 ^ q) (2 ^ (p - q))]
        exact Nat.mul_le_mul_left _ h2q_lt_3q.le
      omega
    omega
  have hodd_q : oddCount (T3d d) n q = q := (rising hd_cop.1 hnd q le_rfl).2
  have hodd_p : oddCount (T3d d) n p = q := by
    have hpq : p = q + (p - q) := by omega
    rw [hpq, oddCount_add_eq, hodd_q, hAtQ, (falling (m := n) (d := d) (r := p - q) (p - q) le_rfl).2]
    omega
  have hcyc : (T3d d)^[p] n = n := by
    have hpq : p = (p - q) + q := by omega
    rw [hpq, Function.iterate_add_apply, hAtQ]
    have hf := (falling (m := n) (d := d) (r := p - q) (p - q) le_rfl).1
    simp only [Nat.sub_self, pow_zero, one_mul] at hf
    exact hf
  have hodd_lt_q : ∀ i, i < q → (T3d d)^[i] n % 2 = 1 ∧ n ≤ (T3d d)^[i] n := by
    intro i hi
    have hr := (rising hd_cop.1 hnd i hi.le).1
    have hqi : q - i = (q - (i + 1)) + 1 := by omega
    have hsum_even : ((T3d d)^[i] n + d) % 2 = 0 := by
      have hfac : (T3d d)^[i] n + d = 2 * (2 ^ (q - (i + 1)) * (3 ^ i * c)) := by
        rw [hr, hqi, pow_succ]; ring
      omega
    have hodd_i : (T3d d)^[i] n % 2 = 1 := by omega
    have hge_n : n ≤ (T3d d)^[i] n := by
      have hpow : 2 ^ q ≤ 2 ^ (q - i) * 3 ^ i := by
        have h2q_split : 2 ^ q = 2 ^ (q - i) * 2 ^ i := by
          rw [← pow_add]; congr 1; omega
        rw [h2q_split]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) i)
      have hmul : 2 ^ q * c ≤ 2 ^ (q - i) * (3 ^ i * c) := by
        calc 2 ^ q * c ≤ (2 ^ (q - i) * 3 ^ i) * c := Nat.mul_le_mul_right c hpow
          _ = 2 ^ (q - i) * (3 ^ i * c) := by ring
      omega
    exact ⟨hodd_i, hge_n⟩
  have heven_ge_q : ∀ i, q ≤ i → i < p → (T3d d)^[i] n % 2 = 0 := by
    intro i hqi hip
    have hi_eq : i = (i - q) + q := by omega
    rw [hi_eq, Function.iterate_add_apply, hAtQ]
    have hf := (falling (m := n) (d := d) (r := p - q) (i - q) (by omega)).1
    rw [hf]
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p - q - (i - q) ≠ 0)
    have hfac : 2 ^ (p - q - (i - q)) * n = 2 * (2 ^ l * n) := by
      rw [hl, pow_succ]; ring
    omega
  have hfilt : (Finset.range p).filter
      (fun i => (T3d d)^[i] n % 2 = 0 ∧ (T3d d)^[i + 1] n % 2 = 1) = {p - 1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hip, hev, hodd1⟩
      by_contra hne
      by_cases hltq : i < q
      · have := (hodd_lt_q i hltq).1; omega
      · have := heven_ge_q (i + 1) (by omega) (by omega); omega
    · rintro rfl
      refine ⟨by omega, heven_ge_q (p - 1) (by omega) (by omega), ?_⟩
      have hp1 : p - 1 + 1 = p := by omega
      rw [hp1, hcyc]
      exact (hodd_lt_q 0 (by omega)).1
  refine ⟨d, n, p, hd_cop.1, hd_cop.2, hn_pos, ?_, hcyc, ?_⟩
  · rw [hodd_p]; exact h3q_lt_2p
  · intro i hip hodd_i
    rw [hodd_p, hfilt, Finset.card_singleton]
    have hiq : i < q := by
      by_contra hge
      have := heven_ge_q i (by omega) hip
      omega
    have hge_n : n ≤ (T3d d)^[i] n := (hodd_lt_q i hiq).2
    have h6 : 3 * d * q * (1 + 1) = 6 * q * d := by ring
    rw [h6]
    exact le_trans h6qd_le_n hge_n

private lemma s0444_from_valid {L U p q : ℕ}
    (hval : Valid (L, U) p q)
    (hq : 2 ≤ q) (hqp : q < p) (hL : S < L) (hSU : S ≤ U)
    (hU : 12 * q * (U - S) ≤ S) : Collatz.S.S0444 := by
  have h3q_lt_2p : 3 ^ q < 2 ^ p := by
    have h1 : L * 3 ^ q ≤ S * 2 ^ p := hval.1
    have h2 : S * 3 ^ q < L * 3 ^ q :=
      Nat.mul_lt_mul_of_pos_right hL (Nat.pow_pos (by norm_num))
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h2 h1)
  have h2q_half : 2 * 2 ^ q ≤ 3 ^ q := two_pow_le_half_three_pow hq
  have h6qd_le_n : 6 * q * (2 ^ p - 3 ^ q) ≤ 3 ^ q - 2 ^ q := by
    have hSd : S * (2 ^ p - 3 ^ q) ≤ (U - S) * 3 ^ q := by
      have h1 : S * (2 ^ p - 3 ^ q) + S * 3 ^ q = S * 2 ^ p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel h3q_lt_2p.le]
      have h2 : (U - S) * 3 ^ q + S * 3 ^ q = U * 3 ^ q := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hSU]
      have hval2 : S * 2 ^ p ≤ U * 3 ^ q := hval.2
      omega
    have h12qd : 12 * q * (2 ^ p - 3 ^ q) ≤ 3 ^ q := by
      have hstep : S * (12 * q * (2 ^ p - 3 ^ q)) ≤ S * 3 ^ q := by
        calc S * (12 * q * (2 ^ p - 3 ^ q))
            = 12 * q * (S * (2 ^ p - 3 ^ q)) := by ring
          _ ≤ 12 * q * ((U - S) * 3 ^ q) := Nat.mul_le_mul_left _ hSd
          _ = (12 * q * (U - S)) * 3 ^ q := by ring
          _ ≤ S * 3 ^ q := Nat.mul_le_mul_right _ hU
      exact Nat.le_of_mul_le_mul_left hstep S_pos
    have h2x : 2 * (6 * q * (2 ^ p - 3 ^ q)) = 12 * q * (2 ^ p - 3 ^ q) := by ring
    omega
  exact one_run_witness hq hqp h3q_lt_2p h6qd_le_n

theorem S0444 : Collatz.S.S0444 :=
  s0444_from_valid target_valid (by norm_num) (by norm_num)
    (by norm_num [S]) (by norm_num [S]) (by norm_num [S])

end Collatz.P
