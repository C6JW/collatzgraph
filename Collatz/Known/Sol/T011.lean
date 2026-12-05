import Collatz.Known.Tasks.T011
import Collatz.Known.Sol.T003

namespace Collatz.Loop

/-! Odd backward tree from 5. A node `m` (odd, `3 ∤ m`) has odd preimages
`(2^(j0+1+2t) m − 1)/3`, `t = 0,1,2`, which are `c, 4c+1, 16c+5` for `c = c0 m`;
exactly one of them is `≡ 0 mod 3`, the other two are the children. -/

def j0 (m : ℕ) : ℕ := if m % 3 = 2 then 0 else 1

def c0 (m : ℕ) : ℕ := (2 ^ (j0 m + 1) * m - 1) / 3

def cand (m t : ℕ) : ℕ := if t = 0 then c0 m else if t = 1 then 4 * c0 m + 1 else 16 * c0 m + 5

def tsel (m b : ℕ) : ℕ := if c0 m % 3 = 0 then b + 1 else if c0 m % 3 = 1 then b else 2 * b

def child (m b : ℕ) : ℕ := cand m (tsel m b)

theorem j0_le (m : ℕ) : j0 m ≤ 1 := by unfold j0; split_ifs <;> omega

theorem c0_spec {m : ℕ} (h3 : m % 3 ≠ 0) : 3 * c0 m + 1 = 2 ^ (j0 m + 1) * m := by
  unfold c0 j0
  split_ifs with h
  · rw [show (2 : ℕ) ^ (0 + 1) = 2 by norm_num]; omega
  · rw [show (2 : ℕ) ^ (1 + 1) = 4 by norm_num]; omega

theorem c0_odd {m : ℕ} (h3 : m % 3 ≠ 0) : c0 m % 2 = 1 := by
  have h : 3 * c0 m + 1 = 2 * (2 ^ j0 m * m) := by rw [c0_spec h3]; ring
  generalize 2 ^ j0 m * m = Y at h
  omega

theorem tsel_le (m b : ℕ) (hb : b < 2) : tsel m b ≤ 2 := by unfold tsel; split_ifs <;> omega

theorem tsel_lt (m : ℕ) : tsel m 0 < tsel m 1 := by unfold tsel; split_ifs <;> omega

theorem cand_spec (m t : ℕ) (ht : t ≤ 2) : 3 * cand m t + 1 = 4 ^ t * (3 * c0 m + 1) := by
  interval_cases t <;> simp [cand] <;> ring

theorem cand_mono (m t t' : ℕ) (h : t < t') (ht : t' ≤ 2) : cand m t < cand m t' := by
  have : t ≤ 1 := by omega
  interval_cases t <;> interval_cases t' <;> simp [cand] <;> omega

theorem child_spec {m b : ℕ} (h3 : m % 3 ≠ 0) (hb : b < 2) :
    3 * child m b + 1 = 2 * (2 ^ (j0 m + 2 * tsel m b) * m) := by
  unfold child
  rw [cand_spec _ _ (tsel_le m b hb), c0_spec h3]
  have : (4 : ℕ) ^ tsel m b = 2 ^ (2 * tsel m b) := by rw [pow_mul]; norm_num
  rw [this]; ring

theorem child_odd {m b : ℕ} (h3 : m % 3 ≠ 0) : child m b % 2 = 1 := by
  have := c0_odd h3
  unfold child cand; split_ifs <;> omega

theorem child_mod3 {m b : ℕ} (hb : b < 2) : child m b % 3 ≠ 0 := by
  rcases (show b = 0 ∨ b = 1 by omega) with hb | hb <;> subst hb <;>
  rcases (show c0 m % 3 = 0 ∨ c0 m % 3 = 1 ∨ c0 m % 3 = 2 by omega) with hc | hc | hc <;>
    simp [child, tsel, cand, hc] <;> omega

theorem child_le {m b : ℕ} (h3 : m % 3 ≠ 0) (hb : b < 2) : child m b ≤ 22 * m := by
  have h := child_spec h3 hb
  have hj := j0_le m
  have ht := tsel_le m b hb
  have hp : 2 ^ (j0 m + 2 * tsel m b) * m ≤ 2 ^ 5 * m :=
    Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) (by omega))
  omega

theorem T_double (y : ℕ) : T (2 * y) = y := by unfold T; rw [if_pos (by omega)]; omega

theorem iterate_T_two_pow (m : ℕ) : ∀ e, T^[e] (2 ^ e * m) = m := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ e) 2, mul_assoc, T_double, ih]

theorem reaches_trans {a b c : ℕ} (h1 : Reaches T a b) (h2 : Reaches T b c) : Reaches T a c := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩

theorem child_reaches {m b : ℕ} (h3 : m % 3 ≠ 0) (hb : b < 2) : Reaches T (child m b) m := by
  have hT := two_T_odd' (child_odd (b := b) h3)
  rw [child_spec h3 hb] at hT
  have hT' := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hT
  exact ⟨j0 m + 2 * tsel m b + 1, by rw [Function.iterate_succ_apply, hT', iterate_T_two_pow]⟩

theorem two_pow_mul_inj : ∀ e e' m m' : ℕ, m % 2 = 1 → m' % 2 = 1 →
    2 ^ e * m = 2 ^ e' * m' → m = m' := by
  intro e
  induction e with
  | zero =>
    intro e' m m' hm hm' h
    rcases e' with _ | e'
    · simpa using h
    · have : m = 2 * (2 ^ e' * m') := by rw [← mul_assoc, ← pow_succ']; simpa using h
      generalize 2 ^ e' * m' = Y at this; omega
  | succ e ih =>
    intro e' m m' hm hm' h
    rcases e' with _ | e'
    · have : m' = 2 * (2 ^ e * m) := by rw [← mul_assoc, ← pow_succ']; simpa using h.symm
      generalize 2 ^ e * m = Y at this; omega
    · apply ih e' m m' hm hm'
      have : 2 * (2 ^ e * m) = 2 * (2 ^ e' * m') := by
        rw [← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_succ']; exact h
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) this

theorem child_inj {m m' b b' : ℕ} (hm : m % 2 = 1) (hm' : m' % 2 = 1) (h3 : m % 3 ≠ 0)
    (h3' : m' % 3 ≠ 0) (hb : b < 2) (hb' : b' < 2) (h : child m b = child m' b') :
    m = m' ∧ b = b' := by
  have e1 := child_spec h3 hb
  have e2 := child_spec h3' hb'
  rw [h, e2] at e1
  have e3 := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) e1
  have hmm := two_pow_mul_inj _ _ _ _ hm' hm e3
  subst hmm
  refine ⟨rfl, ?_⟩
  by_contra hne
  rcases (show (b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 0) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    subst h1 h2
  · exact absurd h (ne_of_lt (cand_mono _ _ _ (tsel_lt m') (tsel_le m' 1 (by norm_num))))
  · exact absurd h.symm (ne_of_lt (cand_mono _ _ _ (tsel_lt m') (tsel_le m' 1 (by norm_num))))

def node : ℕ → ℕ → ℕ
  | 0, _ => 5
  | d + 1, c => child (node d (c / 2)) (c % 2)

theorem node_props : ∀ d c, node d c % 2 = 1 ∧ node d c % 3 ≠ 0 ∧ node d c ≤ 5 * 22 ^ d ∧
    Reaches T (node d c) 1 := by
  intro d
  induction d with
  | zero =>
    intro c
    show 5 % 2 = 1 ∧ 5 % 3 ≠ 0 ∧ 5 ≤ 5 * 22 ^ 0 ∧ Reaches T 5 1
    exact ⟨by norm_num, by norm_num, by norm_num, 4, by decide⟩
  | succ d ih =>
    intro c
    obtain ⟨_, h3, hle, hr⟩ := ih (c / 2)
    have hb : c % 2 < 2 := Nat.mod_lt _ (by norm_num)
    refine ⟨child_odd h3, child_mod3 hb, ?_, reaches_trans (child_reaches h3 hb) hr⟩
    show child (node d (c / 2)) (c % 2) ≤ 5 * 22 ^ (d + 1)
    have := child_le h3 hb
    rw [pow_succ]
    nlinarith

theorem node_inj : ∀ d c c', c < 2 ^ d → c' < 2 ^ d → node d c = node d c' → c = c' := by
  intro d
  induction d with
  | zero => intro c c' hc hc' _; simp at hc hc'; omega
  | succ d ih =>
    intro c c' hc hc' h
    obtain ⟨hm, h3, -, -⟩ := node_props d (c / 2)
    obtain ⟨hm', h3', -, -⟩ := node_props d (c' / 2)
    obtain ⟨e1, e2⟩ := child_inj hm hm' h3 h3' (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) h
    rw [pow_succ] at hc hc'
    have := ih (c / 2) (c' / 2) (by omega) (by omega) e1
    omega

theorem count_lb (d x : ℕ) (hx : 5 * 22 ^ d ≤ x) :
    2 ^ d ≤ Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n 1} := by
  have hfin : Set.Finite {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n 1} :=
    (Set.finite_Iic x).subset (fun n hn => hn.2.1)
  have hcard : ((Finset.range (2 ^ d)).image (node d)).card = 2 ^ d := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro c hc c' hc' h
    exact node_inj d c c' (by simpa using hc) (by simpa using hc') h
  rw [← hcard, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ hfin
  intro n hn
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hn
  obtain ⟨c, _, rfl⟩ := hn
  obtain ⟨hm, -, hle, hr⟩ := node_props d c
  exact ⟨by omega, le_trans hle hx, hr⟩

theorem T011_proved : T011_statement := by
  refine ⟨110, by norm_num, fun x => ?_⟩
  set N := Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n 1} with hN
  rcases Nat.lt_or_ge x 5 with hx | hx
  · rcases Nat.eq_zero_or_pos x with h0 | hpos
    · omega
    · have hfin : Set.Finite {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n 1} :=
        (Set.finite_Iic x).subset (fun n hn => hn.2.1)
      have h1 : 0 < N := (Set.ncard_pos hfin).mpr ⟨1, by norm_num, hpos, ⟨0, rfl⟩⟩
      have : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ h1
      omega
  · have hex : ∃ d, x < 5 * 22 ^ (d + 1) := by
      refine ⟨x, ?_⟩
      have h1 : x < 2 ^ x := Nat.lt_two_pow_self
      have h2 : 2 ^ x ≤ 22 ^ x := Nat.pow_le_pow_left (by norm_num) x
      have h3 : 22 ^ x ≤ 22 ^ (x + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    classical
    set d := Nat.find hex with hd
    have hlt : x < 5 * 22 ^ (d + 1) := Nat.find_spec hex
    have hge : 5 * 22 ^ d ≤ x := by
      rcases hdz : d with _ | d'
      · simpa using hx
      · have := Nat.find_min hex (show d' < Nat.find hex by omega)
        push_neg at this
        exact this
    have hc := count_lb d x hge
    rw [← hN] at hc
    have h5 : (2 ^ d) ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left hc 5
    have h22 : 22 ^ d ≤ (2 ^ d) ^ 5 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) d
    rw [pow_succ] at hlt
    nlinarith

end Collatz.Loop
