import Collatz.Known.Tasks.T015
import Collatz.Known.Sol.T011
import Collatz.Known.Sol1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-! T015: exponent 1/3 for the integers reaching 1.
A node `m` (odd, `3 ∤ m`, `m ≥ 5`, reaches 1) has odd preimages `cn m t`, `t = 0..5`,
with `3·cn m t + 1 = 2^(j0 m + 1 + 2t)·m`, so `cn m t ≤ (4/3)·4^t·m`; exactly the `t` with
`(c0 m + t) % 3 = 0` are dead. With weights `q t ≈ (3/(4·4^t))^(1/3)` (rational, rounded down)
every live set has `Σ q ≥ 1`. The ancestor sets of distinct children are disjoint (else `m`
would be periodic, hence `1` or `2`), so by strong induction on the count, `#A(m) ≥ y`
whenever `y^3 · R · m ≤ X`, `R = 4096/3`. -/

namespace Collatz.Loop

/-- The odd preimages of `m`: `cn m (t+1) = 4·cn m t + 1`. -/
def cn (m : ℕ) : ℕ → ℕ
  | 0 => c0 m
  | t + 1 => 4 * cn m t + 1

theorem cn_spec {m : ℕ} (h3 : m % 3 ≠ 0) : ∀ t, 3 * cn m t + 1 = 2 * (2 ^ (j0 m + 2 * t) * m) := by
  intro t
  induction t with
  | zero => simp only [cn, mul_zero, add_zero]; rw [c0_spec h3]; ring
  | succ t ih =>
    show 3 * (4 * cn m t + 1) + 1 = _
    have : 3 * (4 * cn m t + 1) + 1 = 4 * (3 * cn m t + 1) := by ring
    rw [this, ih]; ring

theorem cn_odd {m : ℕ} (h3 : m % 3 ≠ 0) : ∀ t, cn m t % 2 = 1 := by
  intro t
  induction t with
  | zero => exact c0_odd h3
  | succ t _ => show (4 * cn m t + 1) % 2 = 1; omega

theorem cn_mod3 (m : ℕ) : ∀ t, cn m t % 3 = (c0 m % 3 + t) % 3 := by
  intro t
  induction t with
  | zero => simp [cn]
  | succ t ih => show (4 * cn m t + 1) % 3 = _; omega

theorem cn_strictMono (m : ℕ) : StrictMono (cn m) :=
  strictMono_nat_of_lt_succ (fun t => by show cn m t < 4 * cn m t + 1; omega)

theorem cn_le {m : ℕ} (h3 : m % 3 ≠ 0) (t : ℕ) : 3 * cn m t < 4 ^ (t + 1) * m := by
  have h := cn_spec h3 t
  have hj := j0_le m
  have : 2 * (2 ^ (j0 m + 2 * t) * m) ≤ 4 ^ (t + 1) * m := by
    have e : (4 : ℕ) ^ (t + 1) = 2 * 2 ^ (1 + 2 * t) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']; ring_nf
    rw [e, mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num)
      (by omega)))
  omega

theorem cn_ge {m : ℕ} (h3 : m % 3 ≠ 0) (h5 : 5 ≤ m) (t : ℕ) : 3 ≤ cn m t := by
  have h := cn_spec h3 t
  have : 1 ≤ 2 ^ (j0 m + 2 * t) := Nat.one_le_two_pow
  have : m ≤ 2 ^ (j0 m + 2 * t) * m := Nat.le_mul_of_pos_left m (by omega)
  omega

theorem cn_ne {m : ℕ} (h3 : m % 3 ≠ 0) (h5 : 5 ≤ m) (t : ℕ) : cn m t ≠ m := by
  intro he
  have h := cn_spec h3 t
  rw [he] at h
  have : 1 ≤ 2 ^ (j0 m + 2 * t) := Nat.one_le_two_pow
  rcases Nat.lt_or_ge (2 ^ (j0 m + 2 * t)) 2 with h2 | h2
  · have : 2 ^ (j0 m + 2 * t) = 1 := by omega
    rw [this] at h; omega
  · have : 2 * m ≤ 2 ^ (j0 m + 2 * t) * m := Nat.mul_le_mul_right m h2
    omega

theorem cn_T {m : ℕ} (h3 : m % 3 ≠ 0) (t : ℕ) : T (cn m t) = 2 ^ (j0 m + 2 * t) * m := by
  have hT := two_T_odd' (cn_odd h3 t)
  rw [cn_spec h3 t] at hT
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hT

theorem cn_reaches {m : ℕ} (h3 : m % 3 ≠ 0) (t : ℕ) : Reaches T (cn m t) m :=
  ⟨j0 m + 2 * t + 1, by rw [Function.iterate_succ_apply, cn_T h3, iterate_T_two_pow]⟩

/-! ### orbit facts -/

theorem periodic_reach_one {a j : ℕ} (hj : 0 < j) (hp : T^[j] a = a) (h1 : Reaches T a 1) :
    a = 1 ∨ a = 2 := by
  obtain ⟨k, hk⟩ := h1
  have hm : T^[j * k] a = a := iter_period hp k
  have hge : k ≤ j * k := Nat.le_mul_of_pos_left _ hj
  rw [show j * k = (j * k - k) + k by omega, Function.iterate_add_apply, hk] at hm
  rcases iter_one (j * k - k) with h | h
  · left; exact hm.symm.trans h
  · right; exact hm.symm.trans h

/-- If `m` reaches `c` and `c` reaches `m` in a positive number of steps, `m` is 1 or 2. -/
theorem no_back {m c : ℕ} (h1 : Reaches T m 1) (hmc : Reaches T m c) (hcm : Reaches T c m)
    (hne : c ≠ m) : m = 1 ∨ m = 2 := by
  obtain ⟨i, hi⟩ := hmc
  obtain ⟨j, hj⟩ := hcm
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; exact absurd hj hne
    · exact h
  refine periodic_reach_one (j := j + i) (by omega) ?_ h1
  rw [Function.iterate_add_apply, hi, hj]

theorem comparable {n b b' i i' : ℕ} (h : T^[i] n = b) (h' : T^[i'] n = b') :
    Reaches T b b' ∨ Reaches T b' b := by
  rcases le_total i i' with hle | hle
  · left; refine ⟨i' - i, ?_⟩
    rw [← h, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, h']
  · right; refine ⟨i - i', ?_⟩
    rw [← h', ← Function.iterate_add_apply, Nat.sub_add_cancel hle, h]

/-- From a child `cn m t`, any odd point other than the child and `m` is reached via `m`. -/
theorem pass_through {m t y : ℕ} (h3 : m % 3 ≠ 0) (hr : Reaches T (cn m t) y)
    (hy : y % 2 = 1) (hyc : y ≠ cn m t) (hym : y ≠ m) : Reaches T m y := by
  obtain ⟨s, hs⟩ := hr
  obtain ⟨E, hE⟩ : ∃ E, E = j0 m + 2 * t := ⟨_, rfl⟩
  have hT : T (cn m t) = 2 ^ E * m := by rw [hE]; exact cn_T h3 t
  rcases s with _ | s
  · exact absurd hs.symm hyc
  rw [Function.iterate_succ_apply, hT] at hs
  rcases Nat.lt_or_ge E s with hlt | hle
  · refine ⟨s - E, ?_⟩
    rw [show s = (s - E) + E by omega, Function.iterate_add_apply, iterate_T_two_pow] at hs
    exact hs
  · have e : 2 ^ E * m = 2 ^ s * (2 ^ (E - s) * m) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
    rw [e, iterate_T_two_pow] at hs
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · rw [heq, Nat.sub_self, pow_zero, one_mul] at hs; exact absurd hs.symm hym
    · have : 2 ^ (E - s) = 2 * 2 ^ (E - s - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this] at hs
      have : y = 2 * (2 ^ (E - s - 1) * m) := by rw [← hs]; ring
      omega

/-! ### valid nodes and ancestor sets -/

def Valid (m : ℕ) : Prop := m % 2 = 1 ∧ m % 3 ≠ 0 ∧ 5 ≤ m ∧ Reaches T m 1

open Classical in
/-- Ancestors of `m` up to `X`. -/
noncomputable def Anc (X m : ℕ) : Finset ℕ := (Finset.range (X + 1)).filter (fun n => Reaches T n m)

theorem mem_Anc {X m n : ℕ} : n ∈ Anc X m ↔ n ≤ X ∧ Reaches T n m := by
  unfold Anc; simp [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- The live indices. -/
def live (m : ℕ) : Finset ℕ := (Finset.range 6).filter (fun t => (c0 m % 3 + t) % 3 ≠ 0)

theorem child_valid {m t : ℕ} (hm : Valid m) (ht : t ∈ live m) : Valid (cn m t) := by
  obtain ⟨_, h3, h5, h1⟩ := hm
  simp only [live, Finset.mem_filter, Finset.mem_range] at ht
  have hmod := cn_mod3 m t
  have hodd := cn_odd h3 t
  have hge := cn_ge h3 h5 t
  refine ⟨hodd, by omega, ?_, reaches_trans (cn_reaches h3 t) h1⟩
  omega

theorem anc_disjoint {X m t t' : ℕ} (hm : Valid m) (htt : t ≠ t') :
    Disjoint (Anc X (cn m t)) (Anc X (cn m t')) := by
  obtain ⟨_, h3, h5, h1⟩ := hm
  rw [Finset.disjoint_left]
  intro n hn hn'
  rw [mem_Anc] at hn hn'
  obtain ⟨i, hi⟩ := hn.2
  obtain ⟨i', hi'⟩ := hn'.2
  have hne : cn m t ≠ cn m t' := (cn_strictMono m).injective.ne htt
  have key : ∀ a b, a ≠ b → Reaches T (cn m a) (cn m b) → False := by
    intro a b hab hr
    have hmb := pass_through h3 hr (cn_odd h3 b) ((cn_strictMono m).injective.ne hab).symm
      (cn_ne h3 h5 b)
    rcases no_back h1 hmb (cn_reaches h3 b) (cn_ne h3 h5 b) with h | h <;> omega
  rcases comparable hi hi' with h | h
  · exact key t t' htt h
  · exact key t' t (Ne.symm htt) h

theorem m_not_anc {X m t : ℕ} (hm : Valid m) : m ∉ Anc X (cn m t) := by
  obtain ⟨_, h3, h5, h1⟩ := hm
  rw [mem_Anc]
  rintro ⟨_, hr⟩
  rcases no_back h1 hr (cn_reaches h3 t) (cn_ne h3 h5 t) with h | h <;> omega

theorem anc_sub {X m t : ℕ} (hm : Valid m) : Anc X (cn m t) ⊆ Anc X m := by
  intro n hn
  rw [mem_Anc] at hn ⊢
  exact ⟨hn.1, reaches_trans hn.2 (cn_reaches hm.2.1 t)⟩

theorem anc_count {X m : ℕ} (hm : Valid m) (hmX : m ≤ X) :
    1 + ∑ t ∈ live m, (Anc X (cn m t)).card ≤ (Anc X m).card := by
  classical
  have hdisj : ((live m : Set ℕ)).PairwiseDisjoint (fun t => Anc X (cn m t)) := by
    intro t _ t' _ htt
    exact anc_disjoint hm htt
  have hsub : insert m ((live m).biUnion (fun t => Anc X (cn m t))) ⊆ Anc X m := by
    intro n hn
    rw [Finset.mem_insert, Finset.mem_biUnion] at hn
    rcases hn with rfl | ⟨t, _, hnt⟩
    · rw [mem_Anc]; exact ⟨hmX, ⟨0, rfl⟩⟩
    · exact anc_sub hm hnt
  have hnot : m ∉ (live m).biUnion (fun t => Anc X (cn m t)) := by
    rw [Finset.mem_biUnion]
    rintro ⟨t, _, ht⟩
    exact m_not_anc hm ht
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_biUnion hdisj] at this
  omega

theorem anc_lt {X m t : ℕ} (hm : Valid m) (hmX : m ≤ X) :
    (Anc X (cn m t)).card < (Anc X m).card := by
  apply Finset.card_lt_card
  refine ⟨anc_sub hm, fun h => m_not_anc hm (t := t) (h ?_)⟩
  rw [mem_Anc]; exact ⟨hmX, ⟨0, rfl⟩⟩

/-! ### weights -/

/-- Rational lower bounds for `(3/(4·4^t))^(1/3)`. -/
noncomputable def q : ℕ → ℝ
  | 0 => 9 / 10
  | 1 => 57 / 100
  | 2 => 36 / 100
  | 3 => 22 / 100
  | 4 => 14 / 100
  | _ => 9 / 100

theorem q_nonneg (t : ℕ) : 0 ≤ q t := by
  unfold q; split <;> norm_num

theorem q_cube (t : ℕ) (ht : t < 6) : q t ^ 3 * 4 ^ (t + 1) ≤ 3 := by
  interval_cases t <;> norm_num [q]

theorem q_sum (m : ℕ) : 1 ≤ ∑ t ∈ live m, q t := by
  unfold live
  have hr : c0 m % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize c0 m % 3 = r at hr
  interval_cases r <;> simp [Finset.sum_filter, Finset.sum_range_succ, q] <;> norm_num

/-! ### the induction -/

theorem anc_lower (X : ℕ) : ∀ k m, (Anc X m).card = k → Valid m → m ≤ X →
    ∀ y : ℝ, 0 ≤ y → y ^ 3 * (4096 / 3 * m) ≤ X → y ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m hk hm hmX y hy hyX
  have hk1 : 1 ≤ k := by
    rw [← hk]; exact Finset.card_pos.mpr ⟨m, by rw [mem_Anc]; exact ⟨hmX, ⟨0, rfl⟩⟩⟩
  rcases le_or_gt y 1 with hy1 | hy1
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have h3 := hm.2.1
  have hmpos : (0 : ℝ) < m := by have := hm.2.2.1; positivity
  have hy3 : 1 < y ^ 3 := one_lt_pow₀ hy1 (by norm_num)
  -- each live child gets weight `y * q t`
  have hchild : ∀ t ∈ live m, y * q t ≤ (Anc X (cn m t)).card := by
    intro t ht
    have ht6 : t < 6 := by simp only [live, Finset.mem_filter, Finset.mem_range] at ht; exact ht.1
    have hc := cn_le h3 t
    have hcR : (3 : ℝ) * cn m t < 4 ^ (t + 1) * m := by exact_mod_cast hc
    have h46 : (4 : ℝ) ^ (t + 1) ≤ 4096 := by
      calc (4 : ℝ) ^ (t + 1) ≤ 4 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4096 := by norm_num
    have hcX : cn m t ≤ X := by
      have : (cn m t : ℝ) ≤ X := by
        have h1 : (3 : ℝ) * cn m t ≤ 4096 * m := by nlinarith
        have h2 : 4096 / 3 * (m : ℝ) < y ^ 3 * (4096 / 3 * m) := by nlinarith
        linarith
      exact_mod_cast this
    have hlt : (Anc X (cn m t)).card < k := by rw [← hk]; exact anc_lt hm hmX
    refine ih _ hlt (cn m t) rfl (child_valid hm ht) hcX (y * q t)
      (mul_nonneg hy (q_nonneg t)) ?_
    have hq := q_cube t ht6
    have hq0 := q_nonneg t
    have hcpos : (0 : ℝ) ≤ cn m t := Nat.cast_nonneg _
    -- (y q)^3 · R · c ≤ y^3 · R · m
    have hqc : q t ^ 3 * cn m t ≤ m := by
      have a1 : q t ^ 3 * (3 * cn m t) ≤ q t ^ 3 * (4 ^ (t + 1) * m) :=
        mul_le_mul_of_nonneg_left hcR.le (by positivity)
      have a2 : q t ^ 3 * (4 ^ (t + 1) * m) ≤ 3 * m := by
        have := mul_le_mul_of_nonneg_right hq hmpos.le
        linarith
      linarith
    calc (y * q t) ^ 3 * (4096 / 3 * (cn m t : ℝ)) = y ^ 3 * (4096 / 3) * (q t ^ 3 * cn m t) := by
          ring
      _ ≤ y ^ 3 * (4096 / 3) * m := mul_le_mul_of_nonneg_left hqc (by positivity)
      _ = y ^ 3 * (4096 / 3 * m) := by ring
      _ ≤ X := hyX
  have hsum : y ≤ ∑ t ∈ live m, ((Anc X (cn m t)).card : ℝ) := by
    calc y = y * 1 := by ring
      _ ≤ y * ∑ t ∈ live m, q t := mul_le_mul_of_nonneg_left (q_sum m) hy
      _ = ∑ t ∈ live m, y * q t := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum hchild
  have hcount := anc_count hm hmX
  rw [hk] at hcount
  have : (1 : ℝ) + ∑ t ∈ live m, ((Anc X (cn m t)).card : ℝ) ≤ k := by exact_mod_cast hcount
  linarith

theorem valid_five : Valid 5 := ⟨by norm_num, by norm_num, le_refl 5, ⟨4, by decide⟩⟩

theorem T015_proved : T015_statement := by
  refine ⟨54614, by norm_num, fun x => ?_⟩
  set N := Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n 1} with hN
  have hfin : Set.Finite {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n 1} :=
    (Set.finite_Iic x).subset (fun n hn => hn.2.1)
  rcases Nat.lt_or_ge x 5 with hx | hx
  · rcases Nat.eq_zero_or_pos x with h0 | hpos
    · omega
    · have h1 : 0 < N := (Set.ncard_pos hfin).mpr ⟨1, by norm_num, hpos, ⟨0, rfl⟩⟩
      have : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ h1
      omega
  · have hAN : (Anc x 5).card ≤ N := by
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ hfin
      intro n hn
      rw [Finset.mem_coe, mem_Anc] at hn
      refine ⟨?_, hn.1, reaches_trans hn.2 valid_five.2.2.2⟩
      rcases Nat.eq_zero_or_pos n with h | h
      · obtain ⟨k, hk⟩ := hn.2
        subst h
        have : ∀ k, T^[k] 0 = 0 := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih]; decide
        rw [this] at hk; omega
      · exact h
    have hlow := anc_lower x _ 5 rfl valid_five hx ((Anc x 5).card + 1) (by positivity)
    by_contra hcon
    push_neg at hcon
    have hle : ((Anc x 5).card : ℝ) + 1 ≤ N + 1 := by exact_mod_cast Nat.add_le_add_right hAN 1
    have hN1 : (1 : ℝ) ≤ N := by
      have : 0 < N := (Set.ncard_pos hfin).mpr ⟨1, by norm_num, by omega, ⟨0, rfl⟩⟩
      exact_mod_cast this
    have hcR : (54614 : ℝ) * N ^ 3 < x := by exact_mod_cast hcon
    have : ((Anc x 5).card + 1 : ℝ) ^ 3 * (4096 / 3 * (5 : ℕ)) ≤ x := by
      have h8 : ((Anc x 5).card + 1 : ℝ) ^ 3 ≤ 8 * N ^ 3 := by
        have h0 : (0 : ℝ) ≤ (Anc x 5).card + 1 := by positivity
        calc ((Anc x 5).card + 1 : ℝ) ^ 3 ≤ (N + 1) ^ 3 := pow_le_pow_left₀ h0 hle 3
          _ ≤ (2 * N) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
          _ = 8 * N ^ 3 := by ring
      push_cast
      nlinarith
    have := hlow this
    linarith

end Collatz.Loop
