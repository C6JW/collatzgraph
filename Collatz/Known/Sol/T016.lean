import Collatz.Known.Tasks.T016
import Collatz.Known.Sol.T015

/-! T016: exponent 3/7 for the integers reaching 1 (Krasikov's exponent).
Same backward tree as T015 (children `cn m t`, `t < 6`, `3·cn m t < 2^e·m`, `e = j0 m + 1 + 2t`),
but the induction carries a weight `w(m mod 9)` (types mod 9, checked over `m mod 27`):
`Σ_{t live} ρ_e · w(cn m t mod 9) ≥ w(m mod 9)` with `ρ_e ≤ (3/2^e)^(3/7)` (rational,
`ρ_e^7 · 8^e ≤ 27`). Then `#Anc(m) ≥ y·w(m mod 9)` whenever `y^7 (1366 m)^3 ≤ X^3`. -/

namespace Collatz.Loop

/-- Exponent of the size ratio of child `t` of a node with residue `r`. -/
def ee (r t : ℕ) : ℕ := j0 r + 1 + 2 * t

/-- Residue mod 9 of child `t` of a node `m` with `m % 27 = r`. -/
def cres (r t : ℕ) : ℕ := ((2 ^ ee r t * r - 1) / 3) % 9

/-- `1000 ρ_e`, rounded down. -/
def P : ℕ → ℕ
  | 1 => 1189 | 2 => 884 | 3 => 656 | 4 => 488 | 5 => 362 | 6 => 269
  | 7 => 200 | 8 => 148 | 9 => 110 | 10 => 82 | 11 => 61 | 12 => 45 | _ => 0

/-- `1000 w`, weights on the residues mod 9. -/
def W : ℕ → ℕ
  | 1 => 743 | 2 => 1000 | 4 => 572 | 5 => 551 | 7 => 410 | 8 => 770 | _ => 0

theorem P_ok : ∀ e, 1 ≤ e → e ≤ 12 → P e ^ 7 * 8 ^ e ≤ 27 * 1000 ^ 7 := by decide +kernel

theorem W_check : ∀ r, r < 27 → r % 3 ≠ 0 →
    1000 * W (r % 9) ≤ ∑ t ∈ Finset.range 6,
      (if cres r t % 3 ≠ 0 then P (ee r t) * W (cres r t) else 0) := by
  decide +kernel

theorem W_le (a : ℕ) : W a ≤ 1000 := by unfold W; split <;> norm_num

theorem j0_mod27 (m : ℕ) : j0 (m % 27) = j0 m := by
  unfold j0
  rw [Nat.mod_mod_of_dvd m (by norm_num : 3 ∣ 27)]

theorem cn_mod9 {m t : ℕ} (h3 : m % 3 ≠ 0) (ht : t < 6) : cn m t % 9 = cres (m % 27) t := by
  have h := cn_spec h3 t
  unfold cres ee
  rw [j0_mod27]
  rcases (show j0 m = 0 ∨ j0 m = 1 by unfold j0; split_ifs <;> simp) with hj | hj <;>
    rw [hj] at h ⊢ <;> interval_cases t <;> norm_num at h ⊢ <;> omega

theorem ee_eq (m t : ℕ) : ee (m % 27) t = j0 m + 1 + 2 * t := by
  unfold ee; rw [j0_mod27]

theorem wsumN {m : ℕ} (h3 : m % 3 ≠ 0) :
    1000 * W (m % 9) ≤ ∑ t ∈ live m, P (j0 m + 1 + 2 * t) * W (cn m t % 9) := by
  have hc := W_check (m % 27) (Nat.mod_lt _ (by norm_num))
    (by rw [Nat.mod_mod_of_dvd m (by norm_num : 3 ∣ 27)]; exact h3)
  rw [Nat.mod_mod_of_dvd m (by norm_num : 9 ∣ 27)] at hc
  refine hc.trans (le_of_eq ?_)
  unfold live
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have ht6 : t < 6 := Finset.mem_range.mp ht
  have hm9 := cn_mod9 h3 ht6
  have hm3 := cn_mod3 m t
  have hiff' : cn m t % 9 % 3 = (c0 m % 3 + t) % 3 := by
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9), hm3]
  rw [ee_eq, ← hm9, hiff']

/-- Size of child `t` relative to `m`, cubed and weighted. -/
theorem child_ratio {m t : ℕ} (h3 : m % 3 ≠ 0) (ht : t < 6) :
    P (j0 m + 1 + 2 * t) ^ 7 * cn m t ^ 3 ≤ 1000 ^ 7 * m ^ 3 ∧ cn m t < 1366 * m := by
  have h := cn_spec h3 t
  set e := j0 m + 1 + 2 * t with he
  have hj := j0_le m
  have hlt : 3 * cn m t < 2 ^ e * m := by
    have : 2 * (2 ^ (j0 m + 2 * t) * m) = 2 ^ e * m := by
      rw [he, show j0 m + 1 + 2 * t = (j0 m + 2 * t) + 1 by ring, pow_succ]; ring
    omega
  constructor
  · have c1 : (3 * cn m t) ^ 3 < (2 ^ e * m) ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
    have c2 : (2 ^ e * m) ^ 3 = 8 ^ e * m ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm e 3, pow_mul]; norm_num
    have c3 : (3 * cn m t) ^ 3 = 27 * cn m t ^ 3 := by ring
    rw [c2, c3] at c1
    have hP := P_ok e (by omega) (by omega)
    have d1 : P e ^ 7 * (27 * cn m t ^ 3) ≤ P e ^ 7 * (8 ^ e * m ^ 3) :=
      Nat.mul_le_mul_left _ c1.le
    have d2 : P e ^ 7 * (8 ^ e * m ^ 3) ≤ 27 * 1000 ^ 7 * m ^ 3 := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hP
    have d3 : 27 * (P e ^ 7 * cn m t ^ 3) ≤ 27 * (1000 ^ 7 * m ^ 3) := by
      calc 27 * (P e ^ 7 * cn m t ^ 3) = P e ^ 7 * (27 * cn m t ^ 3) := by ring
        _ ≤ 27 * 1000 ^ 7 * m ^ 3 := d1.trans d2
        _ = 27 * (1000 ^ 7 * m ^ 3) := by ring
    exact Nat.le_of_mul_le_mul_left d3 (by norm_num)
  · have : 2 ^ e ≤ 4096 := by
      calc 2 ^ e ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4096 := by norm_num
    have : 2 ^ e * m ≤ 4096 * m := Nat.mul_le_mul_right m this
    omega

theorem anc_lower7 (X : ℕ) : ∀ k m, (Anc X m).card = k → Valid m → m ≤ X →
    ∀ y : ℝ, 0 ≤ y → y ^ 7 * (1366 * (m : ℝ)) ^ 3 ≤ (X : ℝ) ^ 3 →
      y * ((W (m % 9) : ℝ) / 1000) ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m hk hm hmX y hy hyX
  have hk1 : 1 ≤ k := by
    rw [← hk]; exact Finset.card_pos.mpr ⟨m, by rw [mem_Anc]; exact ⟨hmX, ⟨0, rfl⟩⟩⟩
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hW : (W (m % 9) : ℝ) / 1000 ≤ 1 := by
    have : (W (m % 9) : ℝ) ≤ 1000 := by exact_mod_cast W_le _
    rw [div_le_one (by norm_num)]; exact this
  have hW0 : (0 : ℝ) ≤ (W (m % 9) : ℝ) / 1000 := by positivity
  rcases le_or_gt y 1 with hy1 | hy1
  · have := mul_le_mul hy1 hW hW0 (by norm_num); linarith
  have h3 := hm.2.1
  have hmpos : (0 : ℝ) < m := by have := hm.2.2.1; positivity
  have hy7 : 1 < y ^ 7 := one_lt_pow₀ hy1 (by norm_num)
  have hRX : 1366 * (m : ℝ) < X := by
    have h1 : (1366 * (m : ℝ)) ^ 3 < y ^ 7 * (1366 * (m : ℝ)) ^ 3 := by
      have : (0 : ℝ) < (1366 * (m : ℝ)) ^ 3 := by positivity
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 3 (Nat.cast_nonneg X) (h1.trans_le hyX)
  have hchild : ∀ t ∈ live m,
      y * (((P (j0 m + 1 + 2 * t) : ℝ) / 1000) * ((W (cn m t % 9) : ℝ) / 1000)) ≤
        (Anc X (cn m t)).card := by
    intro t ht
    have ht6 : t < 6 := by simp only [live, Finset.mem_filter, Finset.mem_range] at ht; exact ht.1
    obtain ⟨hr, hcl⟩ := child_ratio h3 ht6
    have hcX : cn m t ≤ X := by
      have : (cn m t : ℝ) < 1366 * m := by exact_mod_cast hcl
      have : (cn m t : ℝ) < X := by linarith
      exact_mod_cast this.le
    have hlt : (Anc X (cn m t)).card < k := by rw [← hk]; exact anc_lt hm hmX
    have hP0 : (0 : ℝ) ≤ (P (j0 m + 1 + 2 * t) : ℝ) / 1000 := by positivity
    have := ih _ hlt (cn m t) rfl (child_valid hm ht) hcX (y * ((P (j0 m + 1 + 2 * t) : ℝ) / 1000))
      (mul_nonneg hy hP0) ?_
    · calc y * (((P (j0 m + 1 + 2 * t) : ℝ) / 1000) * ((W (cn m t % 9) : ℝ) / 1000))
          = y * ((P (j0 m + 1 + 2 * t) : ℝ) / 1000) * ((W (cn m t % 9) : ℝ) / 1000) := by ring
        _ ≤ _ := this
    · have hrR : ((P (j0 m + 1 + 2 * t) : ℝ)) ^ 7 * (cn m t : ℝ) ^ 3 ≤ 1000 ^ 7 * (m : ℝ) ^ 3 := by
        exact_mod_cast hr
      calc (y * ((P (j0 m + 1 + 2 * t) : ℝ) / 1000)) ^ 7 * (1366 * (cn m t : ℝ)) ^ 3
          = y ^ 7 * 1366 ^ 3 / 1000 ^ 7 *
              (((P (j0 m + 1 + 2 * t) : ℝ)) ^ 7 * (cn m t : ℝ) ^ 3) := by ring
        _ ≤ y ^ 7 * 1366 ^ 3 / 1000 ^ 7 * (1000 ^ 7 * (m : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hrR (by positivity)
        _ = y ^ 7 * (1366 * (m : ℝ)) ^ 3 := by ring
        _ ≤ (X : ℝ) ^ 3 := hyX
  have hws : (W (m % 9) : ℝ) / 1000 ≤
      ∑ t ∈ live m, ((P (j0 m + 1 + 2 * t) : ℝ) / 1000) * ((W (cn m t % 9) : ℝ) / 1000) := by
    have hN := wsumN h3
    have hR : (1000 : ℝ) * W (m % 9) ≤
        ∑ t ∈ live m, (P (j0 m + 1 + 2 * t) : ℝ) * W (cn m t % 9) := by exact_mod_cast hN
    have e : ∑ t ∈ live m, ((P (j0 m + 1 + 2 * t) : ℝ) / 1000) * ((W (cn m t % 9) : ℝ) / 1000) =
        (∑ t ∈ live m, (P (j0 m + 1 + 2 * t) : ℝ) * W (cn m t % 9)) / 1000000 := by
      rw [Finset.sum_div]; congr 1; ext t; ring
    rw [e]
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have hsum : y * ((W (m % 9) : ℝ) / 1000) ≤ ∑ t ∈ live m, ((Anc X (cn m t)).card : ℝ) := by
    calc y * ((W (m % 9) : ℝ) / 1000)
        ≤ y * ∑ t ∈ live m, ((P (j0 m + 1 + 2 * t) : ℝ) / 1000) * ((W (cn m t % 9) : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_left hws hy
      _ = ∑ t ∈ live m, y * (((P (j0 m + 1 + 2 * t) : ℝ) / 1000) *
            ((W (cn m t % 9) : ℝ) / 1000)) := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum hchild
  have hcount := anc_count hm hmX
  rw [hk] at hcount
  have : (1 : ℝ) + ∑ t ∈ live m, ((Anc X (cn m t)).card : ℝ) ≤ k := by exact_mod_cast hcount
  linarith

theorem T016_proved : T016_statement := by
  refine ⟨16384 * 6830 ^ 3, by norm_num, fun x => ?_⟩
  set N := Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n 1} with hN
  have hfin : Set.Finite {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n 1} :=
    (Set.finite_Iic x).subset (fun n hn => hn.2.1)
  rcases Nat.lt_or_ge x 5 with hx | hx
  · rcases Nat.eq_zero_or_pos x with h0 | hpos
    · subst h0; simp
    · have h1 : 0 < N := (Set.ncard_pos hfin).mpr ⟨1, by norm_num, hpos, ⟨0, rfl⟩⟩
      have : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ h1
      have : x ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have : 16384 * 6830 ^ 3 * 1 ≤ 16384 * 6830 ^ 3 * N ^ 7 := Nat.mul_le_mul_left _ ‹1 ≤ N ^ 7›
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
    have hN1 : (1 : ℝ) ≤ N := by
      have : 0 < N := (Set.ncard_pos hfin).mpr ⟨1, by norm_num, by omega, ⟨0, rfl⟩⟩
      exact_mod_cast this
    by_contra hcon
    push_neg at hcon
    have hcR : (16384 * 6830 ^ 3 : ℝ) * N ^ 7 < (x : ℝ) ^ 3 := by exact_mod_cast hcon
    have hlow := anc_lower7 x _ 5 rfl valid_five hx (2 * ((N : ℝ) + 1)) (by positivity) ?_
    · have hW5 : (W (5 % 9) : ℝ) / 1000 = 551 / 1000 := by norm_num [W]
      rw [hW5] at hlow
      have : ((Anc x 5).card : ℝ) ≤ N := by exact_mod_cast hAN
      nlinarith
    · have h2 : 2 * ((N : ℝ) + 1) ≤ 4 * N := by linarith
      have h3 : (2 * ((N : ℝ) + 1)) ^ 7 ≤ (4 * N) ^ 7 := pow_le_pow_left₀ (by positivity) h2 7
      have e : (4 * (N : ℝ)) ^ 7 * (1366 * ((5 : ℕ) : ℝ)) ^ 3 = 16384 * 6830 ^ 3 * N ^ 7 := by
        push_cast; ring
      have h0 : (0 : ℝ) ≤ (1366 * ((5 : ℕ) : ℝ)) ^ 3 := by positivity
      calc (2 * ((N : ℝ) + 1)) ^ 7 * (1366 * ((5 : ℕ) : ℝ)) ^ 3
          ≤ (4 * N) ^ 7 * (1366 * ((5 : ℕ) : ℝ)) ^ 3 := mul_le_mul_of_nonneg_right h3 h0
        _ = 16384 * 6830 ^ 3 * N ^ 7 := e
        _ ≤ (x : ℝ) ^ 3 := hcR.le

end Collatz.Loop
