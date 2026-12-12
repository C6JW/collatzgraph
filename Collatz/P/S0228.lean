import Collatz.S.S0228

namespace Collatz.P

private lemma orbit_bounded_of_repeat' {n i j : ℕ} (hij : i < j) (heq : T^[i] n = T^[j] n) :
    ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B := by
  have hper : ∀ q : ℕ, T^[i + (j - i) * q] n = T^[i] n := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm (i + (j - i) * q),
          Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
          show j - i + i = j by omega, heq]
  refine ⟨(Finset.range j).sup (fun r => T^[r] n), ?_⟩
  intro k
  by_cases hki : k < i
  · exact Finset.le_sup (f := fun r => T^[r] n) (Finset.mem_range.mpr (by omega))
  · set d := j - i
    have hd : 0 < d := by omega
    have hstep : T^[k] n = T^[i + (k - i) % d] n := by
      have hk : k = (k - i) % d + (i + d * ((k - i) / d)) := by
        have := Nat.div_add_mod (k - i) d
        omega
      conv_lhs => rw [hk, Function.iterate_add_apply, hper ((k - i) / d)]
      rw [← Function.iterate_add_apply, Nat.add_comm]
    rw [hstep]
    have hlt : i + (k - i) % d < j := by
      have := Nat.mod_lt (k - i) hd
      omega
    exact Finset.le_sup (f := fun r => T^[r] n) (Finset.mem_range.mpr hlt)

private lemma bernoulli_mul (a k : ℕ) : k * a ^ k ≤ a * (a + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : a ^ k ≤ (a + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    calc
      (k + 1) * a ^ (k + 1) = k * a ^ k * a + a * a ^ k := by rw [pow_succ]; ring
      _ ≤ a * (a + 1) ^ k * a + a * (a + 1) ^ k :=
        Nat.add_le_add (Nat.mul_le_mul_right a ih) (Nat.mul_le_mul_left a hle)
      _ = a * (a + 1) ^ (k + 1) := by rw [pow_succ]; ring

private lemma s0228_aux (E : ℕ)
    (h224 : ∀ n t : ℕ, 0 < n → 2 ^ E * n * 3 ^ (oddCount T n t) < 2 ^ t →
      ∃ i j : ℕ, i < j ∧ j ≤ t ∧ T^[i] n = T^[j] n)
    (hT10 : Collatz.Loop.T010_statement) (n : ℕ) (hn : 0 < n) :
    (∀ B : ℕ, ∃ j, B < T^[j] n) ↔ ∀ t : ℕ, 2 ^ t ≤ 2 ^ E * n * 3 ^ (oddCount T n t) := by
  constructor
  · intro hunb t
    by_contra hlt
    have hstrict : 2 ^ E * n * 3 ^ (oddCount T n t) < 2 ^ t := Nat.lt_of_not_ge hlt
    obtain ⟨i, j, hij, _, heq⟩ := h224 n t hn hstrict
    obtain ⟨B, hB⟩ := orbit_bounded_of_repeat' hij heq
    obtain ⟨k, hk⟩ := hunb B
    exact absurd (hB k) (by omega)
  · intro hbound
    have hnb : ¬ Collatz.Loop.BoundedOrbit n := by
      rw [hT10 n hn]
      intro c d hcd
      set M := (2 ^ E * n) ^ d
      refine ⟨M * 3 ^ c + 1, ?_⟩
      intro k hk
      by_contra hlt
      have hda_lt : d * oddCount T n k < c * k := by omega
      have h1 : (2 ^ d) ^ k ≤ M * (3 ^ c) ^ k := by
        have hb := Nat.pow_le_pow_left (hbound k) d
        calc
          (2 ^ d) ^ k = (2 ^ k) ^ d := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
          _ ≤ (2 ^ E * n * 3 ^ (oddCount T n k)) ^ d := hb
          _ = M * 3 ^ (d * oddCount T n k) := by
            rw [mul_pow, ← pow_mul, Nat.mul_comm (oddCount T n k) d]
          _ ≤ M * 3 ^ (c * k) := Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by omega) (by omega))
          _ = M * (3 ^ c) ^ k := by rw [pow_mul]
      have h2 : M * (3 ^ c) ^ k < (2 ^ d) ^ k := by
        have h3c_pos : 0 < (3 ^ c) ^ k := Nat.pos_of_ne_zero (by positivity)
        have hmul_lt : (3 ^ c) * (M * (3 ^ c) ^ k) < (3 ^ c) * (2 ^ d) ^ k := by
          calc
            (3 ^ c) * (M * (3 ^ c) ^ k) = (M * 3 ^ c) * (3 ^ c) ^ k := by ring
            _ < k * (3 ^ c) ^ k := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_succ_le hk) h3c_pos
            _ ≤ (3 ^ c) * (3 ^ c + 1) ^ k := bernoulli_mul (3 ^ c) k
            _ ≤ (3 ^ c) * (2 ^ d) ^ k :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
        exact Nat.lt_of_mul_lt_mul_left hmul_lt
      omega
    intro B
    by_contra hall
    apply hnb
    refine ⟨B, ?_⟩
    intro k
    by_contra hgt
    exact hall ⟨k, by omega⟩

theorem S0228 : Collatz.S.S0228 := fun h224 hT10 n hn => s0228_aux 693 h224 hT10 n hn

end Collatz.P
