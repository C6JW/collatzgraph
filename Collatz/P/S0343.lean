import Collatz.S.S0343

namespace Collatz.P

private lemma s0343_eventually_periodic_add {f : ℕ → ℕ} {n a p : ℕ}
    (h : f^[a + p] n = f^[a] n) : ∀ c r : ℕ, f^[a + c * p + r] n = f^[a + r] n
  | 0, r => by simp
  | c + 1, r => by
    have hstep : f^[a + (c + 1) * p + r] n = f^[c * p + r] (f^[a + p] n) := by
      rw [← Function.iterate_add_apply]
      congr 1; ring
    rw [hstep, h, ← Function.iterate_add_apply]
    have hrew : c * p + r + a = a + c * p + r := by ring
    rw [hrew]
    exact s0343_eventually_periodic_add h c r

private lemma s0343_distinct_of_unbounded {n : ℕ} (hunb : ∀ B : ℕ, ∃ j, B < T^[j] n) :
    ∀ i j : ℕ, i < j → T^[i] n ≠ T^[j] n := by
  intro i j hij heq
  set p := j - i
  have hp : 0 < p := by omega
  have hper : T^[i + p] n = T^[i] n := by
    have : i + p = j := by omega
    rw [this, heq.symm]
  set B := ((Finset.range (i + p)).image (fun k => T^[k] n)).sup id
  obtain ⟨k, hk⟩ := hunb B
  have hmem_le : ∀ idx < i + p, T^[idx] n ≤ B := fun idx hidx =>
    Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hidx))
  have hle : T^[k] n ≤ B := by
    by_cases hki : k < i
    · exact hmem_le k (by omega)
    · have hdecomp : k = i + ((k - i) / p) * p + (k - i) % p := by
        have hdm := Nat.div_add_mod (k - i) p
        rw [mul_comm] at hdm
        omega
      rw [hdecomp, s0343_eventually_periodic_add hper]
      exact hmem_le (i + (k - i) % p) (by have := Nat.mod_lt (k - i) hp; omega)
  omega

theorem S0343 : Collatz.S.S0343 := by
  intro h250 h225 n hn
  constructor
  · intro hunb t
    have hdist := s0343_distinct_of_unbounded hunb
    by_contra hle
    have hle' : n * 3 ^ oddCount T n t ≤ 2 ^ t := Nat.le_of_not_lt hle
    have h1 : T^[t] n = 1 :=
      h250 n t hn (fun i j hij _ => hdist i j hij) hle'
    have h2 : T^[t + 2] n = 1 := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1]
      decide
    exact hdist t (t + 2) (by omega) (h1.trans h2.symm)
  · intro hlt
    refine (h225 n hn).mpr fun t => ?_
    have ht : 2 ^ t ≤ n * 3 ^ oddCount T n t := Nat.le_of_lt (hlt t)
    have h1 : 1 ≤ 2 ^ 693 := Nat.one_le_pow 693 2 (by decide)
    calc 2 ^ t ≤ n * 3 ^ oddCount T n t := ht
      _ = 1 * (n * 3 ^ oddCount T n t) := (Nat.one_mul _).symm
      _ ≤ 2 ^ 693 * (n * 3 ^ oddCount T n t) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ 693 * n * 3 ^ oddCount T n t := (Nat.mul_assoc _ _ _).symm

end Collatz.P
