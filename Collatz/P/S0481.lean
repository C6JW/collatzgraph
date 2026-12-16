import Collatz.S.S0481

/-!
# Bridge S0481: S0175 → S0480

If an orbit `T^[j] n` is unbounded, it is injective, hence eventually exceeds any threshold `X`.
Choosing a clean scale `X ≥ max (n + 1) 2`, let `j₁` be the last index with `T^[j₁] n < X`.
Then `T^[j₁ + 1] n` satisfies `X ≤ T^[j₁ + 1] n` and `2 * T^[j₁ + 1] n < 3 * X`.
The minimum `m` of the tail `{T^[j] n | j > j₁}` is a divergent record low with `X ≤ m`
and `2 * m < 3 * X`, contradicting `S0175` together with the clean-scale hypothesis.
-/

namespace Collatz.P.S0481Aux

private lemma iter_periodic_shift {n a b : ℕ} (hab : a < b) (heq : T^[a] n = T^[b] n) :
    ∀ k : ℕ, T^[a + k * (b - a)] n = T^[a] n
  | 0 => by simp
  | k + 1 => by
    have ih := iter_periodic_shift hab heq k
    have hstep : a + (k + 1) * (b - a) = (b - a) + (a + k * (b - a)) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hstep, Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
      show b - a + a = b by omega, ← heq]

private lemma orbit_bounded_by_repeat {n a b : ℕ} (hab : a < b) (heq : T^[a] n = T^[b] n)
    (j : ℕ) : ∃ r : ℕ, r < b ∧ T^[r] n = T^[j] n := by
  by_cases hj : j < b
  · exact ⟨j, hj, rfl⟩
  · let p := b - a
    have hp : 0 < p := by omega
    let r := a + (j - a) % p
    have hr : r < b := by
      have hmod : (j - a) % p < p := Nat.mod_lt _ hp
      omega
    refine ⟨r, hr, ?_⟩
    have hdiv : j = (j - a) % p + (a + ((j - a) / p) * p) := by
      have := Nat.div_add_mod (j - a) p
      have : p * ((j - a) / p) = ((j - a) / p) * p := Nat.mul_comm _ _
      omega
    conv_rhs => rw [hdiv, Function.iterate_add_apply, iter_periodic_shift hab heq ((j - a) / p)]
    rw [← Function.iterate_add_apply, add_comm]

private lemma fin_prefix_bound (n : ℕ) : ∀ b : ℕ, ∃ B : ℕ, ∀ r < b, T^[r] n ≤ B
  | 0 => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | b + 1 => by
    obtain ⟨B, hB⟩ := fin_prefix_bound n b
    refine ⟨max B (T^[b] n), fun r hr => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact le_trans (hB r hlt) (le_max_left _ _)
    · exact le_max_right _ _

lemma unbounded_injective {n : ℕ} (hunb : ∀ B : ℕ, ∃ j, B < T^[j] n) :
    Function.Injective (fun j => T^[j] n) := by
  intro a b heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · obtain ⟨B, hB⟩ := fin_prefix_bound n b
    obtain ⟨j, hj⟩ := hunb B
    obtain ⟨r, hrb, hr⟩ := orbit_bounded_by_repeat hab heq j
    have := hB r hrb
    omega
  · obtain ⟨B, hB⟩ := fin_prefix_bound n a
    obtain ⟨j, hj⟩ := hunb B
    obtain ⟨r, hra, hr⟩ := orbit_bounded_by_repeat hba heq.symm j
    have := hB r hra
    omega

lemma eventually_ge {n : ℕ} (hinj : Function.Injective (fun j => T^[j] n)) :
    ∀ X : ℕ, ∃ J : ℕ, ∀ j, J ≤ j → X ≤ T^[j] n
  | 0 => ⟨0, fun _ _ => Nat.zero_le _⟩
  | X + 1 => by
    classical
    obtain ⟨J, hJ⟩ := eventually_ge hinj X
    by_cases hhit : ∃ j, J ≤ j ∧ T^[j] n = X
    · obtain ⟨j₁, _, hj₁⟩ := hhit
      refine ⟨max J (j₁ + 1), fun j hj => ?_⟩
      have hge : X ≤ T^[j] n := hJ j (le_trans (le_max_left _ _) hj)
      have hne : T^[j] n ≠ X := by
        intro heq
        have : j = j₁ := hinj (heq.trans hj₁.symm)
        have : j₁ + 1 ≤ j := le_trans (le_max_right _ _) hj
        omega
      omega
    · refine ⟨J, fun j hj => ?_⟩
      have hge : X ≤ T^[j] n := hJ j hj
      have hne : T^[j] n ≠ X := fun heq => hhit ⟨j, hj, heq⟩
      omega

lemma exists_last_lt {n X : ℕ} (h0 : T^[0] n < X) :
    ∀ J : ℕ, (∀ j, J ≤ j → X ≤ T^[j] n) → ∃ j₁ : ℕ, T^[j₁] n < X ∧ ∀ j, j₁ < j → X ≤ T^[j] n
  | 0, hJ => absurd (hJ 0 (le_refl 0)) (not_le_of_gt h0)
  | J + 1, hJ => by
    by_cases hlt : T^[J] n < X
    · exact ⟨J, hlt, fun j hj => hJ j hj⟩
    · exact exists_last_lt h0 J (fun j hj => by
        rcases Nat.eq_or_lt_of_le hj with rfl | hgt
        · omega
        · exact hJ j hgt)

lemma two_mul_T_lt {x X : ℕ} (hx : x < X) : 2 * T x < 3 * X := by
  rw [T]
  split <;> omega

end Collatz.P.S0481Aux

theorem Collatz.P.S0481 : Collatz.S.S0481 := by
  classical
  intro h175 hclean n hn
  by_contra hnotb
  have hunb : ∀ B : ℕ, ∃ j, B < T^[j] n := by
    intro B
    by_contra h
    exact hnotb ⟨B, fun j => by
      by_contra hgt
      exact h ⟨j, by omega⟩⟩
  have hinj := Collatz.P.S0481Aux.unbounded_injective hunb
  obtain ⟨X, hXge, hXclean⟩ := hclean (max (n + 1) 2)
  obtain ⟨J, hJ⟩ := Collatz.P.S0481Aux.eventually_ge hinj X
  have h0 : T^[0] n < X := by
    change n < X
    have : n + 1 ≤ X := le_trans (le_max_left _ _) hXge
    omega
  obtain ⟨j₁, hj₁_lt, hj₁_last⟩ := Collatz.P.S0481Aux.exists_last_lt h0 J hJ
  have h2next : 2 * T^[j₁ + 1] n < 3 * X := by
    rw [Function.iterate_succ_apply']
    exact Collatz.P.S0481Aux.two_mul_T_lt hj₁_lt
  have hex_tail : ∃ y : ℕ, ∃ j : ℕ, j₁ < j ∧ T^[j] n = y :=
    ⟨T^[j₁ + 1] n, j₁ + 1, Nat.lt_succ_self j₁, rfl⟩
  let m := Nat.find hex_tail
  obtain ⟨j₀, hj₀_gt, hj₀_eq'⟩ := Nat.find_spec hex_tail
  have hj₀_eq : T^[j₀] n = m := hj₀_eq'
  have hm_le_tail : ∀ j : ℕ, j₁ < j → m ≤ T^[j] n :=
    fun j hj => Nat.find_min' hex_tail ⟨j, hj, rfl⟩
  have hXm : X ≤ m := by
    rw [← hj₀_eq]
    exact hj₁_last j₀ hj₀_gt
  have h2m : 2 * m < 3 * X := by
    have hle : m ≤ T^[j₁ + 1] n := hm_le_tail (j₁ + 1) (Nat.lt_succ_self j₁)
    omega
  have hm2 : 2 ≤ m := by
    have : 2 ≤ X := le_trans (le_max_right _ _) hXge
    omega
  have hm_min : ∀ t : ℕ, m ≤ T^[t] m := by
    intro t
    have hstep : T^[t] m = T^[t + j₀] n := by
      rw [← hj₀_eq, ← Function.iterate_add_apply]
    rw [hstep]
    exact hm_le_tail (t + j₀) (by omega)
  have hm_unb : ∀ B : ℕ, ∃ t : ℕ, B < T^[t] m := by
    intro B
    obtain ⟨JB, hJB⟩ := Collatz.P.S0481Aux.eventually_ge hinj (B + 1)
    let j := max JB j₀
    refine ⟨j - j₀, ?_⟩
    have hstep : T^[j - j₀] m = T^[j] n := by
      rw [← hj₀_eq, ← Function.iterate_add_apply, show j - j₀ + j₀ = j by omega]
    rw [hstep]
    have := hJB j (le_max_left _ _)
    omega
  have hge := h175 m hm2 hm_unb hm_min
  obtain ⟨k, hk⟩ := hXclean m hXm h2m
  have := hge k
  omega
