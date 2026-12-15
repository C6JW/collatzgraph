import Collatz.S.S0398
import Collatz.P.S0285
import Collatz.P.S0287

open Collatz Collatz.Loop Collatz.P.S0285Aux Collatz.P.S0285Aux.Canopy Collatz.P.S0287Aux

namespace Collatz.P.S0398Aux

private lemma not_reaches_one_of_reaches {a b : ℕ} (hab : Reaches T a b) (hb : ¬ Reaches T b 1) :
    ¬ Reaches T a 1 := by
  intro ha1
  obtain ⟨t, ht⟩ := hab
  have h1 := forward ha1 t
  rw [ht] at h1
  exact hb h1

end Collatz.P.S0398Aux

theorem Collatz.P.S0398 : Collatz.S.S0398 := by
  classical
  intro n0 hn0 hnot1 k r hr
  obtain ⟨m, hm_pos, _, hm3, hm_free, i, j, _, hij⟩ := side_root n0 hn0
  have htree : Tree m := ⟨hm_pos, hm3, hm_free⟩
  have hm_not1 : ¬ Reaches T m 1 := by
    intro hm1
    have h1 := forward hm1 i
    rw [hij] at h1
    exact hnot1 (reaches_trans ⟨j, rfl⟩ h1)
  let v := T^[k] r
  let a := oddCount T r k + k
  let y := 3 * v + 1
  let S := 2 * 3 ^ a
  let M := r + 6 ^ k * 2 ^ S
  have hM_pos : 0 < M := by
    have : 0 < 6 ^ k * 2 ^ S := by positivity
    omega
  refine ⟨(45 * (S + 1)) ^ 2 * (2 * M * m), M * (m + 2 * y + 1), by positivity, fun x hx0 => ?_⟩
  let Y := x / M
  have hmY : m ≤ Y := by
    have h1 : M * m ≤ x := le_trans (Nat.mul_le_mul_left M (by omega)) hx0
    exact (Nat.le_div_iff_mul_le hM_pos).mpr (by rw [Nat.mul_comm]; exact h1)
  have hyY : 2 * y ≤ Y := by
    have h1 : M * (2 * y) ≤ x := le_trans (Nat.mul_le_mul_left M (by omega)) hx0
    exact (Nat.le_div_iff_mul_le hM_pos).mpr (by rw [Nat.mul_comm]; exact h1)
  have hY_pos : 0 < Y := by omega
  have hMY_le : M * Y ≤ x := Nat.mul_div_le x M
  have hx_le : x ≤ 2 * M * Y := by
    have hmod : x % M < M := Nat.mod_lt x hM_pos
    have hdiv : M * Y + x % M = x := Nat.div_add_mod x M
    have h1 : M ≤ M * Y := Nat.le_mul_of_pos_right M hY_pos
    linarith
  let D : Set ℕ := {n : ℕ | 0 < n ∧ n ≤ x ∧ n % 2 ^ k = r ∧ ¬ Reaches T n 1}
  have hD_fin : D.Finite := (Set.finite_Iic x).subset (fun _ hn => hn.2.1)
  have hex : ∀ w ∈ band Y m,
      ∃ s u : ℕ, 1 ≤ s ∧ s < S + 1 ∧ 2 ^ s * w = y + 3 ^ (a + 1) * u ∧ 0 < u := by
    intro w hw
    obtain ⟨⟨hwY, hwm⟩, hlo, hw3⟩ := mem_band.mp hw
    have hyw : y < w := by omega
    obtain ⟨s, hs1, hs2, he⟩ := align_three (a + 1) w y 1 hw3 (by unfold y; omega)
    have hs_lt : s < S + 1 := by
      simp only [Nat.add_sub_cancel] at hs2
      unfold S
      omega
    have hle : y ≤ 2 ^ s * w := by
      have hpow : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
      calc
        y ≤ w := hyw.le
        _ = 1 * w := (Nat.one_mul w).symm
        _ ≤ 2 ^ s * w := Nat.mul_le_mul_right w hpow
    obtain ⟨u, hu⟩ := (Nat.modEq_iff_exists_eq_add hle).mp he.symm
    have hu_pos : 0 < u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      rw [hu0, mul_zero, add_zero] at hu
      have hpow : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
      have : w ≤ 2 ^ s * w := by
        calc
          w = 1 * w := (Nat.one_mul w).symm
          _ ≤ 2 ^ s * w := Nat.mul_le_mul_right w hpow
      omega
    exact ⟨s, u, hs1, hs_lt, hu, hu_pos⟩
  let g : ℕ → ℕ × ℕ := fun w =>
    if hw : w ∈ band Y m then
      let s := (hex w hw).choose
      let u := (hex w hw).choose_spec.choose
      (r + 6 ^ k * u, s)
    else (0, 0)
  have hg_prop : ∀ w (hw : w ∈ band Y m),
      (g w).1 ∈ hD_fin.toFinset ∧ (g w).2 ∈ Finset.range (S + 1) ∧
      T (T^[k] (g w).1) = 2 ^ ((g w).2 - 1) * w := by
    intro w hw
    set s := (hex w hw).choose
    set u := (hex w hw).choose_spec.choose
    have hspec : 1 ≤ s ∧ s < S + 1 ∧ 2 ^ s * w = y + 3 ^ (a + 1) * u ∧ 0 < u :=
      (hex w hw).choose_spec.choose_spec
    obtain ⟨hs1, hs_lt, heq, hu_pos⟩ := hspec
    have hgw : g w = (r + 6 ^ k * u, s) := by simp [g, hw, s, u]
    rw [hgw]
    dsimp only
    obtain ⟨⟨hwY, hwm⟩, hlo, hw3⟩ := mem_band.mp hw
    have hTk : T^[k] (r + 6 ^ k * u) = v + 3 ^ a * u := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, mul_pow, mul_assoc, iter_add_pow]
      unfold a v
      rw [pow_add, mul_assoc]
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have hstep : T (v + 3 ^ a * u) = 2 ^ d * w := by
      have hp : 3 * (v + 3 ^ a * u) + 1 = 2 * (2 ^ d * w) := by
        unfold y at heq
        rw [hd, pow_succ' 2 d, pow_succ' 3 a] at heq
        linarith only [heq]
      unfold T
      rw [ite_eq_right (by omega)]
      omega
    have hre_w : Reaches T (r + 6 ^ k * u) w := by
      refine ⟨d + 1 + k, ?_⟩
      rw [Function.iterate_add_apply, hTk, Function.iterate_succ_apply, hstep, iterate_T_two_pow]
    have hnot1_n : ¬ Reaches T (r + 6 ^ k * u) 1 :=
      Collatz.P.S0398Aux.not_reaches_one_of_reaches (reaches_trans hre_w hwm) hm_not1
    have hn_pos : 0 < r + 6 ^ k * u := by
      have : 0 < 6 ^ k * u := by positivity
      omega
    have hn_mod : (r + 6 ^ k * u) % 2 ^ k = r := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, mul_pow, mul_assoc, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hr]
    have hn_le : r + 6 ^ k * u ≤ x := by
      have hu_le : u ≤ 2 ^ S * w := by
        have h3 : 1 ≤ 3 ^ (a + 1) := Nat.one_le_pow _ 3 (by decide)
        have h2 : 2 ^ s ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
        calc
          u = 1 * u := (Nat.one_mul u).symm
          _ ≤ 3 ^ (a + 1) * u := Nat.mul_le_mul_right u h3
          _ ≤ y + 3 ^ (a + 1) * u := Nat.le_add_left _ _
          _ = 2 ^ s * w := heq.symm
          _ ≤ 2 ^ S * w := Nat.mul_le_mul_right w h2
      have hw_pos : 1 ≤ w := by omega
      calc
        r + 6 ^ k * u ≤ r + 6 ^ k * (2 ^ S * w) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hu_le) _
        _ = r + (6 ^ k * 2 ^ S) * w := by rw [mul_assoc]
        _ ≤ r * w + (6 ^ k * 2 ^ S) * w := Nat.add_le_add_right (Nat.le_mul_of_pos_right r hw_pos) _
        _ = M * w := by unfold M; ring
        _ ≤ M * Y := Nat.mul_le_mul_left M hwY
        _ ≤ x := hMY_le
    refine ⟨hD_fin.mem_toFinset.mpr ⟨hn_pos, hn_le, hn_mod, hnot1_n⟩,
      Finset.mem_range.mpr hs_lt, ?_⟩
    rw [hTk, hstep, hd]
    rfl
  have hcard : (band Y m).card ≤ D.ncard * (S + 1) := by
    let P : Finset (ℕ × ℕ) := hD_fin.toFinset ×ˢ Finset.range (S + 1)
    have hinj : Set.InjOn g (band Y m : Set ℕ) := by
      intro w1 hw1 w2 hw2 hge
      have h1 := (hg_prop w1 hw1).2.2
      have h2 := (hg_prop w2 hw2).2.2
      rw [hge] at h1
      have heq' : 2 ^ ((g w2).2 - 1) * w1 = 2 ^ ((g w2).2 - 1) * w2 := h1.symm.trans h2
      exact Nat.eq_of_mul_eq_mul_left (by positivity) heq'
    have hmaps : Set.MapsTo g (band Y m : Set ℕ) (P : Set (ℕ × ℕ)) := by
      intro w hw
      have hp := hg_prop w hw
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩)
    have hle := Finset.card_le_card_of_injOn g hmaps hinj
    rw [Finset.card_product, Finset.card_range] at hle
    rw [Set.ncard_eq_toFinset_card D hD_fin]
    exact hle
  have hscale : Y ^ 19 ≤ (45 * (band Y m).card) ^ 25 * m ^ 19 := scale htree hmY
  have hD_pos : 0 < D.ncard := by
    by_contra h0
    have hD0 : D.ncard = 0 := by omega
    rw [hD0, zero_mul] at hcard
    have hb0 : (band Y m).card = 0 := by omega
    rw [hb0, mul_zero, zero_pow (by decide), zero_mul] at hscale
    have : 0 < Y ^ 19 := by positivity
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : 19 ≠ 0)).mp
  calc
    x ^ 19 ≤ (2 * M * Y) ^ 19 := Nat.pow_le_pow_left hx_le 19
    _ = (2 * M) ^ 19 * Y ^ 19 := mul_pow (2 * M) Y 19
    _ ≤ (2 * M) ^ 19 * ((45 * (band Y m).card) ^ 25 * m ^ 19) := Nat.mul_le_mul_left _ hscale
    _ ≤ (2 * M) ^ 19 * ((45 * (D.ncard * (S + 1))) ^ 25 * m ^ 19) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hcard) _))
    _ ≤ (2 * M) ^ 19 * ((45 * (D.ncard * (S + 1))) ^ (2 * 19) * m ^ 19) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (by decide)))
    _ = ((45 * (S + 1)) ^ 2 * (2 * M * m) * D.ncard ^ 2) ^ 19 := by
      rw [pow_mul]
      have h1 : (2 * M) ^ 19 * (((45 * (D.ncard * (S + 1))) ^ 2) ^ 19 * m ^ 19) =
          (2 * M * ((45 * (D.ncard * (S + 1))) ^ 2 * m)) ^ 19 := by
        rw [← mul_pow, ← mul_pow]
      rw [h1]
      congr 1
      ring
    _ ≤ ((45 * (S + 1)) ^ 2 * (2 * M * m) * D.ncard ^ 3) ^ 19 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD_pos (by decide))) 19
