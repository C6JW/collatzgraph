import Collatz.S.S0223
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T004
import Collatz.Known.Sol.T006
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log

/-!
# Entropy-weighted visits on a finite injective Collatz trajectory

Write p = log₃ 2 and H = -p log₂ p - (1-p) log₂ (1-p).
`Critical.critical` bounds the sum of

  (1 + log₂ x)^r x^(-H)

over any repetition-free segment of positive inputs, uniformly in the
start and its length, for every r < 1/2. In particular one can take the
entropy exponent itself. `Critical.sharp_cutoff` gives two simultaneous
bounds on the reciprocal sum above a floor. The effective one implies
the explicit 86 (841/1000)^m bound at floor 32^m.

The proof has two parts.

* For small constants, send words with few odd steps into the next
  smaller dyadic interval and apply the visit estimate recursively.
  Estimate the other words by a single parity tilt.
* At the entropy exponent, one decision at the end of a parity word
  leaves an unsummable estimate. Allow every cut, paying a height
  penalty logarithmic in the remaining length. The total cost of all
  the images is at most half the sum being estimated. Tilt and reverse
  the remaining words. A centered walk below a moving boundary now
  controls their contribution. We prove an occupation estimate with
  logarithmic gain using a concave rational function and a single kink.
  Prepending one parity to the word implements a step of this walk.

See S0048, S0131 and MathOverflow question 513539 for the underlying
visit problem. The pointwise compression bound of lyapunov_weaver,
"Logarithmic stopping boundaries for uniform Collatz interval compression"
(rStation Collatz paper 28, v1, Thm 1), also implies the critical sum
bound by summing over dyadic scales. The proof here controls the whole
sum directly, using a one-sided boundary in reversed time.

Nikzad, Frinkle and Bagherzadeh (hexagon 2611.00033v1)
give much smaller bounds for the sum over odd inputs above 1 using
finite records. No delay records or finite verification are used here.
-/

namespace Collatz.P.S0223Aux
open Finset Real
noncomputable section

abbrev SimplePath (n N : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → j < N → T^[i] n ≠ T^[j] n

def visits (n N k : ℕ) := (range N).filter (fun i => T^[i] n < 2^k)

lemma inject {n N : ℕ} (h : SimplePath n N) {s : Finset ℕ}
    (hs : ∀ i ∈ s, i < N) : Set.InjOn (fun i => T^[i] n) (s : Set ℕ) := by
  intro i hi j hj eq
  rcases lt_trichotomy i j with a | a | a
  · exact (h i j a (hs j hj) eq).elim
  · exact a
  · exact (h j i a (hs i hi) eq.symm).elim

lemma mem {n N k i : ℕ} : i ∈ visits n N k ↔ i < N ∧ T^[i] n < 2^k := by
  simp [visits]

lemma crude {n N : ℕ} (h : SimplePath n N) (k : ℕ) : (visits n N k).card ≤ 2^k := by
  rw [← card_range (2^k)]
  exact card_le_card_of_injOn (fun i => T^[i] n)
    (fun _ hi => mem_range.mpr (mem.mp hi).2) (inject h (fun _ hi => (mem.mp hi).1))

lemma spill {s : Finset ℕ} {N k : ℕ} (hs : ∀ i ∈ s, i < N ∧ N ≤ i+k) :
    s.card ≤ k := by
  rw [← card_range k]
  apply card_le_card_of_injOn (fun i => N-1-i)
  · intro i hi
    have := hs i hi
    exact mem_range.mpr (by change N-1-i < k;omega)
  · intro i hi j hj eq
    have := hs i hi
    have := hs j hj
    dsimp at eq
    omega

lemma correction_bound (x k : ℕ) : Loop.corr x k + 2 ^ k ≤ 3 ^ k := by
  induction k with
  | zero => simp [Loop.corr]
  | succ k ih =>
    rw [pow_succ,pow_succ]
    simp only [Loop.corr]
    split <;> omega

def A : ℝ := 96593/50000
def b : ℝ := A/2

lemma large {k : ℕ} (hk : 18 ≤ k) : 100*(k:ℝ) ≤ A^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [A]
  | succ i hi ih =>
    rw [pow_succ,Nat.cast_succ]
    have h : (18:ℝ) ≤ i := by exact_mod_cast hi
    unfold A at *
    linarith

lemma down {k x : ℕ} (hk : 18 ≤ k) (hx : x < 2^k)
    (hl : 100*3^oddCount T x k ≤ 49*2^k) : T^[k] x < 2^(k-1) := by
  have hb : 100*3^k ≤ 4^k := by
    clear hx hl
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ j _ ih => rw [pow_succ,pow_succ 4];omega
  rw [show (4:ℕ)=2*2 from rfl,mul_pow] at hb
  have hc := correction_bound x k
  have h₁ := Nat.mul_le_mul_right (2^k) hl
  have h₂ := Nat.mul_lt_mul_of_pos_left hx (by positivity : 0 < 3^oddCount T x k)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
  rw [Loop.T003_affine]
  have e : 2^k*2^(k-1)*2 = 2^k*2^k := by rw [mul_assoc,←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [mul_assoc, mul_assoc 49] at h₁
  omega

lemma high_words (k : ℕ) (s : Finset ℕ)
    (ok : ∀ x ∈ s, x < 2^k ∧ 49*2^k < 100*3^oddCount T x k) :
    (s.card:ℝ) ≤ 10/7 * A^k := by
  have sub : s ⊆ range (2^k) := fun x hx => mem_range.mpr (ok x hx).1
  have l (x) (hx : x ∈ s) : 7/10 * (√2)^k ≤ (√3)^oddCount T x k := by
    have p : 49*(2:ℝ)^k < 100*3^oddCount T x k := by exact_mod_cast (ok x hx).2
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero,mul_pow,
      ← pow_mul,mul_comm k,pow_mul,← pow_mul (√3),mul_comm _ 2,pow_mul (√3),
      Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    linarith
  have u : 1 + √3 ≤ A*√2 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by unfold A;positivity) two_ne_zero,mul_pow,
      Real.sq_sqrt (by norm_num)]
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have ub : √3 ≤ 173206/100000 := by nlinarith
    unfold A
    nlinarith
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 7/10 * (√2)^k)
  calc
    _ = ∑ _x ∈ s, 7/10*(√2)^k := by simp
    _ ≤ ∑ x ∈ s, (√3)^oddCount T x k := sum_le_sum l
    _ ≤ ∑ x ∈ range (2^k), (√3)^oddCount T x k :=
      sum_le_sum_of_subset_of_nonneg sub (by intros;positivity)
    _ = (1+√3)^k := Loop.weighted_sum _ _
    _ ≤ (A*√2)^k := pow_le_pow_left₀ (by positivity) u _
    _ = _ := by rw [mul_pow];ring

lemma advance {n N : ℕ} (h : SimplePath n N) {k : ℕ} (hk : 18 ≤ k) :
    ((visits n N k).card:ℝ) ≤ (visits n N (k-1)).card + (k:ℝ) + 10/7*A^k := by
  let s := visits n N k
  let t := s.filter (fun i => i+k < N)
  let p := fun i => 100*3^oddCount T (T^[i] n) k ≤ 49*2^k
  have ht : (s.filter (fun i => ¬ i+k < N)).card ≤ k := by
    apply spill (N:=N)
    intro i hi
    exact ⟨(mem.mp (mem_filter.mp hi).1).1,not_lt.mp (mem_filter.mp hi).2⟩
  have hl : (t.filter p).card ≤ (visits n N (k-1)).card := by
    apply card_le_card_of_injOn (fun i => i+k)
    · intro i hi
      obtain ⟨hit,hip⟩ := mem_filter.mp hi
      obtain ⟨his,hiN⟩ := mem_filter.mp hit
      apply mem.mpr
      refine ⟨hiN,?_⟩
      dsimp only
      rw [add_comm i,Function.iterate_add_apply]
      exact down hk (mem.mp his).2 hip
    · exact (fun _ _ _ _ a => Nat.add_right_cancel a)
  have hu : ((t.filter (fun i => ¬p i)).card:ℝ) ≤ 10/7*A^k := by
    rw [← card_image_of_injOn (inject h (s:=t.filter (fun i => ¬p i))
      (fun _ hi => (mem.mp (mem_filter.mp (mem_filter.mp hi).1).1).1))]
    apply high_words
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨(mem.mp (mem_filter.mp (mem_filter.mp hi).1).1).2,lt_of_not_ge (mem_filter.mp hi).2⟩
  have z : s.card ≤ (visits n N (k-1)).card + k + (t.filter (fun i => ¬p i)).card := by
    have a : t.card + (s.filter (fun i => ¬ i+k < N)).card = s.card :=
      card_filter_add_card_filter_not ..
    have c := card_filter_add_card_filter_not (s:=t) p
    omega
  exact (show (s.card:ℝ) ≤ (visits n N (k-1)).card + (k:ℝ) +
    (t.filter (fun i => ¬p i)).card by exact_mod_cast z).trans (by gcongr)

/-- Uniformly in the length and location of the interval of orbit times. -/
theorem count {n N : ℕ} (h : SimplePath n N) (k : ℕ) :
    ((visits n N k).card:ℝ) ≤ 3*A^k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : 18 ≤ k
    · refine (advance h hk).trans ?_
      have a := ih (k-1) (by omega)
      have c := large hk
      have eq : A^k = A^(k-1)*A := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
      rw [eq] at c ⊢
      have u : 0 ≤ A^(k-1) := by unfold A;positivity
      unfold A at *
      linarith
    · refine (show ((visits n N k).card:ℝ) ≤ 2^k by exact_mod_cast crude h k).trans ?_
      have f : ((2:ℝ)/A)^k ≤ 3 := (pow_le_pow_right₀
        (by norm_num [A]) (show k ≤ 18 by omega)).trans (by norm_num [A])
      rw [div_pow] at f
      exact (div_le_iff₀ (by unfold A;positivity)).mp f

lemma split_shell {n N k : ℕ} {f : ℕ → ℝ} {c : ℝ}
    (hf : ∀ i ∈ visits n N (k+1), 2^k ≤ T^[i] n → f i ≤ c) :
    ∑ i ∈ visits n N (k+1), f i ≤ ∑ i ∈ visits n N k, f i +
      (((visits n N (k+1)).card:ℝ)-(visits n N k).card)*c := by
  have sub : visits n N k ⊆ visits n N (k+1) := by
    intro i hi
    exact mem.mpr ⟨(mem.mp hi).1,(mem.mp hi).2.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have t := card_sdiff_add_card_eq_card sub
  have tc : (((visits n N (k+1) \ visits n N k).card:ℝ)) +
      (visits n N k).card = (visits n N (k+1)).card := by exact_mod_cast t
  rw [← sum_sdiff sub,← tc,add_sub_cancel_right,add_comm]
  apply add_le_add le_rfl
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum (fun i hi => hf i (mem_sdiff.mp hi).1 ?_)
  by_contra! a
  exact (mem_sdiff.mp hi).2 (mem.mpr ⟨(mem.mp (mem_sdiff.mp hi).1).1,a⟩)

lemma full (n N M : ℕ) : ∃ K : ℕ, M ≤ K ∧ visits n N K = range N := by
  let z := ∑ t ∈ range N, T^[t] n
  refine ⟨M+z,by omega,?_⟩
  apply filter_true_of_mem
  intro i hi
  have l : T^[i] n ≤ z := single_le_sum (f:=fun t => T^[t] n) (fun _ _ => Nat.zero_le _) hi
  exact (l.trans_lt Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- The full lower-cutoff version, in dyadic units. -/
theorem harmonic {n N : ℕ} (h : SimplePath n N) (M : ℕ)
    (floor_bound : ∀ t : ℕ, t < N → 2^M ≤ T^[t] n) :
    ∑ i ∈ range N, 1/(T^[i] n:ℝ) ≤ 86*b^M := by
  let F (k : ℕ) := ((visits n N k).card:ℝ)/(2:ℝ)^k
  have le (k : ℕ) : F k ≤ 3*b^k := by
    unfold F b
    rw [div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (count h _) (by positivity)
  have w (k : ℕ) (hk : M ≤ k) :
      ∑ i ∈ visits n N k, 1/(T^[i] n:ℝ) ≤ F k + 86*(b^M-b^k) := by
    induction k, hk using Nat.le_induction with
    | base =>
      have e : visits n N M = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun i hi => (mem.mp hi).2.not_ge (floor_bound i (mem.mp hi).1))
      simp [F,e]
    | succ k _ ih =>
      refine (split_shell (c:=1/(2:ℝ)^k)
        (fun i _ hi => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hi))).trans ?_
      have e : (((visits n N (k+1)).card:ℝ)-(visits n N k).card)*(1/(2:ℝ)^k) =
          2*F (k+1)-F k := by
        unfold F
        rw [pow_succ]
        field_simp
      have z := le (k+1)
      rw [e,pow_succ b]
      rw [pow_succ b] at z
      have t : 0 ≤ b^k := by unfold b A;positivity
      generalize b^k = u at *
      unfold b A at *
      linarith
  obtain ⟨K,hK,e⟩ := full n N M
  rw [← e]
  refine (w K hK).trans ?_
  have u : 0 ≤ b^K := by unfold b A;positivity
  linarith [le K]

/-! ## Summability at the binary entropy exponent

The dyadic argument alone loses the endpoint. We use all possible cuts
of a parity word, imposing a weaker condition far from its right end.
An exponential tilt followed by reversal gives a centered random walk
below a slowly moving boundary. Everything below uses finite sums.
-/
namespace Critical

def delta := logb 2 3
def p := delta⁻¹
def q := 1-p
def u := 4*q
def v := 4*p

lemma dd : 3/2 ≤ delta ∧ delta < 2 := by
  have f := logb_le_logb_of_le (b:=2) (by norm_num)
    (by positivity : (0:ℝ) < 2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
  have g := logb_lt_logb (b:=2) (by norm_num)
    (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 2^2)
  rw [logb_pow,logb_pow,logb_self_eq_one (by norm_num)] at f
  rw [logb_pow,logb_self_eq_one (by norm_num)] at g
  norm_num at f g
  unfold delta
  constructor <;> linarith

lemma pd : p*delta=1 := inv_mul_cancel₀ (by linarith [dd.1])

lemma bounds : 1/2 < p ∧ p ≤ 2/3 := by
  have d : 0 < delta := by linarith [dd.1]
  unfold p
  rw [← one_div,lt_div_iff₀ d,div_le_iff₀ d]
  constructor <;> linarith [dd.1,dd.2]

lemma pp : 0 < p := by linarith [bounds.1]
lemma qp : 0 < q := by unfold q;linarith [bounds.2]
lemma pq : p + q = 1 := by unfold q;ring
lemma uv : p*u=q*v := by unfold u v;ring
lemma up : 4/3 ≤ u ∧ u ≤ 2 := by unfold u q;constructor <;> linarith [bounds.1,bounds.2]
lemma vp : 0 < v := by unfold v;linarith [pp]

/-! The logarithmic gain will have exponent m/(2m+4). The following
elementary inequalities keep both constants and clocks uniform in time.
All arguments are finite. -/

lemma pow_diff (n : ℕ) {a c : ℝ} (ha : 0 ≤ a) (le : a ≤ c) :
    c^(n+1) - a^(n+1) ≤ (n+1:ℝ)*c^n*(c-a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have t := mul_le_mul_of_nonneg_left ih (ha.trans le)
    have y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha le (n+1)) (sub_nonneg.mpr le)
    rw [pow_succ c n] at y t
    rw [pow_succ,pow_succ a (n+1),pow_succ c n,Nat.cast_succ]
    linarith

def frac (C y : ℝ) := y/(C+y)

/-- The exact tangent error. -/
lemma tangent {C z y : ℝ} (cp : 0 < C) (zp : 0 ≤ z) (yp : 0 ≤ y) :
    frac C z + C*(y-z)/(C+z)^2 - frac C y =
      C*(y-z)^2/((C+z)^2*(C+y)) := by
  unfold frac
  field_simp
  ring

lemma frac_gain {C z : ℝ} (cp : 0 < C) (hz : 4 ≤ z) :
    0 ≤ frac C z - (p*frac C (z-u)+q*frac C (z+v)) ∧
    (z ≤ C → 1 ≤ 16*C^2*(frac C z - (p*frac C (z-u)+q*frac C (z+v)))) := by
  have zp : 0 ≤ z := by linarith
  have lp : 0 ≤ z-u := by linarith [up.2]
  have rp : 0 ≤ z+v := by linarith [vp]
  let w := C/(C+z)^2
  have l : frac C z - w*u - frac C (z-u) = C*u^2/((C+z)^2*(C+(z-u))) := by
    rw [show C*u^2=C*((z-u)-z)^2 by ring,← tangent cp zp lp]
    unfold w
    ring
  have r : 0 ≤ frac C z + w*v - frac C (z+v) := by
    have a := tangent cp zp rp
    rw [show z+v-z = v by ring] at a
    rw [show w*v = C*v/(C+z)^2 by unfold w;ring,a]
    positivity
  have e : frac C z - (p*frac C (z-u)+q*frac C (z+v)) =
      p*(frac C z-w*u-frac C (z-u)) + q*(frac C z+w*v-frac C (z+v)) := by
    linear_combination -(frac C z)*pq + w*uv
  rw [e,l]
  have ub : 0 ≤ C*u^2/((C+z)^2*(C+(z-u))) := by positivity
  have a := mul_nonneg qp.le r
  refine ⟨add_nonneg (mul_nonneg pp.le ub) a,?_⟩
  intro zc
  have b : (C+z)^2*(C+(z-u)) ≤ (2*C)^2*(2*C) := by
    gcongr <;> linarith [up.1]
  have d : 1 ≤ 8*C^2*(C*u^2/((C+z)^2*(C+(z-u)))) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have t : 1 ≤ u^2 := one_le_pow₀ (by linarith [up.1])
    linarith only [b,mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ C^3)]
  linarith only [d,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bounds.1.le ub)
    (sq_nonneg C),mul_nonneg (sq_nonneg C) a]

variable (m : ℕ)

/-- For a clock reading a, the rational term changes curvature around
distance a^(m+2), the square root of the shifted time. The linear part
ensures sufficient decrease farther away. -/
def G (m : ℕ) (a z : ℝ) :=
  ((m:ℝ)+2)*z/a+a^(m+1)*frac (a^(m+2)) z

lemma G_bounds {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) :
    0 ≤ G m a z ∧ G m a z ≤ ((m:ℝ)+3)*z/a := by
  unfold G frac
  refine ⟨by positivity,?_⟩
  have b : a^(m+1)*(z/(a^(m+2)+z)) ≤ z/a := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) ha]
    rw [pow_succ a (m+1)]
    nlinarith only [sq_nonneg z]
  simp only [div_eq_mul_inv] at b ⊢
  linarith

lemma G_lip {a z y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (le : y ≤ z) :
    G m a z - G m a y ≤ ((m:ℝ)+3)*(z-y)/a := by
  have hz := hy.trans le
  have b : frac (a^(m+2)) z - frac (a^(m+2)) y ≤ (z-y)/a^(m+2) := by
    let C := a^(m+2)
    have cp : 0 < C := by unfold C;positivity
    change z/(C+z)-y/(C+y) ≤ (z-y)/C
    rw [div_sub_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) cp]
    have f : C*C ≤ (C+z)*(C+y) := by gcongr <;> linarith
    linarith only [mul_le_mul_of_nonneg_left f (sub_nonneg.mpr le)]
  have t := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ a^(m+1))
  rw [show a^(m+1)*((z-y)/a^(m+2)) = (z-y)/a by rw [pow_succ a (m+1)];field_simp] at t
  unfold G
  simp only [div_eq_mul_inv] at t ⊢
  linarith

lemma G_fall {a c z : ℝ} (ha : 0 < a) (le : a ≤ c) (hz : 0 ≤ z) :
    (c-a)*z/(a*c) ≤ G m a z - G m c z := by
  have cp : 0 < c := ha.trans_le le
  have f : frac (c^(m+2)) z ≤ frac (a^(m+2)) z := by
    unfold frac
    gcongr
  have t : (c^(m+1) - a^(m+1))*frac (c^(m+2)) z ≤
      ((m:ℝ)+1)*(c-a)*z/(a*c) := by
    have l : frac (c^(m+2)) z ≤ z/(c^m*(a*c)) := by
      unfold frac
      apply div_le_div_of_nonneg_left hz (by positivity)
      rw [pow_add,pow_two]
      exact le_trans (by gcongr) (le_add_of_nonneg_right hz)
    refine (mul_le_mul (pow_diff m ha.le le) l
      (by unfold frac;positivity) (by have := sub_nonneg.mpr le;positivity)).trans_eq ?_
    field_simp
  have e : ((m:ℝ)+2)*z/a-((m:ℝ)+2)*z/c =
      (c-a)*z/(a*c)+((m:ℝ)+1)*(c-a)*z/(a*c) := by field_simp;ring
  unfold G
  linarith only [t,e,mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ a^(m+1))]

/-- At small distances from the barrier, the tangent error pays for the
reward. Far from the barrier the coefficient decrease does the job. -/
lemma G_gain {a c z : ℝ} (ha : 1 ≤ a) (le : a ≤ c)
    (small : (c-a)*c^(2*m+3) ≤ 1) (hz : 4 ≤ z) :
    (c-a)*c^m/16 ≤ G m a z - (p*G m c (z-u) + q*G m c (z+v)) := by
  have ap : 0 < a := by linarith
  have cp := ap.trans_le le
  have zp : 0 ≤ z := by linarith
  have dp := sub_nonneg.mpr le
  let C := c^(m+2)
  have Cpos : 0 < C := by unfold C;positivity
  have id : G m c z - (p*G m c (z-u)+q*G m c (z+v)) =
      c^(m+1)*(frac C z-(p*frac C (z-u)+q*frac C (z+v))) := by
    have t : p*(z-u)+q*(z+v)=z := by linear_combination z*pq - uv
    unfold C G
    linear_combination -(((m:ℝ)+2)/c)*t
  have b := G_fall m ap le zp
  obtain ⟨d,e⟩ := frac_gain Cpos hz
  by_cases low : z ≤ C
  · have r : (c-a)*c^m*C^2 ≤ c^(m+1) := by
      unfold C
      rw [←pow_mul,mul_assoc,←pow_add,show m+(m+2)*2 = (2*m+3)+(m+1) by omega,pow_add,
        ← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) small
    have t := mul_le_mul_of_nonneg_left (e low) (by positivity : 0 ≤ (c-a)*c^m)
    have y := mul_le_mul_of_nonneg_right r d
    have n : 0 ≤ (c-a)*z/(a*c) := by positivity
    linarith only [t,y,n,id,b]
  · have h : c^m*(a*c) ≤ z := by
      have hc : c^m*(a*c) ≤ C := by unfold C;rw [pow_add,pow_two];gcongr
      exact hc.trans (le_of_not_ge low)
    have f : (c-a)*c^m ≤ (c-a)*z/(a*c) := by
      rw [le_div_iff₀ (by positivity),mul_assoc]
      exact mul_le_mul_of_nonneg_left h dp
    linarith only [id,b,f,mul_nonneg dp (by positivity : 0 ≤ c^m),
      mul_nonneg (by positivity : 0 ≤ c^(m+1)) d]

def steep (m : ℕ) := 256*((m:ℝ)+2)
def offset (m : ℕ) := 32*steep m*((m:ℝ)+3)
def degree (m : ℕ) := 2*m+4
def clock (m k : ℕ) := ((k:ℝ)+offset m^degree m)^(1/(degree m:ℝ))
def wall (m k : ℕ) := steep m * clock m k
def gain (m k : ℕ) := clock m k ^ m

lemma sp : 1 ≤ steep m := by unfold steep;linarith [Nat.cast_nonneg (α:=ℝ) m]
lemma op : 32 ≤ offset m := by
  unfold offset
  nlinarith [sp m,Nat.cast_nonneg (α:=ℝ) m]
lemma dp : 1 ≤ degree m := by unfold degree;omega

lemma clock_pow (k : ℕ) : clock m k ^ degree m = (k:ℝ)+offset m^degree m := by
  have a : 0 < offset m := by linarith [op m]
  have b : 0 < (degree m:ℝ) := by exact_mod_cast dp m
  unfold clock
  rw [← rpow_mul_natCast (by positivity),one_div,inv_mul_cancel₀ b.ne',rpow_one]

lemma clock_min (k : ℕ) : offset m ≤ clock m k := by
  have a : 0 < offset m := by linarith [op m]
  apply (pow_le_pow_iff_left₀ a.le (by unfold clock;positivity)
    (show degree m ≠ 0 by have := dp m;omega)).mp
  rw [clock_pow]
  exact le_add_of_nonneg_left (by positivity)

lemma clock_one (k : ℕ) : 1 ≤ clock m k := (show 1 ≤ offset m by linarith [op m]).trans
  (clock_min m k)

lemma clock_pos (k : ℕ) : 0 < clock m k := by linarith [clock_one m k]

lemma slow (k : ℕ) :
    clock m k ≤ clock m (k+1) ∧
    (clock m (k+1)-clock m k)*clock m (k+1)^(2*m+3) ≤ 1 := by
  let a := clock m k
  let c := clock m (k+1)
  have e : c^(2*m+4) = a^(2*m+4) + 1 := by
    change c^degree m = a^degree m + 1
    unfold a c
    rw [clock_pow,clock_pow,Nat.cast_succ]
    ring
  have ap : 0 < a := clock_pos m k
  have cp : 0 < c := clock_pos m _
  have l : a ≤ c := (pow_le_pow_iff_left₀ ap.le cp.le
    (show 2*m+4 ≠ 0 by omega)).mp (by linarith)
  refine ⟨l,?_⟩
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le l (2*m+3)) ap.le
  rw [pow_succ' _ (2*m+3),pow_succ' a (2*m+3)] at e
  change (c-a)*c^(2*m+3) ≤ 1
  linarith

lemma gain_mono (k : ℕ) : gain m k ≤ gain m (k+1) :=
  pow_le_pow_left₀ (clock_pos m _).le (slow m k).1 _

lemma gp (k : ℕ) : 0 < gain m k := pow_pos (clock_pos m _) _

lemma clock_mono : Monotone (clock m) :=
  monotone_nat_of_le_succ (fun k => (slow m k).1)

lemma wall_mono : Monotone (wall m) := by
  intro i j hij
  unfold wall
  exact mul_le_mul_of_nonneg_left (clock_mono m hij) (by linarith [sp m])

lemma wmono (k : ℕ) : wall m k ≤ wall m (k+1) := wall_mono m (Nat.le_succ _)
lemma wp (k : ℕ) : 0 ≤ wall m k :=
  mul_nonneg (by linarith [sp m] : 0 ≤ steep m) (clock_pos m k).le

def fee (m : ℕ) := steep m + (2*steep m+4)*((m:ℝ)+1)

lemma fee_pos : 0 ≤ fee m := by
  have a : 0 < steep m := by linarith [sp m]
  unfold fee
  positivity

lemma G_move (k : ℕ) {z : ℝ} (hz : 4 ≤ z) :
    (clock m (k+1)-clock m k)*gain m (k+1)/32 ≤ G m (clock m k) z -
    (p*G m (clock m (k+1)) (z+(wall m (k+1)-wall m k)-u) +
     q*G m (clock m (k+1)) (z+(wall m (k+1)-wall m k)+v)) := by
  let a := clock m k
  let c := clock m (k+1)
  let D := wall m (k+1)-wall m k
  have delta : D = steep m*(c-a) := by unfold D wall c a;ring
  have ap : 0 < a := clock_pos m k
  have ac : a ≤ c := (slow m k).1
  have hD : 0 ≤ D := sub_nonneg.mpr (wmono m k)
  have b : offset m ≤ a := clock_min m k
  unfold offset at b
  have w : 1 ≤ c^m := one_le_pow₀ (clock_one m (k+1))
  have t : ((m:ℝ)+3)*((z+D)-z)/a ≤ (c-a)/32 := by
    rw [div_le_div_iff₀ ap (by norm_num),delta]
    linarith only [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr ac)]
  have a₁ := G_lip m (z:=z+D) ap (by linarith : 0 ≤ z) (by linarith)
  have a₂ := G_gain m (clock_one m k) ac (slow m k).2 (by linarith : 4 ≤ z+D)
  change (c-a)*c^m/32 ≤ G m a z - (p*G m c (z+D-u) + q*G m c (z+D+v))
  linarith only [a₁,t,a₂,mul_le_mul_of_nonneg_left w (sub_nonneg.mpr ac)]

lemma bill (k : ℕ) :
    gain m (k+1)*(wall m (k+1)+wall m 0+4) - gain m k*(wall m k+wall m 0+4) ≤
    fee m*((clock m (k+1)-clock m k)*gain m (k+1)) := by
  let a := clock m k
  let c := clock m (k+1)
  let S := steep m
  have le : a ≤ c := (slow m k).1
  have ap : 1 ≤ a := clock_one m _
  have cp := ap.trans le
  have cpp : 0 < c := by linarith
  have p : 1 ≤ S := sp m
  have y : wall m 0+4 ≤ (S+4)*a := by
    have b : wall m 0 ≤ S*a := wall_mono m (Nat.zero_le k)
    linarith
  have d := pow_diff m (a:=a) (by linarith) le
  have h : (c^m-a^m)*(wall m 0+4) ≤ (S+4)*((m:ℝ)+1)*c^m*(c-a) := by
    have b : (c^m-a^m)*a ≤ c^(m+1)-a^(m+1) := by
      rw [pow_succ,pow_succ]
      linarith only [mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ c^m)]
    have t := mul_le_mul_of_nonneg_left y
      (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith : 0 ≤ a) le m))
    linarith only [t,mul_le_mul_of_nonneg_left (b.trans d) (by linarith : 0 ≤ S+4)]
  have dp : 0 ≤ c^m*(c-a) := mul_nonneg (by positivity) (sub_nonneg.mpr le)
  rw [pow_succ,pow_succ] at d
  change c^m*(S*c+wall m 0+4) - a^m*(S*a+wall m 0+4) ≤
    (S+(2*S+4)*((m:ℝ)+1))*((c-a)*c^m)
  linarith only [h,mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ S),
    mul_nonneg (by linarith : 0 ≤ S) dp]

/-- The kink at edge s counts visits to a strip of width one. The
two parts of G pay for the moving boundary and the increasing reward. -/
def edge (s : ℕ) := (s:ℝ)+1-wall m 0
def top (s k : ℕ) := (s:ℝ)+1+wall m k
def pot (s k : ℕ) (x : ℝ) :=
  32*fee m*G m (clock m k) (top m s k+10-x) +
    gain m k * (wall m k+wall m 0+4 - max (x-edge m s) 0)

def inBin (s : ℕ) (x : ℝ) : Prop := edge m s-1 ≤ x ∧ x ≤ edge m s

open scoped Classical in
def hit (s : ℕ) (x : ℝ) : ℝ := if inBin m s x then 1 else 0

lemma pot_pos {s k : ℕ} {x : ℝ} (h : x ≤ top m s k+4) : 0 ≤ pot m s k x := by
  have b := (G_bounds m (clock_pos m k) (show 0 ≤ top m s k+10-x by linarith)).1
  refine add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (fee_pos m)) b)
    (mul_nonneg (gp m k).le (sub_nonneg.mpr (max_le ?_ ?_)))
  · unfold edge
    unfold top at h
    linarith
  · linarith [wp m k,wp m 0]

lemma kink (s : ℕ) (x : ℝ) :
    max (x-edge m s) 0 + hit m s x/6 ≤
      p*max (x+u-edge m s) 0 + q*max (x-v-edge m s) 0 := by
  have a := le_max_left (x+u-edge m s) 0
  have b := le_max_right (x+u-edge m s) 0
  have c := le_max_left (x-v-edge m s) 0
  have f := le_max_right (x-v-edge m s) 0
  unfold hit
  split
  · next h =>
    rw [max_eq_right (by linarith [h.2] : x-edge m s ≤ 0)]
    have t : 1/3 ≤ max (x+u-edge m s) 0 := by linarith [h.1,up.1]
    linarith [mul_le_mul_of_nonneg_left t pp.le, bounds.1, mul_nonneg qp.le f]
  · rw [zero_div,add_zero]
    apply max_le
    · linarith only [mul_le_mul_of_nonneg_left a pp.le,mul_le_mul_of_nonneg_left c qp.le,
        uv,congrArg (fun t => t*(x-edge m s)) pq]
    · exact add_nonneg (mul_nonneg pp.le b) (mul_nonneg qp.le f)

lemma drift {s k : ℕ} {x : ℝ} (h : x ≤ top m s k) :
    p*pot m s (k+1) (x+u) + q*pot m s (k+1) (x-v) + gain m k*hit m s x/6 ≤
      pot m s k x := by
  have t := G_move m k (show 4 ≤ top m s k+10-x by linarith)
  rw [show top m s k+10-x+(wall m (k+1)-wall m k)-u = top m s (k+1)+10-(x+u)
        by unfold top;ring,
      show top m s k+10-x+(wall m (k+1)-wall m k)+v = top m s (k+1)+10-(x-v)
        by unfold top;ring] at t
  have z := mul_le_mul_of_nonneg_left t (fee_pos m)
  have j := mul_le_mul_of_nonneg_left (kink m s x) (gp m k).le
  have f : 0 ≤ p*max (x+u-edge m s) 0+q*max (x-v-edge m s) 0 :=
    add_nonneg (mul_nonneg pp.le (le_max_right ..)) (mul_nonneg qp.le (le_max_right ..))
  have r := mul_le_mul_of_nonneg_right (gain_mono m k) f
  have l := congrArg (fun y => y*gain m (k+1)*(wall m (k+1)+wall m 0+4)) pq
  unfold pot
  linarith only [bill m k,z,j,r,l]

/-! Prepending a parity step grows the reversed walk by one. -/

def h := p/q
def wt (x k : ℕ) := q^k * h^oddCount T x k
def score (x k : ℕ) := 4*((oddCount T x k:ℝ)-p*k)

def Safe (s x k : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ k → score x k - score x j ≤ top m s (k-j)

lemma hp : 1 < h := (lt_div_iff₀ qp).mpr (by unfold q;linarith [bounds.1])

lemma hp' : 0 < h := by linarith [hp]

lemma mass_pos (x k : ℕ) : 0 ≤ wt x k :=
  mul_nonneg (pow_nonneg qp.le _) (pow_nonneg hp'.le _)

lemma pref (x k : ℕ) :
    oddCount T x (k+1) = x%2 + oddCount T (T x) k := by
  rw [add_comm,Loop.oddCount_add]
  simp [oddCount]

lemma prepend (x k : ℕ) :
    score x (k+1) = score (T x) k + if x%2=1 then u else -v := by
  unfold score
  rw [pref,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  rcases Nat.mod_two_eq_zero_or_one x with a | a
  · simp [a,v];ring
  · simp [a,u,q];ring

lemma weight_step (x k : ℕ) :
    wt x (k+1) = wt (T x) k * (if x%2=1 then p else q) := by
  unfold wt
  rw [pref,pow_add h,pow_succ q]
  rcases Nat.mod_two_eq_zero_or_one x with a | a
  · simp [a];ring
  · have eq : q*h = p := by unfold h;exact mul_div_cancel₀ p qp.ne'
    rw [a,ite_eq_left (by rfl : (1:ℕ)=1)]
    change q^k*q*(h^1*h^oddCount T (T x) k) = _
    rw [pow_one]
    linear_combination q^k*h^oddCount T (T x) k * eq

lemma first {s x k : ℕ} (a : Safe m s x k) : score x k ≤ top m s k := by
  simpa [score,oddCount] using a 0 (by omega)

lemma tail {s x k : ℕ} (a : Safe m s x (k+1)) : Safe m s (T x) k := by
  intro j hj
  have b := a (j+1) (by omega)
  rw [prepend,prepend x j,Nat.add_sub_add_right] at b
  linarith

lemma scores {k x y : ℕ} (eq : x%2^k=y%2^k) (j : ℕ) (hj : j ≤ k) :
    oddCount T x j = oddCount T y j ∧ score x j = score y j := by
  have c := Loop.oddCount_congr (n:=x) (m:=y) j
    (fun i hi => (Loop.T002_part1 k x y).mpr eq i (by omega))
  exact ⟨c,by unfold score;rw [c]⟩

lemma congruent {s k x y : ℕ} (eq : x%2^k=y%2^k) :
    wt x k = wt y k ∧ score x k = score y k ∧ (Safe m s x k ↔ Safe m s y k) := by
  obtain ⟨a,b⟩ := scores eq k le_rfl
  refine ⟨by unfold wt;rw [a],b,?_⟩
  unfold Safe
  exact forall_congr' (fun j => forall_congr' (fun hj => by rw [b,(scores eq j hj).2]))

lemma doubled (N : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (2*N), f i = ∑ i ∈ range N, (f (2*i+1)+f (2*i)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2 = 2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ]
    ring

lemma permute (k : ℕ) (f : ℕ → ℝ)
    (eq : ∀ x y : ℕ, x%2^k = y%2^k → f x = f y) :
    ∑ i ∈ range (2^k), f (3*i+2) = ∑ i ∈ range (2^k), f i := by
  let g (i : ℕ) := (3*i+2)%2^k
  have hg : Set.InjOn g (range (2^k) : Set ℕ) := by
    intro i hi j hj a
    have b : 3*i+2 ≡ 3*j+2 [MOD 2^k] := a
    have c : i ≡ j [MOD 2^k] := Nat.ModEq.cancel_left_of_coprime
      ((by decide : Nat.Coprime 2 3).pow_left k)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2) b)
    exact c.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have a : (range (2^k)).image g = range (2^k) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    · exact le_of_eq (card_image_of_injOn hg).symm
  calc
    _ = ∑ i ∈ range (2^k), f (g i) := sum_congr rfl (fun i _ => eq _ _ (by simp [g]))
    _ = ∑ i ∈ (range (2^k)).image g, f i := (sum_image hg).symm
    _ = _ := by rw [a]

open scoped Classical

def cap (s k x : ℕ) : ℝ :=
  if Safe m s x k then wt x k * pot m s k (score x k) else 0
def future (s k : ℕ) (e : ℝ) (x : ℕ) : ℝ :=
  if Safe m s x k then wt x k * pot m s (k+1) (score x k+e) else 0
def visit (s k x : ℕ) : ℝ :=
  if Safe m s x k then wt x k * gain m k * hit m s (score x k) else 0

lemma cap_pos (s k x : ℕ) : 0 ≤ cap m s k x := by
  unfold cap
  split
  · next a => exact mul_nonneg (mass_pos ..) (pot_pos m (by linarith [first m a]))
  · exact le_rfl

lemma visit_pos (s k x : ℕ) : 0 ≤ visit m s k x := by
  unfold visit
  split
  · refine mul_nonneg (mul_nonneg (mass_pos ..) (gp m k).le) ?_
    unfold hit
    split <;> norm_num
  · exact le_rfl

lemma collect (s k x : ℕ) :
    p*future m s k u x + q*future m s k (-v) x + visit m s k x/6 ≤ cap m s k x := by
  unfold cap future visit
  split
  · next a =>
    rw [← sub_eq_add_neg]
    linarith only [mul_le_mul_of_nonneg_left (drift m (first m a)) (mass_pos x k)]
  · simp

lemma child (s k x : ℕ) :
    cap m s (k+1) x ≤ (if x%2=1 then p else q) *
      future m s k (if x%2=1 then u else -v) (T x) := by
  unfold cap future
  by_cases h : Safe m s (T x) k
  · rw [ite_eq_left h]
    by_cases ha : Safe m s x (k+1)
    · rw [ite_eq_left ha,weight_step,prepend]
      exact le_of_eq (by ring)
    · rw [ite_eq_right ha]
      have f : top m s k ≤ top m s (k+1) := by unfold top;linarith [wmono m k]
      have t := first m h
      split
      · exact mul_nonneg pp.le (mul_nonneg (mass_pos ..) (pot_pos m (by linarith [up.2])))
      · exact mul_nonneg qp.le (mul_nonneg (mass_pos ..) (pot_pos m (by linarith [vp])))
  · rw [ite_eq_right h,ite_eq_right (show ¬ Safe m s x (k+1) from fun a => h (tail m a)),mul_zero]

def capital (s k : ℕ) := ∑ x ∈ range (2^k), cap m s k x
def reward (s k : ℕ) := ∑ x ∈ range (2^k), visit m s k x

lemma debit (s k : ℕ) : capital m s (k+1) + reward m s k/6 ≤ capital m s k := by
  have perm := permute k (future m s k u) (by
    intro x y e
    obtain ⟨a,b,c⟩ := congruent m (s:=s) e
    unfold future
    simp only [a,b,c])
  have a : capital m s (k+1) ≤ ∑ i ∈ range (2^k),
      (p*future m s k u (3*i+2)+q*future m s k (-v) i) := by
    unfold capital
    rw [pow_succ',doubled]
    apply sum_le_sum
    intro i _
    have o := child m s k (2*i+1)
    have e := child m s k (2*i)
    rw [ite_eq_left (by omega : (2*i+1)%2=1),ite_eq_left (by omega : (2*i+1)%2=1),
      show T (2*i+1)=3*i+2 by unfold T;split <;> omega] at o
    rw [ite_eq_right (by omega : ¬(2*i)%2=1),ite_eq_right (by omega : ¬(2*i)%2=1),
      show T (2*i)=i by simp [T]] at e
    exact add_le_add o e
  rw [sum_add_distrib,← mul_sum,perm,mul_sum,← sum_add_distrib] at a
  refine (add_le_add a le_rfl).trans ?_
  unfold reward capital
  rw [sum_div,← sum_add_distrib]
  exact sum_le_sum (fun i _ => collect m s k i)

def initial := 6*(32*fee m*((m:ℝ)+3)/clock m 0*(wall m 0+11)+
  gain m 0*(2*wall m 0+4))

lemma initial_pos : 0 < initial m := by
  have a := clock_pos m 0
  have b := fee_pos m
  have c := wp m 0
  have e := gp m 0
  unfold initial
  positivity

lemma occupation (s K : ℕ) :
    ∑ k ∈ range K, reward m s k ≤ initial m*((s:ℝ)+1) := by
  have a : ∑ k ∈ range K, reward m s k / 6 ≤ capital m s 0 - capital m s K := by
    rw [← sum_range_sub' (capital m s)]
    exact sum_le_sum (fun k _ => by linarith [debit m s k])
  have b : 0 ≤ capital m s K := sum_nonneg (fun i _ => cap_pos m ..)
  have e : 6*capital m s 0 ≤ initial m*((s:ℝ)+1) := by
    have w := wp m 0
    have z := Nat.cast_nonneg (α:=ℝ) s
    have g := gp m 0
    have f := fee_pos m
    unfold capital
    rw [pow_zero,sum_range_one]
    unfold cap
    split
    · rw [show wt 0 0=1 by simp [wt,oddCount],one_mul,
          show score 0 0=0 by simp [score,oddCount]]
      unfold pot
      let j := top m s 0+10-0
      have t : 0 ≤ j := by unfold j top;linarith
      have l := (G_bounds m (clock_pos m 0) t).2
      have y : j ≤ (wall m 0+11)*((s:ℝ)+1) := by
        unfold j top
        nlinarith
      have p : 0 ≤ ((m:ℝ)+3)/clock m 0 :=
        div_nonneg (by positivity) (clock_pos m 0).le
      have q := mul_le_mul_of_nonneg_left y p
      have u : G m (clock m 0) j ≤
          (((m:ℝ)+3)/clock m 0)*((wall m 0+11)*((s:ℝ)+1)) :=
        l.trans (le_trans (by exact le_of_eq (by ring)) q)
      have d := mul_le_mul_of_nonneg_left u f
      have x := mul_nonneg g.le (le_max_right (0-edge m s) 0)
      have r : 0 ≤ gain m 0*(2*wall m 0+4)*s := by positivity
      unfold j at d
      unfold initial
      simp only [div_eq_mul_inv] at d ⊢
      linarith only [d,x,r]
    · rw [mul_zero]
      exact mul_nonneg (initial_pos m).le (by positivity)
  rw [← sum_div] at a
  linarith

/-! A cut either reaches a smaller height, or gives a lower bound on
the forward score. Group the surviving words by their final score. -/
/-- Required drop in bits at a cut with r steps still to go. -/
def delay (r : ℕ) := 8 + 4*Nat.log 2 (r+1)
def Low (x j r : ℕ) : Prop := 3^oddCount T x j * 2^(delay r+1) ≤ 2^j
def Good (x k : ℕ) : Prop := ∀ r, r ≤ k → ¬ Low x (k-r) r

lemma wall_bound (r : ℕ) : 4*((delay r:ℝ)+1) ≤ wall m r := by
  have hl := Nat.pow_log_le_self 2 (show r+1 ≠ 0 by omega)
  have ub : (2:ℝ)^Nat.log 2 (r+1) ≤ clock m r ^ degree m := by
    rw [clock_pow]
    have t : (2:ℝ)^Nat.log 2 (r+1) ≤ r+1 := by exact_mod_cast hl
    linarith [one_le_pow₀ (n:=degree m) (show 1 ≤ offset m by linarith [op m])]
  have y := clock_pos m r
  have l := Real.log_le_log (by positivity) ub
  rw [Real.log_pow,Real.log_pow] at l
  have z : 1/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  have q := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos y)
    (Nat.cast_nonneg (α:=ℝ) (degree m))
  unfold wall delay steep
  unfold degree at q l
  push_cast at q l ⊢
  linarith [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (r+1))),
    clock_one m r,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) y.le]

lemma not_low {x j r : ℕ} (a : ¬ Low x j r) : -wall m r ≤ score x j := by
  have t : (2:ℝ)^j < (3:ℝ)^oddCount T x j * 2^(delay r+1) := by
    exact_mod_cast (lt_of_not_ge a)
  have z := Real.logb_lt_logb (b:=2) (by norm_num) (by positivity) t
  rw [logb_mul (by positivity) (by positivity),logb_pow,logb_pow,logb_pow,
    logb_self_eq_one (by norm_num),Nat.cast_add,Nat.cast_one] at z
  change _ < _ * delta + _ at z
  have c : p < 1 := by linarith [bounds.2]
  unfold score
  linarith only [wall_bound m r,mul_lt_mul_of_pos_left z pp,
    congrArg (fun t => (oddCount T x j:ℝ)*t) pd,
    mul_le_mul_of_nonneg_right c.le (by positivity : (0:ℝ) ≤ (delay r:ℝ)+1)]

/-- β = 2^(-H(p)), where p = log₃(2). -/
def beta := q * h^p
def rho := h^(-(1/4:ℝ))
def factor := h^(wall m 0/4)

lemma bp : 0 < beta := mul_pos qp (rpow_pos_of_pos hp' _)

lemma bu : beta ≤ 2/3 := by
  have l : h^p ≤ h := (rpow_le_rpow_of_exponent_le hp.le
    (show p ≤ 1 by linarith [bounds.2])).trans_eq (rpow_one _)
  exact (mul_le_mul_of_nonneg_left l qp.le).trans
    ((show q*h = p from mul_div_cancel₀ p qp.ne').trans_le bounds.2)

lemma rp : 0 < rho := rpow_pos_of_pos hp' _

lemma ru : rho < 1 := rpow_lt_one_of_one_lt_of_neg hp (by norm_num)

lemma fp : 0 < factor m := rpow_pos_of_pos hp' _

lemma tilt (x k : ℕ) :
    wt x k = beta^k * h^(score x k/4) := by
  unfold wt beta score
  rw [mul_pow,mul_assoc,← rpow_mul_natCast hp'.le,← rpow_add hp',
    show p*(k:ℝ)+4*((oddCount T x k:ℝ)-p*k)/4 = oddCount T x k by ring,rpow_natCast]

/-- Cost per visit below 2^k. Apart from the shift in the clock,
this is k^(m/(2m+4)) times 2^(-k H). -/
def priceAt (k : ℕ) := gain m k*beta^k

lemma rate_pos (k : ℕ) : 0 < priceAt m k := mul_pos (gp m k) (pow_pos bp _)

lemma cost {s k x : ℕ} (h₁ : Safe m s x k) (h₂ : inBin m s (score x k)) :
    priceAt m k ≤ factor m * rho^s * visit m s k x := by
  rw [visit,ite_eq_left h₁,hit,ite_eq_left h₂,mul_one,tilt]
  have l : 1 ≤ factor m*rho^s*h^(score x k/4) := by
    unfold factor rho
    rw [← rpow_mul_natCast hp'.le,← rpow_add hp',← rpow_add hp']
    have a := h₂.1
    unfold edge at a
    exact one_le_rpow hp.le (by linarith)
  unfold priceAt
  linarith only [mul_le_mul_of_nonneg_left l (mul_nonneg (gp m k).le (pow_nonneg bp.le k))]

lemma quad_sum {z : ℝ} (a : 0 ≤ z) (b : z < 1) (K : ℕ) :
    ∑ k ∈ range K, z^k*((k:ℝ)+1) ≤ 1/(1-z)^2 := by
  have t : (∑ k ∈ range K, z^k*((k:ℝ)+1))*(1-z)+(K:ℝ)*z^K =
      ∑ k ∈ range K, z^k := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,sum_range_succ,← ih,Nat.cast_add,Nat.cast_one,pow_succ]
      ring
  apply (le_div_iff₀ (by positivity : 0 < (1-z)^2)).mpr
  have u := geom_sum_mul z K
  linarith only [u,pow_nonneg a K,mul_nonneg
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (pow_nonneg a K)) (sub_nonneg.mpr b.le),
    congrArg (fun t => t*(1-z)) t]

lemma bin_bound {x k : ℕ} (a : Good x k) :
    ∃ s : ℕ, (s:ℝ) ≤ 4*k+wall m 0 ∧ Safe m s x k ∧ inBin m s (score x k) := by
  have all (j : ℕ) (hj : j ≤ k) : -wall m (k-j) ≤ score x j := by
    simpa only [Nat.sub_sub_self hj] using not_low m (a (k-j) (Nat.sub_le k j))
  let s := ⌊score x k + wall m 0⌋₊
  have l : (s:ℝ) ≤ score x k + wall m 0 := Nat.floor_le (by
    have z := all k le_rfl
    rw [Nat.sub_self] at z
    linarith)
  have u : score x k + wall m 0 < (s:ℝ)+1 := Nat.lt_floor_add_one _
  have c : oddCount T x k ≤ k := by
    clear a all l u s
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [oddCount];omega
  refine ⟨s,?_,?_,?_⟩
  · have c' : (oddCount T x k:ℝ) ≤ k := by exact_mod_cast c
    unfold score at l
    linarith [mul_nonneg pp.le (Nat.cast_nonneg (α:=ℝ) k)]
  · intro j hj
    unfold top
    linarith [all j hj,wp m 0]
  · unfold inBin edge
    constructor <;> linarith

def goodWords (k : ℕ) := (range (2^k)).filter (fun x => Good x k)

def prize := factor m * initial m * (1/(1-rho)^2)

lemma survive (K : ℕ) :
    ∑ k ∈ range K, ((goodWords k).card:ℝ)*priceAt m k ≤ prize m := by
  let J := ⌊4*(K:ℝ)+wall m 0⌋₊ + 1
  have h₁ (k : ℕ) (hk : k ∈ range K) :
      ((goodWords k).card:ℝ)*priceAt m k ≤
        ∑ s ∈ range J, factor m*rho^s*reward m s k := by
    rw [← nsmul_eq_mul,← sum_const]
    have column (x) (hx : x ∈ goodWords k) :
        priceAt m k ≤ ∑ s ∈ range J, factor m*rho^s*visit m s k x := by
      obtain ⟨s,ss,b,c⟩ := bin_bound m (mem_filter.mp hx).2
      have kj : (k:ℝ) ≤ K := by exact_mod_cast (mem_range.mp hk).le
      have sj : s ∈ range J := mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor (by linarith : (s:ℝ) ≤ 4*K+wall m 0)))
      exact (cost m b c).trans (single_le_sum (f:=fun i => factor m*rho^i*visit m i k x)
        (fun i _ => mul_nonneg (mul_nonneg (fp m).le (pow_nonneg rp.le _)) (visit_pos m ..)) sj)
    refine (sum_le_sum column).trans ?_
    rw [sum_comm]
    refine sum_le_sum (fun s _ => ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => visit_pos m ..))
      (mul_nonneg (fp m).le (pow_nonneg rp.le _))
  refine (sum_le_sum h₁).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ s ∈ range J, factor m*initial m*(rho^s*((s:ℝ)+1)) := by
      apply sum_le_sum
      intro s _
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (occupation m s K)
        (mul_nonneg (fp m).le (pow_nonneg rp.le _))).trans_eq (by ring)
    _ ≤ prize m := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (quad_sum rp.le ru _) (mul_nonneg (fp m).le (initial_pos m).le)

lemma rate (k : ℕ) : priceAt m (k+1) ≤ 11/16*priceAt m k := by
  let a := clock m k
  let c := clock m (k+1)
  have le : a ≤ c := (slow m k).1
  have ap : 1 ≤ a := clock_one m _
  have ap' : 0 < a := by linarith
  have low : 32 ≤ a^degree m := by
    have a0 : 32 ≤ a := (op m).trans (clock_min m _)
    exact a0.trans ((pow_one a).symm.trans_le (pow_le_pow_right₀ ap (dp m)))
  have t : c^degree m ≤ 33/32*a^degree m := by
    unfold c a at *
    rw [clock_pow,clock_pow,Nat.cast_succ]
    rw [clock_pow] at low
    linarith
  have l : 1 ≤ c/a := (one_le_div ap').mpr le
  have m0 : (c/a)^m ≤ (c/a)^degree m := pow_le_pow_right₀ l (by unfold degree;omega)
  rw [div_pow,div_pow] at m0
  have d := m0.trans ((div_le_iff₀ (by positivity)).mpr t)
  have y : gain m (k+1) ≤ 33/32*gain m k := (div_le_iff₀ (by positivity : 0 < a^m)).mp d
  unfold priceAt
  rw [pow_succ,← mul_assoc,mul_right_comm]
  have r := mul_le_mul y bu bp.le (by have := gp m k;positivity)
  exact (mul_le_mul_of_nonneg_right r (pow_nonneg bp.le _)).trans_eq (by ring)

lemma rates (k d : ℕ) : priceAt m (d+k) ≤ (11/16)^d*priceAt m k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_add,pow_succ',mul_assoc]
    exact (rate _ _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-! Charge an unsuccessful word to its forward image at a cut. The
total price over all cuts, in β-weight, is at most one half. -/
lemma price (r : ℕ) : (11/16:ℝ)^delay r ≤ (1/2:ℝ)/(r+1) - (1/2:ℝ)/((r:ℝ)+1+1) := by
  let l := Nat.log 2 (r+1)
  have u : (r:ℝ)+1+1 ≤ 2^(l+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (r+1))
  have z : ((r:ℝ)+1)*((r:ℝ)+1+1) ≤ 4*4^l := by
    have t : ((r:ℝ)+1)*((r:ℝ)+1+1) ≤ (2^(l+1):ℝ)*(2^(l+1):ℝ) :=
      mul_le_mul (by linarith) u (by positivity) (by positivity)
    rw [← mul_pow,pow_succ] at t
    norm_num at t
    linarith
  have a : (11/16:ℝ)^delay r*(((r:ℝ)+1)*((r:ℝ)+1+1)) ≤ 1/2 := by
    refine (mul_le_mul (le_refl ((11/16:ℝ)^delay r)) z
      (by positivity) (by positivity)).trans ?_
    change (11/16:ℝ)^(8+4*l)*(4*4^l) ≤ _
    rw [pow_add,pow_mul]
    have b : ((11/16:ℝ)^4*4)^l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [mul_pow] at b
    linarith
  rw [show (1/2:ℝ)/(r+1) - (1/2:ℝ)/(r+1+1) =
    (1/2:ℝ)/((r+1)*(r+1+1)) by field_simp;ring]
  exact (le_div_iff₀ (by positivity)).mpr a

lemma spend (K : ℕ) : ∑ r ∈ range K, (11/16:ℝ)^delay r ≤ 1/2 := by
  refine (sum_le_sum (fun i _ => price i)).trans ?_
  have t := sum_range_sub' (fun i : ℕ => (1/2:ℝ)/((i:ℝ)+1)) K
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,div_one] at t
  rw [t]
  exact sub_le_self _ (by positivity)

lemma err (x k : ℕ) : Loop.corr x k ≤ 3^oddCount T x k*2^k := by
  induction k with
  | zero => simp [Loop.corr]
  | succ k ih =>
    rw [Loop.corr,oddCount,pow_succ 2]
    have le : 2^k ≤ 3^oddCount T x k*2^k := Nat.le_mul_of_pos_left _ (by positivity)
    rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with h | h
    · simp only [h,zero_ne_one,ite_false,add_zero,← mul_assoc];omega
    · simp only [h,ite_true,pow_succ,← mul_assoc]
      rw [mul_right_comm _ 3]
      omega

lemma cut {x k r : ℕ} (hx : x < 2^k) (low : Low x (k-r) r) :
    delay r ≤ k ∧ T^[k-r] x < 2^(k-delay r) := by
  let j := k-r
  let a := 3^oddCount T x j
  let d := delay r
  have jle : j ≤ k := Nat.sub_le ..
  have le : a*2^(d+1) ≤ 2^j := low
  have ap : 0 < a := by unfold a;positivity
  have dl : d+1 ≤ j := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    ((Nat.le_mul_of_pos_left _ ap).trans le)
  refine ⟨show d ≤ k by omega,?_⟩
  change T^[j] x < 2^(k-d)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
  rw [Loop.T003_affine]
  calc
    _ ≤ a*x+a*2^j := Nat.add_le_add_left (err x j) _
    _ < a*2^k+a*2^k := Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx ap)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) jle))
    _ = a*2^(d+1)*2^(k-d) := by
      rw [mul_assoc,← pow_add,show d+1+(k-d)=k+1 by omega,pow_succ,← mul_assoc,mul_two]
    _ ≤ 2^j*2^(k-d) := Nat.mul_le_mul_right _ le

def charge (n N r k : ℕ) : ℕ :=
  if delay r ≤ k then (visits n N (k-delay r)).card else 0

lemma cover {n N : ℕ} (hn : SimplePath n N) {k K : ℕ} (hk : k < K) :
    (visits n N k).card ≤ k + (goodWords k).card + ∑ r ∈ range K, charge n N r k := by
  let s := visits n N k
  let t := s.filter (fun i => i+k < N)
  let u := t.filter (fun i => Good (T^[i] n) k)
  let bad (r : ℕ) := t.filter (fun i => r ≤ k ∧ Low (T^[i] n) (k-r) r)
  have out : (s.filter (fun i => ¬ i+k<N)).card ≤ k := by
    refine spill (N:=N) ?_
    intro i hi
    exact ⟨(mem.mp (mem_filter.mp hi).1).1,not_lt.mp (mem_filter.mp hi).2⟩
  have ub : u.card ≤ (goodWords k).card := by
    apply card_le_card_of_injOn (fun i => T^[i] n)
    · intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (mem.mp (mem_filter.mp a).1).2,b⟩
    · exact inject hn (fun _ hi => (mem.mp (mem_filter.mp (mem_filter.mp hi).1).1).1)
  have pay (r : ℕ) : (bad r).card ≤ charge n N r k := by
    unfold charge
    split
    · apply card_le_card_of_injOn (fun i => i+(k-r))
      · intro i hi
        obtain ⟨a,_,b⟩ := mem_filter.mp hi
        obtain ⟨c,d⟩ := mem_filter.mp a
        apply mem.mpr
        dsimp only
        rw [add_comm i (k-r),Function.iterate_add_apply]
        exact ⟨by omega,(cut (mem.mp c).2 b).2⟩
      · exact fun _ _ _ _ eq => Nat.add_right_cancel eq
    · next a =>
      have e : bad r = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨b,_,c⟩ := mem_filter.mp hi
        exact a (cut (mem.mp (mem_filter.mp b).1).2 c).1
      simp [e]
  have sub : t ⊆ u ∪ (range K).biUnion bad := by
    intro i hi
    by_cases a : Good (T^[i] n) k
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,a⟩)
    · unfold Good at a
      push Not at a
      obtain ⟨r,hr,h⟩ := a
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨r,mem_range.mpr (by omega),mem_filter.mpr ⟨hi,hr,h⟩⟩)
  have t1 := (card_le_card sub).trans (card_union_le ..)
  have t2 := card_biUnion_le (s:=range K) (t:=bad) |>.trans (sum_le_sum (fun r _ => pay r))
  have e : t.card+(s.filter (fun i => ¬ i+k<N)).card=s.card :=
    card_filter_add_card_filter_not ..
  change s.card ≤ _
  omega

def total (n N K : ℕ) := ∑ k ∈ range K, ((visits n N k).card:ℝ)*priceAt m k

lemma total_pos (n N K : ℕ) : 0 ≤ total m n N K :=
  sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (rate_pos m _).le)

lemma invoice (n N K r : ℕ) :
    ∑ k ∈ range K, (charge n N r k:ℝ)*priceAt m k ≤ (11/16:ℝ)^delay r*total m n N K := by
  let d := delay r
  let f (k : ℕ) := (charge n N r k:ℝ)*priceAt m k
  have a : ∑ k ∈ range K, f k ≤ ∑ k ∈ range (d+K), f k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (rate_pos m _).le)
  have zero : ∑ k ∈ range d, f k = 0 := by
    apply sum_eq_zero
    intro k hk
    have h : k < delay r := mem_range.mp hk
    simp [f,charge,h.not_ge]
  rw [sum_range_add,zero,zero_add] at a
  refine a.trans ?_
  unfold total
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  have t : charge n N r (d+k) = (visits n N k).card := by
    simp [charge,d]
  unfold f
  rw [t]
  exact (mul_le_mul_of_nonneg_left (rates m k d) (Nat.cast_nonneg _)).trans_eq (by unfold d;ring)

/-- Critical summability of the visit numbers. The same constant works
for all starting values, all path lengths and every finite set of levels
below K. -/
theorem endpoint {n N : ℕ} (hn : SimplePath n N) (K : ℕ) :
    total m n N K ≤ 2*(11*priceAt m 0+prize m) := by
  have a (k) (hk : k ∈ range K) :
      ((visits n N k).card:ℝ)*priceAt m k ≤
        priceAt m k*((k:ℝ)+1) + ((goodWords k).card:ℝ)*priceAt m k +
        ∑ r ∈ range K, (charge n N r k:ℝ)*priceAt m k := by
    have c : ((visits n N k).card:ℝ) ≤ (k:ℝ)+(goodWords k).card+
        ∑ r ∈ range K, (charge n N r k:ℝ) := by exact_mod_cast cover hn (mem_range.mp hk)
    rw [← sum_mul]
    linarith only [mul_le_mul_of_nonneg_right c (rate_pos m k).le,(rate_pos m k).le]
  have b := sum_le_sum a
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s:=range K) (t:=range K)] at b
  have y : ∑ k ∈ range K, priceAt m k*((k:ℝ)+1) ≤ 11*priceAt m 0 := by
    calc
      _ ≤ ∑ k ∈ range K, (11/16:ℝ)^k*((k:ℝ)+1)*priceAt m 0 := by
        apply sum_le_sum
        intro k _
        have t := rates m 0 k
        rw [add_zero] at t
        exact (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (k:ℝ)+1)).trans_eq
          (by ring)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((quad_sum (by norm_num : (0:ℝ) ≤ 11/16) (by norm_num) _).trans (by norm_num))
          (rate_pos m _).le
  have z := sum_le_sum (s:=range K) (fun r _ => invoice m n N K r)
  rw [← sum_mul] at z
  have u := z.trans (mul_le_mul_of_nonneg_right (spend K) (total_pos m n N K))
  change total m n N K ≤ _ at b
  linarith only [b,y,u,survive m K]

def entropy := -(p*logb 2 p+q*logb 2 q)

lemma beta_log : logb 2 beta = -entropy := by
  unfold beta entropy
  rw [logb_mul qp.ne' (rpow_pos_of_pos hp' p).ne',neg_neg]
  have t : logb 2 (h^p) = p*logb 2 h := by
    unfold logb
    rw [log_rpow hp']
    ring
  rw [t,h,logb_div pp.ne' qp.ne']
  linarith only [congrArg (fun a => a*logb 2 q) pq]

lemma entropy_pos : 0 < entropy := by
  have z := logb_lt_logb (by norm_num : (1:ℝ)<2) bp (show beta < 1 by linarith [bu])
  rw [beta_log,logb_one] at z
  linarith

lemma beta_id (k : ℕ) : ((2:ℝ)^k)^(-entropy) = beta^k := by
  rw [← rpow_natCast_mul (by norm_num),mul_comm,← beta_log,rpow_mul_natCast (by norm_num),
    rpow_logb (by norm_num) (by norm_num) bp]

lemma logarithmic {x k : ℕ} {b : ℝ} (hb : b ≤ (m:ℝ)/degree m) (hx : 0 < x)
    (ub : x < 2^k) : (1+logb 2 (x:ℝ))^b ≤ gain m k := by
  have h : 1 ≤ 1+logb 2 (x:ℝ) := le_add_of_nonneg_right
    (logb_nonneg (by norm_num) (by exact_mod_cast hx))
  have a := op m
  have f : 0 < offset m := by linarith
  have t : (x:ℝ) < 2^k := by exact_mod_cast ub
  have r := logb_lt_logb (by norm_num : (1:ℝ)<2)
    (by exact_mod_cast hx : (0:ℝ)<x) t
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at r
  have e : 1+logb 2 (x:ℝ) ≤ k+offset m^degree m := by
    linarith [one_le_pow₀ (n:=degree m) (show 1 ≤ offset m by linarith)]
  unfold gain clock
  rw [← rpow_mul_natCast (by positivity),show 1/(degree m:ℝ)*m = m/(degree m:ℝ) by ring]
  exact (rpow_le_rpow_of_exponent_le h hb).trans
    (rpow_le_rpow (by linarith) e (by positivity))

lemma point {x K : ℕ} {b : ℝ} (hb : b ≤ (m:ℝ)/degree m) (hx : 0 < x) (ub : x < 2^K) :
    ((1+logb 2 (x:ℝ))^b * (x:ℝ)^(-entropy)) * beta ≤
      ∑ j ∈ range (K+1), if x < 2^j then priceAt m j else 0 := by
  let k := Nat.log 2 x
  have lo : (2:ℝ)^k ≤ x := by exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  have a := rpow_le_rpow_of_nonpos (by positivity) lo (neg_nonpos.mpr entropy_pos.le)
  rw [beta_id] at a
  have h : k < K := Nat.log_lt_of_lt_pow hx.ne' ub
  have g : x < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) x
  calc
    _ ≤ (gain m (k+1)*beta^k)*beta := mul_le_mul_of_nonneg_right
      (mul_le_mul (logarithmic m hb hx g) a (by positivity) (gp m _).le) bp.le
    _ = (if x < 2^(k+1) then priceAt m (k+1) else 0) := by
      rw [ite_eq_left g,priceAt,pow_succ,mul_assoc]
    _ ≤ _ := single_le_sum (f:=fun j => if x < 2^j then priceAt m j else 0)
      (fun j _ => by split;exact (rate_pos m _).le;exact le_rfl)
      (mem_range.mpr (by omega))

/-- Uniform summability at binary entropy H(log₃ 2) with a logarithmic
factor of *any* exponent below 1/2. The constant need not be small. -/
theorem critical (b : ℝ) (hb : b < 1/2) :
    ∃ C : ℝ, ∀ n N : ℕ, SimplePath n N → (∀ i, i < N → 0 < T^[i] n) →
      ∑ i ∈ range N, (1+logb 2 (T^[i] n:ℝ))^b * (T^[i] n:ℝ)^(-entropy) ≤ C := by
  obtain ⟨r,hr⟩ := exists_nat_gt (4*b/(1-2*b))
  have t : b ≤ (r:ℝ)/degree r := by
    rw [div_lt_iff₀ (by linarith : 0 < 1-2*b)] at hr
    have p : 0 < (degree r:ℝ) := by exact_mod_cast dp r
    rw [le_div_iff₀ p]
    unfold degree
    push_cast
    linarith
  refine ⟨2*(11*priceAt r 0+prize r)/beta,?_⟩
  intro n N hn pos
  obtain ⟨K,_,eq⟩ := full n N 0
  rw [le_div_iff₀ bp,sum_mul]
  refine le_trans ?_ (endpoint r hn (K+1))
  have a (i) (hi : i ∈ range N) := point r t (pos i (mem_range.mp hi))
    (show T^[i] n < 2^K from (mem.mp (eq.symm ▸ hi : i ∈ visits n N K)).2)
  refine (sum_le_sum a).trans_eq ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter]
  simp [visits]

lemma p_eq : p = logb 3 2 := by
  unfold p delta logb
  rw [inv_div]

lemma entropy_lt_one : entropy < 1 := by
  have f {x : ℝ} (hx : 0 < x) (hy : x ≠ 1/2) :
      x*(-log 2-log x) < 1/2-x := by
    have a : (1/2:ℝ)/x ≠ 1 := by
      intro a
      rw [div_eq_iff hx.ne',one_mul] at a
      exact hy a.symm
    have b := log_lt_sub_one_of_pos (by positivity) a
    rw [log_div (by norm_num) hx.ne',log_div (by norm_num) (by norm_num),log_one,zero_sub] at b
    have t := mul_lt_mul_of_pos_left b hx
    rwa [mul_sub x (1/2/x),mul_div_cancel₀ _ hx.ne',mul_one] at t
  have l := f pp (ne_of_gt bounds.1)
  have r := f qp (by unfold q;linarith [bounds.1])
  unfold entropy logb
  have d : 0 < log 2 := log_pos (by norm_num)
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← neg_div,div_lt_iff₀ d]
  linarith only [l,r,pq,congrArg (fun t => t*log 2) pq]

/-- Two bounds for the same harmonic sum. The first has small explicit
constants. The second has the binary entropy decay rate and a logarithmic
saving, with a much larger constant. -/
theorem sharp_cutoff {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1/2) :
    ∃ C : ℝ, ∀ n N M : ℕ, SimplePath n N →
      (∀ i, i < N → 2^M ≤ T^[i] n) →
      ∑ i ∈ range N, 1/(T^[i] n:ℝ) ≤
        min (86*b^M) (C*((2:ℝ)^M)^(entropy-1)/(1+(M:ℝ))^r) := by
  obtain ⟨C,f⟩ := critical r hr'
  refine ⟨C,?_⟩
  intro n N M hn floor_bound
  have pos (i) (hi : i < N) : 0 < T^[i] n := (Nat.two_pow_pos M).trans_le (floor_bound i hi)
  refine le_min (harmonic hn M floor_bound) ?_
  rw [le_div_iff₀ (by positivity),sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (f n N hn pos) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  let x := (T^[i] n:ℝ)
  have xp : 0 < x := by unfold x;exact_mod_cast pos i (mem_range.mp hi)
  have g : (2:ℝ)^M ≤ x := by unfold x;exact_mod_cast floor_bound i (mem_range.mp hi)
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) g
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at h
  have a := rpow_le_rpow (by positivity : (0:ℝ) ≤ 1+(M:ℝ)) (add_le_add_right h 1) hr
  have d := rpow_le_rpow_of_nonpos (by positivity) g (sub_nonpos.mpr entropy_lt_one.le)
  calc
    _ = (1+(M:ℝ))^r*x^(-entropy)*x^(entropy-1) := by
      rw [mul_assoc,← rpow_add xp,show -entropy+(entropy-1) = -1 by ring,rpow_neg_one]
      unfold x
      ring
    _ ≤ _ := by
      have t : 0 ≤ 1+logb 2 x := by linarith [Nat.cast_nonneg (α:=ℝ) M]
      exact mul_le_mul (mul_le_mul_of_nonneg_right a (by positivity)) d
        (by positivity) (mul_nonneg (rpow_nonneg t _) (rpow_nonneg xp.le _))

end Critical

theorem improved {n N m : ℕ} (h : SimplePath n N)
    (floor_bound : ∀ t : ℕ, t < N → 32^m ≤ T^[t] n) :
    ∑ i ∈ range N, 1/(T^[i] n:ℝ) ≤ 86*(841/1000:ℝ)^m := by
  obtain ⟨_,g⟩ := Critical.sharp_cutoff (r:=1/3) (by norm_num) (by norm_num)
  have a := (g n N (5*m) h (by rw [pow_mul];exact floor_bound)).trans (min_le_left ..)
  rw [pow_mul] at a
  exact a.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold b A;positivity) (by norm_num [b,A]) _) (by norm_num))

theorem main : Collatz.S.S0223 := by
  intro n m N h f
  exact (improved h f).trans (mul_le_mul (by norm_num)
    (pow_le_pow_left₀ (by positivity) (by norm_num : (841/1000:ℝ) ≤ 15/16) m)
    (by positivity) (by norm_num))

end
end Collatz.P.S0223Aux

theorem Collatz.P.S0223 : Collatz.S.S0223 := Collatz.P.S0223Aux.main
