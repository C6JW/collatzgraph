import Collatz.S.S0224
import Collatz.Known.Sol1
import Collatz.Known.Sol.T006
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# A finite parity certificate and where the reciprocal mass occurs

Write a(x,k) for the odd count in the first k inputs, and H for the
sum of the reciprocals of all odd inputs, with multiplicity.

* `residue_bound` bounds the correction product by 16 on any simple
  input segment above 1. Consequently `certificate` replaces 2^693
  by 16, allowing equality at the threshold.
* `cover` gives H ≤ (315M + 423)/46, where M counts occurrences in
  that segment of **any** future state. This applies with repetitions
  and without a lower bound other than positivity. Under the original
  hypothesis, `laps` gives at least 210 full turns of the least period.
* `Growth.localized`, `Growth.frequent`, `Growth.sparse` and
  `Growth.forced` specify a sparse set of odd inputs selected by
  coefficient growth at lengths near log₂ x. For any fixed s ≥ 6
  its reciprocal sum is bounded, yet on paths staying above their
  start ≥ 2^s it eventually accounts for at least 1/8 of H.

The proof uses no external verification interval. Moving each odd input
x forward by floor(log₂(x/3)) steps gives a strictly increasing clock
even across different size classes. We charge part of 1/x to that
future input. A piecewise potential on the binary parity tree pays
for the excess over all scales together. A second construction using
two slots per step localizes the growth.

For context see Nikzad, Frinkle and Bagherzadeh, *On Bounds for
Reciprocal Sums and Residues in Collatz Orbits, and Their Consequences*
(https://hexagonmath.org/pdf/2611.00033v1), who report the much sharper
nonrepeating bound 4/3 using finite computations. See also the
distinct-state estimates at https://rstation.ai/problems/collatz/papers/28/v1.
-/

namespace Collatz.P.S0224Aux
open Finset Real Loop

noncomputable section

/-! ## A potential for multiplicative parity increments -/

def G (z : ℝ) := max 0 (1-1/z)
def curve (z : ℝ) := 7*log z+3/2+3/z
def F (z : ℝ) := if z≤1 then (9/2)*z else curve z

lemma slope : AntitoneOn (fun z : ℝ => curve z-(9/2)*z) (Set.Ioi 0) := by
  have a (x : ℝ) (h : 0<x) :
      HasDerivAt (fun z : ℝ => curve z-(9/2)*z)
        (7*x⁻¹ + (0*x-3*1)/x^2 - (9/2)*1) x := by
    exact ((((Real.hasDerivAt_log h.ne').const_mul 7).add_const (3/2)).add
      ((hasDerivAt_const x (3:ℝ)).div (hasDerivAt_id' x) h.ne')).sub
      ((hasDerivAt_id' x).const_mul (9/2))
  apply antitoneOn_of_deriv_nonpos (convex_Ioi (0:ℝ))
    (fun x h => (a x (Set.mem_Ioi.mp h)).continuousAt.continuousWithinAt)
    (fun x h => (a x (Set.mem_Ioi.mp (interior_subset h))).differentiableAt.differentiableWithinAt)
  intro x h
  have u : 0<x := Set.mem_Ioi.mp (interior_subset h)
  rw [(a x u).deriv]
  field_simp
  nlinarith [sq_nonneg (9*x-7)]

lemma branches {z : ℝ} (h : 0<z) : F z ≤ (9/2)*z ∧ F z ≤ curve z := by
  have t : curve 1 = 9/2 := by norm_num [curve]
  unfold F
  split
  · next u =>
    have := slope (Set.mem_Ioi.mpr h) (Set.mem_Ioi.mpr (show (0:ℝ)<1 by norm_num)) u
    constructor <;> linarith
  · next u =>
    have := slope (Set.mem_Ioi.mpr (show (0:ℝ)<1 by norm_num)) (Set.mem_Ioi.mpr h) (le_of_not_ge u)
    constructor <;> linarith

lemma fp {z : ℝ} (h : 0<z) : 0 ≤ F z := by
  unfold F curve
  split
  · positivity
  · next t =>
    have := Real.log_nonneg (le_of_not_ge t)
    positivity

lemma gp (z : ℝ) : 0 ≤ G z := le_max_left ..

lemma debit {z : ℝ} (h : 0<z) :
    G z + (F (z/2)+F (3*z/2))/2 ≤ F z := by
  have x := branches (show 0<z/2 by positivity)
  have y := branches (show 0<3*z/2 by positivity)
  rcases le_or_gt z 1 with l|l
  · rw [G,max_eq_left (by have := (le_div_iff₀ h).mpr (by simpa using l : 1*z≤1);linarith),
      show F z=9/2*z by rw [F,ite_eq_left l]]
    linarith [x.1,y.1]
  · have a : curve (z/2)+curve (3*z/2) =
        2*curve z-14*log 2+7*log 3+2/z := by
      unfold curve
      rw [log_div h.ne' (by norm_num),log_div (by positivity : (3:ℝ)*z ≠ 0) (by norm_num),
        log_mul (by norm_num) h.ne']
      field_simp
      ring
    rw [G,max_eq_right (by have := (div_le_iff₀ h).mpr (by simpa using l.le : 1≤1*z);linarith),
      show F z=curve z by rw [F,ite_eq_right (not_le.mpr l)]]
    rw [show 2/z = 2*(1/z) by ring] at a
    linarith only [x.2,y.2,a,log_two_gt_d9,log_three_lt_d9]

lemma initial : F 10 ≤ 18 := by
  have := (branches (by norm_num : (0:ℝ)<10)).2
  unfold curve at this
  rw [log_ten_eq] at this
  linarith [log_two_lt_d9, log_five_lt_d9]

/-! ## Sum all the debits over the parity tree. The first
parity is fixed to be odd. -/

def z (x k : ℕ) := (20:ℝ)/3*3^oddCount T x k/2^k

lemma zp (x k : ℕ) : 0 < z x k := by unfold z;positivity

def value (f : ℝ → ℝ) (k x : ℕ) : ℝ := if x%2=1 then f (z x k) else 0
def total (f : ℝ → ℝ) (k : ℕ) := (∑ x ∈ range (2^k), value f k x)/(2:ℝ)^k

lemma branches_sum (x k : ℕ) :
    F (z x (k+1))+F (z (2^k+x) (k+1)) =
    F (z x k/2)+F (3*z x k/2) := by
  have u : oddCount T (2^k+x) (k+1) = oddCount T x k + (T^[k] x%2+1)%2 := by
    simpa only [mul_one,add_comm x] using oddCount_top x k 1
  have e : oddCount T x (k+1) = oddCount T x k + T^[k] x%2 := rfl
  have a : (20:ℝ)/3 * 3^oddCount T x k/2^(k+1) = z x k/2 := by
    unfold z
    rw [pow_succ 2 k]
    ring
  have b : (20:ℝ)/3 * 3^(oddCount T x k+1)/2^(k+1) = 3*z x k/2 := by
    unfold z
    rw [pow_succ 2 k,pow_succ 3]
    ring
  conv_lhs => unfold z
  rw [u,e]
  rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with h|h <;>
    simp only [h, show (0+1)%2=1 by decide,show (1+1)%2=0 by decide,add_zero,a,b]
  exact add_comm ..

lemma node (x : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    2*value G k x + (value F (k+1) x + value F (k+1) (2^k+x)) ≤ 2*value F k x := by
  have t : 2 ∣ 2^k := pow_dvd_pow 2 hk
  have v : (2^k+x)%2=x%2 := by omega
  unfold value
  rw [v]
  by_cases e : x%2=1
  · simp only [ite_eq_left e,branches_sum]
    linarith only [debit (zp x k)]
  simp [e]

theorem budget {k : ℕ} (hk : 1 ≤ k) :
    total G k + total F (k+1) ≤ total F k := by
  have h := sum_le_sum (s:=range (2^k)) (fun x _ => node x hk)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at h
  unfold total
  rw [pow_succ (2:ℕ),mul_two,sum_range_add,pow_succ (2:ℝ)]
  field_simp
  linarith

lemma ft (k : ℕ) : 0 ≤ total F k := by
  unfold total
  apply div_nonneg _ (by positivity)
  refine sum_nonneg (fun x _ => ?_)
  unfold value
  split
  · exact fp (zp x _)
  · exact le_rfl

lemma gt (k : ℕ) : 0 ≤ total G k := by
  unfold total
  apply div_nonneg _ (by positivity)
  refine sum_nonneg (fun x _ => ?_)
  unfold value
  split
  · exact gp _
  · exact le_rfl

theorem tree (K : ℕ) : ∑ k ∈ range K, total G (k+1) ≤ 9 := by
  suffices (∑ k ∈ range K, total G (k+1)) + total F (K+1) ≤ 9 by linarith [ft (K+1)]
  induction K with
  | zero =>
    norm_num [total,value,z,oddCount,sum_range_succ]
    linarith [initial]
  | succ k ih =>
    rw [sum_range_succ]
    linarith only [ih,budget (show 1≤k+1 by omega)]

/-! ## Three lifts of a residue class -/

lemma charge {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    (u : α → β) {f : α → ℝ} {g : β → ℝ}
    (pos : ∀ j, 0≤g j)
    (maps : ∀ i ∈ s, u i ∈ t)
    (inj : Set.InjOn u (s : Set α))
    (le : ∀ i ∈ s, f i ≤ g (u i)) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j := by
  refine (sum_le_sum le).trans ?_
  rw [←sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr maps) (fun i _ _ => pos i)

def price (k r j : ℕ) : ℝ :=
  if (r+(3+j)*2^k)%3=0 then 0 else value G k r/(2:ℝ)^k/(3+j)

lemma value_pos (k r : ℕ) : 0 ≤ value G k r := by
  unfold value
  split
  · exact gp _
  · exact le_rfl

lemma price_pos (k r j : ℕ) : 0 ≤ price k r j := by
  unfold price
  have := value_pos k r
  split <;> positivity

lemma discount (k r : ℕ) :
    ∑ j ∈ range 3, price k r j ≤ 7/12*(value G k r/(2:ℝ)^k) := by
  let w := value G k r/(2:ℝ)^k
  have hw : 0 ≤ w := div_nonneg (value_pos ..) (by positivity)
  have ub (j : ℕ) : price k r j ≤ w/(3+j) := by
    unfold price
    split
    · positivity
    · exact le_rfl
  have u : 2^k%3=1 ∨ 2^k%3=2 := by
    clear ub hw w
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with a|a <;> rw [a] <;> decide
  have a : (r+(3+0)*2^k)%3=0 ∨ (r+(3+1)*2^k)%3=0 ∨ (r+(3+2)*2^k)%3=0 := by
    have e (j : ℕ) : (r+(3+j)*2^k)%3 = (r%3+(3+j)%3*(2^k%3))%3 := by
      rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod_mod]
    rw [e,e,e]
    rcases u with v|v <;> rw [v] <;> omega
  have b := ub 0
  have c := ub 1
  have d := ub 2
  norm_num at b c d
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  change _ ≤ 7/12*w
  rcases a with h|h|h
  · rw [show price k r 0=0 by rw [price,ite_eq_left h]]
    linarith
  · rw [show price k r 1=0 by rw [price,ite_eq_left h]]
    linarith
  · rw [show price k r 2=0 by rw [price,ite_eq_left h]]
    linarith

lemma invoice (k : ℕ) :
    ∑ p ∈ range (2^k) ×ˢ range 3, price k p.1 p.2 ≤ 7/12*total G k := by
  rw [sum_product]
  exact (sum_le_sum (fun i _ => discount k i)).trans_eq
    (by rw [←mul_sum,←sum_div];rfl)

def tag (k x : ℕ) := (x%2^k,x/2^k-3)

lemma tag_eq {k x : ℕ} (h : 3*2^k≤x) :
    (tag k x).1+(3+(tag k x).2)*2^k=x := by
  have t : 3≤x/2^k := (Nat.le_div_iff_mul_le (by positivity)).mpr h
  unfold tag
  dsimp
  rw [Nat.add_sub_of_le t,mul_comm (x/2^k),Nat.mod_add_div]

lemma residue (x k : ℕ) :
    z (x%2^k) k=z x k := by
  unfold z
  rw [oddCount_congr k ((T002_part1 k _ x).mpr (Nat.mod_mod ..))]

def admissible (x k : ℕ) : Prop :=
  3*2^k≤x ∧ x<6*2^k ∧ x%2=1 ∧ x%3≠0

lemma price_ge {k x : ℕ} (hk : 1≤k) (h : admissible x k) :
    G (z x k)/(x:ℝ) ≤ price k (tag k x).1 (tag k x).2 := by
  have v := tag_eq h.1
  have a : (tag k x).1%2=1 := by
    change x%2^k%2=1
    rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 2^k from pow_dvd_pow 2 hk),h.2.2.1]
  rw [price,v,ite_eq_right h.2.2.2,value,ite_eq_left a]
  have e : z (tag k x).1 k=z x k := residue ..
  rw [e,div_div]
  have d : (2:ℝ)^k*(3+((tag k x).2:ℝ)) ≤ x := by
    exact_mod_cast (show 2^k*(3+(tag k x).2) ≤ x by rw [mul_comm];omega)
  exact div_le_div_of_nonneg_left (gp _) (by positivity) d

lemma shell {s : Finset ℕ} {k : ℕ} (hk : 1≤k) (h : ∀ x ∈ s, admissible x k) :
    ∑ x ∈ s, G (z x k)/(x:ℝ) ≤ 7/12*total G k := by
  refine le_trans ?_ (invoice k)
  refine charge (tag k) (fun _ => price_pos ..) ?_ ?_ (fun x hx => price_ge hk (h x hx))
  · intro x hx
    have u : x/2^k<6 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (h x hx).2.1
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
      mem_range.mpr (show x/2^k-3<3 by omega)⟩
  · intro x hx y hy e
    have v := tag_eq (h x hx).1
    rw [e,tag_eq (h y hy).1] at v
    exact v.symm

/-! ## Shift each input by its own dyadic scale -/

def delay (x : ℕ) := Nat.log 2 (x/3)
def due (x : ℕ) := G (z x (delay x))/(x:ℝ)
def clock (n i : ℕ) := i + delay (T^[i] n)

lemma shell_bounds (x : ℕ) (h : 6≤x) :
    1≤delay x ∧ 3*2^delay x ≤ x ∧ x<6*2^delay x := by
  unfold delay
  have a := Nat.pow_log_le_self 2 (show x/3 ≠ 0 by omega)
  have b := Nat.lt_pow_succ_log_self (by decide : 1<2) (x/3)
  rw [pow_succ] at b
  have t : 1 ≤ Nat.log 2 (x/3) := Nat.le_log_of_pow_le (by decide) (by simp;omega)
  omega

def large (x : ℕ) : Prop := 6≤x ∧ x%2=1 ∧ x%3≠0

lemma tally {s : Finset ℕ} (h : ∀ x ∈ s, large x) (K : ℕ) (u : ∀ x ∈ s, delay x ≤ K) :
    ∑ x ∈ s, due x ≤ 7/12 * ∑ k ∈ range K, total G (k+1) := by
  classical
  induction K generalizing s with
  | zero =>
    have a : s=∅ := eq_empty_of_forall_notMem (fun x hx =>
      (not_lt_of_ge (u x hx)) (shell_bounds x (h x hx).1).1)
    simp [a]
  | succ k ih =>
    let p := fun x => delay x ≤ k
    have l := ih (s:=s.filter p) (fun x hx => h x (mem_filter.mp hx).1)
      (fun x hx => (mem_filter.mp hx).2)
    let t := s.filter (fun x => ¬p x)
    have e (x) (hx : x ∈ t) : delay x=k+1 := by
      have := u x (mem_filter.mp hx).1
      have a : ¬delay x≤k := (mem_filter.mp hx).2
      omega
    have g (x) (hx : x ∈ t) : admissible x (k+1) := by
      have a := h x (mem_filter.mp hx).1
      obtain ⟨_,v,w⟩ := shell_bounds x a.1
      rw [←e x hx]
      exact ⟨v,w,a.2⟩
    have r : ∑ x ∈ t, due x ≤ 7/12*total G (k+1) := by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (shell (by omega) g)
      intro x hx
      rw [due,e x hx]
    rw [←sum_filter_add_sum_filter_not s p,sum_range_succ,mul_add]
    exact add_le_add l r

theorem all_due {s : Finset ℕ} (h : ∀ x ∈ s, large x) :
    ∑ x ∈ s, due x ≤ 21/4 := by
  let K := ∑ x ∈ s, delay x
  have t := tally h K (fun x hx => single_le_sum (f:=delay) (fun _ _ => Nat.zero_le _) hx)
  linarith only [t,tree K]

lemma affine (x k : ℕ) :
    3*2^k*T^[k] x ≤ 3^oddCount T x k*(3*x+2^k) := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [Function.iterate_succ_apply',oddCount,pow_succ 2]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with a|a
    · rw [a,add_zero]
      linarith only [ih,Nat.zero_le (3^oddCount T x k*2^k),
        congrArg (fun t => 2^k*t) (two_T_even a)]
    · rw [a,pow_succ 3]
      linarith only [ih,congrArg (fun t => 2^k*t) (two_T_odd a),
        Nat.mul_le_mul_right (2^k) (show 1≤3^oddCount T x k from (by positivity : 0<3^oddCount T x k))]

lemma scaled {x k : ℕ} (h : 3*2^k ≤ x) :
    6*(T^[k] x:ℝ) ≤ z x k*x := by
  have u : 3*2^k*(6*T^[k] x) ≤ 20*3^oddCount T x k*x := by
    linarith only [affine x k,Nat.mul_le_mul_left (3^oddCount T x k) h]
  have v : 3*(2:ℝ)^k*(6*(T^[k] x:ℝ)) ≤ 20*(3:ℝ)^oddCount T x k*x := by exact_mod_cast u
  unfold z
  field_simp
  linarith only [v]

lemma one_step {x : ℕ} (h : 6≤x) : 1/(x:ℝ) ≤ due x + (1/(T^[delay x] x:ℝ))/6 := by
  let k := delay x
  have a : 0 < (x:ℝ) := by positivity
  have b : 0 < (T^[k] x:ℝ) := by exact_mod_cast iter_pos (by omega : 0<x) k
  have c := one_div_le_one_div_of_le (by positivity : (0:ℝ)<6*T^[k] x)
    (scaled (shell_bounds x h).2.1)
  have g := div_le_div_of_nonneg_right (le_max_right 0 (1-1/z x k)) a.le
  rw [sub_div,div_div] at g
  change 1/(x:ℝ) ≤ max 0 (1-1/z x k)/x + 1/(T^[k] x:ℝ)/6
  rw [div_div,mul_comm _ (6:ℝ)]
  linarith only [c,g]

lemma fall (x j : ℕ) : x ≤ 2^j*T^[j] x := by
  have t := pow_oddCount_mul_le x j
  exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) t

/-- Odd steps do not contract. This prevents overlapping charges,
including when the inputs belong to different shells. -/
lemma strict {n i j : ℕ} (hi : large (T^[i] n)) (hj : large (T^[j] n)) (l : i < j) :
    clock n i < clock n j := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have v := fall (T (T^[i] n)) d
  rw [←Function.iterate_succ_apply' T i n,←Function.iterate_add_apply,add_comm d,←e] at v
  rw [Function.iterate_succ_apply'] at v
  have b : T^[i] n ≤ T (T^[i] n) := by have := two_T_odd hi.2.1;omega
  have f := b.trans v
  have g := Nat.mul_lt_mul_of_pos_left (shell_bounds _ hj.1).2.2
    (show 0<2^d by positivity)
  have a := (shell_bounds _ hi.1).2.1.trans_lt (f.trans_lt g)
  have m : 3*2^delay (T^[i] n) < 3*2^(d+delay (T^[j] n)+1) := by
    rw [pow_succ,pow_add]
    exact a.trans_eq (by ring)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_mul_lt_mul_left m)
  unfold clock
  omega

/-! ## Reciprocal budget on a path -/

def Simple (n t : ℕ) := ∀ i j : ℕ, i < j → j<t → T^[i] n≠T^[j] n
def Above (n t : ℕ) := ∀ i : ℕ, i<t → 1<T^[i] n

def mass (n : ℕ) (s : Finset ℕ) := ∑ i ∈ s, 1/(T^[i] n:ℝ)
def odds (n t : ℕ) := (range t).filter (fun i => T^[i] n%2=1)
def H (n t : ℕ) := mass n (odds n t)

variable {n t : ℕ} {s : Finset ℕ}

def visits (n t x : ℕ) := (range t).filter (fun i => T^[i] n=x)
def multiplicity (n t x : ℕ) := (visits n t x).card
def Cap (n t m : ℕ) := ∀ x, large x → multiplicity n t x ≤ m

lemma hit_between {i j u : ℕ} (l : i<j) (e : T^[i] n=T^[j] n) (a : i≤u) :
    ∃ r, i≤r ∧ r<j ∧ T^[r] n=T^[u] n := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases b : u<j
    · exact ⟨u,a,b,rfl⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt b)
    obtain ⟨r,hr,hj,eq⟩ := ih (i+d) (by omega) (by omega)
    refine ⟨r,hr,hj,eq.trans ?_⟩
    rw [add_comm i,add_comm j,Function.iterate_add_apply,Function.iterate_add_apply,e]

lemma visits_mono (n x : ℕ) {i j : ℕ} (h : i ≤ j) : visits n i x ⊆ visits n j x :=
  filter_subset_filter _ (range_mono h)

/-- Between successive visits to x the orbit visits every future state y.
Counting past visits to y thus distinguishes the occurrences of x. -/
theorem dominate (n t x u : ℕ) (h : t≤u) :
    multiplicity n t x ≤ multiplicity n t (T^[u] n)+1 := by
  let y := T^[u] n
  let f := fun i => multiplicity n i y
  have inc (i) (hi : i ∈ visits n t x) (j) (hj : j ∈ visits n t x) (l : i<j) :
      f i < f j := by
    obtain ⟨w,e⟩ := mem_filter.mp hi
    obtain ⟨r,hr,v,eq⟩ := hit_between l (e.trans (mem_filter.mp hj).2.symm)
      ((mem_range.mp w).le.trans h)
    apply card_lt_card
    exact ⟨visits_mono n y l.le,fun g =>
      (not_lt.mpr hr) (mem_range.mp (mem_filter.mp
        (g (show r ∈ visits n j y from mem_filter.mpr ⟨mem_range.mpr v,eq⟩))).1)⟩
  have z : (visits n t x).card ≤ (range (f t+1)).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card
        (visits_mono n y (mem_range.mp (mem_filter.mp hi).1).le)))
    · intro i hi j hj e
      rcases lt_trichotomy i j with a|a|a
      · exact ((inc i hi j hj a).ne e).elim
      · exact a
      · exact ((inc j hj i hi a).ne e.symm).elim
  rw [card_range] at z
  exact z

lemma simple_cap (h : Simple n t) : Cap n t 1 := by
  intro x _
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨a,e⟩ := mem_filter.mp hi
  obtain ⟨b,f⟩ := mem_filter.mp hj
  rcases lt_trichotomy i j with l|l|l
  · exact (h i j l (mem_range.mp b) (e.trans f.symm)).elim
  · exact l
  · exact (h j i l (mem_range.mp a) (f.trans e.symm)).elim

lemma due_cap {m : ℕ} (c : Cap n t m) (a : ∀ i ∈ s, i<t)
    (h : ∀ i ∈ s, large (T^[i] n)) :
    ∑ i ∈ s, due (T^[i] n) ≤ (m:ℝ)*(21/4) := by
  let f := fun i => T^[i] n
  have e (i) (hi : i ∈ s) : f i ∈ s.image f := mem_image_of_mem f hi
  have b (x) (hx : x ∈ s.image f) : large x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact h i hi
  change ∑ i ∈ s, due (f i) ≤ _
  rw [←sum_fiberwise_of_maps_to e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (all_due b) (by positivity : (0:ℝ)≤m))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  let d := s.filter (fun i => f i=x)
  have v : d.card≤m := by
    refine le_trans (card_le_card ?_) (c x (b x hx))
    intro i hi
    obtain ⟨o,l⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (a i o),l⟩
  calc
    _ = ∑ _i ∈ d, due x := sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
    _ = (d.card:ℝ)*due x := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast v)
      (div_nonneg (gp _) (by positivity))

lemma paid {C : ℕ} (cp : 0<C) (a : ∀ i ∈ s, i<t)
    (z : ∀ i ∈ s, 2^t*C ≤ 2^i*T^[i] n) : mass n s ≤ 1/(C:ℝ) := by
  have e : (∑ i ∈ range t, (2:ℝ)^i)+1=2^t := by
    clear a z
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,pow_succ]
      linarith
  have g : s ⊆ range t := fun _ hi => mem_range.mpr (a _ hi)
  have f : mass n s * (2^t*C) ≤ ∑ i ∈ range t, (2:ℝ)^i := by
    unfold mass
    rw [sum_mul]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg g (by intros;positivity))
    intro i hi
    have m := (show 0<2^t*C by positivity).trans_le (z _ hi)
    have p : 0<(T^[i] n:ℝ) := by exact_mod_cast (Nat.pos_of_mul_pos_left m)
    rw [one_div,inv_mul_le_iff₀ p,mul_comm (T^[i] n:ℝ)]
    exact_mod_cast z _ hi
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<2^t*C by positivity)
  rw [show (1:ℝ)/C*(2^t*C)=2^t by field_simp]
  linarith only [e,f]

lemma spill (a : ∀ i ∈ s, i<t) (h : ∀ i ∈ s, large (T^[i] n))
    (u : ∀ i ∈ s, t≤clock n i) : mass n s ≤ 1/3 := by
  have z (i) (hi : i ∈ s) : 2^t*3 ≤ 2^i*T^[i] n := by
    have p := (shell_bounds _ (h i hi).1).2.1
    have b := Nat.pow_le_pow_right (by decide : 0<2) (u i hi)
    rw [clock,pow_add] at b
    linarith only [b,Nat.mul_le_mul_left (2^i) p]
  simpa using paid (by decide : 0<3) a z

lemma early {m : ℕ} (c : Cap n t m) (a : ∀ i ∈ s, i<t)
    (h : ∀ i ∈ s, large (T^[i] n)) (u : ∀ i ∈ s, clock n i<t) :
    mass n s ≤ (m:ℝ)*(21/4) + mass n (range t)/6 := by
  have v := due_cap c a h
  have m : ∑ i ∈ s, 1/(T^[delay (T^[i] n)] (T^[i] n):ℝ) ≤ mass n (range t) := by
    refine charge (clock n) (by intros;positivity) (fun _ hi => mem_range.mpr (u _ hi)) ?_ ?_
    · intro i hi j hj e
      rcases lt_trichotomy i j with l|l|l
      · exact ((strict (h i hi) (h j hj) l).ne e).elim
      · exact l
      · exact ((strict (h j hj) (h i hi) l).ne e.symm).elim
    · intro i _
      rw [clock,add_comm i,Function.iterate_add_apply]
  unfold mass
  have q := sum_le_sum (s:=s) (fun i hi => one_step (h i hi).1)
  rw [sum_add_distrib,←sum_div] at q
  exact q.trans (add_le_add v (div_le_div_of_nonneg_right m (by norm_num)))

lemma at_most_one {B : ℕ} (hb : 0<B) (v : ∀ i ∈ s, B ≤ T^[i] n)
    (u : ∀ i ∈ s, ∀ j ∈ s, i < j → False) : mass n s ≤ 1/(B:ℝ) := by
  have w : s.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases lt_trichotomy i j with l|l|l
    · exact (u i hi j hj l).elim
    · exact l
    · exact (u j hj i hi l).elim
  calc
    _ ≤ ∑ _i ∈ s, 1/(B:ℝ) :=
      sum_le_sum (fun i hi => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast v i hi))
    _ = (s.card:ℝ) * (1/B) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 1 * (1/B) := mul_le_mul_of_nonneg_right (by exact_mod_cast w) (by positivity)
    _ = _ := one_mul _

lemma three_free {i j : ℕ} (a : T^[i] n%2=1) (v : i < j) : T^[j] n%3≠0 := by
  induction j, v using Nat.le_induction with
  | base =>
    rw [Function.iterate_succ_apply']
    have := two_T_odd a
    omega
  | succ j _ ih =>
    rw [Function.iterate_succ_apply',T]
    split <;> omega

lemma big {m : ℕ} (c : Cap n t m) (a : ∀ i ∈ s, i<t) (h : ∀ i ∈ s, large (T^[i] n)) :
    mass n s ≤ (m:ℝ)*(21/4) + mass n (range t)/6 + 1/3 := by
  let p := fun i => clock n i<t
  have l := early (s:=s.filter p) c (fun _ hi => a _ (mem_filter.mp hi).1)
    (fun _ hi => h _ (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
  have r := spill (s:=s.filter (fun i => ¬p i)) (fun _ hi => a _ (mem_filter.mp hi).1)
    (fun _ hi => h _ (mem_filter.mp hi).1) (fun _ hi => le_of_not_gt (mem_filter.mp hi).2)
  unfold mass
  rw [←sum_filter_add_sum_filter_not s p]
  exact add_le_add l r

lemma odd_bound {m : ℕ} (c : Cap n t m) (above : Above n t) :
    H n t ≤ 1/3+1/5+((m:ℝ)*(21/4) + mass n (range t)/6 + 1/3) := by
  let p := fun i => T^[i] n%3=0
  let q := fun i => T^[i] n<6
  let a := odds n t
  let b := a.filter (fun i => ¬p i)
  have odds' (i) (hi : i ∈ a) : i<t ∧ 1<T^[i] n ∧ T^[i] n%2=1 := by
    have := mem_range.mp (mem_filter.mp hi).1
    exact ⟨this,above _ this,(mem_filter.mp hi).2⟩
  have f : mass n (a.filter p) ≤ 1/3 := by
    have v (i) (hi : i ∈ a.filter p) : 3≤T^[i] n := by
      have := odds' _ (mem_filter.mp hi).1
      omega
    simpa using at_most_one (by decide) v
      (fun i hi _ hj l => three_free (odds' i (mem_filter.mp hi).1).2.2 l (mem_filter.mp hj).2)
  have eq (i) (hi : i ∈ b.filter q) : i<t ∧ T^[i] n=5 := by
    obtain ⟨w,u⟩ := mem_filter.mp hi
    obtain ⟨x,y⟩ := mem_filter.mp w
    have := odds' i x
    unfold p at y
    unfold q at u
    omega
  have five (i) (hi : i ∈ b.filter q) (j) (hj : j ∈ b.filter q) (l : i<j) : False := by
    have a := (eq i hi).2
    have f (k : ℕ) : T^[i+k] n=T^[k] 5 := by
      rw [add_comm,Function.iterate_add_apply,a]
    have y : i+4≥t := by
      by_contra! d
      have w := above (i+4) d
      rw [f] at w
      exact (by decide : ¬1<T^[4] 5) w
    obtain ⟨b,e⟩ := eq j hj
    have : j=i+1 ∨ j=i+2 ∨ j=i+3 := by omega
    rcases this with rfl|rfl|rfl <;> rw [f] at e
    · exact (by decide : T^[1] 5≠5) e
    · exact (by decide : T^[2] 5≠5) e
    · exact (by decide : T^[3] 5≠5) e
  have v : mass n (b.filter q) ≤ 1/5 := by
    simpa using at_most_one (n:=n) (s:=b.filter q) (by decide : 0<5)
      (fun i hi => (eq i hi).2.ge)
      five
  have e (i) (hi : i ∈ b.filter (fun i => ¬q i)) : i<t ∧ large (T^[i] n) := by
    obtain ⟨x,y⟩ := mem_filter.mp hi
    obtain ⟨z,w⟩ := mem_filter.mp x
    have m := odds' i z
    exact ⟨m.1,le_of_not_gt y,m.2.2,w⟩
  have u := big c (fun _ h => (e _ h).1) (fun _ h => (e _ h).2)
  change mass n a ≤ _
  unfold mass at *
  rw [←sum_filter_add_sum_filter_not a p,←sum_filter_add_sum_filter_not b q]
  linarith only [f,v,u]

/-! ## Telescoping the reciprocal sum and the log residue -/

def fee (x : ℕ) : ℝ := if x%2=1 then 1/(x:ℝ) else 0

lemma H_step (n t : ℕ) : H n (t+1) = H n t + fee (T^[t] n) := by
  unfold H mass odds fee
  rw [sum_filter,sum_filter,sum_range_succ]

lemma compare {x : ℕ} (h : 1<x) :
    1/(x:ℝ) + 1/(x:ℝ) ≤ 7/5*fee x + 1/(T x:ℝ) := by
  have a : 0<(x:ℝ) := by positivity
  have b : 0<(T x:ℝ) := by exact_mod_cast T_pos (by omega : 0<x)
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · have u : 2*(T x:ℝ)=x := by exact_mod_cast two_T_even e
    simp [fee,e]
    field_simp
    linarith
  · have u : 2*(T x:ℝ)=3*x+1 := by exact_mod_cast two_T_odd e
    have v : (3:ℝ) ≤ x := by exact_mod_cast (show 3≤x by omega)
    simp [fee,e]
    field_simp
    linarith

lemma total_mass (a : Above n t) :
    mass n (range t) + 1/(n:ℝ) ≤ 7/5*H n t + 1/(T^[t] n:ℝ) := by
  induction t with
  | zero => simp [mass,H,odds]
  | succ t ih =>
    have w := ih (fun i hi => a i (by omega))
    have x := compare (a t (by omega))
    rw [H_step,Function.iterate_succ_apply']
    unfold mass at w ⊢
    rw [sum_range_succ]
    linarith

theorem harmonic_cap {m : ℕ} (hn : 0<n) (c : Cap n t m) (above : Above n t) :
    H n t ≤ (315*(m:ℝ)+62)/46 := by
  have e : 1/(T^[t] n:ℝ) ≤ 1 :=
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (by exact_mod_cast (show 1≤T^[t] n from iter_pos hn _))).trans_eq (by norm_num)
  have f : 0 ≤ 1/(n:ℝ) := by positivity
  linarith only [odd_bound c above,total_mass above,e,f]

theorem harmonic (hn : 0<n) (simple : Simple n t) (above : Above n t) : H n t ≤ 377/46 := by
  have z := harmonic_cap hn (simple_cap simple) above
  norm_num at z
  exact z

lemma log_step {x : ℕ} (h : 0<x) :
    log 2+log (T x) ≤ (x%2:ℕ)*log 3 + log x + fee x/3 := by
  have a : (0:ℝ)<x := by positivity
  have b : (0:ℝ)<T x := by exact_mod_cast T_pos h
  rw [←log_mul (by norm_num) b.ne']
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · have u : 2*(T x:ℝ)=x := by exact_mod_cast two_T_even e
    simp [u,fee,e]
  · have u : 2*(T x:ℝ)=3*x*(1+1/(3*x)) := by
      rw [show 2*(T x:ℝ)=3*x+1 by exact_mod_cast two_T_odd e]
      field_simp
    rw [u,log_mul (by positivity) (by positivity),log_mul (by norm_num) a.ne']
    have v := log_le_sub_one_of_pos (show (0:ℝ)<1+1/(3*x) by positivity)
    rw [fee,ite_eq_left e,e,Nat.cast_one,one_mul]
    rw [show (1:ℝ)/x/3=1/(3*x) by ring]
    linarith

lemma log_residue (hn : 0<n) (t : ℕ) :
    t*log 2+log (T^[t] n) ≤ oddCount T n t*log 3 + log n + H n t/3 := by
  induction t with
  | zero => simp [oddCount,H,mass,odds]
  | succ t ih =>
    rw [H_step,oddCount,Function.iterate_succ_apply']
    push_cast
    linarith only [log_step (iter_pos hn t),ih]

lemma ratio (hn : 0<n) (h : H n t < 12*log 2) :
    2^t*T^[t] n < 16*n*3^oddCount T n t := by
  have a : (0:ℝ)<n := by positivity
  have b : (0:ℝ)<T^[t] n := by exact_mod_cast iter_pos hn _
  suffices (2:ℝ)^t*T^[t] n < 16*n*3^oddCount T n t by exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) b.ne',log_mul (by positivity) (by positivity),
    log_mul (by norm_num) a.ne',show (16:ℝ)=2^4 by norm_num,log_pow,log_pow,log_pow]
  push_cast
  linarith only [log_residue hn t,h]

/-- Uniform finite-path bound with no external computation. -/
theorem residue_bound (hn : 0<n) (simple : Simple n t) (above : Above n t) :
    2^t*T^[t] n < 16*n*3^oddCount T n t :=
  ratio hn (by linarith [harmonic hn simple above,log_two_gt_d9])

theorem certificate (hn : 0<n) (h : 16*n*3^oddCount T n t ≤ 2^t) :
    ∃ i j : ℕ, i < j ∧ j≤t ∧ T^[i] n=T^[j] n := by
  by_contra! e
  have simple : Simple n t := fun i j a b => e i j a b.le
  have above : Above n t := by
    intro i hi
    have v := iter_pos hn i
    by_contra! l
    have eq : T^[i] n=1 := by omega
    cases i with
    | zero =>
      have w : 2≤t := by
        by_contra! a
        have b : 0<3^oddCount T n t := by positivity
        rw [show t=1 by omega] at h b
        nlinarith
      have z := e 0 2 (by decide) w
      change n=1 at eq
      subst n
      exact z rfl
    | succ i =>
      rw [Function.iterate_succ_apply'] at eq
      have f : T^[i] n=2 := by
        rw [T] at eq
        have := iter_pos hn i
        split at eq <;> omega
      apply e i (i+1+1) (by omega) hi
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',f]
      rfl
  exact (residue_bound hn simple above).not_ge
    (h.trans (Nat.le_mul_of_pos_right _ (iter_pos hn _)))

lemma tail_one {j : ℕ} (e : T^[j] n=1) (l : j≤t) :
    H n t ≤ H n j + multiplicity n t 1 := by
  have small (i) (hi : j ≤ i) : T^[i] n=1 ∨ T^[i] n=2 := by
    induction i, hi using Nat.le_induction with
    | base => exact .inl e
    | succ i _ ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with v|v
      · rw [v];exact .inr rfl
      · rw [v];exact .inl rfl
  induction t, l using Nat.le_induction with
  | base => exact le_add_of_nonneg_right (by positivity)
  | succ t ht ih =>
    rw [H_step]
    rcases small t ht with v|v
    · have d : multiplicity n (t+1) 1=multiplicity n t 1+1 := by
        simp [multiplicity,visits,range_add_one,filter_insert,v]
      rw [v,d]
      simpa [fee,←add_assoc] using ih
    · have d : multiplicity n (t+1) 1=multiplicity n t 1 := by
        simp [multiplicity,visits,range_add_one,filter_insert,v]
      rw [v,d]
      simpa [fee] using ih

/-- The entire prefix is controlled by visits to any particular future
state. Truncating the path once at 1 handles the exceptional two-cycle. -/
theorem cover (hn : 0<n) {u : ℕ} (h : t≤u) :
    H n t ≤ (315*(multiplicity n t (T^[u] n):ℝ)+423)/46 := by
  by_cases p : Above n t
  · have a := harmonic_cap hn (m:=multiplicity n t (T^[u] n)+1)
      (fun x _ => dominate n t x u h) p
    push_cast at a
    linarith only [a]
  classical
  have ex : ∃ j, j<t ∧ T^[j] n=1 := by
    unfold Above at p
    push Not at p
    obtain ⟨j,l,e⟩ := p
    have := iter_pos hn j
    exact ⟨j,l,by omega⟩
  let j := Nat.find ex
  obtain ⟨l,e⟩ : j<t ∧ T^[j] n=1 := Nat.find_spec ex
  have a : Above n j := by
    intro i hi
    have b : T^[i] n ≠ 1 := fun v => Nat.find_min ex hi ⟨hi.trans l,v⟩
    have := iter_pos hn i
    omega
  have s : Simple n j := by
    intro i k v w eq
    obtain ⟨r,_,hr,f⟩ := hit_between v eq (v.trans w).le
    exact (a r (hr.trans w)).ne (e.symm.trans f.symm)
  have f : (multiplicity n t 1:ℝ) ≤ multiplicity n t (T^[u] n)+1 := by
    exact_mod_cast dominate n t 1 u h
  linarith only [tail_one e l.le,harmonic hn s a,f,Nat.cast_nonneg (α:=ℝ) (multiplicity n t (T^[u] n))]

theorem coverage {b u : ℕ} (hn : 0<n) (hu : t≤u) (hb : 693≤b)
    (h : 2^b*n*3^oddCount T n t ≤ 2^t*T^[t] n) :
    210 ≤ multiplicity n t (T^[u] n) := by
  by_contra! v
  have f : (multiplicity n t (T^[u] n):ℝ) ≤ 209 := by
    exact_mod_cast (show multiplicity n t (T^[u] n)≤209 by omega)
  have a : (0:ℝ)<n := by positivity
  have c : (0:ℝ)<T^[t] n := by exact_mod_cast iter_pos hn _
  have p : (2:ℝ)^b*n*3^oddCount T n t ≤ 2^t*T^[t] n := by exact_mod_cast h
  have w := Real.log_le_log (by positivity) p
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) a.ne',
    log_mul (by positivity) c.ne',log_pow,log_pow,log_pow] at w
  have y := mul_le_mul_of_nonneg_right (show (693:ℝ)≤b by exact_mod_cast hb)
    (log_nonneg (by norm_num : (1:ℝ)≤2))
  linarith only [f,w,y,log_two_gt_d9,log_residue hn t,cover hn hu]

lemma period_at {i j x : ℕ} (h : i<j) (a : T^[i] n=x) (b : T^[j] n=x) :
    T^[j-i] x=x := by
  have e : j-i+i=j := Nat.sub_add_cancel h.le
  rw [←a,←Function.iterate_add_apply,e,b,a]

lemma pack {x p m : ℕ} (least : ∀ d, 0<d → T^[d] x=x → p≤d)
    (e : T^[t] n=x) (h : m≤multiplicity n t x) :
    ∃ i, T^[i] n=x ∧ i+m*p≤t := by
  induction m generalizing t with
  | zero => exact ⟨t,e,by simp⟩
  | succ m ih =>
    let v := visits n t x
    have a : v.Nonempty := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) h)
    let j := v.max' a
    have b : j ∈ v := max'_mem _ _
    obtain ⟨w,f⟩ := mem_filter.mp b
    have u : j<t := mem_range.mp w
    have d := least (t-j) (by omega) (period_at u f e)
    have c : v.erase j ⊆ visits n j x := by
      intro k hk
      obtain ⟨ne,l⟩ := mem_erase.mp hk
      have z : k≤j := le_max' v _ l
      exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne z ne),(mem_filter.mp l).2⟩
    have y : m≤(v.erase j).card := by
      rw [card_erase_of_mem b]
      change m+1≤v.card at h
      omega
    obtain ⟨i,hi,l⟩ := ih f (y.trans (card_le_card c))
    exact ⟨i,hi,by rw [Nat.succ_mul];omega⟩

/-- The certificate forces at least 210 complete laps of the eventual
cycle by time t. Here p is its least positive period. -/
theorem laps {b : ℕ} (hn : 0<n) (hb : 693≤b)
    (h : 2^b*n*3^oddCount T n t ≤ 2^t*T^[t] n) :
    ∃ i p : ℕ, 0<p ∧ i+210*p≤t ∧ T^[i] n=T^[t] n ∧ T^[i+p] n=T^[i] n ∧
      ∀ d, 0<d → T^[i+d] n=T^[i] n → p≤d := by
  classical
  have c := coverage hn le_rfl hb h
  let x := T^[t] n
  have ex : ∃ d, 0<d ∧ T^[d] x=x := by
    obtain ⟨i,hi⟩ : (visits n t x).Nonempty :=
      card_pos.mp (lt_of_lt_of_le (by decide : 0<210) c)
    have a := mem_range.mp (mem_filter.mp hi).1
    exact ⟨t-i,Nat.sub_pos_of_lt a,period_at a (mem_filter.mp hi).2 rfl⟩
  let p := Nat.find ex
  obtain ⟨hp,e⟩ : 0<p ∧ T^[p] x=x := Nat.find_spec ex
  have least (d) (hd : 0<d) (f : T^[d] x=x) : p≤d := Nat.find_min' ex ⟨hd,f⟩
  obtain ⟨i,hi,u⟩ := pack least rfl c
  refine ⟨i,p,hp,u,hi,?_,?_⟩
  · rw [add_comm,Function.iterate_add_apply,hi,e]
  · intro d hd f
    rw [add_comm,Function.iterate_add_apply,hi] at f
    exact least d hd f

/-! ## Growth at lengths determined by the current input

The next argument gives a necessary condition for an orbit to stay
above its start. It makes no injectivity or period assumption. -/
namespace Growth

def bits (x : ℕ) := Nat.log 2 x
def len (s x : ℕ) := bits x-s
def grows (x k : ℕ) : Prop := 11*2^k < 10*3^oddCount T x k
def strong (s x : ℕ) : Prop := grows x (len s x) ∨ grows x (len s x+1)

def selected (s n t : ℕ) : Finset ℕ := by
  classical
  exact (odds n t).filter (fun i => strong s (T^[i] n))

def W (s n t : ℕ) := mass n (selected s n t)

variable {s x y i j k : ℕ}

lemma floors (h : 2^s≤x) : s≤bits x :=
  Nat.le_log_of_pow_le (by decide) h

lemma square {x : ℕ} (a : 0<x) :
    2*bits x ≤ bits (x^2) ∧ bits (x^2)<2*bits x+2 := by
  have b := Nat.pow_log_le_self 2 a.ne'
  have c := Nat.lt_pow_succ_log_self (by decide : 1<2) x
  constructor
  · apply floors
    rw [mul_comm 2,pow_mul]
    exact Nat.pow_le_pow_left b _
  · apply Nat.log_lt_of_lt_pow (by positivity : x^2≠0)
    rw [show 2*bits x+2=(bits x+1)*2 by omega,pow_mul]
    exact Nat.pow_lt_pow_left c (by decide)

def start (s n i : ℕ) := 2*i + bits ((T^[i] n)^2)-2*s

lemma start_bounds (v : 2^s≤T^[i] n) :
    2*(i+len s (T^[i] n)) ≤ start s n i ∧
    start s n i ≤ 2*(i+len s (T^[i] n))+1 := by
  have a := floors v
  have := square ((show 0<2^s by positivity).trans_le v)
  unfold start len
  omega

/-- Two slots per time. Consecutive odd sources have room for at
least three slots, since 3² ≥ 2³. -/
lemma separated (v : 2^s≤T^[i] n) (odd : T^[i] n%2=1) (u : i < j) :
    start s n i+3 ≤ start s n j := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le u
  have a := fall (T (T^[i] n)) d
  rw [←Function.iterate_succ_apply' T i n,←Function.iterate_add_apply,add_comm d,←e,
    Function.iterate_succ_apply'] at a
  have f : 3*T^[i] n ≤ 2^(d+1)*T^[j] n := by
    have := two_T_odd odd
    rw [pow_succ,mul_right_comm]
    omega
  have g : 2^(bits ((T^[i] n)^2)+3) < 2^((d+1)*2+(bits ((T^[j] n)^2)+1)) := by
    have hp := (show 0<2^s by positivity).trans_le v
    have b := Nat.pow_log_le_self 2 (show (T^[i] n)^2 ≠ 0 by positivity)
    have c := Nat.lt_pow_succ_log_self (by decide : 1<2) ((T^[j] n)^2)
    rw [pow_add,pow_add 2 ((d+1)*2),pow_mul]
    have z := Nat.pow_le_pow_left f 2
    rw [mul_pow,mul_pow] at z
    exact ((Nat.mul_le_mul b (by decide : 2^3≤3^2)).trans_eq (mul_comm ..)).trans_lt
      (z.trans_lt (Nat.mul_lt_mul_of_pos_left c (by positivity)))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp g
  have l := floors v
  have lb := (square ((show 0<2^s by positivity).trans_le v)).1
  unfold start
  omega

lemma controlled (h : 32*2^k ≤ x) (e : ¬grows x k) :
    8*T^[k] x ≤ 9*x := by
  have a := affine x k
  have b : 10*3^oddCount T x k ≤ 11*2^k := le_of_not_gt e
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^k by positivity)
  linarith only [a,Nat.mul_le_mul_right (3*x+2^k) b,Nat.mul_le_mul_left (2^k) h,
    Nat.zero_le (2^k*x)]

lemma pair_bound (hs : 6≤s) (v : 2^s≤x) (h : ¬strong s x) :
    8*T^[len s x] x ≤ 9*x ∧ 8*T^[len s x+1] x ≤ 9*x := by
  have e : 2^(len s x+s) ≤ x := by
    rw [len,Nat.sub_add_cancel (floors v)]
    exact Nat.pow_log_le_self 2 (by have := (show 0<2^s by positivity).trans_le v;omega)
  rw [pow_add] at e
  have a : 64 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0<2) hs
  have u := Nat.mul_le_mul_left (2^len s x) a
  refine ⟨controlled (by omega) (fun f => h (.inl f)),controlled ?_ (fun f => h (.inr f))⟩
  rw [pow_succ]
  omega

lemma reciprocal_pair {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (a : 8*y≤9*x) (b : 8*T y≤9*x) :
    (28/9:ℝ)/x ≤ 1/(y:ℝ)+1/(T y:ℝ)+min (1/(y:ℝ)) (1/(T y:ℝ)) := by
  have xp : (0:ℝ)<x := by positivity
  have yp : (0:ℝ)<y := by positivity
  have tp : (0:ℝ)<T y := by exact_mod_cast T_pos hy
  have u : (8/9:ℝ)/x ≤ 1/(y:ℝ) := by
    have : 8*(y:ℝ)≤9*x := by exact_mod_cast a
    field_simp
    linarith
  have w : (8/9:ℝ)/x ≤ 1/(T y:ℝ) := by
    have : 8*(T y:ℝ)≤9*x := by exact_mod_cast b
    field_simp
    linarith
  have m := le_min u w
  have d : (28/9:ℝ)/x = 7/2*((8/9:ℝ)/x) := by ring
  rcases Nat.mod_two_eq_zero_or_one y with e|e
  · have l : 3/2*(1/(y:ℝ)) ≤ 1/(T y:ℝ) := by
      have : 2*(T y:ℝ)=y := by exact_mod_cast two_T_even e
      field_simp
      linarith
    linarith only [d,u,l,m]
  · have l : 3/2*(1/(T y:ℝ)) ≤ 1/(y:ℝ) := by
      have : 2*(T y:ℝ)=3*y+1 := by exact_mod_cast two_T_odd e
      field_simp
      linarith
    linarith only [d,w,l,m]

def slot (n j : ℕ) : ℝ := 1/(T^[j/2] n:ℝ)

lemma triple (hs : 6≤s) (v : 2^s≤T^[i] n) (h : ¬strong s (T^[i] n)) :
    28/9 * (1/(T^[i] n:ℝ)) ≤ ∑ u ∈ range 3, slot n (start s n i+u) := by
  obtain ⟨a,b⟩ := pair_bound hs v h
  rw [Function.iterate_succ_apply'] at b
  have hp := (show 0<2^s by positivity).trans_le v
  have w := reciprocal_pair hp (iter_pos hp _) a b
  let k := len s (T^[i] n)
  have t := start_bounds v
  have l : (start s n i+0)/2=i+k := by unfold k;omega
  have r : (start s n i+2)/2=i+k+1 := by unfold k;omega
  have m : (start s n i+1)/2=i+k ∨ (start s n i+1)/2=i+k+1 := by unfold k;omega
  have eq : T^[i+k] n=T^[k] (T^[i] n) := by rw [add_comm,Function.iterate_add_apply]
  rw [show (28:ℝ)/9*(1/(T^[i] n:ℝ))=28/9/(T^[i] n:ℝ) by ring]
  apply w.trans
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  unfold slot
  rw [l,r,Function.iterate_succ_apply',eq]
  rcases m with e|e
  · rw [e,eq]
    linarith only [min_le_left (1/(T^[k] (T^[i] n):ℝ)) (1/(T (T^[k] (T^[i] n)):ℝ))]
  · rw [e,Function.iterate_succ_apply',eq]
    linarith only [min_le_right (1/(T^[k] (T^[i] n):ℝ)) (1/(T (T^[k] (T^[i] n)):ℝ))]

lemma slots (n t : ℕ) : ∑ j ∈ range (2*t), slot n j = 2*mass n (range t) := by
  unfold mass
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    simp only [slot,show (2*t+1)/2=t by omega,show 2*t/2=t by omega]
    ring

def openAt (s n i t : ℕ) : Prop := i+len s (T^[i] n)+1<t

/-- Each slow input whose two endpoints are visible uses three
consecutive slots. No slot is used more than once. -/
lemma slow {a : Finset ℕ} (hs : 6≤s)
    (u : ∀ i ∈ a, 2^s≤T^[i] n)
    (odd : ∀ i ∈ a, T^[i] n%2=1)
    (lo : ∀ i ∈ a, ¬strong s (T^[i] n))
    (inside : ∀ i ∈ a, openAt s n i t) :
    28/9*mass n a ≤ 2*mass n (range t) := by
  have room (i) (hi : i ∈ a) : start s n i + 2 < 2*t := by
    have x := inside i hi
    unfold openAt at x
    have := start_bounds (u i hi)
    omega
  unfold mass
  rw [mul_sum]
  refine (sum_le_sum (s:=a) (fun i hi => triple hs (u i hi) (lo i hi))).trans ?_
  rw [←sum_product']
  refine le_trans ?_ (slots n t).le
  refine charge (fun ij : ℕ × ℕ => start s n ij.1+ij.2) (fun j => by unfold slot;positivity)
    ?_ ?_ (fun _ _ => le_rfl)
  · rintro ⟨i,j⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    have v : j<3 := mem_range.mp b
    have := room i a
    exact mem_range.mpr (show start s n i+j < 2*t by omega)
  · rintro ⟨i,j⟩ hi ⟨x,y⟩ hx eq
    dsimp at eq
    obtain ⟨ai,aj⟩ := mem_product.mp hi
    obtain ⟨ax,ay⟩ := mem_product.mp hx
    have u' : j<3 := mem_range.mp aj
    have v' : y<3 := mem_range.mp ay
    rcases lt_trichotomy i x with l|rfl|l
    · have := separated (u i ai) (odd i ai) l
      omega
    · exact Prod.ext rfl (Nat.add_left_cancel eq)
    · have := separated (u x ax) (odd x ax) l
      omega

lemma tiny (hs : 6≤s) (h : x<13) (odd : x%2=1) : strong s x := by
  have v : 64 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0<2) hs
  have a : bits x < s := Nat.log_lt_of_lt_pow (by omega : x≠0) (by omega : x<2^s)
  right
  rw [len,Nat.sub_eq_zero_of_le a.le]
  norm_num [grows,oddCount,odd]

lemma eligible (h : ¬strong s x) (odd : x%2=1) : 2^s≤x := by
  by_contra! e
  have a : bits x < s := Nat.log_lt_of_lt_pow (by omega : x≠0) e
  apply h
  right
  rw [len,Nat.sub_eq_zero_of_le a.le]
  norm_num [grows,oddCount,odd]

open scoped Classical in
lemma W_step (s n t : ℕ) :
    W s n (t+1) = W s n t + (if strong s (T^[t] n) then fee (T^[t] n) else 0) := by
  classical
  unfold W selected mass odds fee
  simp only [sum_filter,sum_range_succ]
  split_ifs <;> rfl

lemma short_budget (hs : 6≤s) (hn : 0<n) (t : ℕ) (r : ℝ) (hr : 0≤r)
    (h : ∀ i, i<t → 13≤T^[i] n ∨ 3/20≤r) :
    mass n (range t)+1/(n:ℝ) ≤ 27/20*H n t+r*W s n t+1/(T^[t] n:ℝ) := by
  classical
  have step (x : ℕ) (xp : 0<x) (a : 13≤x ∨ 3/20≤r) :
      1/(x:ℝ) + 1/(x:ℝ) ≤ 27/20*fee x +
        r*(if strong s x then fee x else 0) + 1/(T x:ℝ) := by
    have b : 0<(x:ℝ) := by positivity
    have c : 0<(T x:ℝ) := by exact_mod_cast T_pos xp
    rcases Nat.mod_two_eq_zero_or_one x with e|e
    · have u : 2*(T x:ℝ)=x := by exact_mod_cast two_T_even e
      simp [fee,e]
      field_simp
      linarith
    · have u : 2*(T x:ℝ)=3*x+1 := by exact_mod_cast two_T_odd e
      by_cases v : 13≤x
      · have d : (13:ℝ) ≤ x := by exact_mod_cast v
        have z : 0≤r*(if strong s x then fee x else 0) := by unfold fee;split_ifs <;> positivity
        apply le_trans _ (add_le_add (le_add_of_nonneg_right z) le_rfl)
        simp [fee,e]
        field_simp
        linarith
      · have d : 3/20≤r := a.resolve_left v
        have y : (1:ℝ)≤x := by exact_mod_cast (show 1≤x from xp)
        rw [ite_eq_left (tiny hs (by omega) e)]
        have m := mul_le_mul_of_nonneg_right d (show 0≤fee x by unfold fee;split <;> positivity)
        refine le_trans ?_ (add_le_add (add_le_add le_rfl m) le_rfl)
        simp [fee,e]
        field_simp
        linarith
  induction t with
  | zero => simp [mass,H,odds,W,selected]
  | succ t ih =>
    have w := ih (fun i hi => h i (by omega))
    have x := step _ (iter_pos hn t) (h t (by omega))
    rw [H_step,W_step,Function.iterate_succ_apply']
    unfold mass at w ⊢
    rw [sum_range_succ]
    linarith

lemma upper (hs : 6≤s) (hn : 2^s≤n) (least : ∀ i, n ≤ T^[i] n) (t : ℕ) :
    mass n (range t) ≤ 27/20*H n t := by
  have a : 64≤2^s := Nat.pow_le_pow_right (by decide : 0<2) hs
  have u := short_budget hs (by omega : 0<n) t 0 le_rfl (fun i _ => Or.inl (by have := least i;omega))
  have v := one_div_le_one_div_of_le (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega))
    (show (n:ℝ) ≤ T^[t] n by exact_mod_cast least t)
  linarith only [u,v]

lemma late {a : Finset ℕ} (hs : 6≤s) (u : ∀ i ∈ a, 2^s≤T^[i] n)
    (v : ∀ i ∈ a, i<t) (out : ∀ i ∈ a, ¬openAt s n i t) :
    mass n a ≤ 1/32 := by
  have z (i) (hi : i ∈ a) : 2^t*32 ≤ 2^i*T^[i] n := by
    have p := u _ hi
    have q := out _ hi
    unfold openAt len at q
    have := floors p
    have g : t+5 ≤ i + bits (T^[i] n) := by omega
    have b := Nat.pow_le_pow_right (by decide : 0<2) g
    rw [pow_add,pow_add 2 i] at b
    exact b.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2
      ((show 0<2^s by positivity).trans_le p).ne'))
  simpa using paid (by decide : 0<32) v z

lemma H_mono (n : ℕ) : Monotone (H n) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [H_step]
  have : 0 ≤ fee (T^[t] n) := by unfold fee;split <;> positivity
  linarith

lemma visibility {J : ℕ} (hs : 6≤s) (v : J≤t) :
    ∃ e : ℝ, H n J ≤ W s n t + 9/14*mass n (range t) + e ∧ e ≤ 1/32 ∧
      ((∀ i, i<J → openAt s n i t) → e=0) := by
  classical
  let f := fun i => strong s (T^[i] n)
  let g := fun i => openAt s n i t
  let a := odds n J
  let b := a.filter (fun i => ¬f i)
  let c := b.filter g
  let d := b.filter (fun i => ¬g i)
  have p (i) (hi : i ∈ a) : i<J ∧ T^[i] n%2=1 :=
    ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have good : mass n (a.filter f) ≤ W s n t := by
    unfold W mass
    refine sum_le_sum_of_subset_of_nonneg ?_ (by intros;positivity)
    intro i hi
    obtain ⟨x,y⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((p _ x).1.trans_le v),(p _ x).2⟩,y⟩
  have pos (i) (hi : i ∈ b) := eligible (show ¬strong s (T^[i] n) from (mem_filter.mp hi).2)
    (p _ (mem_filter.mp hi).1).2
  have l := slow (a:=c) hs (fun _ hi => pos _ (mem_filter.mp hi).1)
    (fun _ hi => (p _ (mem_filter.mp (mem_filter.mp hi).1).1).2)
    (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2)
    (fun _ hi => (show openAt s n _ t from (mem_filter.mp hi).2))
  have w : mass n c ≤ 9/14*mass n (range t) := by linarith only [l]
  have e (i) (hi : i ∈ d) : i<J := (p i (mem_filter.mp (mem_filter.mp hi).1).1).1
  refine ⟨mass n d,?_,?_,?_⟩
  · have split : H n J=mass n (a.filter f)+mass n c+mass n d := by
      change mass n a=_
      unfold mass
      rw [←sum_filter_add_sum_filter_not a f,←sum_filter_add_sum_filter_not b g,add_assoc]
    rw [split]
    exact add_le_add (add_le_add good w) le_rfl
  · exact late hs (fun _ hi => pos _ (mem_filter.mp hi).1) (fun _ hi => (e _ hi).trans_le v)
      (fun _ hi => (mem_filter.mp hi).2)
  · intro h
    have z : d=∅ := eq_empty_of_forall_notMem (fun i hi =>
      (mem_filter.mp hi).2 (h i (e _ hi)))
    simp [z,mass]

lemma visible {J : ℕ} (hs : 6≤s) (hn : 2^s≤n) (least : ∀ i, n ≤ T^[i] n) (v : J≤t) :
    ∃ e : ℝ, H n J ≤ W s n t + 243/280*H n t + e ∧ e ≤ 1/32 ∧
      ((∀ i, i<J → openAt s n i t) → e=0) := by
  obtain ⟨e,h,u⟩ := visibility hs (n:=n) v
  exact ⟨e,by linarith only [h,upper hs hn least t],u⟩

/-- Every positive path, even with repetitions and with arbitrary
endpoints. A deterministic subset of the inputs controls the entire
correction budget. -/
theorem localized (hs : 6≤s) (hn : 0<n) (t : ℕ) :
    37*H n t ≤ 307*W s n t+189 := by
  obtain ⟨e,u,a,_⟩ := visibility hs (n:=n) (le_refl t)
  have y := short_budget hs hn t (3/20) (by norm_num) (fun _ _ => Or.inr le_rfl)
  have v : 1/(T^[t] n:ℝ) ≤ 1 :=
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (by exact_mod_cast (show 1≤T^[t] n from iter_pos hn _))).trans_eq (by norm_num)
  linarith only [u,a,y,v,show 0≤1/(n:ℝ) by positivity]

/-- On any orbit staying above its start n ≥ 2^s, s ≥ 6, at least
one eighth of the odd reciprocal mass in every sufficiently long
prefix comes from inputs x with multiplicative coefficient > 11/10
at one of the two times floor(log₂ x) − s and its successor. -/
theorem frequent (hs : 6≤s) (hn : 2^s≤n) (least : ∀ i, n ≤ T^[i] n) :
    ∃ N, ∀ t≥N, H n t ≤ 8*W s n t := by
  by_cases u : ∃ j, 5≤H n j
  · obtain ⟨j,hj⟩ := u
    refine ⟨j,?_⟩
    intro t ht
    obtain ⟨e,a,b,_⟩ := visible hs hn least (le_refl t)
    have := hj.trans (H_mono n ht)
    linarith
  let S := Set.range (H n)
  have b : BddAbove S := ⟨5, by
    rintro _ ⟨i,rfl⟩
    exact (lt_of_not_ge (fun v => u ⟨i,v⟩)).le⟩
  have m (i) : H n i ≤ sSup S := le_csSup b ⟨i,rfl⟩
  have best : ∃ j, 139/140*sSup S ≤ H n j := by
    by_cases h : 0<sSup S
    · obtain ⟨_,⟨j,rfl⟩,a⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (H n))
        (by linarith : (139:ℝ)/140*sSup S < sSup S)
      exact ⟨j,a.le⟩
    refine ⟨0,?_⟩
    rw [show H n 0=0 by simp [H,odds,mass]]
    linarith
  obtain ⟨j,hj⟩ := best
  let a (i : ℕ) := i+len s (T^[i] n)+2
  refine ⟨j+∑ i ∈ range j, a i,?_⟩
  intro t ht
  obtain ⟨e,k,_,z⟩ := visible hs hn least (by omega : j≤t)
  have y : e=0 := z (by
    intro i hi
    have x := single_le_sum (s:=range j) (f:=a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    unfold openAt
    change i+len s (T^[i] n)+2 ≤ t
    exact x.trans (by omega))
  linarith only [k,y,hj,m t]

/-! ## Sparsity of the selected inputs among all positive integers -/

lemma pays (h : strong s x) : 35/44 ≤ G (z x (len s x)) := by
  let k := len s x
  have v : 22*2^k ≤ 30*3^oddCount T x k := by
    rcases h with a|a
    · change 11*2^k<10*3^oddCount T x k at a
      omega
    · change 11*2^(k+1)<10*3^oddCount T x (k+1) at a
      rw [pow_succ 2,oddCount] at a
      have b := Nat.pow_le_pow_right (by decide : 0<3)
        (show oddCount T x k+T^[k] x%2 ≤ oddCount T x k+1 by omega)
      rw [pow_succ 3 (oddCount T x k)] at b
      omega
  have w : (44:ℝ)/9 ≤ z x k := by
    have b : 22*(2:ℝ)^k ≤ 30*(3:ℝ)^oddCount T x k := by exact_mod_cast v
    unfold z
    field_simp
    linarith only [b]
  have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<44/9) w
  exact le_trans (by linarith : 35/44 ≤ 1-1/z x k) (le_max_right ..)

lemma low {a : Finset ℕ} (s : ℕ) (h : ∀ x ∈ a, x%2=1 ∧ x<2^(s+1)) :
    ∑ x ∈ a, 1/(x:ℝ) ≤ 1+(s:ℝ)/2 := by
  classical
  induction s generalizing a with
  | zero =>
    have b : a ⊆ ({1} : Finset ℕ) := by
      intro x hx
      have := h x hx
      exact mem_singleton.mpr (by norm_num at this;omega)
    exact (sum_le_sum_of_subset_of_nonneg b (by intros;positivity)).trans (by simp)
  | succ s ih =>
    let p := fun x : ℕ => x<2^(s+1)
    let b := a.filter (fun x => ¬p x)
    have v := ih (a:=a.filter p) (fun x hx =>
      ⟨(h x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩)
    have u (x) (hx : x ∈ b) : x%2=1 ∧ 2*2^s≤x ∧ x<4*2^s := by
      obtain ⟨m,f⟩ := mem_filter.mp hx
      have z := h _ m
      unfold p at f
      rw [pow_succ] at f
      rw [pow_succ,pow_succ] at z
      omega
    have d : ∑ x ∈ b, 1/(x:ℝ) ≤ 1/2 := by
      have r : (∑ _i ∈ range (2^s), 1/(2*(2:ℝ)^s))=1/2 := by
        rw [sum_const,card_range,nsmul_eq_mul]
        push_cast
        field_simp
      refine le_trans ?_ r.le
      refine charge (fun x => x/2-2^s) (fun _ => by positivity) ?_ ?_ ?_
      · intro x hx
        have := u _ hx
        exact mem_range.mpr (by omega)
      · intro x hx y hy e
        have := u _ hx
        have := u _ hy
        dsimp at e
        omega
      · intro x hx
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (u _ hx).2.1)
    rw [←sum_filter_add_sum_filter_not a p,Nat.cast_succ]
    linarith only [v,d]

lemma upper_block {a : Finset ℕ} (s k : ℕ)
    (h : ∀ x ∈ a, x%2=1 ∧ strong s x ∧ len s x=k+1) :
    ∑ x ∈ a, 1/(x:ℝ) ≤ 44/35*total G (k+1) := by
  let m := 2^(k+1)
  let L := 2^s
  let j := fun x : ℕ => (x%m,x/m-L)
  have b (x) (hx : x ∈ a) : L*m ≤ x ∧ x<2*L*m ∧ (j x).1+((j x).2+L)*m=x := by
    obtain ⟨o,_,e⟩ := h _ hx
    unfold len at e
    have w : L*m=2^bits x := by unfold L m;rw [←pow_add,show s+(k+1)=bits x by omega]
    have lo : L*m≤x := w.le.trans (Nat.pow_log_le_self _ (by omega))
    have hi : x<2*L*m := by
      rw [mul_assoc,w,mul_comm,←pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have pos : 0<m := by unfold m;positivity
    have r := (Nat.le_div_iff_mul_le pos).mpr lo
    refine ⟨lo,hi,?_⟩
    unfold j
    dsimp
    rw [Nat.sub_add_cancel r,mul_comm (x/m),Nat.mod_add_div]
  let wt := fun u : ℕ × ℕ => (44/35:ℝ)*value G (k+1) u.1/((L:ℝ)*m)
  have t : ∑ u ∈ range m ×ˢ range L, wt u = 44/35*total G (k+1) := by
    rw [sum_product]
    unfold wt total
    simp only [sum_const,card_range,nsmul_eq_mul,←Finset.mul_sum,←sum_div]
    unfold L m
    push_cast
    field_simp
  refine le_trans ?_ t.le
  refine charge j (fun z => by unfold wt;have := value_pos (k+1) z.1;positivity) ?_ ?_ ?_
  · intro x hx
    have p : 0<m := by unfold m;positivity
    have : x/m<2*L := (Nat.div_lt_iff_lt_mul p).mpr (b x hx).2.1
    have pos : 0<L := by unfold L;positivity
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ p),
      mem_range.mpr (show x/m-L<L by omega)⟩
  · intro x hx y hy e
    have v := (b x hx).2.2
    rw [e,(b y hy).2.2] at v
    exact v.symm
  · intro x hx
    obtain ⟨o,g,e⟩ := h _ hx
    have odd : (j x).1%2=1 := by
      change x%2^(k+1)%2=1
      rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 2^(k+1) from pow_dvd_pow 2 (by omega : 1≤k+1)),o]
    have u : value G (k+1) (j x).1 ≥ 35/44 := by
      rw [value,ite_eq_left odd,show z (j x).1 (k+1)=z x (k+1) from residue ..,←e]
      exact pays g
    have a : 0<(L:ℝ)*m := by unfold L m;positivity
    exact (one_div_le_one_div_of_le a (by exact_mod_cast (b x hx).1)).trans
      (div_le_div_of_nonneg_right (by linarith only [u]) a.le)

theorem sparse {a : Finset ℕ} (s : ℕ) (h : ∀ x ∈ a, x%2=1 ∧ strong s x) :
    ∑ x ∈ a, 1/(x:ℝ) ≤ 1+(s:ℝ)/2+396/35 := by
  have aux (K : ℕ) (b : Finset ℕ) (u : ∀ x ∈ b, x%2=1 ∧ strong s x)
      (v : ∀ x ∈ b, len s x ≤ K) :
      ∑ x ∈ b, 1/(x:ℝ) ≤ 1+(s:ℝ)/2+44/35*∑ k ∈ range K, total G (k+1) := by
    induction K generalizing b with
    | zero =>
      rw [sum_range_zero,mul_zero,add_zero]
      apply low
      intro x hx
      have f := v x hx
      unfold len at f
      exact ⟨(u _ hx).1,(Nat.lt_pow_succ_log_self (by decide : 1<2) x).trans_le
        (Nat.pow_le_pow_right (by decide) (by change bits x+1 ≤ s+1;omega))⟩
    | succ k ih =>
      let p := fun x => len s x ≤ k
      have l := ih (b.filter p) (fun _ hx => u _ (mem_filter.mp hx).1)
        (fun _ hx => (mem_filter.mp hx).2)
      have r := upper_block (a:=b.filter (fun x => ¬p x)) s k (by
        intro x hx
        obtain ⟨e,f⟩ := mem_filter.mp hx
        have := v x e
        unfold p at f
        exact ⟨(u x e).1,(u x e).2,by omega⟩)
      rw [←sum_filter_add_sum_filter_not b p,sum_range_succ]
      linarith only [l,r]
  let K := ∑ x ∈ a, len s x
  have v := aux K a h (fun _ hx => single_le_sum (f:=len s) (fun _ _ => Nat.zero_le _) hx)
  linarith only [v,tree K]

/-- Every orbit has a tail minimum that meets all the growth tests. -/
theorem minimum (hn : 0<n) (t : ℕ) :
    ∃ u≥t, T^[u] n%2=1 ∧ ∀ s≥6, strong s (T^[u] n) := by
  classical
  have ex : ∃ x, ∃ u≥t, T^[u] n=x := ⟨_,t,le_rfl,rfl⟩
  obtain ⟨u,hu,e⟩ := Nat.find_spec ex
  let x := T^[u] n
  have p : 0<x := iter_pos hn _
  have least (j : ℕ) : x ≤ T^[j] x := by
    change T^[u] n≤T^[j] (T^[u] n)
    rw [←Function.iterate_add_apply]
    exact e.le.trans (Nat.find_min' ex ⟨j+u,by omega,rfl⟩)
  have odd : x%2=1 := by
    have w : x ≤ T x := least 1
    rcases Nat.mod_two_eq_zero_or_one x with v|v
    · have := two_T_even v
      omega
    · exact v
  refine ⟨u,hu,odd,?_⟩
  intro s hs
  change strong s x
  by_contra h
  obtain ⟨a,b⟩ := pair_bound hs (eligible h odd) h
  have c := least (len s x)
  have d := least (len s x+1)
  rw [Function.iterate_succ_apply'] at b d
  rcases Nat.mod_two_eq_zero_or_one (T^[len s x] x) with f|f
  · have := two_T_even f
    omega
  · have := two_T_odd f
    omega

theorem forced {b : ℕ} (hn : 0<n) (hb : 693≤b) (h : 2^b*n*3^oddCount T n t ≤ 2^t) :
    ∃ x : ℕ, x%2=1 ∧ (∀ s≥6, strong s x) ∧ 210≤multiplicity n t x := by
  obtain ⟨u,hu,o,g⟩ := minimum hn t
  exact ⟨_,o,g,coverage hn hu hb (h.trans (Nat.le_mul_of_pos_right _ (iter_pos hn _)))⟩

end Growth

end
end Collatz.P.S0224Aux

theorem Collatz.P.S0224 : Collatz.S.S0224 := by
  intro n t hn h
  obtain ⟨i,p,a,b,_,e,_⟩ := Collatz.P.S0224Aux.laps hn (le_refl 693)
    (h.le.trans (Nat.le_mul_of_pos_right _ (Collatz.iter_pos hn _)))
  exact ⟨i,i+p,by omega,by omega,e.symm⟩
