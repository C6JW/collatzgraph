import Collatz.S.S0225
import Collatz.P.S0224
import Collatz.P.S0223
import Collatz.P.S0166
import Collatz.Known.Sol.T004

/-!
# A parity barrier and gaps between points of infinite coefficient stopping time

Write x_i = T^[i] n and q_i = 3^(oddCount T n i)/2^i.

* `returns` detects failure of the barrier n q_t ≥ 2^(-b) after
  (4B+2)(log(B+1/4)+b log 2) previous visits to [1,B], at any
  return to that interval. It allows excursions of arbitrary height.
  Use the shift 4x+1, as in S0240, to charge *every* step.
* `threshold` gives an alternative barrier n q_t > 800000000.
  A divergent path stays above the S0166 verification range. Estimate
  the remaining potential of S0224 at level 28 with just a binomial
  sum. Delayed payments can be sent to longer prefixes, giving a
  contraction of the uniform harmonic bound. The resulting relative
  correction x_t/(n q_t) is less than 15/8 on the whole orbit.
* `Scales.transfer` assigns time intervals to gaps. Call a point good
  if its coefficient never drops below 1. Suppose n diverges. For
  every X>n such that [X,3X/2) misses all good points of this orbit,
  charge log(X/(X-1)) to an interval of that same orbit. At a gap
  we start at the last y below X, and jump to the last point with
  coefficient at most 3/2 relative to y. This point is good and
  the next jump can start no earlier than its landing time.
* In particular the missing scales have total logarithmic length
  at most 1879/3000. More strongly, their sum of
  (1+log₂ X)^b X^(-H) is bounded uniformly in n for 0 ≤ b < 1/2,
  with H the binary entropy at log₃ 2. See `Scales.exceptional`.
  Thus `Scales.window` replaces the fixed fractional safety margin of
  S0097 by o(X^H/(1+log₂ X)^b). The aggregate result gives an
  exact-factor version of the clean-scale test in S0098, requiring
  sufficiently many scales, in `Scales.criterion`.

These deductions use the finite path estimates in S0223 and S0224.
For related interval compression see rStation Collatz paper 28 v1.
Nikzad, Frinkle and Bagherzadeh (hexagon 2611.00033v1) report a
stronger numerical residue bound of 4/3 with finite records. The
only verification range used here is the kernel-checked S0166.
-/

namespace Collatz.P.S0225Aux
open Finset Real Loop S0224Aux
noncomputable section

variable {n t : ℕ}

/-! ## Finite detection, with gaps between visits allowed -/

def L (x : ℕ) : ℝ := 4*(x:ℝ)+1

lemma lp (x : ℕ) : 0<L x := by unfold L; positivity

/-- The shift by 1/4 gives the same relative gain at *both* parities. -/
theorem shift (x : ℕ) : 2*L (T x) = 3^(x%2)*(L x+1) := by
  unfold L
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · have e : 2*(T x:ℝ)=x := by exact_mod_cast two_T_even h
    rw [h,pow_zero]
    linarith
  · have e : 2*(T x:ℝ)=3*x+1 := by exact_mod_cast two_T_odd h
    rw [h,pow_one]
    linarith

def cost (x : ℕ) : ℝ := 1/(L x+1)
def spent (n t : ℕ) : ℝ := ∑ i ∈ range t, cost (T^[i] n)

lemma gain (x : ℕ) :
    log 3*(x%2:ℕ) + log (L x) + cost x ≤ log 2 + log (L (T x)) := by
  have a := lp x
  have b := lp (T x)
  have r := log_le_sub_one_of_pos (show 0<L x/(L x+1) by positivity)
  rw [log_div a.ne' (by positivity)] at r
  rw [← log_mul (by norm_num) b.ne',shift,log_mul (by positivity) (by positivity),log_pow]
  have w : cost x + L x/(L x+1) = 1 := by unfold cost;field_simp;ring
  linarith

theorem account (n t : ℕ) :
    log 3*oddCount T n t + log (L n) + spent n t ≤ t*log 2 + log (L (T^[t] n)) := by
  induction t with
  | zero => simp [oddCount,spent]
  | succ t ih =>
    unfold spent at ih ⊢
    rw [oddCount,Function.iterate_succ_apply',sum_range_succ]
    push_cast
    linarith only [gain (T^[t] n),ih]

def visitCount (n t B : ℕ) : ℕ := ((range t).filter fun i => T^[i] n≤B).card

lemma charged (n t B : ℕ) :
    (visitCount n t B:ℝ) / (4*B+2) ≤ spent n t := by
  let s := (range t).filter (fun i => T^[i] n≤B)
  calc
    _ = ∑ _i ∈ s, 1/(4*(B:ℝ)+2) := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]; rfl
    _ ≤ ∑ i ∈ s, cost (T^[i] n) := by
      apply sum_le_sum
      intro i hi
      unfold cost L
      apply one_div_le_one_div_of_le (by positivity)
      have u : (T^[i] n:ℝ) ≤ B := by exact_mod_cast (mem_filter.mp hi).2
      linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (by intros;unfold cost L;positivity)

/-- For any b, the displayed parity test must fail at a return to [1,B]
once the accumulated reciprocal cost reaches the stated budget. -/
theorem detect {B b : ℕ} (hn : 0<n) (v : T^[t] n≤B)
    (h : log (L B/4) + b*log 2 ≤ spent n t) :
    2^b*n*3^oddCount T n t < 2^t := by
  have np : (0:ℝ)<n := by positivity
  have u : log (4*n:ℝ) < log (L n) :=
    log_lt_log (by positivity) (by unfold L;linarith)
  have w : log (L (T^[t] n)) ≤ log (L B) := by
    apply log_le_log (lp _)
    unfold L
    gcongr
  rw [log_mul (by norm_num) np.ne'] at u
  rw [log_div (lp _).ne' (by norm_num)] at h
  suffices (2:ℝ)^b*n*3^oddCount T n t < 2^t by exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) np.ne',
    log_pow,log_pow,log_pow]
  linarith only [account n t,u,w,h]

theorem returns {B b : ℕ} (hn : 0<n) (v : T^[t] n≤B)
    (h : (4*B+2:ℝ)*(log (L B/4) + b*log 2) ≤ visitCount n t B) :
    2^b*n*3^oddCount T n t < 2^t :=
  detect hn v (le_trans ((le_div_iff₀' (by positivity)).mpr h) (charged n t B))

theorem finite {B b : ℕ} (hn : 0<n) (v : ∀ i≤t, T^[i] n≤B)
    (h : (4*B+2:ℝ)*(log (L B/4) + b*log 2) ≤ t) :
    2^b*n*3^oddCount T n t < 2^t := by
  have e : visitCount n t B = t := by
    unfold visitCount
    rw [filter_true_of_mem fun i hi => v i (mem_range.mp hi).le,card_range]
  exact returns hn (v _ le_rfl) (e.symm ▸ h : (4*B+2:ℝ)*(log (L B/4)+b*log 2) ≤ visitCount n t B)

theorem crosses (hn : 0<n) (h : BoundedOrbit n) (b : ℕ) :
    ∃ t, 2^b*n*3^oddCount T n t < 2^t := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨t,ht⟩ := exists_nat_gt ((4*B+2:ℝ)*(log (L B/4)+b*log 2))
  exact ⟨t,finite hn (fun i _ => hB i) ht.le⟩

theorem unbounded_iff (n : ℕ) :
    (∀ B : ℕ, ∃ j, B < T^[j] n) ↔ ¬BoundedOrbit n := by
  unfold BoundedOrbit
  simp only [not_exists,not_forall,not_le]

lemma distinct (hu : ¬BoundedOrbit n) : Function.Injective (fun i => T^[i] n) := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (hu (bounded_of_repeat n i j h e)).elim
  · exact h
  · exact (hu (bounded_of_repeat n j i h e.symm)).elim

theorem high (hn : 0<n) (hu : ¬BoundedOrbit n) (i : ℕ) :
    1500000000 < T^[i] n := by
  by_contra! v
  obtain ⟨j,e⟩ := S0166 _ (iter_pos hn i) v
  rw [← Function.iterate_add_apply] at e
  have w : T^[2+(j+i)] n = T^[j+i] n := by rw [Function.iterate_add_apply,e];rfl
  have : 2+(j+i) = j+i := distinct hu w
  omega

theorem base (hn : 0<n) (hu : ¬BoundedOrbit n) (t : ℕ) : 2^t ≤ 2^693*n*3^oddCount T n t := by
  have x : 2^t < 16*n*3^oddCount T n t := by
    by_contra! h
    obtain ⟨i,j,hij,_,e⟩ := certificate hn h
    exact hu (bounded_of_repeat n i j hij e)
  have p (k : ℕ) (h : 4≤k) : 16≤2^k := Nat.pow_le_pow_right (by decide : 0<2) h
  exact x.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (p 693 (by decide))))

/-! ## The potential left after 28 levels of the parity tree

Count with a binomial sum over weights, avoiding expansion of residue classes. -/

lemma both (f : ℝ → ℝ) (x k : ℕ) :
    f (z x (k+1))+f (z (2^k+x) (k+1)) =
    f (z x k/2)+f (3*z x k/2) := by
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

lemma halve (f : ℝ → ℝ) {k : ℕ} (hk : 1≤k) :
    total f (k+1) = total (fun y => (f (y/2)+f (3*y/2))/2) k := by
  let g := fun y => (f (y/2)+f (3*y/2))/2
  have v (r : ℕ) (_ : r ∈ range (2^k)) :
      value f (k+1) r + value f (k+1) (2^k+r) = value g k r * 2 := by
    have a : 2 ∣ 2^k := pow_dvd_pow 2 hk
    have b : (2^k+r)%2 = r%2 := by omega
    unfold value g
    rw [b]
    by_cases h : r%2=1
    · simp only [ite_eq_left h,both];ring
    · simp [h]
  have w := sum_congr rfl v
  rw [sum_add_distrib,←sum_mul] at w
  unfold total
  rw [pow_succ (2:ℕ),mul_two,sum_range_add,w,pow_succ (2:ℝ)]
  unfold g
  ring

lemma pascal (k : ℕ) (f : ℕ → ℝ) :
    ∑ h ∈ range (k+2), ((k+1).choose h:ℝ)*f h =
    ∑ h ∈ range (k+1), (k.choose h:ℝ)*(f h+f (h+1)) := by
  rw [sum_range_succ' _ (k+1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add,add_mul,sum_add_distrib,Nat.choose_zero_right,Nat.succ_eq_add_one,
    Nat.cast_one,one_mul]
  have e : (∑ h ∈ range (k+1), (k.choose (h+1):ℝ)*f (h+1)) + f 0 =
      ∑ h ∈ range (k+1), (k.choose h:ℝ)*f h := by
    have w := sum_range_succ' (fun h => (k.choose h:ℝ)*f h) (k+1)
    rw [sum_range_succ _ (k+1)] at w
    simpa using w.symm
  simp only [mul_add,sum_add_distrib]
  linarith only [e]

lemma levels (f : ℝ → ℝ) (k : ℕ) :
    total f (k+1) = (∑ h ∈ range (k+1), (k.choose h:ℝ)*f (10*3^h/2^k))/2^(k+1) := by
  induction k generalizing f with
  | zero =>
    norm_num [total,value,z,oddCount,sum_range_succ]
  | succ k ih =>
    rw [halve f (by omega),ih,pascal (k:=k) (f:=fun h => f (10*3^h/2^(k+1)))]
    have e (h : ℕ) :
        ((k.choose h:ℝ)*((f (10*3^h/2^k/2)+f (3*(10*3^h/2^k)/2))/2)) =
        (k.choose h:ℝ)*(f (10*3^h/2^(k+1))+f (10*3^(h+1)/2^(k+1)))/2 := by
      rw [pow_succ (2:ℝ) k,pow_succ (3:ℝ) h]
      ring_nf
    rw [sum_congr rfl (fun h _ => e h),←sum_div,pow_succ (2:ℝ) (k+1)]
    ring

def cap (h : ℕ) : ℝ :=
  if h<15 then 9/2*(10*3^h/2^27) else
    7*(2303/1000 + h*(1099/1000) - 27*(693/1000))+3/2+3/(10*3^h/2^27)

lemma major (h : ℕ) : F (10*3^h/2^27) ≤ cap h := by
  have w := branches (by positivity : (0:ℝ) < 10*3^h/2^27)
  unfold cap
  split
  · exact w.1
  refine w.2.trans ?_
  unfold curve
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_pow,log_ten_eq]
  push_cast
  have a := mul_le_mul_of_nonneg_left (show log 3≤1099/1000 by linarith [log_three_lt_d9])
    (show 0≤(h:ℝ) by positivity)
  linarith only [a,log_two_gt_d9,log_two_lt_d9,log_five_lt_d9]

set_option maxHeartbeats 2000000 in
lemma residual : (∑ h ∈ range 28, ((27:ℕ).choose h:ℝ)*cap h) ≤ 5/2 * 2^28 := by
  have e (h : ℕ) (v : h ∈ range 28) :
      ((27:ℕ).choose h:ℝ)*cap h =
      ((((27:ℕ).factorial / (h.factorial*(27-h).factorial)):ℕ):ℝ)*cap h := by
    have := mem_range.mp v
    rw [Nat.choose_eq_factorial_div_factorial (by omega)]
  rw [sum_congr rfl e]
  norm_num [sum_range_succ,cap,Nat.factorial]

theorem remainder28 : total F 28 ≤ 5/2 := by
  rw [levels F 27]
  apply (div_le_iff₀ (by positivity)).mpr
  exact (sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (major h) (by positivity)).trans residual

/-! ## Charging the entire infinite path

Never truncate a delayed payment at the right endpoint. We pay for
a longer prefix using the pre-existing uniform finite bound, then
iterate the improvement. -/

lemma tail_charge {s : Finset ℕ} (a : ∀ x ∈ s, large x) (d : ∀ x ∈ s, 28≤delay x)
    (K : ℕ) (u : ∀ x ∈ s, delay x<28+K) :
    ∑ x ∈ s, due x + 7/12*total F (28+K) ≤ 7/12*total F 28 := by
  classical
  induction K generalizing s with
  | zero =>
    have e : s=∅ := eq_empty_of_forall_notMem (fun x hx => (d x hx).not_gt (u x hx))
    simp [e]
  | succ k ih =>
    let p := fun x => delay x<28+k
    have l := ih (s:=s.filter p) (fun x hx => a x (mem_filter.mp hx).1)
      (fun x hx => d x (mem_filter.mp hx).1) (fun x hx => (mem_filter.mp hx).2)
    let t := s.filter (fun x => ¬p x)
    have e (x) (h : x ∈ t) : delay x = 28+k := by
      have := u x (mem_filter.mp h).1
      have w : ¬delay x<28+k := (mem_filter.mp h).2
      omega
    have g (x) (h : x ∈ t) : admissible x (28+k) := by
      have w := a x (mem_filter.mp h).1
      obtain ⟨_,v,b⟩ := shell_bounds x w.1
      rw [←e x h]
      exact ⟨v,b,w.2⟩
    have r : ∑ x ∈ t, due x ≤ 7/12*total G (28+k) := by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (shell (by omega) g)
      intro x hx
      rw [due,e x hx]
    rw [←sum_filter_add_sum_filter_not s p,Nat.add_succ]
    change _ + (∑ x ∈ t, due x) + _ ≤ _
    linarith only [l,r,budget (show 1≤28+k by omega)]

lemma distant {s : Finset ℕ} (hn : 0<n) (hu : ¬BoundedOrbit n)
    (h : ∀ i ∈ s, large (T^[i] n)) : ∑ i ∈ s, due (T^[i] n) ≤ 35/24 := by
  let r := s.image (fun i => T^[i] n)
  have a (x) (hx : x ∈ r) : large x ∧ 28≤delay x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine ⟨h _ hi, Nat.le_log_of_pow_le (by decide) ?_⟩
    have := high hn hu i
    norm_num
    omega
  let K := ∑ x ∈ r, delay x
  have w := tail_charge (s:=r) (fun x hx => (a x hx).1) (fun x hx => (a x hx).2) K
    (fun x hx => by
      have : delay x≤K := single_le_sum (f:=delay) (fun _ _ => Nat.zero_le _) hx
      omega)
  rw [←sum_image (f:=due) (distinct hu).injOn]
  change (∑ x ∈ r, due x) ≤ _
  linarith only [w,ft (28+K),remainder28]

lemma delayed {s : Finset ℕ} (hn : 0<n) (hu : ¬BoundedOrbit n)
    (h : ∀ i ∈ s, large (T^[i] n)) (u : ∀ i ∈ s, clock n i<t) :
    mass n s ≤ 35/24 + mass n (range t)/6 := by
  have v := distant hn hu h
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

lemma compare_high {x : ℕ} (h : 1500000000<x) :
    1/(x:ℝ) + 1/(x:ℝ) ≤ 267/200*fee x + 1/(T x:ℝ) := by
  have a : 0<(x:ℝ) := by positivity
  have b : 0<(T x:ℝ) := by exact_mod_cast T_pos (by omega : 0<x)
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · have u : 2*(T x:ℝ)=x := by exact_mod_cast two_T_even e
    simp [fee,e]
    field_simp
    linarith
  · have u : 2*(T x:ℝ)=3*x+1 := by exact_mod_cast two_T_odd e
    have v : (200:ℝ) ≤ x := by exact_mod_cast (show 200≤x by omega)
    simp [fee,e]
    field_simp
    linarith

lemma total_high (hn : 0<n) (hu : ¬BoundedOrbit n) (t : ℕ) :
    mass n (range t) + 1/(n:ℝ) ≤ 267/200*H n t + 1/(T^[t] n:ℝ) := by
  induction t with
  | zero => simp [mass,H,odds]
  | succ t ih =>
    have x := compare_high (high hn hu t)
    rw [H_step,Function.iterate_succ_apply']
    unfold mass at ih ⊢
    rw [sum_range_succ]
    linarith

lemma update (hn : 0<n) (hu : ¬BoundedOrbit n) {C : ℝ} (bound : ∀ i, H n i ≤ C)
    (t : ℕ) : H n t ≤ 35/24+2/1500000000 + 267/1200*C := by
  let p := fun i => T^[i] n%3=0
  let a := odds n t
  let s := a.filter (fun i => ¬p i)
  let M := (∑ i ∈ s, clock n i)+1
  have v (i : ℕ) : 1500000000 ≤ T^[i] n := (high hn hu i).le
  have f : mass n (a.filter p) ≤ 1/1500000000 := by
    have u := at_most_one (s:=a.filter p) (by decide) (fun i _ => v i)
      (fun _ hi _ hj l => three_free (mem_filter.mp (mem_filter.mp hi).1).2 l (mem_filter.mp hj).2)
    norm_num at u
    exact u
  have w (i) (hi : i ∈ s) : large (T^[i] n) :=
    ⟨(show 6≤1500000000 by decide).trans (v i),
      (mem_filter.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩
  have d := delayed (t:=M) hn hu w (fun i hi =>
    Nat.lt_succ_of_le (single_le_sum (f:=clock n) (fun _ _ => Nat.zero_le _) hi))
  have e : 1/(T^[M] n:ℝ) ≤ 1/1500000000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast v M)
  have split : H n t = mass n (a.filter p)+mass n s :=
    (sum_filter_add_sum_filter_not a p (fun i => 1/(T^[i] n:ℝ))).symm
  linarith only [split,d,f,e,total_high hn hu M,bound M,show 0≤1/(n:ℝ) by positivity]

theorem harmonic_high (hn : 0<n) (hu : ¬BoundedOrbit n) (t : ℕ) :
    H n t ≤ 1879/1000 := by
  have u (i : ℕ) : H n i ≤ 377/46 := harmonic hn
    (fun _ _ l _ e => l.ne (distinct hu e))
    (fun j _ => lt_trans (by decide) (high hn hu j))
  have w := update hn hu (update hn hu (update hn hu (update hn hu (update hn hu
    (update hn hu u))))) t
  linarith only [w]

theorem correction (hn : 0<n) (hu : ¬BoundedOrbit n) (t : ℕ) :
    8*2^t*T^[t] n < 15*n*3^oddCount T n t := by
  have a : (0:ℝ)<n := by positivity
  have b : (0:ℝ)<T^[t] n := by exact_mod_cast iter_pos hn _
  have r := log_le_sub_one_of_pos (show (0:ℝ) < 2^4/15 by norm_num)
  rw [log_div (by norm_num) (by norm_num),log_pow] at r
  suffices 8*(2:ℝ)^t*T^[t] n < 15*n*3^oddCount T n t by exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) b.ne',log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) a.ne',
    show (8:ℝ)=2^3 by norm_num,log_pow,log_pow,log_pow]
  push_cast at r ⊢
  linarith only [log_residue hn t,harmonic_high hn hu t,r,log_two_gt_d9]

theorem threshold (hn : 0<n) :
    ¬BoundedOrbit n ↔ ∀ t, 800000000 * 2^t < n*3^oddCount T n t := by
  constructor
  · intro hu t
    have v := Nat.mul_le_mul_left (8*2^t) (high hn hu t).le
    linarith only [correction hn hu t,v]
  · intro w e
    obtain ⟨t,ht⟩ := crosses hn e 0
    rw [pow_zero,one_mul] at ht
    exact ht.not_ge ((Nat.le_mul_of_pos_left _ (by decide : 0<800000000)).trans (w t).le)

/-! ## Which scales can miss a point with infinite coefficient stopping time?

An exception to the *exact* factor 3/2 costs logarithmic length. We
assign disjoint time intervals to all the gaps and transfer weighted
reciprocal estimates from the path to the missing integer scales. -/

namespace Scales

def good (x : ℕ) : Prop := ∀ k, 2^k ≤ 3^oddCount T x k
def miss (n X : ℕ) : Prop :=
  ∀ i, X ≤ T^[i] n → 2*T^[i] n < 3*X → ¬good (T^[i] n)

lemma remains (hu : ¬BoundedOrbit n) (t : ℕ) : ¬BoundedOrbit (T^[t] n) := by
  rintro ⟨B,hB⟩
  obtain ⟨m,w⟩ := eventually_ge n hu (B+1)
  have v := hB m
  rw [← Function.iterate_add_apply] at v
  exact (w (m+t) (by omega)).not_gt (Nat.lt_succ_of_le v)

lemma miss_tail {X : ℕ} (h : miss n X) (t : ℕ) : miss (T^[t] n) X := by
  intro i
  rw [←Function.iterate_add_apply]
  exact h _

lemma last {P : ℕ → Prop} {i : ℕ} (p : P i) (q : ∃ B, ∀ k, B≤k → ¬P k) :
    ∃ j, i≤j ∧ P j ∧ ∀ k, j<k → ¬P k := by
  classical
  obtain ⟨B,hB⟩ := q
  have v : i<B := lt_of_not_ge (fun l => hB i l p)
  let s := (range B).filter P
  have w : i ∈ s := mem_filter.mpr ⟨mem_range.mpr v,p⟩
  have h : s.Nonempty := ⟨i,w⟩
  refine ⟨s.max' h,le_max' s i w,(mem_filter.mp (max'_mem s h)).2,?_⟩
  intro k hk a
  have u : k<B := lt_of_not_ge (fun l => hB k l a)
  exact hk.not_ge (le_max' s k (mem_filter.mpr ⟨mem_range.mpr u,a⟩))

lemma exit {X : ℕ} (hu : ¬BoundedOrbit n) (h : n<X) :
    ∃ i, T^[i] n < X ∧ ∀ j, 0<j → X≤T^[j] (T^[i] n) := by
  obtain ⟨K,e⟩ := eventually_ge n hu X
  obtain ⟨i,_,v,w⟩ := last (P:=fun i => T^[i] n<X) (i:=0) h
    ⟨K,fun k hk => (e _ hk).not_gt⟩
  refine ⟨i,v,fun j hj => ?_⟩
  rw [←Function.iterate_add_apply]
  exact le_of_not_gt (w _ (by omega))

def small (y j : ℕ) : Prop := 2*3^oddCount T y j ≤ 3*2^j

lemma height (hn : 0<n) (hu : ¬BoundedOrbit n) (p : small n t) :
    T^[t] n < 3*n := by
  have w := correction hn hu t
  unfold small at p
  apply Nat.lt_of_mul_lt_mul_left (a:=8*2^t)
  linarith only [w,Nat.mul_le_mul_left n p,show 0<(2:ℕ)^t*n by positivity]

/-- Jump to the last index whose coefficient is at most 3/2.
It is at least one and its suffix never goes below unit coefficient. -/
theorem gate (hn : 0<n) (hu : ¬BoundedOrbit n) :
    ∃ k, 0<k ∧ small n k ∧ good (T^[k] n) := by
  have w : small n 1 := by
    rcases Nat.mod_two_eq_zero_or_one n with h|h <;> norm_num [small,oddCount,h]
  obtain ⟨K,e⟩ := eventually_ge n hu (3*n)
  obtain ⟨k,hk,p,q⟩ := last w ⟨K,fun j hj r => (e j hj).not_gt (height hn hu r)⟩
  refine ⟨k,hk,p,?_⟩
  intro j
  by_contra! b
  have a : 0<j := by
    by_contra! z
    simp [Nat.eq_zero_of_le_zero z,oddCount] at b
  apply q (k+j) (by omega)
  unfold small at *
  rw [oddCount_add,pow_add,pow_add,←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul p b.le

lemma interval {B : ℕ} (hn : 0<n) (p : small n t) (v : 3*B≤2*T^[t] n)
    (h : n≤B) : log (B:ℝ) - log n ≤ H n t/3 := by
  have xp : (0:ℝ)<T^[t] n := by exact_mod_cast iter_pos hn _
  have bp : (0:ℝ)<B := by exact_mod_cast hn.trans_le h
  have a : (2:ℝ)*3^oddCount T n t ≤ 3*2^t := by unfold small at p; exact_mod_cast p
  have b : (3:ℝ)*B ≤ 2*T^[t] n := by exact_mod_cast v
  have u := log_le_log (by positivity) a
  have r := log_le_log (by positivity) b
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_pow] at u
  rw [log_mul (by norm_num) bp.ne',log_mul (by norm_num) xp.ne'] at r
  linarith only [log_residue hn t,u,r]

def toll (X : ℕ) := log (X:ℝ) - log ((X-1:ℕ):ℝ)

lemma ge {X : ℕ} (h : 1<X) : 1/(X:ℝ) ≤ toll X := by
  have a : (0:ℝ)<X := by positivity
  have b : (0:ℝ)<(X-1:ℕ) := by exact_mod_cast (by omega : 0<X-1)
  have u := log_le_sub_one_of_pos (div_pos b a)
  rw [log_div b.ne' a.ne'] at u
  have e : ((X-1:ℕ):ℝ)/X + 1/X = 1 := by
    rw [← add_div,Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel,div_self a.ne']
  unfold toll
  linarith

lemma toll_sum {y B : ℕ} (h : y≤B) :
    ∑ X ∈ Ico (y+1) (B+1), toll X = log (B:ℝ)-log y := by
  rw [← sum_Ico_add' toll y B 1]
  simpa [toll] using sum_Ico_sub (fun x : ℕ => log (x:ℝ)) h

structure Regular (W : ℕ → ℝ) (D : ℝ) : Prop where
  dp : 0≤D
  wp : ∀ x, 0<x → 0≤W x
  mono : ∀ x y, 0<x → x≤y → W x ≤ W y
  dbl : ∀ x, 0<x → W (2*x) ≤ D*W x

def work (W : ℕ → ℝ) (y k : ℕ) :=
  ∑ j ∈ range k, W (T^[j] y) * fee (T^[j] y)

variable {W : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}

lemma work_add (W : ℕ → ℝ) (n j k : ℕ) :
    work W n (j+k) = work W n j + work W (T^[j] n) k := by
  unfold work
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [add_comm j,Function.iterate_add_apply]

lemma work_pos (r : Regular W D) (hn : 0<n) (t : ℕ) : 0≤work W n t := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (r.wp _ (iter_pos hn _)) (by unfold fee;split <;> positivity)

lemma work_le (r : Regular W D) (hn : 0<n) (m : ∀ i, n≤T^[i] n) (t : ℕ) :
    W n*H n t ≤ work W n t := by
  unfold H mass odds work
  rw [sum_filter,mul_sum]
  apply sum_le_sum
  intro i _
  unfold fee
  split
  · exact mul_le_mul_of_nonneg_right (r.mono _ _ hn (m _)) (by positivity)
  · simp

lemma group (r : Regular W D) (hn : 0<n) (hu : ¬BoundedOrbit n)
    (m : ∀ i, n≤T^[i] n) (p : small n t)
    (a : ∀ X ∈ s, n<X ∧ 3*X≤2*T^[t] n) :
    ∑ X ∈ s, W X*toll X ≤ D/3*work W n t := by
  rcases s.eq_empty_or_nonempty with e|e
  · rw [e,sum_empty]
    exact mul_nonneg (div_nonneg r.dp (by norm_num)) (work_pos r hn _)
  let B := s.max' e
  have b := a B (max'_mem s e)
  have v : B≤2*n := by have := height hn hu p; omega
  have sub : s ⊆ Ico (n+1) (B+1) := fun X hx =>
    mem_Ico.mpr ⟨(a X hx).1,Nat.lt_succ_of_le (le_max' s X hx)⟩
  have d := mul_nonneg r.dp (r.wp n hn)
  have pos (X) (hx : X ∈ Ico (n+1) (B+1)) : 0≤toll X :=
    (show 0≤1/(X:ℝ) by positivity).trans (ge (by have := (mem_Ico.mp hx).1;omega))
  calc
    _ ≤ ∑ X ∈ s, D*W n*toll X := by
      apply sum_le_sum
      intro X hx
      exact mul_le_mul_of_nonneg_right
        ((r.mono _ _ (hn.trans (a X hx).1) ((le_max' s _ hx).trans v)).trans (r.dbl n hn))
        (pos X (sub hx))
    _ ≤ ∑ X ∈ Ico (n+1) (B+1), D*W n*toll X :=
      sum_le_sum_of_subset_of_nonneg sub (fun X hx _ => mul_nonneg d (pos X hx))
    _ = D*W n*(log (B:ℝ)-log n) := by rw [← mul_sum,toll_sum b.1.le]
    _ ≤ D*W n*(H n t/3) :=
      mul_le_mul_of_nonneg_left (interval hn p b.2 b.1.le) d
    _ = D/3*(W n*H n t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (work_le r hn m _) (div_nonneg r.dp (by norm_num))

/-- For a least remaining scale A, start at the last y below A. The
jump from y to z covers all remaining gaps up to z. Recurse on z,
with no overlap of the paid time intervals. -/
theorem transfer (r : Regular W D) (hn : 0<n) (hu : ¬BoundedOrbit n)
    (a : ∀ X ∈ s, n<X ∧ miss n X) :
    ∃ N, ∑ X ∈ s, W X*toll X ≤ D/3*work W n N := by
  classical
  induction s using Finset.strongInductionOn generalizing n with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|e
    · exact ⟨0,by simp [e,work]⟩
    let A := s.min' e
    have ha : A ∈ s := min'_mem s e
    obtain ⟨i,hi,f⟩ := exit hu (a A ha).1
    let y := T^[i] n
    have hy : 0<y := iter_pos hn _
    have uy := remains hu i
    obtain ⟨k,hk,p,g⟩ := gate hy uy
    let z := T^[k] y
    have az : A≤z := f k hk
    let q := fun X => X≤z
    let b := s.filter (fun X => ¬q X)
    have sub : b ⊂ s := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨A,ha,fun w => (mem_filter.mp w).2 az⟩
    have u (X) (hx : X ∈ b) : z<X ∧ miss z X := by
      obtain ⟨w,v⟩ := mem_filter.mp hx
      exact ⟨lt_of_not_ge v,miss_tail (miss_tail (a X w).2 i) k⟩
    obtain ⟨N,v⟩ := ih b sub (iter_pos hy k) (remains uy k) u
    have m (j : ℕ) : y≤T^[j] y := by
      rcases Nat.eq_zero_or_pos j with h|h
      · simp [h]
      exact hi.le.trans (f j h)
    have c (X) (hx : X ∈ s.filter q) : y<X ∧ 3*X≤2*T^[k] y := by
      obtain ⟨w,v⟩ := mem_filter.mp hx
      refine ⟨hi.trans_le (min'_le s X w),le_of_not_gt ?_⟩
      intro u
      exact miss_tail (a X w).2 i k v u g
    have w := group r hy uy m p c
    refine ⟨i+(k+N),?_⟩
    rw [←sum_filter_add_sum_filter_not s q,work_add,work_add,mul_add,mul_add]
    exact le_trans (add_le_add w v)
      (le_add_of_nonneg_left (mul_nonneg (div_nonneg r.dp (by norm_num)) (work_pos r hn i)))

lemma flat : Regular (fun _ => 1) 1 where
  dp := by norm_num
  wp := by intros;norm_num
  mono := by intros;exact le_rfl
  dbl := by intros;norm_num

theorem logarithmic (hn : 0<n) (hu : ¬BoundedOrbit n)
    (a : ∀ X ∈ s, n<X ∧ miss n X) : ∑ X ∈ s, toll X ≤ 1879/3000 := by
  obtain ⟨N,v⟩ := transfer flat hn hu a
  have e : work (fun _ => 1) n N = H n N := by
    unfold work H odds mass
    rw [sum_filter]
    simp [fee]
  rw [e] at v
  simp only [one_mul] at v
  linarith only [v,harmonic_high hn hu N]

open S0223Aux.Critical (entropy entropy_lt_one entropy_pos critical)

def weight (b : ℝ) (x : ℕ) : ℝ := (1+logb 2 (x:ℝ))^b*(x:ℝ)^(1-entropy)
def term (b : ℝ) (x : ℕ) : ℝ := (1+logb 2 (x:ℝ))^b*(x:ℝ)^(-entropy)

lemma log2_pos {x : ℕ} (hx : 0<x) : 0≤logb 2 (x:ℝ) :=
  logb_nonneg (by norm_num) (by exact_mod_cast (show 1≤x from hx))

lemma wp (b : ℝ) (x : ℕ) (hx : 0<x) : 0 ≤ weight b x :=
  mul_nonneg (rpow_nonneg (by linarith [log2_pos hx]) _) (by positivity)

lemma regular {b : ℝ} (hb : 0≤b) (hb' : b<1/2) : Regular (weight b) 4 where
  dp := by norm_num
  wp := wp b
  mono := by
    intro x y hx h
    have hy := hx.trans_le h
    have xy : (x:ℝ)≤y := by exact_mod_cast h
    have e := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) xy
    exact mul_le_mul
      (rpow_le_rpow (by linarith [log2_pos hx]) (add_le_add_right e 1) hb)
      (rpow_le_rpow (by positivity) xy (sub_nonneg.mpr entropy_lt_one.le)) (by positivity)
      (rpow_nonneg (by linarith [log2_pos hy]) _)
  dbl := by
    intro x hx
    unfold weight
    push_cast
    have a := log2_pos hx
    have u : (1+logb 2 (2*(x:ℝ)))^b ≤ 2*(1+logb 2 (x:ℝ))^b := by
      rw [logb_mul (by norm_num) (by positivity),logb_self_eq_one (by norm_num)]
      have t : (2:ℝ)^b ≤ 2 := by
        simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show b≤1 by linarith)
      calc
        _ ≤ (2*(1+logb 2 (x:ℝ)))^b := rpow_le_rpow (by linarith) (by linarith) hb
        _ ≤ _ := by
          rw [mul_rpow (by norm_num) (by linarith)]
          exact mul_le_mul_of_nonneg_right t (rpow_nonneg (by linarith) _)
    have v : (2*(x:ℝ))^(1-entropy) ≤ 2*(x:ℝ)^(1-entropy) := by
      rw [mul_rpow (by norm_num) (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
        (show 1-entropy≤1 by linarith [entropy_pos])
    refine le_trans (mul_le_mul u v (by positivity)
      (mul_nonneg (by norm_num) (rpow_nonneg (by linarith) _))) ?_
    exact le_of_eq (by ring)

lemma term_eq (b : ℝ) {x : ℕ} (hx : 0<x) : term b x = weight b x*(1/x) := by
  have a : (0:ℝ)<x := by positivity
  unfold term weight
  rw [mul_assoc,mul_one_div,←rpow_sub_one a.ne',show 1-entropy-1 = -entropy by ring]

/-- The exceptional scales have a uniformly bounded sum at the binary
entropy exponent, including any logarithmic gain below 1/2. An
exception here need only be missing from this particular orbit. -/
theorem exceptional (b : ℝ) (hb : 0≤b) (hb' : b<1/2) :
    ∃ C : ℝ, ∀ (n : ℕ), 0<n → ¬BoundedOrbit n →
      ∀ s : Finset ℕ, (∀ X ∈ s, n<X ∧ miss n X) →
      ∑ X ∈ s, term b X ≤ C := by
  obtain ⟨C,e⟩ := critical b hb'
  refine ⟨4/3*C,?_⟩
  intro n hn hu s a
  obtain ⟨N,v⟩ := transfer (regular hb hb') hn hu a
  have h : S0223Aux.SimplePath n N := fun _ _ l _ u => l.ne (distinct hu u)
  have w : work (weight b) n N ≤ C := by
    refine le_trans ?_ (e n N h (fun i _ => iter_pos hn i))
    unfold work
    apply sum_le_sum
    intro i _
    change _ ≤ term b (T^[i] n)
    rw [term_eq b (iter_pos hn i)]
    apply mul_le_mul_of_nonneg_left _ (wp _ _ (iter_pos hn i))
    unfold fee
    split <;> first | exact le_rfl | positivity
  refine le_trans ?_ (v.trans (mul_le_mul_of_nonneg_left w (by norm_num)))
  apply sum_le_sum
  intro X hx
  have p := hn.trans (a X hx).1
  rw [term_eq b p]
  exact mul_le_mul_of_nonneg_left (ge ((show 1≤n from hn).trans_lt (a X hx).1)) (wp _ _ p)

def clean (X : ℕ) : Prop :=
  ∀ m, X ≤ m → 2*m < 3*X → ∃ k, 3^oddCount T m k < 2^k

lemma absent {X : ℕ} (h : clean X) (n : ℕ) : miss n X := by
  intro i a b g
  obtain ⟨k,v⟩ := h _ a b
  exact v.not_ge (g k)

theorem explicit_test (hn : 0<n) (h : ∀ X ∈ s, n<X ∧ clean X)
    (w : 1879/3000 < ∑ X ∈ s, toll X) : BoundedOrbit n := by
  by_contra hu
  exact w.not_ge (logarithmic hn hu (fun X hx => ⟨(h _ hx).1,absent (h _ hx).2 _⟩))

lemma lower {b : ℝ} (hb : 0≤b) {x : ℕ} (hx : 0<x) :
    log ((x+1:ℕ):ℝ) - log x ≤ term b x := by
  have a : (0:ℝ)<x := by positivity
  have u := log_le_sub_one_of_pos (show (0:ℝ)<((x+1:ℕ):ℝ)/x by positivity)
  rw [log_div (by positivity) a.ne'] at u
  have e : ((x+1:ℕ):ℝ)/x - 1 = 1/(x:ℝ) := by
    push_cast
    field_simp
    ring
  rw [e] at u
  have w : 1 ≤ weight b x := one_le_mul_of_one_le_of_one_le
    (one_le_rpow (by linarith [log2_pos hx]) hb)
    (one_le_rpow (by exact_mod_cast (show 1≤x from hx)) (sub_nonneg.mpr entropy_lt_one.le))
  rw [term_eq b hx]
  exact u.trans (le_mul_of_one_le_left (by positivity) w)

/-- Exact-ratio parity-only criterion for absence of divergent orbits.
The test permits a sparse collection of scales, even with finite
logarithmic measure. -/
theorem criterion (b : ℝ) (hb : 0≤b) (hb' : b<1/2) :
    (∀ n : ℕ, 0<n → BoundedOrbit n) ↔
      ∀ (A : ℕ) (B : ℝ), ∃ s : Finset ℕ, (∀ X ∈ s, A<X ∧ clean X) ∧
        B < ∑ X ∈ s, term b X := by
  constructor
  · intro h A B
    let M := A+1
    obtain ⟨L,w⟩ := exists_nat_gt (exp (B+log M))
    let K := max M L
    have v : M≤K := le_max_left _ _
    have d : exp (B+log M)<K := w.trans_le (by exact_mod_cast (show L≤K from le_max_right _ _))
    refine ⟨Ico M K,?_,?_⟩
    · intro X hx
      have u : A<X := (mem_Ico.mp hx).1
      refine ⟨u,?_⟩
      intro m t _
      have p : 0<m := by omega
      obtain ⟨k,hk⟩ := crosses p (h m p) 0
      rw [pow_zero,one_mul] at hk
      exact ⟨k,lt_of_le_of_lt (Nat.le_mul_of_pos_left _ p) hk⟩
    · have r := log_lt_log (exp_pos _) d
      rw [log_exp] at r
      have u := sum_Ico_sub (fun x : ℕ => log (x:ℝ)) v
      rw [← lt_sub_iff_add_lt,←u] at r
      exact r.trans_le (sum_le_sum fun i hi =>
        lower hb (lt_of_lt_of_le (Nat.succ_pos A) (mem_Ico.mp hi).1))
  · intro h n hn
    by_contra hu
    obtain ⟨C,e⟩ := exceptional b hb hb'
    obtain ⟨s,v,w⟩ := h n C
    exact w.not_ge (e n hn hu s (fun X hx => ⟨(v _ hx).1,absent (v _ hx).2 _⟩))

/-- Absolute summability for arbitrary finite subfamilies also gives a
small tail, without any decision procedure for membership in a gap. -/
lemma tail (hn : 0<n) (hu : ¬BoundedOrbit n) {b ε : ℝ} (hb : 0≤b)
    (hb' : b<1/2) (he : 0<ε) :
    ∃ A, ∀ s : Finset ℕ, (∀ X ∈ s, A<X ∧ miss n X) → ∑ X ∈ s, term b X < ε := by
  classical
  obtain ⟨C,w⟩ := exceptional b hb hb'
  let R : Set ℝ := {x | ∃ s : Finset ℕ, (∀ X ∈ s, n<X ∧ miss n X) ∧ x=∑ X ∈ s, term b X}
  have non : R.Nonempty := ⟨0,∅,by simp⟩
  have u : BddAbove R := ⟨C,by rintro _ ⟨s,a,rfl⟩;exact w n hn hu s a⟩
  obtain ⟨_,⟨s,a,rfl⟩,v⟩ := exists_lt_of_lt_csSup non
    (show sSup R - ε < sSup R by linarith)
  let A := n + ∑ X ∈ s, X
  have h (X) (hx : X ∈ s) : X≤A :=
    (single_le_sum (f:=fun x => x) (fun _ _ => Nat.zero_le _) hx).trans (Nat.le_add_left _ _)
  refine ⟨A,?_⟩
  intro t d
  have e : Disjoint s t := disjoint_left.mpr fun X hx ht => (d X ht).1.not_ge (h X hx)
  have y : (∑ X ∈ s ∪ t, term b X) ∈ R := by
    refine ⟨s ∪ t,?_,rfl⟩
    intro X hx
    rcases mem_union.mp hx with p|p
    · exact a X p
    exact ⟨(Nat.le_add_right n _).trans_lt (d X p).1,(d X p).2⟩
  have z := le_csSup u y
  rw [sum_union e] at z
  linarith only [v,z]

lemma area {x : ℕ} {b : ℝ} (hb : 0≤b) (hx : 0<x) : 1≤(x:ℝ)*term b x := by
  have w : 1 ≤ weight b x := one_le_mul_of_one_le_of_one_le
    (one_le_rpow (by linarith [log2_pos hx]) hb)
    (one_le_rpow (by exact_mod_cast (show 1≤x from hx)) (sub_nonneg.mpr entropy_lt_one.le))
  rw [term_eq b hx]
  have : (0:ℝ)<x := by positivity
  exact w.trans_eq (by field_simp)

lemma neighbor {x y : ℕ} {b : ℝ} (hb : 0≤b) (hx : 0<x) (h : x≤y) (u : y≤2*x)
    (hb' : b<1/2) : term b x / 2 ≤ term b y := by
  have r := regular hb hb'
  have yp := hx.trans_le h
  rw [term_eq b hx,term_eq b yp,mul_one_div,mul_one_div,div_div,mul_comm (x:ℝ)]
  apply div_le_div₀ (wp b _ yp) (r.mono _ _ hx h) (by positivity)
  exact_mod_cast u

/-- Along **every** divergent orbit every sufficiently large X sees
a good point below 3/2 (X + ε X^H/(1+log₂ X)^b), for any fixed ε>0.
Here H denotes binary entropy at log₃ 2. -/
theorem window (hn : 0<n) (hu : ¬BoundedOrbit n) {b ε : ℝ} (hb : 0≤b)
    (hb' : b<1/2) (he : 0<ε) :
    ∃ A : ℕ, ∀ X : ℕ, A<X → ∃ i,
      X ≤ T^[i] n ∧ 2*(T^[i] n:ℝ) < 3*((X:ℝ) + ε/term b X) ∧ good (T^[i] n) := by
  let δ := min ε 1
  have dp : 0<δ := lt_min he one_pos
  obtain ⟨A,e⟩ := tail hn hu hb hb' (show 0<δ/2 by positivity)
  refine ⟨A,fun X hx => ?_⟩
  have xp : 0<X := (Nat.zero_le A).trans_lt hx
  have tp : 0 < term b X := pos_of_mul_pos_right (one_pos.trans_le (area hb xp)) (by positivity)
  have d : ∃ m : ℕ, δ ≤ (m:ℝ)*term b X := ⟨X,(min_le_right ε 1).trans (area hb xp)⟩
  let m := Nat.find d
  have mm : m≤X := Nat.find_min' d ((min_le_right ε 1).trans (area hb xp))
  have ma : δ≤(m:ℝ)*term b X := Nat.find_spec d
  let s := Ico X (X+m)
  have charge : δ/2 ≤ ∑ Y ∈ s, term b Y := by
    calc
      _ ≤ ∑ _ ∈ s, term b X/2 := by
        rw [sum_const,nsmul_eq_mul,show s.card=m by simp [s],←mul_div_assoc]
        exact div_le_div_of_nonneg_right ma (by norm_num)
      _ ≤ _ := by
        apply sum_le_sum
        intro Y hy
        obtain ⟨h,w⟩ := mem_Ico.mp hy
        exact neighbor hb xp h (by omega) hb'
  by_contra! f
  apply (e s ?_).not_ge charge
  intro Y hy
  obtain ⟨h,w⟩ := mem_Ico.mp hy
  refine ⟨hx.trans_le h,?_⟩
  intro i yi q g
  have l : ((Y-X:ℕ):ℝ)*term b X < δ :=
    lt_of_not_ge (Nat.find_min d (show Y-X<m by omega))
  rw [Nat.cast_sub h] at l
  have a := (lt_div_iff₀ tp).mpr (l.trans_le (min_le_left ε 1))
  have v : 2*(T^[i] n:ℝ)<3*Y := by exact_mod_cast q
  have o : 2*(T^[i] n:ℝ)<3*((X:ℝ)+ε/term b X) := by linarith
  exact f i (h.trans yi) o g

end Scales

end
end Collatz.P.S0225Aux

open Collatz.P.S0225Aux in
theorem Collatz.P.S0225 : Collatz.S.S0225 := by
  intro n hn
  rw [unbounded_iff]
  constructor
  · exact base hn
  · intro a h
    obtain ⟨t,ht⟩ := crosses hn h 693
    exact (a t).not_gt ht
