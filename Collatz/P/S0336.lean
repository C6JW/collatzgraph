import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Covolume
import Collatz.S.S0336
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Base
noncomputable section
namespace A
local syntax "mN" (ident "=" term),+ : command
local macro_rules | `(mN $[$a = $b],*) => do return Lean.mkNullNode (← (a.zip b).mapM fun (x,t) => `(local notation $(Lean.Syntax.mkStrLit x.getId.toString):str => $t))
local macro "tp" : tactic => `(tactic| positivity)
local macro "tl" : tactic => `(tactic| linarith)
local macro "tn" : tactic => `(tactic| nlinarith)
local macro "pn" : tactic => `(tactic| push_neg)
local macro "to" : tactic => `(tactic| omega)
local macro "rg" : tactic => `(tactic| ring)
local macro "nn" : tactic => `(tactic| norm_num)
local macro "tm" t:term : tactic => `(tactic| exact_mod_cast $t)
local macro "te" t:term : tactic => `(tactic| exact $t)
local macro "tr" t:term : tactic => `(tactic| refine $t)
local macro "ta" t:term : tactic => `(tactic| apply $t)
local macro "bk" h:ident : tactic => `(tactic| by_contra $h)
local macro "bc" h:ident ":" t:term : tactic => `(tactic| by_cases $h : $t)
local macro "ti" x:ident : tactic => `(tactic| intro $x:term)
local macro "i2" a:ident b:ident : tactic => `(tactic| intro $a:term $b:term)
local macro "i3" a:ident b:ident c:ident : tactic => `(tactic| intro $a:term $b:term $c:term)
local macro "fc" x:ident : tactic => `(tactic| fin_cases $x:term)
local macro "p0" : tactic => `(tactic| push_cast)
local macro "n0" : tactic => `(tactic| norm_cast)
local macro "f0" : tactic => `(tactic| field_simp)
local macro "g0" : tactic => `(tactic| gcongr)
local macro "l0" : tactic => `(tactic| constructor)
local macro "so" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [$ts,*])
local macro "sp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [$ts,*])
local macro "s0" : tactic => `(tactic| simp)
local macro "v" h:ident ":" t:term ":=" p:term : tactic => `(tactic| have $h : $t := $p)
local macro "v" h:ident ":=" p:term : tactic => `(tactic| have $h := $p)
mN J=ℝ,O=Fin,U=ℕ,o=ℤ,V=ℚ,I=Real.log,T=MvPolynomial,A0=Finsupp.single,A1=Real.rpow_le_rpow_of_exponent_le,A2=Fin.sum_univ_three,A3=Finset.sum_congr,A4=MvPolynomial.map,A5=Finset.mem_univ,A6=Int.castRingHom,A7=MvPolynomial.notMem_support_iff.mp,A8=MvPolynomial.coeff_monomial,A9=Nat.choose,Aa=Fin.last,Ab=MvPolynomial.pderiv,Ac=Finset.sum_eq_single,Ad=MvPolynomial.mem_support_iff.mp,Ae=Finsupp.notMem_support_iff.mp,Af=Finsupp.equivFunOnFinite.symm,Ag=Real.rpow_pos_of_pos,Ah=Finset.sum_le_sum,Ai=Int.cast_natCast,Aj=Finset.le_sup,Ak=MvPolynomial.mem_support_iff,Al=Finset.mul_sum,Am=MvPolynomial.eval,An=MvPolynomial.support_eq_empty.not.mpr,Ao=Real.rpow_add,Ap=Int.natCast_natAbs,Aq=Nat.cast_nonneg,Ar=Finset.nonempty_iff_ne_empty.mpr,As=Finsupp.mem_support_iff,At=Nat.prime_three,Au=Nat.cast_pos.mpr,Av=Finset.sum_add_distrib,Aw=Int.natAbs_ne_zero.mpr,Ax=MvPolynomial.coeff_map,Ay=Finset.sum_eq_zero,Az=Int.natAbs_natCast,AA=Nat.prime_two,AB=Int.cast_ne_zero.mpr,AC=Polynomial.derivative,AD=Int.natAbs_pos.mpr,AE=Polynomial.C,AF=Matrix.cons_val_zero,AG=Finsupp.add_apply,AH=Fintype.piFinset,AI=Finset.abs_sum_le_sum_abs,AJ=Finset.mem_filter.mp,AK=Real.exp,AL=Finsupp.single_apply,AM=Finset.subset_univ,AN=Finset.prod_subset,AO=Finset.prod_congr,AP=Finset.sum_insert,AQ=Nat.pos_of_ne_zero,AR=Fintype.mem_piFinset,AS=Real.log_le_log,AT=Finset.mem_filter.mpr,AU=Finset.single_le_sum,AV=Finset.univ.erase,AW=Int.cast_abs,AX=Int.natAbs_mul,AY=Int.natCast_dvd.mpr,AZ=MvPolynomial.monomial_eq,B0=Real.rpow_def_of_pos,B1=Finsupp.tsub_apply,B4=Int.cast_mul,B5=Real.logb,B6=Matrix.cons_val_one,B7=MvPolynomial.mem_support_iff.mpr,B8=Nat.cast_ne_zero.mpr,B9=Nat.mul_le_mul_right,Ba=Matrix.mulVec_mulVec,Bb=Finset.prod_insert,Bc=MvPolynomial.coeff_C_mul,Bd=Fintype.mem_piFinset.mpr,Be=Finsupp.ext,Bf=MvPolynomial.as_sum,Bg=MvPolynomial.coeff_zero,Bh=Finset.mem_range,Bi=Nat.gcd_dvd_left,Bj=Finset.sum_sub_distrib,Bk=MvPolynomial.coeff_sum,Bl=Nat.pow_le_pow_left,Bm=Finset.sup_le_iff,Bn=Finset.sum_subset,Bo=Nat.pow_le_pow_right,Bp=Pi.smul_apply,Bq=MvPolynomial.coeff_mul,Br=Finset.range,Bs=Fin.sum_univ_two,Bt=Real.log_pow,Bu=Matrix.head_cons,Bv=Nat.mul_div_cancel',Bw=Finset.univ,Bx=Finset.mem_filter,By=Matrix.one_mulVec,Bz=Pi.zero_apply,BA=Finset.mem_antidiagonal,BB=Int.mul_ediv_cancel',BC=Finset.sum_const,BD=MvPolynomial.C_mul_monomial,BE=MvPolynomial.support_nonempty.mpr,BF=MvPolynomial.coeff_one,BG=Finset.mem_antidiagonal.mp,BH=Finsupp.single_eq_same,BI=Finset.sum_mul,BJ=Matrix.of,BK=Nat.zero_le,BL=Real.log_nonneg,BM=Fintype.card_fin,BN=RingHom.comp_apply,BO=MvPolynomial.support_sum,BP=Real.exp_log,BQ=Nat.mul_le_mul,BR=Module.finrank,BS=Nat.choose_mul_factorial_mul_factorial,BT=Nat.ceil,BU=Nat.mul_pos,BV=Finset.prod_mul_distrib,BW=Finset.prod_empty,BX=Int.coe_castRingHom,BY=MvPolynomial.support_monomial_subset,BZ=Matrix.adjugate_mul,C1=Finset.mem_insert_self,C2=Finset.mem_product.mpr,C3=Polynomial.leadingCoeff_ne_zero.mpr,C4=Finset.prod_pow_eq_pow_sum,C5=Finset.mem_biUnion.mp,C6=Fintype.sum_prod_type,C7=Function.update_of_ne,C8=Finsupp.prod_single_index,C9=Matrix.of_apply,Cb=Finset.mem_attach,Cc=Fin.castSucc_ne_last,Cd=Nat.gcd_dvd_right,Ce=Real.log_pos,Cf=Finset.mem_insert_of_mem,Cg=IsFractionRing.injective,Ch=Real.rpow_neg,Ci=Int.cast_eq_zero.mp,Cj=Finset.sdiff_subset,Ck=Matrix.cons_val_two,Cl=Polynomial.derivative_C,Cm=Finset.card_univ
mN Cn=Finset.sum_div,Co=Finsupp.mapDomain_notin_range,Cp=Nat.le_ceil,Cq=Polynomial.X,Cr=Real.log_mul,Cs=Matrix.smul_mulVec,Ct=RingHom.map_det,Cu=Nat.ordProj_dvd,Cv=Nat.le_of_dvd,Cw=Real.rpow_mul,Cx=Real.sqrt,Cy=Submodule.subset_span,Cz=Real.logb_self_eq_one,CA=Ne.symm,CB=Finset.mem_insert,CC=Finset.mem_singleton,CD=Function.update_self,CE=Real.rpow_lt_rpow_left_iff,CF=Finset.sum_le_sum_of_subset_of_nonneg,CG=Nat.cast_mul,CH=Matrix.map_apply,CI=Real.exp_pos,CJ=Matrix.tail_cons,CK=Finset.exists_ne_zero_of_sum_ne_zero,CL=Finset.antidiagonal,CM=Nat.mul_le_mul_left,CN=Nat.exists_prime_and_dvd,CO=MvPolynomial.ringHom_ext,CP=Int.ceil,CQ=Finset.univ.sup,CR=Equiv.Perm.sign,CS=Nat.cast_le.mpr,CT=Function.update,CU=MvPolynomial.map_C,CV=Submodule.finrank_lt_finrank_of_lt,CW=Nat.le_mul_of_pos_right,CX=ZMod.intCast_zmod_eq_zero_iff_dvd,CY=Submodule.span,CZ=Nat.lt_succ_of_le,D0=Nat.pos_iff_ne_zero.mp,D1=MvPolynomial.C,D2=Nat.succ_pos,D3=Int.cast_sum,D4=Nat.gcd_eq_zero_iff.mp,D5=Real.rpow_le_rpow,D6=MvPolynomial.finSuccEquiv_apply,D7=MvPolynomial.support_map_subset,D8=Int.natAbs_eq_zero.mp,D9=Algebra.smul_def,Da=Finset.mem_image,Db=Matrix.mul_apply,Dc=Finset.add_sum_erase,Dd=Finset.prod_le_prod',De=MvPolynomial.support_monomial,Df=Int.cast,Dg=Real.rpow_sum_of_pos,Dh=Nat.zero_lt_one,Di=Finset.sum_comm,Dj=Fin.prod_univ_three,Dk=Finset.prod_le_prod,Dl=Real.exp_le_exp.mpr,Dm=Fin.castSucc,Dn=Nat.gcd,Do=Real.log_exp,Dp=Derivation.leibniz,Dq=Pi.single_eq_of_ne,Dr=Function.Injective,Ds=MvPolynomial.algebraMap_eq,Dt=Int.natCast_dvd.mp,Du=Matrix.det_mul,Dv=Nat.lt_of_lt_of_le,Dw=Finset.prod_nonneg,Dx=Matrix.mulVec_zero,Dy=MvPolynomial.map_monomial,Dz=Nat.eq_of_mul_eq_mul_left,DA=Fintype.sum_equiv,DB=RingHom.congr_fun,DC=Fintype.equivFinOfCardEq,DD=MvPolynomial.support_mul,DE=Real.logb_mul,DF=Finsupp.single_eq_of_ne,DG=RingHom.mapMatrix_apply,DH=Nat.gcd_pos_of_pos_left,DI=Finset.mem_sigma,DJ=Real.one_lt_exp_iff.mpr,DK=Real.logb_le_logb_of_le,DM=Pi.add_apply,DN=Nat.eq_zero_of_le_zero,DO=Fin.prod_univ_castSucc,DP=MvPolynomial.coeff_add,DQ=Matrix.nonsing_inv_mul,DS=Finset.mul_prod_erase,DT=Polynomial.coeff_eq_zero_of_natDegree_lt,DU=Fin.sum_univ_castSucc,DV=MvPolynomial.rename_C,DW=Submodule.mem_span_range_iff_exists_fun,DX=Finset.gcd_dvd,DY=Matrix.det_transpose,DZ=Finset.sum_bij,E0=Finset.sum_singleton,E1=Real.rpow_zero,E4=Nat.Prime.pow_dvd_iff_le_factorization,E5=Fin.elim0,E6=Polynomial.eq_C_of_natDegree_eq_zero,E7=Nat.add_le_add_left,E8=Finsupp.sum_fintype,E9=Finset.notMem_empty,Ea=Matrix.det_diagonal,Eb=Nat.lt_two_pow_self,Ec=MvPolynomial.coeff_rename_mapDomain,Ed=Int.cast_zero,Ee=Real.logb_pow,Ef=Equiv.Perm,Eg=Nat.lt_succ_iff.mp,Eh=MvPolynomial.monomial_mul_monomial,Ei=Matrix.mulVec_smul,Ej=Finset.Icc,Ek=MvPolynomial.coeff_rename_eq_zero,El=Nat.cast_add,Em=MvPolynomial.finSuccEquiv_X_succ,En=Finset.sum_apply',Eo=Finset.sum_nonneg,Ep=Finset.mem_add.mp,Eq=Int.natAbs_add_le,Er=Real.rpow_natCast,Es=Nat.le_succ_of_le,Et=Real.sq_sqrt,Eu=Polynomial.natDegree_derivative,Ev=Finset.prod_cons,Ew=Matrix.det_apply,Ex=Fin.sum_univ_one,Ey=Polynomial.aeval,Ez=Finsupp.prod_of_support_subset,EA=Matrix.one_apply,EB=Fintype.linearIndependent_iff,EC=Int.le_ceil,ED=Set.not_nonempty_iff_eq_empty,EE=Finset.prod_pos,EF=Rat.num_div_den,EG=Finset.prod_bij,EH=Matrix.diagonal,EI=Real.log_lt_log,EJ=Int.ofNat_le.mp,EK=Finsupp.mem_support_iff.mpr,EL=Finset.mem_antidiagonal.mpr,EM=Polynomial.coeff_derivative,EN=Finset.sum_le_sum_of_subset,EO=Finset.sum_range_id_mul_two,EP=Polynomial.coeff_mul_X_pow',EQ=MvPolynomial.monomial_zero'
mN ER=Nat.Prime.factorization_pow,ES=Nat.one_le_iff_ne_zero.mpr,ET=Int.natAbs_pow,EU=Polynomial.coeff_natDegree,EV=Finset.mem_coe,EW=Finset.dvd_gcd,EX=Fintype.card_subtype_compl,EY=Nat.gcdB,EZ=Nat.cast_ofNat,F0=Polynomial.derivative_mul,F3=Nat.le_of_mul_le_mul_left,F4=Finset.subset_union_right,F5=Int.natAbs_dvd_natAbs.mpr,F6=Finset.exists_mem_eq_sup,F7=Nat.find_spec,F8=Finsupp.mapDomain_single,F9=MvPolynomial.eval_rename,Fa=Finset.Nonempty.card_pos,Fb=Finset.subset_union_left,Fc=Real.log_rpow,Fd=MvPolynomial.map_rename,Fe=Finset.exists_max_image,Ff=Fintype.mem_piFinset.mp,Fg=Pi.single,Fh=Finset.dvd_prod_of_mem,Fi=Polynomial.coeff_C_mul,Fj=Module.finrank_fin_fun,Fk=Fin.ext,Fl=Finset.sum_neg_distrib,Fm=Nat.find_min,Fn=Finset.mem_union_right,Fo=Fintype.prod_prod_type,Fp=Real.exp_add,Fq=Int.cast_one,Fr=Matrix.mulVec_diagonal,Fs=Int.ofNat_dvd_left.mpr,Ft=Int.cast_neg,Fu=MvPolynomial.monomial,Fv=Nat.choose_le_two_pow,Fw=Fintype.card_piFinset,Fx=Fintype.equivOfCardEq,Fy=Finset.mem_union_left,Fz=Nat.factorization_mul,FA=Matrix.transpose_smul,FB=Nat.cast,FC=Nat.mul_dvd_mul_left,FD=Nat.add_le_add_right,FE=Nat.gcdA,FF=Matrix.transpose_mul,FG=Matrix.transpose_one,FH=Finset.mem_image.mpr,FI=Int.lt_floor_add_one,FJ=Finset.mem_erase.mp,FK=Finset.mem_image.mp,FL=Int.units_eq_one_or,FM=MvPolynomial.rename,FN=Finset.gcd_mul_left,FO=Finset.prod_eq_zero,FP=Int.toNat_of_nonneg,FQ=Finset.card_le_card,FR=Finset.mem_sdiff.mp,FS=MvPolynomial.C.comp,FT=Real.exp_lt_exp.mpr,FU=Int.ceil_lt_add_one,FV=Int.cast_injective,FW=Nat.sub_add_cancel,FX=Finset.prod_attach,FY=Int.natAbs_eq_zero,FZ=Matrix.ext,G1=MvPolynomial.map_X,G2=Nat.one_le_two_pow,G3=Finset.fold_insert,G4=Pi.single_eq_same,G5=Fin.prod_univ_two,G6=Finset.prod_const,G7=Nat.gcd_eq_gcd_ab,G8=Pi.basisFun_apply,G9=Real.sqrt_pos.mpr,Ga=Polynomial.C_mul,Gb=Fintype.card_coe,Gc=Matrix.mul_assoc,Gd=Real.one_le_rpow,Ge=Real.logb_nonneg,Gf=Finset.smul_sum,Gg=Int.natAbs_zero,Gh=Nat.pow_dvd_pow,Gi=Pi.single_apply,Gj=Real.log_nonpos,Gk=Finset.biUnion,Gl=Nat.add_le_add,Gm=Equiv.sum_comp,Gn=Int.natAbs_neg,Go=Matrix.det_one,Gp=Finset.mem_Icc,Gq=Finset.sup_le,Gr=Nat.find_min',Gs=Nat.cast_prod,Gt=Real.inv_rpow,Gu=Real.div_rpow,Gv=Nat.cast_one,Gw=Fintype.card,Gx=Nat.floor_le,Gy=Real.exp_sum,Gz=Nat.cast_sum,GA=Real.log_one,GB=Set.mem_univ,GC=Real.log_inv,GE=Int.floor_le,GF=Fin.le_last,GG=Set.mem_Ioo,GH=mul_le_mul_of_nonneg_left,GI=mul_le_mul_of_nonneg_right,GJ=mul_le_mul,GK=mul_pos,GM=mul_nonneg,GN=div_nonneg,GO=div_pos,GQ=le_trans,GR=lt_of_lt_of_le,GS=lt_of_le_of_lt,GT=le_of_lt,GU=le_max_left,GV=le_max_right,GW=min_le_left,GX=min_le_right,GY=max_le,GZ=abs_nonneg,H0=abs_mul,H1=abs_le,H2=pow_nonneg,H3=pow_pos,H4=zpow_neg,H5=zpow_natCast,H6=div_le_div_of_nonneg_right,H7=div_le_div_of_nonneg_left,H8=div_le_iff₀,H9=le_div_iff₀,Ha=mul_comm,Hb=mul_assoc,Hc=add_comm,Hd=mul_add,He=mul_one,Hf=one_mul,Hg=mul_zero,Hh=zero_mul,Hi=add_zero,Hj=zero_add,Hk=pow_le_pow_left₀,Hl=pow_le_pow_right₀,Hm=one_le_pow₀
mN Hn=pow_add,Ho=pow_mul,Hp=div_eq_mul_inv,Hq=mul_div_assoc,Hr=div_mul_eq_mul_div,Hs=lt_div_iff₀,Ht=div_lt_iff₀,Hu=mul_lt_mul_of_pos_left,Hv=mul_lt_mul_of_pos_right,Hw=abs_of_nonneg,Hx=abs_of_pos,Hy=abs_div,Hz=sq_nonneg,HA=sq_abs,HB=mul_ne_zero,HC=pow_ne_zero,HD=ne_of_gt,HE=le_refl,HF=le_rfl,HG=map_mul,HH=map_add,HI=map_zero,HJ=map_one,HK=map_pow,HL=map_sum,HM=map_prod,HN=le_mul_of_one_le_right,HO=le_mul_of_one_le_left,HP=if_neg,HQ=if_pos,HR=absurd,HS=div_mul_cancel₀,HT=mul_div_cancel₀,HU=sub_eq_add_neg,HV=one_div,HW=inv_mul_cancel₀,HX=le_of_eq,HY=pow_zero,HZ=pow_succ,I0=one_pow,I1=smul_eq_mul,I2=le_add_left,I3=tsub_add_cancel_of_le,I4=add_tsub_cancel_right,I5=mul_left_cancel₀,I6=mul_right_cancel₀,I7=mul_pow,I8=div_pow,I9=div_le_div_iff₀,Ia=sq_pos_of_pos,Ib=sq_pos_of_ne_zero,Ic=nsmul_eq_mul
section
open MvPolynomial Finset BigOperators
def Z0 {n:U}(x:O n->o):U :=CQ (λi=>(x i).natAbs)
def Z1 {q:Type*}(P:T q o):U :=P.support.sup (λm=>(P.coeff m).natAbs)
lemma Z2 {q:Type*}(P:T q o)(m:q →₀ U) :(P.coeff m).natAbs<=Z1 P:=by
 bc k:m∈P.support
 ·te Finset.le_sup (f:=λm=>(P.coeff m).natAbs) k
 ·rw[A7 k];s0
def Z3 {n:U}(u:O n->o):T (O n) o :=∑ i:O n,C (u i)*X i
def Z4 {n:U}(u:O n->o):Prop :=∀ p:U,p.Prime->∃ i:O n,¬ ((p:o)∣u i)
lemma Z5 {n:U}(u:O n->o)(m:O n →₀ U) :(Z3 u).coeff m=∑ i:O n,if m=A0 i 1 then u i else 0:=by
 so[Z3,coeff_sum,coeff_C_mul,coeff_X,mul_ite,He,Hg];tr A3 rfl λi _=>?_;bc h:A0 i 1=m
 ·sp[h]
 ·sp[h,CA h]
lemma Z6 {n:U}(u:O n->o)(i:O n) :(Z3 u).coeff (A0 i 1)=u i:=by
 rw[Z5];rw[Ac i]
 ·s0
 ·intro j _ q;sp[Finsupp.single_left_inj (one_ne_zero:(1:U)≠0),q.symm]
 ·ti h;te HR (A5 i) h
lemma Z7 {n:U} (u:O n->o) (k:U) {m:O n →₀ U}
  (w:m∈(Z3 u^k).support):∑ i:O n,m i=k:=by
 induction k generalizing m with
 | zero =>
  rw[HY] at w;v x:m=0:=(by rw[Ak,BF] at w;bk q;rw[HP (CA q)] at w;te w rfl);sp[x]
 | succ k ih =>
  rw[HZ,Ak,Bq] at w;obtain⟨⟨a,b⟩,hab,q⟩:=CK w;v y:a∈(Z3 u^k).support :=B7 (left_ne_zero_of_mul q);v d:b∈(Z3 u).support :=B7 (right_ne_zero_of_mul q);v p:=ih y
  v f:∃ j,b=A0 j 1:=by
   rw[Ak,Z5] at d;obtain⟨j,_,z⟩:=CK d;bc h:b=A0 j 1
   ·te ⟨j,h⟩
   ·simp[h] at z
  obtain⟨j,rfl⟩:=f;v g:a+A0 j 1=m:=BG hab;rw[<- g];sp[AL,Av,p]
lemma Z8 {n:U} (u:O n->o) (q:O n) (k:U) :
  (Z3 u^k).coeff (A0 q k)=(u q)^k:=by
 induction k with
 | zero => s0
 | succ k ih =>
  rw[HZ,HZ,Bq];rw[Ac (A0 q k,A0 q 1)]
  ·rw[ih,Z6]
  ·intro ⟨a,b⟩ hab hne;bc t:(Z3 u^k).coeff a=0
   ·sp[t]
   ·bc d:(Z3 u).coeff b=0
    ·sp[d]
    ·exfalso
     v z:∃ j,b=A0 j 1:=by
      rw[Z5] at d;obtain⟨j,_,m⟩:=CK d;bc h:b=A0 j 1
      ·te ⟨j,h⟩
      ·simp[h] at m
     obtain⟨j,rfl⟩:=z;v w:a+A0 j 1=A0 q (k+1) :=BG hab;v p:j=q:=(by bk y;v g:=congr_fun (congr_arg DFunLike.coe w) j;simp[CA y] at g)
     v f:a=A0 q k:=by
      ext l;v g:=congr_fun (congr_arg DFunLike.coe w) l;rw[p] at g;bc x:q=l
      ·subst x;simp at g ⊢;to
      ·simp[x] at g ⊢;te g
     te hne (Prod.ext f (by rw[p]))
  ·ti h;exfalso;ta h;rw[BA,<- Finsupp.single_add]
lemma Z9 {n:U}(hn:0<n)(u:O n->o)(k:U)(Q:T (O n) o)(hQ:Q≠0) :(Z0 u)^k<=Z1 (Z3 u^k*Q):=by
 v c:(Bw:Finset (O n)).Nonempty:=⟨⟨0,hn⟩,A5 _⟩;obtain⟨q,_,r⟩:=F6 Bw c (λi=>(u i).natAbs);v y:Q.support.Nonempty:=BE hQ;obtain⟨w,q0,g⟩:=F6 Q.support y (λm=>m q)
 set s₀:=Q.support.sup (λm=>m q)
 v x:(Z3 u^k*Q).coeff (A0 q k+w) =(u q)^k*Q.coeff w:=by
  rw[Bq];rw[Ac (A0 q k,w)]
  ·rw[Z8]
  ·intro ⟨a,b⟩ hab hne;bc ha:(Z3 u^k).coeff a=0
   ·sp[ha]
   ·bc hb:Q.coeff b=0
    ·sp[hb]
    ·exfalso;v t:=Z7 u k (B7 ha);v q9:a q<=k:=(by rw[<- t];te AU (λ_ _=>BK _) (A5 q));v qa:b q<=s₀ :=Finset.le_sup (f:=λm=>m q) (B7 hb);v p:a+b=A0 q k+w:=BG hab
     v q5:a q+b q=k+s₀:=by
      have:=congr_fun (congr_arg DFunLike.coe p) q
      simpa [g] using this
     v z:a q=k:=by to
     v d:a=A0 q k:=by
      ext j;bc hj:j=q
      ·subst hj;sp[z]
      ·v q2:a j=0:=by
        v qd:a q+a j<=∑ l:O n,a l:=by
         v q3:({q,j}:Finset (O n)) ⊆ Bw:=AM _
         have:=Finset.sum_le_sum_of_subset_of_nonneg (f:=λl=>a l) q3 (λ_ _ _=>BK _)
         rwa [Finset.sum_pair (CA hj)] at this
        to
       sp[CA hj,q2]
     v q1:b=w:=(by rw[d] at p;te add_left_cancel p);te hne (Prod.ext d q1)
  ·ti h;exfalso;ta h;rw[BA]
 v q4:(Q.coeff w).natAbs>=1 :=ES (Aw (Ad q0))
 calc (Z0 u)^k = (u q).natAbs^k:=by rw[Z0,r]
  _ = ((u q)^k).natAbs:=by rw[ET]
  _ ≤ ((u q)^k).natAbs*(Q.coeff w).natAbs:=CW _ q4
  _ = ((u q)^k*Q.coeff w).natAbs:=(AX _ _).symm
  _ = ((Z3 u^k*Q).coeff (A0 q k+w)).natAbs:=by rw[x]
  _ ≤ Z1 (Z3 u^k*Q):=Z2 _ _
lemma Za {n:U}{u:O n->o}(y:Z4 u){p:U}(g:p.Prime){Q:T (O n) o}(b:∀ m,(p:o)∣(Z3 u*Q).coeff m) :∀ m,(p:o)∣Q.coeff m:=by
 haveI:Fact p.Prime:=⟨g⟩
 let w:o →+* ZMod p:=A6 (ZMod p);v j:A4 w (Z3 u*Q)=0:=(by ext m;rw[Ax,Bg];te (CX _ p).mpr (b m));rw[HG] at j;v k:A4 w (Z3 u)≠0:=(by obtain⟨i,z⟩:=y p g;ti x;v q:=congr_arg (λf=>f.coeff (A0 i 1)) x;rw[Ax,Z6,Bg] at q;te z ((CX _ p).mp q));v d:A4 w Q=0:=(mul_eq_zero.mp j).resolve_left k;ti m;v q:=congr_arg (λf=>f.coeff m) d;rw[Ax,Bg] at q;te (CX _ p).mp q
lemma Zb {n:U} {u:O n->o} (hu:Z4 u) (k:U)
  {P:T (O n) o}
  (q7:(A4 (A6 V) (Z3 u))^k ∣
      A4 (A6 V) P) :
  Z3 u^k∣P:=by
 obtain⟨Q_rat,j⟩:=q7;let d:U:=Q_rat.support.prod (λm=>(Q_rat.coeff m).den);v s:0<d:=EE (λm _=>(Q_rat.coeff m).pos);let Q_int:T (O n) o :=∑ m∈Q_rat.support,Fu m ((Q_rat.coeff m).num*(d/(Q_rat.coeff m).den:U))
 v r:A4 (A6 V) Q_int=C (d:V)*Q_rat:=by
  ext m;simp only [Q_int,HL,Dy,coeff_sum,A8,coeff_C_mul];bc w:m∈Q_rat.support
  ·rw[Ac m]
   ·so[↓reduceIte,BX,B4,Ai];v y:(Q_rat.coeff m).den∣d:=Fh _ w;v q5:((d/(Q_rat.coeff m).den:U):V)*((Q_rat.coeff m).den:V)=(d:V):=(by tm Nat.div_mul_cancel y);v x:((Q_rat.coeff m).den:V)≠0:=B8 (Q_rat.coeff m).den_nz
    set q:=Q_rat.coeff m
    v hq:(q.num:V)/(q.den:V)=q:=EF q
    v q6:(d:V)*q=(d:V)*((q.num:V)/(q.den:V)):=by rw[hq]
    rw[q6];field_simp [x];linear_combination (q.num:V)*q5
   ·intro b _ t;sp[t]
   ·ti h;te HR w h
  ·rw[A7 w,Hg];ta Ay;i2 b hb
   have:b≠m:=λh=>w (h ▸ hb)
   sp[this]
 v q0:C (d:o)*P=Z3 u^k*Q_int:=by ta MvPolynomial.map_injective (A6 V) FV;simp only [HG,HK,CU,BX,Ai,r,j];rg
 suffices ∀ (N:U),0<N->∀ (Q:T (O n) o),C (N:o)*P=Z3 u^k*Q->Z3 u^k∣P from
  this d s Q_int q0
 ti N
 induction N using Nat.strongRecOn with
 | ind N ih =>
  i3 hN Q z;bc q2:N=1
  ·subst q2;simp at z;te ⟨Q,z⟩
  ·obtain⟨p,hp,q1⟩:=CN q2
   v qa:∀ m,(p:o)∣Q.coeff m:=by
    v h1:∀ m,(p:o)∣(Z3 u^k*Q).coeff m:=(by ti m;rw[<- z,coeff_C_mul];te dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr q1) _);clear z ih j q0
    induction k generalizing Q with
    | zero => simpa using h1
    | succ k ihk =>
     v h2:∀ m,(p:o)∣(Z3 u*Q).coeff m :=ihk (Q:=Z3 u*Q) (λm=>by simpa [HZ,Hb] using h1 m)
     te Za hu hp h2
   let Q':T (O n) o :=∑ m∈Q.support,Fu m (Q.coeff m/(p:o))
   v l:Q=C (p:o)*Q':=by
    ext m;so[Q',coeff_C_mul,coeff_sum,A8];bc w:m∈Q.support
    ·rw[Ac m]
     ·so[↓reduceIte];te (BB (qa m)).symm
     ·intro b _ t;sp[t]
     ·ti h;te HR w h
    ·rw[A7 w];symm;rw[mul_eq_zero];right;ta Ay;i2 b hb
     have:b≠m:=λh=>w (h ▸ hb)
     sp[this]
   obtain⟨N',rfl⟩:=q1;v g:0<N':=Nat.pos_of_mul_pos_left hN;v c:N'<p*N':=lt_mul_of_one_lt_left g hp.one_lt
   v q8:C (p:o)*(C (N':o)*P)=C (p:o)*(Z3 u^k*Q'):=by
    calc C (p:o)*(C (N':o)*P) = C ((p*N':U):o)*P:=by p0;rw[HG,Hb]
     _ = Z3 u^k*Q:=z
     _ = C (p:o)*(Z3 u^k*Q'):=by rw[l];rg
   v a:C (p:o)≠(0:T (O n) o):=by
    ti h0
    have:=congr_arg (λf:T (O n) o=>f.coeff 0) h0
    simp at this;te hp.ne_zero this
   v hN'Q':C (N':o)*P=Z3 u^k*Q':=I5 a q8;te ih N' c g Q' hN'Q'
lemma Zc {n:U}(b:0<n){u:O n->o}(p:Z4 u)(k:U){P:T (O n) o}(g:P≠0)(j:(A4 (A6 V) (Z3 u))^k ∣ A4 (A6 V) P) :(Z0 u)^k<=Z1 P:=by
 obtain⟨Q,w⟩:=Zb p k j
 v q:Q≠0:=by ti f;subst f;simp at w;te g w
 rw[w];te Z9 b u k Q q
end
section
open MvPolynomial Finset BigOperators
def Zd {k R:Type*}[CommRing R](q:k →₀ U)(P:T k R) :T k R :=∑ n∈P.support,if q<=n then
  monomial (n-q)
   (((∏ i∈q.support,A9 (n i) (q i):U):R)*P.coeff n)
 else 0
lemma Ze {b R:Type*}[CommRing R](q:b →₀ U)(P:T b R)(m:b →₀ U) :(Zd q P).coeff m = ((∏ i∈q.support,A9 (m i+q i) (q i):U):R)*P.coeff (m+q):=by
 classical
 so[Zd,coeff_sum];rw[Ac (m+q)]
 ·bc p:m+q∈P.support
  ·v k:q<=m+q:=I2 HF;v j:m+q-q=m:=I4 m q;so[k,↓reduceIte,coeff_monomial,j];congr 1
  ·rw[A7 p];v k:q<=m+q:=I2 HF;sp[k]
 ·intro n _ g
  split_ifs with k
  ·rw[coeff_monomial,ite_eq_right];ti j;exfalso;ta g;rw[<- j,I3 k]
  ·s0
 ·ti w;rw[A7 w,Hg]
  split_ifs <;> s0
lemma Zf {q R:Type*}[CommRing R](k:q →₀ U) :Zd k (0:T q R)=0:=by ext m;sp[Ze]
lemma Zg {k R:Type*}[CommRing R](q:k →₀ U)(P Q:T k R) :Zd q (P+Q)=Zd q P+Zd q Q:=by ext m;sp[Ze,Hd]
lemma Zh {k R:Type*}[CommRing R](q:k →₀ U)(c:R)(P:T k R) :Zd q (C c*P)=C c*Zd q P:=by ext m;sp[Ze];rg
lemma Zi {q R:Type*}[CommRing R](P:T q R) :Zd 0 P=P:=by ext m;sp[Ze]
lemma Zj {k R S:Type*}[CommRing R][CommRing S](f:R →+* S)(q:k →₀ U)(P:T k R) :Zd q (A4 f P)=A4 f (Zd q P):=by ext m;so[Ze,coeff_map,HG,map_natCast]
lemma Zk {g R:Type*}[CommRing R][DecidableEq g](l:g)(q:g →₀ U)(P:T g R) :Ab l (Zd q P) = C ((q l+1:U):R)*Zd (q+A0 l 1) P:=by
 ext m;rw[coeff_pderiv,Ze,coeff_C_mul,Ze]
 v c:m+A0 l 1+q=m+(q+A0 l 1):=by abel
 rw[c]
 v f:(m l+1) *(∏ i∈q.support,A9 ((m+A0 l (1:U)) i+q i) (q i)) =(q l+1)*(∏ i∈(q+A0 l (1:U)).support,A9 (m i+(q+A0 l (1:U)) i) ((q+A0 l (1:U)) i)):=by
  let S:=insert l q.support;v t:q.support ⊆ S:=Finset.subset_insert l q.support
  v u:(q+A0 l (1:U)).support ⊆ S:=by
   i2 i k;simp only [As,AG,AL] at k;bc d:i=l
   ·subst d;te C1 _ _
   ·v j:l≠i:=CA d;simp[j] at k;te Cf (EK k)
  rw[AN t (λi _ k=>by
     rw[Ae k];s0)]
  rw[AN u (λi _ k=>by
     rw[Ae k];s0)]
  v p:∏ i∈S,A9 ((m+A0 l (1:U)) i+q i) (q i) =A9 (m l+1+q l) (q l) *∏ i∈S.erase l,A9 (m i+q i) (q i):=by
   rw[<- DS S _ (C1 l q.support)];congr 1
   ·s0
   ·tr AO rfl λi k=>?_;v j:i≠l:=(FJ k).1;sp[DF j]
  v b:∏ i∈S,A9 (m i+(q+A0 l (1:U)) i) ((q+A0 l (1:U)) i) =A9 (m l+(q l+1)) (q l+1) *∏ i∈S.erase l,A9 (m i+q i) (q i):=by
   rw[<- DS S _ (C1 l q.support)];congr 1
   ·s0
   ·tr AO rfl λi k=>?_;v j:i≠l:=(FJ k).1;sp[DF j]
  rw[p,b,<- Hb,<- Hb];congr 1;v s:=Nat.choose_succ_right_eq (m l+q l+1) (q l)
  v x:m l+q l+1-q l=m l+1:=by to
  v y:m l+1+q l=m l+q l+1:=by to
  v z:m l+(q l+1)=m l+q l+1:=by to
  rw[x] at s;rw[y,z];tl
 v w:=congr_arg (Nat.cast (R:=R)) f;simp only [CG,El,Gv] at w
 v n:(↑(∏ i∈q.support,A9 ((m+A0 l (1:U)) i+q i) (q i)):R) *P.coeff (m+(q+A0 l 1))*((m l:R)+1) =(((m l:R)+1)*↑(∏ i∈q.support,A9 ((m+A0 l (1:U)) i+q i) (q i))) *P.coeff (m+(q+A0 l 1)):=by rg
 v r:((q l+1:U):R) *((↑(∏ i∈(q+A0 l (1:U)).support,A9 (m i+(q+A0 l (1:U)) i)
     ((q+A0 l (1:U)) i)):R) *
    P.coeff (m+(q+A0 l 1))) =
   (((q l:R)+1)*↑(∏ i∈(q+A0 l (1:U)).support,A9 (m i+(q+A0 l (1:U)) i)
     ((q+A0 l (1:U)) i))) *
    P.coeff (m+(q+A0 l 1)):=by p0;rg
 rw[n,r,w]
lemma Zl {k:Type*} (S:Finset k) (n q:k →₀ U) :
  ∏ i∈S,A9 (n i) (q i)<=2^(∑ i∈S,n i):=by
 induction S using Finset.cons_induction with
 | empty => s0
 | cons a s ha ih =>
  rw[Ev,Finset.sum_cons,Hn];te BQ (Fv (n a) (q a)) ih
lemma Zm {j:Type*}(q:j →₀ U)(P:T j o) :(Zd q P).support.sup (λm=>((Zd q P).coeff m).natAbs)<= 2^P.totalDegree*P.support.sup (λm=>(P.coeff m).natAbs):=by
 tr Gq λm hm=>?_;rw[Ze];bc k:m+q∈P.support
 ·rw[AX,Az]
  v z:∏ i∈q.support,A9 (m i+q i) (q i)<=2^P.totalDegree:=by
   v d:=Zl q.support (m+q) q;v w:∑ i∈q.support,(m+q) i<=(m+q).sum (λ_ v=>v):=(by rw[Finsupp.sum];tr CF (λi hi=>?_) (λ_ _ _=>BK _);simp only [As,AG] at hi ⊢;to);v p:(m+q).sum (λ_ v=>v)<=P.totalDegree:=MvPolynomial.le_totalDegree k
   v b:∏ i∈q.support,A9 ((m+q) i) (q i) =∏ i∈q.support,A9 (m i+q i) (q i):=by
    tr AO rfl λi _=>by s0
   rw[<- b];te d.trans (Bo (by nn) (w.trans p))
  v g:(P.coeff (m+q)).natAbs<=P.support.sup (λn=>(P.coeff n).natAbs) :=Finset.le_sup (f:=λn=>(P.coeff n).natAbs) k;te BQ z g
 ·rw[A7 k,Hg];s0
lemma Zn {D:Type*}[CommRing D](p q:Polynomial D) :(p*q).coeff (p.natDegree+q.natDegree)=p.leadingCoeff*q.leadingCoeff:=by
 rw[Polynomial.coeff_mul,Ac (p.natDegree,q.natDegree)]
 ·rfl
 ·i3 x w j;rw[BA] at w;bc f:p.natDegree<x.1
  ·rw[DT f,Hh]
  ·v g:q.natDegree<x.2:=by
    rcases x with ⟨a,b⟩;v hne':¬ (a=p.natDegree∧b=q.natDegree):=(by intro ⟨ha,hb⟩;te j (Prod.ext ha hb));to
   rw[DT g,Hg]
 ·ti k;te HR (EL (rfl:p.natDegree+q.natDegree=p.natDegree+q.natDegree)) k
lemma Zo {D:Type*}[CommRing D][IsDomain D][CharZero D](p q:Polynomial D)(hp:p≠0)(h:p*AC q=AC p*q) :AE p.leadingCoeff*q=AE q.leadingCoeff*p:=by
 v m:∀ r:Polynomial D,r≠0 ->p*AC r=AC p*r->r.natDegree=p.natDegree:=by
  i3 r u t;bk q7
  v q9:0<p.natDegree+r.natDegree:=by to
  v w:=congr_arg (λf=>f.coeff (p.natDegree+r.natDegree-1)) t
  v q0:(p*AC r).coeff (p.natDegree+r.natDegree-1) =p.leadingCoeff*(r.natDegree*r.leadingCoeff):=by
   bc a:r.natDegree=0
   ·v k:AC r=0:=by
     rw[E6 a,Cl]
    sp[a,k]
   ·v z:(AC r).natDegree=r.natDegree-1:=by
     rw[Eu]
    v g:p.natDegree+r.natDegree-1=p.natDegree+(AC r).natDegree:=(by to);rw[g,Zn];congr 1;rw[Polynomial.leadingCoeff,z,EM]
    v b:r.natDegree-1+1=r.natDegree:=by to
    rw[b];v s:((r.natDegree-1:U):D)+1=(r.natDegree:D):=(by tm b);rw[s,Ha,Polynomial.leadingCoeff]
  v q2:(AC p*r).coeff (p.natDegree+r.natDegree-1) =(p.natDegree*p.leadingCoeff)*r.leadingCoeff:=by
   bc c:p.natDegree=0
   ·v k:AC p=0:=by
     rw[E6 c,Cl]
    sp[c,k]
   ·v d:(AC p).natDegree=p.natDegree-1:=by
     rw[Eu]
    v g:p.natDegree+r.natDegree-1=(AC p).natDegree+r.natDegree:=(by to);rw[g,Zn];congr 1;rw[Polynomial.leadingCoeff,d,EM]
    v b:p.natDegree-1+1=p.natDegree:=by to
    rw[b];v s:((p.natDegree-1:U):D)+1=(p.natDegree:D):=(by tm b);rw[s,Ha,Polynomial.leadingCoeff]
  rw[q0,q2] at w;v q3:p.leadingCoeff*r.leadingCoeff*((r.natDegree:D)-(p.natDegree:D))=0:=(by linear_combination w);v q4:p.leadingCoeff≠0:=C3 hp;v q6:r.leadingCoeff≠0:=C3 u
  v l:((r.natDegree:D)-(p.natDegree:D))=0:=by
   rcases mul_eq_zero.mp q3 with b | s
   ·rcases mul_eq_zero.mp b with h1a | h1b
    ·te HR h1a q4
    ·te HR h1b q6
   ·te s
  v q1:(r.natDegree:D)=(p.natDegree:D):=sub_eq_zero.mp l;te q7 (Nat.cast_injective q1)
 bc hq:q=0
 ·sp[hq]
 ·v j:q.natDegree=p.natDegree:=m q hq h;let r:=AE p.leadingCoeff*q-AE q.leadingCoeff*p;bc u:r=0
  ·te sub_eq_zero.mp u
  ·exfalso
   v t:p*AC r=AC p*r:=by
    simp only [r,Polynomial.derivative_sub,F0,Cl,Hh,Hj]
    linear_combination AE p.leadingCoeff*h
   v x:r.natDegree=p.natDegree:=m r u t;v y:r.coeff p.natDegree=0:=(by so[r,Polynomial.coeff_sub,Fi,<- j];rw[EU,j,EU];rg);v n:r.coeff r.natDegree≠0:=C3 u;rw[x] at n;te n y
lemma Zp :
  ∀ {N:U} (p q:T (O N) V),p≠0 ->(∀ l:O N,p*Ab l q=Ab l p*q) ->∃ c:V,q=C c*p
 | 0,p,q,hp,_ => by
  v x:p=C (p.coeff 0):=(by ext m;v hm:m=0:=Be λi=>E5 i;subst hm;s0);v q1:q=C (q.coeff 0):=(by ext m;v hm:m=0:=Be λi=>E5 i;subst hm;s0);v q5:p.coeff 0≠0:=(by ti z;ta hp;rw[x,z,HI]);tr ⟨q.coeff 0/p.coeff 0,?_⟩
  calc q = C (q.coeff 0):=q1
   _ = C (q.coeff 0/p.coeff 0*p.coeff 0):=by rw[HS _ q5]
   _ = C (q.coeff 0/p.coeff 0)*C (p.coeff 0):=HG _ _ _
   _ = C (q.coeff 0/p.coeff 0)*p:=by rw[<- x]
 | N+1,p,q,hp,h => by
  let e:=MvPolynomial.finSuccEquiv V N;let P:=e p;let Q:=e q;v hP:P≠0:=λz=>hp (e.injective (by simpa [P] using z))
  v u:P*AC Q=AC P*Q:=by
   v z:=congr_arg e (h 0);simp only [HG] at z
   v t:∀ f:T (O (N+1)) V,e (Ab 0 f)=AC (e f):=by
    ti f
    induction f using MvPolynomial.induction_on with
    | C a =>
     rw[pderiv_C,HI]
     have:e (C a)=AE (C a):=by sp[e,D6]
     rw[this,Cl]
    | add f g hf hg => sp[HH,hf,hg]
    | mul_X f i hf =>
     so[HG,Dp,pderiv_X,F0]
     cases i using Fin.cases with
     | zero =>
      simp only [G4,I1,He,HH,HG,MvPolynomial.finSuccEquiv_X_zero,Polynomial.derivative_X,e] at hf ⊢;rw[hf];rg
     | succ j =>
      simp only [Dq (Fin.succ_ne_zero j),I1,Hg,Hj,HG,Em,Cl,e] at hf ⊢;rw[hf];rg
   rw[t q,t p] at z;te z
  v q2:=Zo P Q hP u
  set a:=P.leadingCoeff
  set b:=Q.leadingCoeff
  v ha:a≠0:=C3 hP;let a':=e.symm (AE a);let b':=e.symm (AE b);v y:a'*q=b'*p:=(by ta e.injective;simpa [a',b',P,Q] using q2)
  v k:∀ (l:O N) (f:T (O N) V),Ab l.succ (e.symm (AE f)) =e.symm (AE (Ab l f)):=by
   i2 l f
   induction f using MvPolynomial.induction_on with
   | C c =>
    v hC:e.symm (AE (C c))=C c:=(by ta e.injective;sp[e,D6]);rw[pderiv_C,hC,pderiv_C,HI,HI]
   | add f g hf hg => sp[HH,hf,hg]
   | mul_X f i hf =>
    v hX:e.symm (AE (X i))=X i.succ:=(by ta e.injective;sp[e,Em]);so[HG,hX,Dp,pderiv_X,hf];bc q0:i=l
    ·subst q0;so[G4,I1,He,HH,HG,hX]
    ·v qb:i.succ≠l.succ:=λh=>q0 (Fin.succ_injective _ h);simp only [Dq q0,Dq qb,I1,Hg,Hj,HG,hX]
  v q8:∀ l:O N,a*Ab l b=Ab l a*b:=by
   ti l;v t:=congr_arg (Ab l.succ) y;simp only [Dp,I1] at t
   v n:Ab l.succ a'*q*p =Ab l.succ b'*p*p:=by
    v h1:=h l.succ
    linear_combination p*t-a'*h1-Ab l.succ p*y
   v r:Ab l.succ a'*q=Ab l.succ b'*p :=I6 hp n;v s:a'*Ab l.succ b'*p =Ab l.succ a'*b'*p:=(by linear_combination -a'*r+Ab l.succ a'*y);v d:a'*Ab l.succ b'=Ab l.succ a'*b' :=I6 hp s
   rw[show Ab l.succ b'=e.symm (AE (Ab l b)) from
      k l b,
     show Ab l.succ a'=e.symm (AE (Ab l a)) from
      k l a] at d
   v w:=congr_arg e d;simp only [a',b',HG,AlgEquiv.apply_symm_apply] at w;rw[<- Ga,<- Ga] at w;te Polynomial.C_injective w
  obtain⟨c,hc⟩:=Zp a b ha q8;tr ⟨c,?_⟩;ta e.injective;v q6:e (C c*p)=AE (C c)*P:=(by rw[HG];congr 1;sp[e,D6]);rw[q6];v q9:AE a≠(0:Polynomial (T (O N) V)) :=Polynomial.C_ne_zero.mpr ha;ta I5 q9
  calc AE a*Q = AE b*P:=q2
   _ = AE (C c*a)*P:=by rw[hc]
   _ = AE a*(AE (C c)*P):=by rw[HG];rg
lemma Zq {R:Type*}[CommRing R][IsDomain R]{k:U}(v:O k->FractionRing R)(t:v≠0) :∃ (a:O k->R) (d:R),d≠0∧a≠0 ∧ ∀ j,algebraMap R (FractionRing R) (a j)=algebraMap R (FractionRing R) d*v j:=by
 classical
 v g:∀ j:O k,∃ p:R × nonZeroDivisors R,algebraMap R (FractionRing R) p.1=algebraMap R (FractionRing R) (p.2:R)*v j:=by ti j;obtain⟨⟨x,s⟩,hxs⟩:=IsLocalization.surj (nonZeroDivisors R) (v j);tr ⟨⟨x,s⟩,?_⟩;rw[Ha,hxs]
 choose p hp using g
 let d:R:=∏ j:O k,((p j).2:R);v f:d≠0:=(by tr Finset.prod_ne_zero_iff.mpr λj _=>?_;te nonZeroDivisors.ne_zero (p j).2.2);let a:O k->R:=λj=>(p j).1*∏ i∈AV j,((p i).2:R)
 v q:∀ j,algebraMap R (FractionRing R) (a j) =algebraMap R (FractionRing R) d*v j:=by
  ti j;so[a,d,HG];v b:∏ i:O k,((p i).2:R) =((p j).2:R)*∏ i∈AV j,((p i).2:R):=(by te (DS Bw (λi=>((p i).2:R)) (A5 j)).symm);rw[b,HG]
  calc algebraMap R (FractionRing R) (p j).1 *algebraMap R (FractionRing R) (∏ i∈AV j,((p i).2:R)) = (algebraMap R (FractionRing R) ((p j).2:R)*v j) *algebraMap R (FractionRing R) (∏ i∈AV j,((p i).2:R)):=by rw[hp j]
   _ = algebraMap R (FractionRing R) ((p j).2:R) *algebraMap R (FractionRing R) (∏ i∈AV j,((p i).2:R))*v j:=by rg
 v w:a≠0:=(by ti y;ta t;funext j;v m:=q j;rw[y,Bz,HI] at m;v u:algebraMap R (FractionRing R) d≠0:=(by ti z;te f (Cg R (FractionRing R) (by simpa using z)));te (mul_eq_zero.mp m.symm).resolve_left u);te ⟨a,d,f,w,q⟩
lemma Zr {N k:U}(Φ:O k->T (O N) V)(qA:LinearIndependent V Φ)(A:Finset (O N →₀ U))(h0:(0:O N →₀ U)∈A)(qc:∀ α∈A,∀ l:O N, (λj=>algebraMap (T (O N) V) (FractionRing (T (O N) V)) (Zd (α+A0 l 1) (Φ j))) ∈ CY (FractionRing (T (O N) V)) (Set.image (fun β=>λj => algebraMap (T (O N) V) (FractionRing (T (O N) V)) (Zd β (Φ j))) (A:Set (O N →₀ U)))) :CY (FractionRing (T (O N) V)) (Set.image (fun β=>λj => algebraMap (T (O N) V) (FractionRing (T (O N) V)) (Zd β (Φ j))) (A:Set (O N →₀ U)))=⊤:=by
 classical
 let R:=T (O N) V;let K:=FractionRing R;let z:=algebraMap R K;let s:(O N →₀ U)->(O k->K):=fun α j=>z (Zd α (Φ j));let W:Submodule K (O k->K):=CY K (s '' (A:Set (O N →₀ U)));bk qF;v qM:BR K W<BR K (O k->K):=(by v h1:=CV (lt_top_iff_ne_top.mpr qF);rwa [finrank_top] at h1)
 let q0:(O k->K) →ₗ[K] (W →ₗ[K] K) :=
  {toFun:=λc =>
    {toFun:=λw=>∑ j:O k,c j*w.1 j
     map_add':=λx y=>by sp[Hd,Av]
     map_smul':=λr x=>by sp[Al];congr 1;ext j;rg}
   map_add':=λc₁ c₂=>by ext w;sp[add_mul,Av]
   map_smul':=λr c=>by ext w;sp[Al];congr 1;ext j;rg}
 v qb:LinearMap.ker q0≠⊥:=(by ti qs;v qw:Dr q0:=LinearMap.ker_eq_bot.mp qs;v qL:BR K (O k->K)<=BR K (W →ₗ[K] K) :=LinearMap.finrank_le_finrank_of_injective qw;v qH:BR K (W →ₗ[K] K)=BR K W:=(by rw[Module.finrank_linearMap,Module.finrank_self,He]);to);obtain⟨c,qg,ql⟩:=Submodule.exists_mem_ne_zero_of_ne_bot qb;obtain⟨a0,d0,_,qi,qh⟩:=Zq c ql;let IsOrth:(O k->R)->Prop:=λa =>a≠0∧∀ w∈W,∑ j:O k,z (a j)*w j=0
 v q4:IsOrth a0:=by
  tr ⟨qi,λw hw=>?_⟩
  v qG:∑ j:O k,c j*w j=0:=by
   have:=LinearMap.mem_ker.mp qg
   te LinearMap.congr_fun this ⟨w,hw⟩
  calc ∑ j:O k,z (a0 j)*w j = ∑ j:O k,z d0*c j*w j:=by
           tr A3 rfl λj _=>by rw[qh j]
   _ = z d0*∑ j:O k,c j*w j:=by
           rw[Al];tr A3 rfl λj _=>by rg
   _ = 0:=by rw[qG,Hg]
 let f:(O k->R)->U:=λa=>(Finset.univ.filter (λj=>a j≠0)).card;v qq:∃ n,∃ a,IsOrth a∧f a=n:=⟨f a0,a0,q4,rfl⟩;obtain⟨a,d,q7⟩:=F7 qq
 v qd:∀ b,IsOrth b->f a<=f b:=λb hb=>by
  rw[q7];te Gr qq ⟨b,hb,rfl⟩
 v qe:∃ g:O k,a g≠0:=(by bk qj;push Not at qj;te d.1 (funext qj));obtain⟨g,q5⟩:=qe
 v t:∀ l:O N,∀ w∈W,∑ j:O k,z (Ab l (a j))*w j=0:=by
  i3 l w hw;tr Submodule.span_induction (p:=λw _ =>∑ j:O k,z (Ab l (a j))*w j=0) ?_ ?_ ?_ ?_ hw
  ·rintro _ ⟨α,hα,rfl⟩
   v q1:∑ j:O k,a j*Zd α (Φ j)=0:=(by ta Cg R K;so[HL,HG,HI];te d.2 (s α) (Cy ⟨α,hα,rfl⟩));v q2:=congr_arg (Ab l) q1;simp only [HL,Dp,Zk,HI] at q2;v q3:∑ j:O k,a j*Zd (α+A0 l 1) (Φ j)=0:=(by ta Cg R K;so[HL,HG,HI];te d.2 (s (α+A0 l 1)) (qc α hα l))
   v q9:∑ j:O k,Ab l (a j)*Zd α (Φ j)=0:=by
    v m:∑ j:O k,(a j*(C ((α l+1:U):V)*Zd (α+A0 l 1) (Φ j)) +Zd α (Φ j)*Ab l (a j))=0:=(by simpa [I1,Ha,mul_left_comm,Hb] using q2);rw[Av] at m
    v qo:∑ j:O k,a j*(C ((α l+1:U):V)*Zd (α+A0 l 1) (Φ j))=0:=by
     calc ∑ j:O k,a j*(C ((α l+1:U):V)*Zd (α+A0 l 1) (Φ j)) = C ((α l+1:U):V) *∑ j:O k,a j*Zd (α+A0 l 1) (Φ j):=by
             rw[Al];tr A3 rfl λj _=>by rg
      _ = 0:=by rw[q3,Hg]
    rw[qo,Hj] at m;simpa [Ha] using m
   v qz:=congr_arg z q9;simpa [s,HL,HG,HI] using qz
  ·s0
  ·intro x y _ _ hx hy;so[DM,Hd,Av,hx,hy,Hi]
  ·intro r x _ hx;so[Bp,I1]
   calc ∑ j:O k,z (Ab l (a j))*(r*x j) = r*∑ j:O k,z (Ab l (a j))*x j:=by
           rw[Al];tr A3 rfl λj _=>by rg
    _ = 0:=by rw[hx,Hg]
 v qk:∀ (j:O k) (l:O N),a g*Ab l (a j)=Ab l (a g)*a j:=by
  i2 j l;let b:O k->R:=λi=>a g*Ab l (a i)-Ab l (a g)*a i;bc qp:b=0
  ·te sub_eq_zero.mp (congr_fun qp j)
  ·exfalso
   v qa:IsOrth b:=by
    tr ⟨qp,λw hw=>?_⟩
    calc ∑ i:O k,z (b i)*w i = z (a g)*(∑ i:O k,z (Ab l (a i))*w i) -
             z (Ab l (a g))*(∑ i:O k,z (a i)*w i):=by
            so[b,map_sub,HG,sub_mul,Bj,Al]
            congr 1 <;> tr A3 rfl λi _=>by rg
     _ = 0:=by rw[t l w hw,d.2 w hw];rg
   v qB:Finset.univ.filter (λi=>b i≠0) ⊂
     Finset.univ.filter (λi=>a i≠0):=by
    rw[Finset.ssubset_iff_subset_ne];tr ⟨λi hi=>?_,λheq=>?_⟩
    ·simp only [Bx,A5,true_and] at hi ⊢;ti qt;ta hi;sp[b,qt]
    ·v u:g∈Finset.univ.filter (λi=>a i≠0):=by sp[q5]
     rw[<- heq] at u;simp only [Bx,A5,true_and,b] at u;te u (by rg)
   v qx:f b<f a:=Finset.card_lt_card qB;v qv:f a<=f b:=qd b qa;to
 v qf:∀ j:O k,∃ q:V,a j=C q*a g:=λj =>Zp (a g) (a j) q5 (qk j)
 choose q hq using qf
 v qC:q g=1:=by
  v h1:C (q g)*a g=C (1:V)*a g:=by rw[<- hq g,HJ,Hf]
  v h2:C (q g)=C (1:V):=I6 q5 h1;te MvPolynomial.C_injective (O N) V h2
 v qm:∑ j:O k,q j•Φ j=0:=by
  v q1:∑ j:O k,a j*Φ j=0:=(by ta Cg R K;so[HL,HG,HI];v qD:=d.2 (s 0) (Cy ⟨0,h0,rfl⟩);simpa [s,Zi] using qD)
  v qy:a g*(∑ j:O k,q j•Φ j)=0:=by
   rw[Al]
   calc ∑ j:O k,a g*(q j • Φ j) = ∑ j:O k,a j*Φ j:=by
           tr A3 rfl λj _=>?_;rw[hq j,D9,Ds];rg
    _ = 0:=q1
  te (mul_eq_zero.mp qy).resolve_left q5
 v q8:∀ j,q j=0:=λj =>Fintype.linearIndependent_iff.mp qA q qm j
 have:=q8 g
 rw[qC] at this;te one_ne_zero this
lemma Zs {N k:U}
  (Φ:O k->T (O N) V) (qf:LinearIndependent V Φ) :
  ∃ β:O k->(O N →₀ U),(∀ i,(β i).sum (λ_ v=>v)<k) ∧(BJ (λi j=>Zd (β i) (Φ j))).det≠0:=by
 classical
 cases k with
 | zero =>
  te ⟨λi=>E5 i,λi=>E5 i,by s0⟩
 | succ k' =>
  let k:=k'+1;let R:=T (O N) V;let K:=FractionRing R;let ι:=algebraMap R K;let p:(O N →₀ U)->(O k->K):=λw j=>ι (Zd w (Φ j))
  let g:U->Finset (O N →₀ U):=λs =>(AH (λ_:O N=>Br (s+1))).image
    (λf=>Af f) |>.filter (λw=>w.sum (λ_ v=>v)<=s)
  v q:∀ s w,w∈g s ↔ w.sum (λ_ v=>v)<=s:=by
   i2 s w;so[g,Bx,Da,AR,Bh];l0
   ·te λh=>h.2
   ·ti x;tr ⟨⟨λi=>w i,λi=>?_,?_⟩,x⟩
    ·v hi:w i<=w.sum (λ_ v=>v):=by
      bc h0:w i=0
      ·to
      ·te Finset.single_le_sum (f:=λj=>w j) (λ_ _=>BK _)
        (EK h0)
     te CZ (hi.trans x)
    ·ext i;s0
  let W:U->Submodule K (O k->K):=λs =>CY K (p '' (g s:Set (O N →₀ U)))
  v d:∀ s₁ s₂,s₁<=s₂->W s₁<=W s₂:=λs₁ s₂ x=>by
   tr Submodule.span_mono (Set.image_mono ?_);i2 w q5;rw[EV,q] at q5 ⊢;to
  v q0:W k'=⊤:=by
   bk qi
   v r:∀ s ≤ k',s+1<=BR K (W s):=by
    i2 s hs
    induction s with
    | zero =>
     v z:p 0∈W 0:=Cy ⟨0,(q 0 0).mpr (by s0),rfl⟩;v q3:p 0≠0:=(by ti h0;v ql:Φ 0=0:=(by v qg:=congr_fun h0 0;simp only [p,Zi,Bz] at qg;te Cg R K (by rw[HI];te qg));te qf.ne_zero 0 ql);v n:W 0≠⊥:=λhbot=>q3 (by rw[hbot] at z;simpa using z);te ES (mt Submodule.finrank_eq_zero.mp n)
    | succ m ih =>
     v hm:m<=k':=by to
     v qt:=ih hm;bc qh:W m=W (m+1)
     ·exfalso;v a:∀ w∈g m,∀ l:O N,p (w+A0 l 1)∈W m:=(by i3 w q5 l;rw[qh];tr Cy ⟨w+A0 l 1,?_,rfl⟩;rw[EV,q];rw[q] at q5;v qs:(w+A0 l 1).sum (λ_ v=>v) =w.sum (λ_ v=>v)+1:=(by rw[Finsupp.sum_add_index' (λ_=>rfl) (λ_ _ _=>rfl),Finsupp.sum_single_index rfl]);to)
      v qm:=Zr Φ qf (g m)
       ((q m 0).mpr (by s0)) a
      te qi (top_unique (by rw[<- qm];te d m k' hm))
     ·v qp:W m<W (m+1):=lt_of_le_of_ne (d m (m+1) (Nat.le_succ m)) qh;v qn:=CV qp;to
   v qu:=r k' HF;v x:BR K (W k')<BR K (O k->K):=(by v h1:=CV (lt_top_iff_ne_top.mpr qi);rwa [finrank_top] at h1);rw[Fj] at x;to
  obtain⟨B,y,c,t⟩ :=exists_linearIndependent K (p '' (g k':Set (O N →₀ U)));v q2:CY K B=⊤:=c.trans q0;v q6:B.Finite:=(Set.Finite.image p (g k').finite_toSet).subset y
  let:Fintype B:=q6.fintype
  v qd:Gw B=k:=(by let b:Module.Basis B K (O k->K):=Module.Basis.mk t (by rw[Subtype.range_coe,q2]);v q4:=Module.finrank_eq_card_basis b;rw[Fj] at q4;te q4.symm);let e:O k ≃ B:=(DC qd).symm;v qb:∀ i:O k,∃ w∈g k',p w=(e i).1:=λi=>y (e i).2
  choose β hβ_mem hβ_eq using qb
  tr ⟨β,λi=>?_,?_⟩
  ·v qj:=hβ_mem i;rw[q] at qj;to
  ·ti qe;v qa:(BJ (λi j=>ι (Zd (β i) (Φ j)))).det=0:=(by v h1:=congr_arg ι qe;rw[Ct,HI] at h1;v hM:(BJ (λi j=>Zd (β i) (Φ j))).map ι =BJ (λi j=>ι (Zd (β i) (Φ j))):=(by ext i j;rfl);rwa [DG,hM] at h1);v q7:LinearIndependent K (λi:O k=>p (β i)):=(by v q9:(λi:O k=>p (β i))=Subtype.val∘e:=(by ext i j;te congr_fun (hβ_eq i) j);rw[q9];te t.comp e e.injective);let M:Matrix (O k) (O k) K:=BJ (λi j=>p (β i) j);v q8:IsUnit M:=Matrix.linearIndependent_row_iff_isUnit.mp q7;v u:IsUnit M.det:=(Matrix.isUnit_iff_isUnit_det M).mp q8;te u.ne_zero qa
end
section
open MvPolynomial Finset BigOperators
def Zt {q:Type*}(k:q->V):T q V →+* T q V :=MvPolynomial.eval₂Hom C (λi=>X i+C (k i))
lemma Zu {k:Type*}(q:k->V)(i:k) :Zt q (X i)=X i+C (q i):=by sp[Zt]
lemma Zv {k:Type*}(q:k->V)(c:V) :Zt q (C c)=C c:=by sp[Zt]
lemma Zw {w:Type*} (j k:w->V) (P:T w V) :
  Zt j (Zt k P)=Zt (λi=>j i+k i) P:=by
 induction P using MvPolynomial.induction_on with
 | C a => sp[Zt]
 | add p q hp hq => sp[HH,hp,hq]
 | mul_X p i hp => sp[HG,Zu,Zv,hp,HH,add_assoc]
lemma Zx {k:Type*} (P:T k V) :
  Zt (0:k->V) P=P:=by
 induction P using MvPolynomial.induction_on with
 | C a => sp[Zt]
 | add p q hp hq => sp[HH,hp,hq]
 | mul_X p i hp => sp[HG,Zu,hp]
lemma Zy {n:Type*} [DecidableEq n] (r:n->V)
  (P:T n V) (w:n →₀ U) :
  (Zt r P).coeff w=Am r (Zd w P):=by
 induction P using MvPolynomial.induction_on' with
 | add p q hp hq => sp[HH,Zg,hp,hq]
 | monomial e a =>
  rw[monomial_eq,Finsupp.prod,HG,Zv,Zh,coeff_C_mul,HG,eval_C];congr 1;v t:(∏ i∈e.support,(X i:T n V)^e i)=monomial e 1:=(by rw[monomial_eq,HJ,Hf];rfl);rw[t]
  v qa:Am r (Zd w (monomial e 1)) =if w<=e then (∏ i∈w.support,(A9 (e i) (w i):V)) *∏ i∈(e-w).support,(r i)^((e-w) i) else 0:=by
   bc d:w<=e
   ·rw[HQ d]
    v q5:Zd w (monomial e (1:V)) =monomial (e-w) (∏ i∈w.support,(A9 (e i) (w i):V)):=by
     ext m;rw[Ze,A8,A8];bc hm:e-w=m
     ·subst hm;rw[HQ rfl,HQ (I3 d).symm,He,Gs];tr AO rfl λi _=>?_;v z:(e-w) i+w i=e i:=(by so[B1];te FW (d i));rw[z]
     ·v q6:e≠m+w:=λh=>hm (by
       have:=congr_arg (· - w) h;simpa using this)
      rw[HP hm,HP q6,Hg]
    rw[q5,eval_monomial,Finsupp.prod]
   ·rw[HP d];v q5:Zd w (monomial e (1:V))=0:=(by ext m;rw[Ze,A8];v q6:e≠m+w:=λh=>d (by rw[h];ti i;te Nat.le_add_left _ _);sp[q6]);rw[q5,HI]
  rw[qa];rw[<- t,HM];v qc:∀ i∈e.support,Zt r ((X i:T n V)^e i) =∑ k∈Br (e i+1),monomial (A0 i k) ((A9 (e i) k:V)*(r i)^(e i-k)):=(by intro i _;rw[HK,Zu,add_pow];tr A3 rfl λk _=>?_;rw[monomial_eq,C8 (by s0),HG,HK,map_natCast];rg);rw[AO rfl qc,Finset.prod_sum];rw[coeff_sum]
  v q7:∀ f:(i:n)->i∈e.support->U,(∏ i∈e.support.attach,monomial (A0 i.1 (f i.1 i.2))
      ((A9 (e i.1) (f i.1 i.2):V)*(r i.1)^(e i.1-f i.1 i.2))).coeff w =
    if (∑ i∈e.support.attach,A0 i.1 (f i.1 i.2))=w then
     ∏ i∈e.support.attach,((A9 (e i.1) (f i.1 i.2):V)*(r i.1)^(e i.1-f i.1 i.2))
    else 0:=by
   ti f
   v q2:∀ (s:Finset {x // x∈e.support}),(∏ i∈s,monomial (A0 i.1 (f i.1 i.2))
      ((A9 (e i.1) (f i.1 i.2):V)*(r i.1)^(e i.1-f i.1 i.2))) =
     monomial (∑ i∈s,A0 i.1 (f i.1 i.2))
      (∏ i∈s,((A9 (e i.1) (f i.1 i.2):V)*(r i.1)^(e i.1-f i.1 i.2))):=by
    ti s
    induction s using Finset.induction_on with
    | empty => sp[monomial_zero']
    | insert a s ha ih =>
     rw[Bb ha,AP ha,Bb ha,ih,monomial_mul]
   rw[q2,A8]
  simp_rw [q7]
  bc d:w<=e
  ·rw[HQ d];let u:(i:n)->i∈e.support->U:=λi _=>w i;v l:u∈Finset.pi e.support (λi=>Br (e i+1)):=(by rw[Finset.mem_pi];intro i _;rw[Bh];te CZ (d i));rw[Ac u]
   ·v c:∑ i∈e.support.attach,A0 i.1 (u i.1 i.2)=w:=by
     ext j;rw[En];bc hj:j∈e.support
     ·rw[Ac ⟨j,hj⟩]
      ·sp[u]
      ·intro b _ hb;rw[AL,HP (λh=>hb (Subtype.ext h))]
      ·ti h;te HR (Cb _ _) h
     ·rw[Ay]
      ·v q8:e j=0:=Ae hj;v qe:w j<=e j:=d j;to
      ·intro b _;rw[AL,HP (λ(h:b.1=j)=>hj (h ▸ b.2))]
    rw[HQ c,BV];congr 1
    ·rw[FX e.support (λi=>(A9 (e i) (w i):V))];symm;tr AN (λi z=>?_) (λi _ z=>?_)
     ·rw[As] at z ⊢;ti q8;te z (DN (q8 ▸ d i))
     ·rw[Ae z];s0
    ·rw[FX e.support (λi=>(r i)^(e i-w i))];symm;tr AN (λi z=>?_) (λi _ z=>?_)
     ·rw[As] at z ⊢;simp only [B1] at z;to
     ·rw[Finsupp.notMem_support_iff] at z;simp only [B1] at z;rw[show (e-w) i=0 from z,HY]
   ·i3 g hg qb;rw[HP];ti y;ta qb;funext i z;v h1:=congr_arg (λm:n →₀ U=>m i) y;rw[En] at h1;rw[Ac ⟨i,z⟩] at h1
    ·simpa [u] using h1
    ·intro b _ hb;rw[AL,HP (λh=>hb (Subtype.ext h))]
    ·ti h;te HR (Cb _ _) h
   ·ti h;te HR l h
  ·rw[HP d];ta Ay;i2 g hg;rw[HP];ti y;ta d;ti j;v h1:=congr_arg (λm:n →₀ U=>m j) y;change (∑ i∈e.support.attach,A0 i.1 (g i.1 i.2)) j=w j at h1;rw[En] at h1;rw[<- h1];bc hj:j∈e.support
   ·rw[Ac ⟨j,hj⟩]
    ·rw[BH];v q3:=Finset.mem_pi.mp hg j hj;rw[Bh] at q3;te Nat.le_of_lt_succ q3
    ·intro b _ hb;rw[AL,HP (λh=>hb (Subtype.ext h))]
    ·ti h;te HR (Cb _ _) h
   ·rw[Ay]
    ·te BK _
    ·intro b _;rw[AL,HP (λ(h:b.1=j)=>hj (h ▸ b.2))]
lemma Zz {t:Type*}[DecidableEq t](q k:t →₀ U)(P:T t V) :Zd q (Zd k P) = C (∏ i∈(q+k).support,(A9 (q i+k i) (q i):V)) * Zd (q+k) P:=by
 ext m;rw[Ze,Ze,coeff_C_mul,Ze]
 v h1:m+q+k=m+(q+k):=by abel
 rw[h1]
 v w:(∏ i∈q.support,(A9 (m i+q i) (q i):V)) *(∏ i∈k.support,(A9 ((m+q) i+k i) (k i):V)) =(∏ i∈(q+k).support,(A9 (q i+k i) (q i):V)) *(∏ i∈(q+k).support,(A9 (m i+(q+k) i) ((q+k) i):V)):=by
  v p:q.support ⊆ (q+k).support:=(by i2 i j;rw[As] at j ⊢;s0;to);v b:k.support ⊆ (q+k).support:=(by i2 i j;rw[As] at j ⊢;s0;to)
  v a:∏ i∈q.support,(A9 (m i+q i) (q i):V) =∏ i∈(q+k).support,(A9 (m i+q i) (q i):V) :=AN p (λi _ j=>by rw[Ae j];s0)
  v l:∏ i∈k.support,(A9 ((m+q) i+k i) (k i):V) =∏ i∈(q+k).support,(A9 ((m+q) i+k i) (k i):V) :=AN b (λi _ j=>by rw[Ae j];s0)
  rw[a,l,<- BV,<- BV];tr AO rfl λi _=>?_;so[AG]
  tm (by
   v y:A9 (m i+q i) (q i)*A9 (m i+q i+k i) (k i) =A9 (q i+k i) (q i)*A9 (m i+(q i+k i)) (q i+k i):=by
    v g:=BS (by to:q i<=m i+q i);v f:=BS (by to:k i<=m i+q i+k i);v d:=BS (by to:q i+k i<=m i+q i+k i);v z:=BS (by to:q i<=q i+k i)
    v n:m i+q i-q i=m i:=by to
    v c:m i+q i+k i-k i=m i+q i:=by to
    v r:m i+q i+k i-(q i+k i)=m i:=by to
    v s:q i+k i-q i=k i:=by to
    rw[n] at g;rw[c] at f;rw[r] at d;rw[s] at z
    v u:m i+(q i+k i)=m i+q i+k i:=by to
    rw[u];v x:0<(q i).factorial*(k i).factorial*(m i).factorial*(m i+q i).factorial*(q i+k i).factorial:=(by tp);ta Nat.eq_of_mul_eq_mul_right x
    calc A9 (m i+q i) (q i)*A9 (m i+q i+k i) (k i) *((q i).factorial*(k i).factorial*(m i).factorial*(m i+q i).factorial*(q i+k i).factorial) = (A9 (m i+q i) (q i)*(q i).factorial*(m i).factorial) *(A9 (m i+q i+k i) (k i)*(k i).factorial*(m i+q i).factorial) *(q i+k i).factorial:=by rg
     _ = (m i+q i).factorial*(m i+q i+k i).factorial*(q i+k i).factorial:=by rw[g,f]
     _ = (A9 (q i+k i) (q i)*(q i).factorial*(k i).factorial) *(A9 (m i+q i+k i) (q i+k i)*(q i+k i).factorial*(m i).factorial) *(m i+q i).factorial:=by rw[d,z];rg
     _ = A9 (q i+k i) (q i)*A9 (m i+q i+k i) (q i+k i) *((q i).factorial*(k i).factorial*(m i).factorial*(m i+q i).factorial*(q i+k i).factorial):=by rg
   te y :
    (A9 (m i+q i) (q i):U)*A9 (m i+q i+k i) (k i) =
    A9 (q i+k i) (q i)*A9 (m i+(q i+k i)) (q i+k i))
 p0
 calc (∏ i∈q.support,(A9 (m i+q i) (q i):V)) *((∏ i∈k.support,(A9 ((m+q) i+k i) (k i):V))*P.coeff (m+(q+k))) = ((∏ i∈q.support,(A9 (m i+q i) (q i):V)) *(∏ i∈k.support,(A9 ((m+q) i+k i) (k i):V)))*P.coeff (m+(q+k)):=by rg
  _ = ((∏ i∈(q+k).support,(A9 (q i+k i) (q i):V)) *(∏ i∈(q+k).support,(A9 (m i+(q+k) i) ((q+k) i):V)))*P.coeff (m+(q+k)):=by rw[w]
  _ = (∏ i∈(q+k).support,(A9 (q i+k i) (q i):V)) *((∏ i∈(q+k).support,(A9 (m i+(q+k) i) ((q+k) i):V))*P.coeff (m+(q+k))):=by rg
lemma ZA {m:U}(w:O m->V)(d:O m->U)(f g:T (O m) V)(q k:J)(z:∀ j:O m →₀ U,(∑ h:O m,(j h:J)/(d h:J))<q ->Am w (Zd j f)=0)(x:∀ j:O m →₀ U,(∑ h:O m,(j h:J)/(d h:J))<k ->Am w (Zd j g)=0)(j:O m →₀ U)(s:(∑ h:O m,(j h:J)/(d h:J))<q+k) :Am w (Zd j (f*g))=0:=by
 rw[<- Zy,HG,Bq];ta Ay;i2 p b;rw[BA] at b;rw[Zy,Zy];v y:(∑ h:O m,(p.1 h:J)/(d h:J)) +(∑ h:O m,(p.2 h:J)/(d h:J)) =∑ h:O m,(j h:J)/(d h:J):=(by rw[<- Av];tr A3 rfl λh _=>?_;rw[<- add_div,<- El,<- AG,b]);bc t:(∑ h:O m,(p.1 h:J)/(d h:J))<q
 ·rw[z p.1 t,Hh]
 ·v u:(∑ h:O m,(p.2 h:J)/(d h:J))<k:=by tl
  rw[x p.2 u,Hg]
lemma ZB {m k:U} (p:O m->V) (d:O m->U)
  (f:O k->T (O m) V) (w:O k->J)
  (b:∀ i:O k,∀ q:O m →₀ U,(∑ h:O m,(q h:J)/(d h:J))<w i ->Am p (Zd q (f i))=0)
  (q:O m →₀ U) (j:(∑ h:O m,(q h:J)/(d h:J))<∑ i:O k,w i) :
  Am p (Zd q (∏ i:O k,f i))=0:=by
 induction k generalizing q with
 | zero =>
  simp at j
  v g:0<=∑ h:O m,(q h:J)/(d h:J) :=Eo λh _=>by tp
  tl
 | succ k ih =>
  rw[DO];rw[DU] at j
  te ZA p d _ _ (∑ i:O k,w i.castSucc) (w (Aa k))
   (fun γ hγ=>ih (λi=>f i.castSucc) (λi=>w i.castSucc)
    (λi=>b i.castSucc) γ hγ)
   (b (Aa k)) q j
lemma ZC {q j R:Type*} [DecidableEq q] [CommRing R]
  (k:q →₀ U) (s:Finset j) (f:j->T q R) :
  Zd k (∑ i∈s,f i)=∑ i∈s,Zd k (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => so[Finset.sum_empty];ext m;sp[Ze]
 | insert a s ha ih => rw[AP ha,Zg,ih,AP ha]
lemma ZD {m k:U}(p:O m->V)(d:O m->U)(M:Matrix (O k) (O k) (T (O m) V))(f:O k->O k->J)(Θ:J)(x:∀ i j:O k,∀ w:O m →₀ U,(∑ h:O m,(w h:J)/(d h:J))<f i j ->Am p (Zd w (M i j))=0)(z:∀ q:Ef (O k),Θ<=∑ i:O k,f i (q i))(w:O m →₀ U)(y:(∑ h:O m,(w h:J)/(d h:J))<Θ) :Am p (Zd w M.det)=0:=by
 rw[Ew,ZC];rw[HL];ta Ay;intro q _
 rw[show CR q•∏ i:O k,M (q i) i =C ((CR q:o):V)*∏ i:O k,M (q i) i by
    rw[Units.smul_def,zsmul_eq_mul];s0]
 rw[Zh,HG,eval_C]
 v g:(∏ i:O k,M (q i) i)=∏ i:O k,M i (q.symm i):=by
  te Fintype.prod_equiv q _ _ (λi=>by s0)
 rw[g]
 v b:Am p (Zd w (∏ i:O k,M i (q.symm i)))=0 :=ZB p d (λi=>M i (q.symm i)) (λi=>f i (q.symm i))
   (λi=>x i (q.symm i)) w (GR y (z q.symm))
 rw[b,Hg]
lemma ZE {u:O 2->o}(c:u 0≠0)(P:T (O 1) V)(k:U)(r:∀ j<k,Am (λ_:O 1=>-(u 1:V)/(u 0:V)) (Zd (A0 0 j) P)=0) :(C (u 0:V)*X 0+C (u 1:V))^k∣P:=by
 let q:O 1->V:=λ_=>-(u 1:V)/(u 0:V);let Q:T (O 1) V:=Zt q P;v w:∀ j<k,Q.coeff (A0 0 j)=0:=(by i2 j hj;rw[Zy];te r j hj)
 v p:(X (0:O 1):T (O 1) V)^k∣Q:=by
  tr ⟨∑ m∈Q.support,monomial (m-A0 0 k) (Q.coeff m),?_⟩;ext m;rw[Al,coeff_sum]
  v g:∀ e∈Q.support,((X (0:O 1):T (O 1) V)^k *monomial (e-A0 0 k) (Q.coeff e)).coeff m =if e=m then Q.coeff e else 0:=by
   i2 e he
   v q5:k<=e 0:=by
    bk z
    push Not at z
    v f:e=A0 0 (e 0):=by
     te Be (λi=>by fc i;s0)
    v a:Q.coeff e=0:=(by rw[f];te w (e 0) z);te (Ad he) a
   v l:(X (0:O 1):T (O 1) V)^k=monomial (A0 0 k) 1:=(by rw[monomial_eq,HJ,Hf,C8 (by s0)]);rw[l,monomial_mul,Hf,A8]
   v s:A0 (0:O 1) k+(e-A0 0 k)=e:=by
    te Be (λi=>by fc i;s0;to)
   rw[s]
  rw[A3 rfl g];bc x:m∈Q.support
  ·rw[Ac m]
   ·s0
   ·intro b _ n;sp[n]
   ·ti h;te HR x h
  ·rw[A7 x];symm;ta Ay;i2 b hb;sp[show b≠m from λh=>x (h ▸ hb)]
 obtain⟨R,hR⟩:=p;v d:P=Zt (λ_=>-q 0) Q:=(by dsimp only [Q];rw[Zw];v h0:(λi:O 1=>-q 0+q i)=(0:O 1->V):=(by funext i;fc i;sp[q]);rw[h0,Zx]);rw[d,hR,HG,HK,Zu];v t:(X 0+C (-q 0):T (O 1) V) =C ((u 0:V)⁻¹)*(C (u 0:V)*X 0+C (u 1:V)):=(by v y:(u 0:V)≠0:=AB c;dsimp only [q];rw[Hd,<- Hb,<- HG,<- HG,HW y,HJ,Hf];congr 1;f0);rw[t,I7]
 te ⟨C ((u 0:V)⁻¹)^k*Zt (λ_=>-q 0) R,by rg⟩
lemma ZF {u:O 2->o}(hu:Z4 u)(qC:u 0≠0)(d:U)(P:T (O 1) o)(hP:P≠0)(qt:∀ e∈P.support,e 0<=d)(k:U)(qM:∀ j<k,Am (λ_:O 1=>-(u 1:V)/(u 0:V)) (Zd (A0 0 j) (A4 (A6 V) P))=0) :(Z0 u)^k<=Z1 P:=by
 v qB:=ZE qC (A4 (A6 V) P) k qM;let q1:T (O 1) o->T (O 2) o:=λf =>∑ e∈f.support,monomial (A0 0 (e 0)+A0 1 (d-e 0)) (f.coeff e);let Ph:T (O 2) o:=q1 P
 v qe:∀ e∈P.support,Ph.coeff (A0 0 (e 0)+A0 1 (d-e 0))=P.coeff e:=by
  i2 e c;so[Ph,q1,coeff_sum,A8];rw[Ac e]
  ·s0
  ·i3 b hb qv;rw[ite_eq_right_iff];ti w;exfalso;ta qv;tr Be λi=>?_;fc i
   have:=congr_arg (λm:O 2 →₀ U=>m 0) w
   simpa using this
  ·ti h;te HR c h
 v qu:Ph≠0:=by
  obtain⟨e,c⟩:=Ar (An hP);ti y
  have:=qe e c
  rw[y,AddMonoidAlgebra.coeff_zero] at this;te (Ad c) this.symm
 v q6:Z1 Ph<=Z1 P:=by
  unfold Z1;rw[Bm];intro m _;so[Ph,q1,coeff_sum,A8];bc qD:∃ e∈P.support,A0 (0:O 2) (e 0)+A0 1 (d-e 0)=m
  ·rcases qD with ⟨e,c,rfl⟩;rw[Ac e]
   ·so[↓reduceIte];te Finset.le_sup (f:=λe=>(P.coeff e).natAbs) c
   ·intro b _ qv;rw[ite_eq_right_iff];ti w;exfalso;ta qv;tr Be λi=>?_;fc i
    have:=congr_arg (λm:O 2 →₀ U=>m 0) w;simpa using this
   ·ti h;te HR c h
  ·rw[Ay]
   ·s0
   ·i2 b hb;rw[ite_eq_right_iff];ti w;te HR ⟨b,hb,w⟩ qD
 obtain⟨Q,hQ⟩:=qB;let φ:T (O 1) V →+* Polynomial V :=MvPolynomial.eval₂Hom AE (λ_=>Cq)
 v x:∀ (p:T (O 1) V) (n:U),(φ p).coeff n=p.coeff (A0 0 n):=by
  i2 p n
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
   v s:m=A0 0 (m 0) :=Be λi=>by fc i;s0
   rw[s,monomial_eq,C8 (by s0),HG,eval₂Hom_C,HK,eval₂Hom_X',Fi,Polynomial.coeff_X_pow,coeff_C_mul]
   v hX:((X (0:O 1):T (O 1) V)^(m 0)).coeff (A0 0 n) =if n=m 0 then 1 else 0:=by
    rw[X_pow_eq_monomial,A8];bc h:m 0=n
    ·sp[h]
    ·v qw:A0 (0:O 1) (m 0)≠A0 0 n:=λh' =>h (by simpa using congr_arg (λt:O 1 →₀ U=>t 0) h');sp[qw,CA h]
   rw[hX]
  | add p q hp hq => sp[HH,hp,hq]
 v qm:Dr φ:=by
  i3 f g qS;ext e
  v c:e=A0 0 (e 0):=Be λi=>by fc i;s0
  rw[c,<- x f,<- x g,qS]
 v qJ:(φ (A4 (A6 V) P)).natDegree<=d:=by
  rw[Polynomial.natDegree_le_iff_coeff_eq_zero];i2 n hn;rw[x,Ax]
  have:A0 (0:O 1) n ∉ P.support:=by ti qG;have:=qt _ qG;simp at this;to
  rw[A7 this,HI]
 v q3:(φ (C (u 0:V)*X 0+C (u 1:V))).natDegree=1:=(by v qH:(u 0:V)≠0:=AB qC;so[φ,HH,HG,eval₂Hom_C,eval₂Hom_X'];v h1:(AE (u 0:V)*Cq).natDegree=1:=(by rw[Polynomial.natDegree_C_mul qH,Polynomial.natDegree_X]);rw[Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw[Polynomial.natDegree_C,h1];to),h1]);v qp:φ (C (u 0:V)*X 0+C (u 1:V))≠0:=(by ti y;rw[y,Polynomial.natDegree_zero] at q3;to)
 v qc:A4 (A6 V) P≠0:=by
  ti y;ta hP;ext e
  have:=congr_arg (λf=>f.coeff e) y
  rw[Ax,AddMonoidAlgebra.coeff_zero] at this;te Ci this
 v qy:Q≠0:=by ti y;rw[y,Hg] at hQ;te qc hQ
 v qn:φ Q≠0:=λy=>qy (qm (by rw[y,HI]));v qN:(φ (A4 (A6 V) P)).natDegree =k+(φ Q).natDegree:=(by v qi:=congr_arg φ hQ;rw[HG,HK] at qi;rw[qi,Polynomial.natDegree_mul (HC k qp) qn,Polynomial.natDegree_pow,q3,He])
 v qO:k<=d:=by to
 v qr:∀ e∈Q.support,e 0<=d-k:=by
  i2 e c
  v qw:(φ Q).coeff (e 0)≠0:=by
   rw[x]
   v qz:e=A0 0 (e 0):=Be λi=>by fc i;s0
   rw[<- qz];te Ad c
  v k2:=Polynomial.le_natDegree_of_ne_zero qw;to
 let Qh:T (O 2) V :=∑ e∈Q.support,monomial (A0 0 (e 0)+A0 1 (d-k-e 0)) (Q.coeff e)
 v ql:(A4 (A6 V) (Z3 u))^k ∣
   A4 (A6 V) Ph:=by
  tr ⟨Qh,?_⟩;let z:T (O 2) V →+* T (O 1) V :=MvPolynomial.eval₂Hom C (λi:O 2=>if i=0 then X (0:O 1) else 1)
  v r:∀ (e:O 2 →₀ U) (a:V),z (monomial e a)=monomial (A0 0 (e 0)) a:=by
   i2 e a;rw[monomial_eq,Finsupp.prod,HG,eval₂Hom_C,HM]
   v h1:∏ i∈e.support,z ((X i:T (O 2) V)^e i) =(X (0:O 1):T (O 1) V)^e 0:=by
    v qF:∏ i∈e.support,z ((X i:T (O 2) V)^e i) =∏ i:O 2,z ((X i:T (O 2) V)^e i) :=AN (AM _) (λi _ hi=>by
      rw[Ae hi,HY,HJ])
    rw[qF,G5];sp[z]
   rw[h1,monomial_eq,C8 (by s0)]
  v q8:∀ (A B:T (O 2) V),(∀ m∈A.support,m 0+m 1=d)->(∀ m∈B.support,m 0+m 1=d) ->z A=z B->A=B:=by
   intro A B hA hB w;ext m;bc s:m 0+m 1=d
   ·v q5:∀ (F:T (O 2) V),(∀ e∈F.support,e 0+e 1=d) ->(z F).coeff (A0 0 (m 0))=F.coeff m:=by
     i2 F hF
     conv_lhs=>rw[F.as_sum]
     rw[HL,coeff_sum]
     v ht:∀ e∈F.support,(z (monomial e (F.coeff e))).coeff (A0 0 (m 0)) =if e=m then F.coeff e else 0:=by
      i2 e c;rw[r,A8]
      v qs:A0 (0:O 1) (e 0)=A0 0 (m 0) ↔ e=m:=by
       l0
       ·ti y;v qR:e 0=m 0:=(by simpa using congr_arg (λt:O 1 →₀ U=>t 0) y);v k1:=hF e c;tr Be λi=>?_;fc i
        ·te qR
        ·so[Fin.mk_one];to
       ·ti h;rw[h]
      bc h:e=m
      ·rw[HQ (qs.mpr h),HQ h]
      ·rw[HP (mt qs.mp h),HP h]
     rw[A3 rfl ht];bc q0:m∈F.support
     ·rw[Ac m]
      ·s0
      ·intro b _ qa;sp[qa]
      ·ti h;te HR q0 h
     ·rw[Ay (λb hb=>HP (λh:b=m=>q0 (h ▸ hb))),A7 q0]
    rw[<- q5 A hA,<- q5 B hB,w]
   ·v h1:m ∉ A.support:=λh=>s (hA m h);v h2:m ∉ B.support:=λh=>s (hB m h);rw[A7 h1,A7 h2]
  v qq:∀ m∈(A4 (A6 V) Ph).support,m 0+m 1=d:=by
   i2 m s;v qT:m∈Ph.support:=D7 _ _ s;v qh:m∈Gk P.support (λe =>(monomial (A0 (0:O 2) (e 0)+A0 1 (d-e 0)) (P.coeff e)).support) :=BO qT;rcases C5 qh with ⟨e,c,hme⟩;v w:=BY hme;simp only [CC] at w;subst w
   have:=qt e c
   s0;to
  v qo:∀ m∈Qh.support,m 0+m 1=d-k:=by
   i2 m s;v qh:m∈Gk Q.support (λe =>(monomial (A0 (0:O 2) (e 0)+A0 1 (d-k-e 0)) (Q.coeff e)).support) :=BO s;rcases C5 qh with ⟨e,c,hme⟩;v w:=BY hme;simp only [CC] at w;subst w
   have:=qr e c
   s0;to
  v qj:∀ m∈(A4 (A6 V) (Z3 u)).support,m 0+m 1=1:=(by i2 m s;v qE:m∈(Z3 u).support:=D7 _ _ s;unfold Z3 at qE;v qh:=BO qE;rcases C5 qh with ⟨i,_,k0⟩;v hmi':m∈(monomial (A0 i 1) (u i)).support:=(by v qP:C (u i)*(X i:T (O 2) o)=monomial (A0 i 1) (u i):=(by rw[monomial_eq,C8 (by s0),pow_one]);rwa [<- qP]);v w:=BY hmi';simp only [CC] at w;subst w;fc i <;> s0)
  v q4:∀ (n1 n2:U) (F1 F2:T (O 2) V),(∀ m∈F1.support,m 0+m 1=n1)->(∀ m∈F2.support,m 0+m 1=n2) ->∀ m∈(F1*F2).support,m 0+m 1=n1+n2:=by
   intro n1 n2 F1 F2 h1 h2 m s;rcases Ep (DD F1 F2 s) with ⟨a,ha,b,hb,rfl⟩
   have:=h1 a ha;have:=h2 b hb;s0;to
  v qk:∀ (j:U),∀ m∈((A4 (A6 V) (Z3 u))^j).support,m 0+m 1=j:=by
   ti j
   induction j with
   | zero =>
    i2 m s;rw[HY] at s;rw[Ak,BF] at s;bc y:m=0
    ·subst y;s0
    ·te HR (HP (CA y)) s
   | succ j ih =>
    rw[HZ];i2 m s;te q4 j 1 _ _ ih qj m s
  v qx:∀ m∈((A4 (A6 V) (Z3 u))^k*Qh).support,m 0+m 1=d:=by
   i2 m s
   have:=q4 k (d-k) _ _ (qk k) qo m s
   to
  ta q8 _ _ qq qx
  v qg:z (A4 (A6 V) Ph) =A4 (A6 V) P:=by
   so[Ph,q1,HL,Dy,r];ext m;rw[coeff_sum,Ax]
   v q7:m=A0 0 (m 0):=Be λi=>by fc i;s0
   bc q0:m∈P.support
   ·rw[Ac m]
    ·sp[A8,<- q7]
    ·intro b _ qa;rw[A8,ite_eq_right_iff];ti w;exfalso;ta qa
     v l:b=A0 0 (b 0):=Be λi=>by fc i;s0
     v y:((A0 (0:O 2) (b 0)+A0 1 (d-b 0):O 2 →₀ U) 0)=b 0:=by s0
     try rw[y] at w
     v h0':((A0 (0:O 2) (b 0)+A0 1 (d-k-b 0):O 2 →₀ U) 0)=b 0:=by s0
     try rw[h0'] at w
     rw[l,w]
    ·ti h;te HR q0 h
   ·rw[Ay,A7 q0,HI];i2 b hb;rw[A8,ite_eq_right_iff];ti w;exfalso;ta q0
    v l:b=A0 0 (b 0):=Be λi=>by fc i;s0
    v y:((A0 (0:O 2) (b 0)+A0 1 (d-b 0):O 2 →₀ U) 0)=b 0:=by s0
    try rw[y] at w
    v h0':((A0 (0:O 2) (b 0)+A0 1 (d-k-b 0):O 2 →₀ U) 0)=b 0:=by s0
    try rw[h0'] at w
    rwa [<- w,<- l]
  v qd:z Qh=Q:=by
   so[Qh,HL,r];ext m;rw[coeff_sum]
   v q7:m=A0 0 (m 0):=Be λi=>by fc i;s0
   bc q0:m∈Q.support
   ·rw[Ac m]
    ·sp[A8,<- q7]
    ·intro b _ qa;rw[A8,ite_eq_right_iff];ti w;exfalso;ta qa
     v l:b=A0 0 (b 0):=Be λi=>by fc i;s0
     v y:((A0 (0:O 2) (b 0)+A0 1 (d-b 0):O 2 →₀ U) 0)=b 0:=by s0
     try rw[y] at w
     v h0':((A0 (0:O 2) (b 0)+A0 1 (d-k-b 0):O 2 →₀ U) 0)=b 0:=by s0
     try rw[h0'] at w
     rw[l,w]
    ·ti h;te HR q0 h
   ·rw[Ay,A7 q0];i2 b hb;rw[A8,ite_eq_right_iff];ti w;exfalso;ta q0
    v l:b=A0 0 (b 0):=Be λi=>by fc i;s0
    v y:((A0 (0:O 2) (b 0)+A0 1 (d-b 0):O 2 →₀ U) 0)=b 0:=by s0
    try rw[y] at w
    v h0':((A0 (0:O 2) (b 0)+A0 1 (d-k-b 0):O 2 →₀ U) 0)=b 0:=by s0
    try rw[h0'] at w
    rwa [<- w,<- l]
  v q9:z (A4 (A6 V) (Z3 u)) =C (u 0:V)*X 0+C (u 1:V):=(by unfold Z3;rw[Bs];sp[z]);rw[qg,HG,HK,q9,qd,hQ]
 te (Zc (by nn) hu k qu ql).trans q6
lemma ZG {k j:Type*}[DecidableEq k](s:Finset j)(f:j->T k o) :Z1 (∑ i∈s,f i)<=∑ i∈s,Z1 (f i):=by
 unfold Z1;rw[Bm];i2 m q;clear q;rw[coeff_sum]
 calc (∑ i∈s,(f i).coeff m).natAbs ≤ ∑ i∈s,((f i).coeff m).natAbs:=by
        classical
        induction s using Finset.induction_on with
        | empty => s0
        | insert a t ha ih =>
         rw[AP ha,AP ha];te (Eq _ _).trans (E7 ih _)
  _ ≤ ∑ i∈s,(f i).support.sup (λe => ((f i).coeff e).natAbs):=by
        tr Ah λi _=>?_;bc q:m∈(f i).support
        ·te Finset.le_sup (f:=λe=>((f i).coeff e).natAbs) q
        ·rw[A7 q];s0
lemma ZH {k:Type*}[DecidableEq k](P:T k o) :Z1 (-P)=Z1 P:=by unfold Z1;v q:(-P).support=P.support:=(by ext m;sp[Ak]);rw[q];tr Finset.sup_congr rfl λe _=>?_;s0
lemma ZI {N:U}(k:O N->U)(f g:T (O N) o)(hf:∀ e∈f.support,∀ h,e h<=k h) :Z1 (f*g)<=(∏ h:O N,(k h+1))*Z1 f*Z1 g:=by
 unfold Z1;rw[Bm];intro m _;rw[Bq]
 v y:(f.support).card<=∏ h:O N,(k h+1):=by
  let w:Finset (O N->U):=AH (λh=>Br (k h+1));v q:w.card=∏ h:O N,(k h+1):=(by sp[w,Fw]);rw[<- q];tr Finset.card_le_card_of_injOn (λe:O N →₀ U=>(e:O N->U)) ?_ ?_
  ·i2 e he;so[w,EV,AR,Bh];ti h;te CZ (hf e he h)
  ·intro a _ b _ j;te Be λh=>congr_fun j h
 v q0:(∑ x∈CL m,f.coeff x.1*g.coeff x.2).natAbs<=∑ x∈f.support,(f.coeff x*g.coeff (m-x)).natAbs:=by
  v h1:∑ x∈CL m,f.coeff x.1*g.coeff x.2 =∑ x∈(CL m).filter (λp=>p.1∈f.support),f.coeff x.1*g.coeff x.2:=by
   symm;tr Bn (Finset.filter_subset _ _) (λp _ hp=>?_);simp only [Bx,not_and] at hp
   have:p.1 ∉ f.support:=λh=>hp (by assumption) h
   rw[A7 this,Hh]
  rw[h1]
  v n:∀ (s:Finset ((O N →₀ U) × (O N →₀ U))) (F:(O N →₀ U) × (O N →₀ U)->o),(∑ p∈s,F p).natAbs<=∑ p∈s,(F p).natAbs:=by
   i2 s F
   induction s using Finset.induction_on with
   | empty => s0
   | insert a t ha ih =>
    rw[AP ha,AP ha];te (Eq _ _).trans (E7 ih _)
  tr (n _ _).trans ?_;let S:=(CL m).filter (λp=>p.1∈f.support)
  v z:∑ p∈S,(f.coeff p.1*g.coeff p.2).natAbs =∑ p∈S,(f.coeff p.1*g.coeff (m-p.1)).natAbs:=by
   tr A3 rfl λp hp=>?_;v h1':=BG (AJ hp).1
   v u:m-p.1=p.2:=by
    ext h;so[B1]
    have:p.1 h+p.2 h=m h:=congr_arg (λt:O N →₀ U=>t h) h1'
    to
   rw[u]
  rw[z];v l:Set.InjOn Prod.fst (S:Set ((O N →₀ U) × (O N →₀ U))):=(by intro p1 q4 c q2 d;v h1':=BG (AJ q4).1;v h2':=BG (AJ q2).1;ta Prod.ext d;ext h;v e1:p1.1 h+p1.2 h=m h:=congr_arg (λt:O N →₀ U=>t h) h1';v e2:c.1 h+c.2 h=m h:=congr_arg (λt:O N →₀ U=>t h) h2';v e3:p1.1 h=c.1 h:=congr_arg (λt:O N →₀ U=>t h) d;to);rw[<- Finset.sum_image (f:=λx=>(f.coeff x*g.coeff (m-x)).natAbs) (λa ha b hb j=>l ha hb j)];tr EN ?_;i2 x r;rcases FK r with ⟨p,hp,rfl⟩;te (AJ hp).2
 tr q0.trans ?_
 calc ∑ x∈f.support,(f.coeff x*g.coeff (m - x)).natAbs ≤ ∑ _x∈f.support,(f.support.sup (λe=>(f.coeff e).natAbs)) *(g.support.sup (λe=>(g.coeff e).natAbs)):=by
         tr Ah λx r=>?_;rw[AX];ta BQ
         ·te Finset.le_sup (f:=λe=>(f.coeff e).natAbs) r
         ·bc hg:m-x∈g.support
          ·te Finset.le_sup (f:=λe=>(g.coeff e).natAbs) hg
          ·rw[A7 hg];s0
  _ = f.support.card*((f.support.sup (λe => (f.coeff e).natAbs)) *(g.support.sup (λe=>(g.coeff e).natAbs))):=by rw[BC,I1]
  _ ≤ (∏ h:O N,(k h+1))*(f.support.sup (λe => (f.coeff e).natAbs)) *(g.support.sup (λe=>(g.coeff e).natAbs)):=by rw[Hb];te B9 _ y
lemma ZJ {N k:U} (d:O N->U) (B:U)
  (f:O k->T (O N) o)
  (q:∀ i,∀ e∈(f i).support,∀ h,e h<=d h)
  (w:∀ i,Z1 (f i)<=B) :
  Z1 (∏ i:O k,f i)<=(∏ h:O N,(d h+1))^k*B^k:=by
 induction k with
 | zero =>
  so[Finset.univ_eq_empty,BW,HY,He];unfold Z1;rw[Bm];i2 m j;rw[Ak,BF] at j
  split_ifs at j with h0
  ·subst h0;s0
  ·te HR rfl j
 | succ k ih =>
  rw[DO,Ha];v b:=ZI d (f (Aa k)) (∏ i:O k,f i.castSucc) (q (Aa k));v p:=ih (λi=>f i.castSucc) (λi=>q i.castSucc) (λi=>w i.castSucc)
  calc Z1 (f (Aa k)*∏ i:O k,f i.castSucc) ≤ (∏ h:O N,(d h+1))*Z1 (f (Aa k)) *Z1 (∏ i:O k,f i.castSucc):=b
   _ ≤ (∏ h:O N,(d h+1))*B*((∏ h:O N,(d h+1))^k*B^k):=by ta BQ (CM _ (w (Aa k))) p
   _ = (∏ h:O N,(d h+1))^(k+1)*B^(k+1):=by rg
lemma ZK {N k:U}(d:O N->U)(B:U)(M:Matrix (O k) (O k) (T (O N) o))(w:∀ i j,∀ e∈(M i j).support,∀ h,e h<=d h)(p:∀ i j,Z1 (M i j)<=B) :Z1 M.det<=k.factorial*(∏ h:O N,(d h+1))^k*B^k:=by
 rw[Ew];tr (ZG _ _).trans ?_
 calc ∑ σ:Ef (O k),Z1 (CR σ • ∏ i:O k,M (σ i) i) ≤ ∑ _σ:Ef (O k),(∏ h:O N,(d h+1))^k*B^k:=by
        tr Ah fun σ _=>?_
        v q:Z1 (CR σ•∏ i:O k,M (σ i) i)<=Z1 (∏ i:O k,M (σ i) i):=by
         rcases FL (CR σ) with h1 | h1
         ·rw[h1,one_smul]
         ·rw[h1,Units.smul_def,Units.val_neg,Units.val_one,neg_one_zsmul,ZH]
        te q.trans (ZJ d B (λi=>M (σ i) i)
         (λi=>w (σ i) i) (λi=>p (σ i) i))
  _ = Gw (Ef (O k))*((∏ h:O N,(d h+1))^k*B^k):=by rw[BC,Cm,I1]
  _ = k.factorial*(∏ h:O N,(d h+1))^k*B^k:=by rw[Fintype.card_perm,BM,Hb]
lemma ZL {N k:U}(d:O N->U)(M:Matrix (O k) (O k) (T (O N) o))(b:∀ i j,∀ e∈(M i j).support,∀ h,e h<=d h) :∀ e∈M.det.support,∀ h,e h<=k*d h:=by
 i3 e f h;rw[Ew] at f;v g:=BO f;rcases C5 g with ⟨σ,_,w⟩
 have hσ':e∈(∏ i:O k,M (σ i) i).support:=by
  rcases FL (CR σ) with h1 | h1
  ·rwa [h1,one_smul] at w
  ·rw[h1,Units.smul_def,Units.val_neg,Units.val_one,neg_one_zsmul] at w;rwa [Ak,coeff_neg,neg_ne_zero,<- Ak] at w
 v p:∀ (s:Finset (O k)),∀ m∈(∏ i∈s,M (σ i) i).support,m h<=s.card*d h:=by
  ti s
  induction s using Finset.induction_on with
  | empty =>
   i2 m q;simp only [BW,Finset.card_empty,Hh] at q ⊢;rw[Ak,BF] at q
   split_ifs at q with h0
   ·subst h0;s0
   ·te HR rfl q
  | insert a t ha ih =>
   i2 m q;rw[Bb ha] at q;rcases Ep (DD _ _ q) with ⟨u,hu,v,hv,rfl⟩;rw[AG,Finset.card_insert_of_notMem ha,Nat.succ_mul,Hc (t.card*d h)];te Gl (b (σ a) a u hu h) (ih v hv)
 simpa using p Bw e hσ'
def ZM {m:U}{R:Type*}[CommSemiring R] :T (O (m+1)) R →ₐ[R] T (O (m+2)) R :=FM Dm
def ZN {m:U}{R:Type*}[CommSemiring R] :T (O 1) R →ₐ[R] T (O (m+2)) R :=FM (λ_=>Aa (m+1))
def ZO {m:U}(e:O (m+2) →₀ U):O (m+1) →₀ U :=Af (λi=>e i.castSucc)
def ZP {m:U}(e:O (m+2) →₀ U):O 1 →₀ U :=A0 0 (e (Aa (m+1)))
def ZQ {m:U}(a:O (m+1) →₀ U)(b:O 1 →₀ U):O (m+2) →₀ U :=a.mapDomain Dm+A0 (Aa (m+1)) (b 0)
lemma ZR {m:U}(a:O (m+1) →₀ U)(b:O 1 →₀ U)(i:O (m+1)) :ZQ a b i.castSucc=a i:=by
 simp only [ZQ,AG,AL,(Cc i).symm,↓reduceIte,Hi]
 induction a using Finsupp.induction_linear with | zero=>s0 | add f g hf hg=>sp[Finsupp.mapDomain_add,hf,hg] | single k v=>sp[F8,AL,Fin.castSucc_inj]
lemma ZS {m:U}(a:O (m+1) →₀ U)(b:O 1 →₀ U) :ZQ a b (Aa (m+1))=b 0:=by
 v q:(a.mapDomain Dm) (Aa (m+1))=0:=by
  rw[Co]
  rintro ⟨i,hi⟩
  te Cc i hi
 so[ZQ,AG,q,Hj,BH]
lemma ZT {m:U}(e:O (m+2) →₀ U) :ZQ (ZO e) (ZP e)=e:=by
 ext i;tr Fin.lastCases ?_ ?_ i
 ·rw[ZS];sp[ZP]
 ·ti j;rw[ZR];sp[ZO]
lemma ZU {m:U}{R:Type*}[CommRing R](F:T (O (m+1)) R)(G:T (O 1) R)(a:O (m+1) →₀ U)(b:O 1 →₀ U) :(ZM F*ZN G).coeff (ZQ a b)=F.coeff a*G.coeff b:=by
 rw[Bq]
 v k:(a.mapDomain Dm,A0 (Aa (m+1)) (b 0)) ∈
   CL (ZQ a b):=by
  rw[BA];rfl
 rw[Ac (a.mapDomain Dm,A0 (Aa (m+1)) (b 0))]
 ·v hL:(ZM F).coeff (a.mapDomain Dm)=F.coeff a:=by
   unfold ZM;rw[Ec _ (Fin.castSucc_injective (m+1))]
  v hR:(ZN G).coeff (A0 (Aa (m+1)) (b 0))=G.coeff b:=by
   unfold ZN
   v c:b=A0 0 (b 0):=Be λi=>by fc i;s0
   v s:b.mapDomain (λ_:O 1=>Aa (m+1)) =A0 (Aa (m+1)) (b 0):=by
    conv_lhs=>rw[c]
    rw[F8]
   rw[<- s,Ec];intro x y _;te Subsingleton.elim x y
  rw[hL,hR]
 ·i3 p d l;rw[BA] at d;bc z:p.1 (Aa (m+1))=0
  ·bc w:∀ j:O (m+1),p.2 j.castSucc=0
   ·exfalso;ta l;ta Prod.ext
    ·ext i;tr Fin.lastCases ?_ ?_ i
     ·rw[z,Co]
      rintro ⟨j,hj⟩;te Cc j hj
     ·ti j;v q:=congr_arg (λt:O (m+2) →₀ U=>t j.castSucc) d;simp only [AG,w j,Hi,ZR] at q;rw[q];v g:=ZR a 0 j;simp only [ZQ,Finsupp.coe_zero,Bz,Finsupp.single_zero,Hi] at g;te g.symm
    ·ext i;tr Fin.lastCases ?_ ?_ i
     ·v q:=congr_arg (λt:O (m+2) →₀ U=>t (Aa (m+1))) d;simp only [AG,z,Hj,ZS] at q;sp[q]
     ·ti j;sp[w j,(Cc j).symm]
   ·push Not at w
    rcases w with ⟨j,hj⟩
    v n:(ZN G).coeff p.2=0:=by
     unfold ZN;rw[Ek];i2 u f
     have:=congr_arg (λt:O (m+2) →₀ U=>t j.castSucc) f
     rw[Co] at this
     ·te HR this.symm hj
     ·rintro ⟨_,hx⟩;te Cc j hx.symm
    rw[n,Hg]
  ·v r:(ZM F).coeff p.1=0:=by
    unfold ZM;rw[Ek];i2 u f
    have:=congr_arg (λt:O (m+2) →₀ U=>t (Aa (m+1))) f
    rw[Co] at this
    ·te HR this.symm z
    ·rintro ⟨j,hj⟩;te Cc j hj
   rw[r,Hh]
 ·ti h;te HR k h
lemma ZV {m:U}(W:T (O (m+2)) o)(F:T (O (m+1)) V)(hF:F≠0)(G:T (O 1) V)(hG:G≠0)(hW:A4 (A6 V) W=ZM F*ZN G) :∃ (U₁:T (O (m+1)) o) (U₂:T (O 1) o) (c:o), U₁≠0∧U₂≠0∧c≠0 ∧ W=C c*(ZM U₁*ZN U₂) ∧ Z1 U₁<=Z1 W ∧ Z1 U₂<=Z1 W ∧ (∀ a∈U₁.support,∀ b∈U₂.support,ZQ a b∈W.support):=by
 v qf:∀ {σ:Type} [DecidableEq σ] (P:T σ V),P≠0 ->∃ (Q:T σ o) (r:V),Q≠0∧r≠0 ∧P=C r*A4 (A6 V) Q ∧(Q.support.gcd (λe=>(Q.coeff e).natAbs)=1):=by
  intro σ _ P hP;let D:U:=∏ e∈P.support,(P.coeff e).den;v q5:0<D:=EE λe _=>(P.coeff e).pos;let Q₀:T σ o :=∑ e∈P.support,monomial e ((P.coeff e).num*((D/(P.coeff e).den:U):o))
  v q:A4 (A6 V) Q₀=C (D:V)*P:=by
   ext e;simp only [Q₀,HL,Dy,coeff_sum,A8,coeff_C_mul];bc w:e∈P.support
   ·rw[Ac e]
    ·so[↓reduceIte,BX,B4,Ai];v qB:(P.coeff e).den∣D:=Fh _ w;v qi:((P.coeff e).den:V)≠0:=B8 (P.coeff e).den_nz;v qA:((D/(P.coeff e).den:U):V)=(D:V)/((P.coeff e).den:V):=(by rw[Nat.cast_div qB qi]);rw[qA,mul_div_assoc',<- Hr,EF,Ha]
    ·intro b _ qn;sp[qn]
    ·ti h;te HR w h
   ·rw[Ay (λb l=>HP (λh:b=e=>w (h ▸ l))),A7 w,Hg]
  v d:Q₀≠0:=by
   ti h0;rw[h0,HI] at q;v q0:(D:V)≠0:=B8 (D0 q5);ta hP;ext e
   have:=congr_arg (λf=>f.coeff e) q
   rw[coeff_C_mul,Bg] at this;te (mul_eq_zero.mp this.symm).resolve_left q0
  let g:U:=Q₀.support.gcd (λe=>(Q₀.coeff e).natAbs);v q6:0<g:=(by obtain⟨e,w⟩:=Ar (An d);tr AQ λhg0=>?_;v hd:g∣(Q₀.coeff e).natAbs:=Finset.gcd_dvd (f:=λe=>(Q₀.coeff e).natAbs) w;rw[hg0,zero_dvd_iff,FY] at hd;te (Ad w) hd);let Q:T σ o :=∑ e∈Q₀.support,monomial e (Q₀.coeff e/(g:o))
  v j:C (g:o)*Q=Q₀:=by
   ext e;so[Q,coeff_C_mul,coeff_sum,A8];bc w:e∈Q₀.support
   ·rw[Ac e]
    ·so[↓reduceIte];v hd:g∣(Q₀.coeff e).natAbs:=DX w;v qE:(g:o)∣Q₀.coeff e:=AY hd;te BB qE
    ·intro b _ qn;sp[qn]
    ·ti h;te HR w h
   ·rw[Ay (λb l=>HP (λh:b=e=>w (h ▸ l))),Hg,A7 w]
  v qt:Q≠0:=by ti h0;rw[h0,Hg] at j;te d j.symm
  v qo:Q.support.gcd (λe=>(Q.coeff e).natAbs)=1:=(by v qy:Q.support=Q₀.support:=(by ext e;rw[Ak,Ak,<- j,coeff_C_mul];v qs:(g:o)≠0:=Int.natCast_ne_zero.mpr (D0 q6);te (mul_ne_zero_iff_left qs).symm);rw[qy];v qa:g*Q₀.support.gcd (λe=>(Q.coeff e).natAbs)=g:=(by change g*Q₀.support.gcd (λe=>(Q.coeff e).natAbs)=Q₀.support.gcd (λe=>(Q₀.coeff e).natAbs);rw[<- normalize_eq g,<- FN];tr Finset.gcd_congr rfl λe _=>?_;rw[<- j,coeff_C_mul,AX,Az]);te Dz q6 (by simpa using qa))
  tr ⟨Q,(g:V)/(D:V),qt,by tp,?_,qo⟩
  v q0:(D:V)≠0:=B8 (D0 q5);v h1:=congr_arg (A4 (A6 V)) j;rw[HG,CU,q] at h1;ext e
  have:=congr_arg (λf=>f.coeff e) h1
  simp only [coeff_C_mul,BX,Ai] at this ⊢;field_simp [q0] at this ⊢;tl
 obtain⟨U₁,qz,s,qb,qv,q3⟩:=qf F hF;obtain⟨U₂,qC,t,qc,qx,q1⟩:=qf G hG;let r:V:=qz*qC;v qu:r≠0:=HB qb qc;v q4:A4 (A6 V) W =C r*(ZM (A4 (A6 V) U₁) *ZN (A4 (A6 V) U₂)):=(by rw[hW,qv,qx,HG,HG];so[ZM,ZN,DV,r,HG];rg)
 v qk:r.den=1:=by
  v q9:∀ a∈U₁.support,∀ b∈U₂.support,r.den∣(U₁.coeff a).natAbs*(U₂.coeff b).natAbs:=by
   intro a _ b _;v hc:=congr_arg (λf=>f.coeff (ZQ a b)) q4;rw[Ax,coeff_C_mul,ZU,Ax,Ax] at hc;simp only [BX] at hc;v qa:(W.coeff (ZQ a b):V)*(r.den:V) =(r.num:V)*((U₁.coeff a:V)*(U₂.coeff b:V)):=(by rw[hc,mul_right_comm,Rat.mul_den_eq_num]);v qH:W.coeff (ZQ a b)*(r.den:o)=r.num*(U₁.coeff a*U₂.coeff b):=(by tm qa)
   v qp:(r.den:o)∣r.num*(U₁.coeff a*U₂.coeff b) :=⟨W.coeff (ZQ a b),by tl⟩
   v qj:r.den∣r.num.natAbs*((U₁.coeff a).natAbs*(U₂.coeff b).natAbs):=by
    have:=Dt qp
    simpa [AX] using this
   te (r.reduced.symm).dvd_of_dvd_mul_left qj
  v qq:∀ a∈U₁.support,r.den∣(U₁.coeff a).natAbs:=(by i2 a ha;v h2:r.den∣U₂.support.gcd (λb=>(U₁.coeff a).natAbs*(U₂.coeff b).natAbs) :=EW (λb l=>q9 a ha b l);rw[FN,normalize_eq,q1,He] at h2;te h2);v h3:r.den∣U₁.support.gcd (λa=>(U₁.coeff a).natAbs) :=EW qq;rw[q3] at h3;te Nat.dvd_one.mp h3
 let c:o:=r.num;v n:r=(c:V):=(by rw[<- EF r,qk];sp[c])
 v p:c≠0:=by ti h0;ta qu;rw[n,h0,Ed]
 v q2:W=C c*(ZM U₁*ZN U₂):=(by ext e;v h1:=congr_arg (λf=>f.coeff e) q4;rw[n] at h1;v qw:A4 (A6 V) (C c*(ZM U₁*ZN U₂)) =C (c:V)*(ZM (A4 (A6 V) U₁) *ZN (A4 (A6 V) U₂)):=(by rw[HG,HG,CU];so[ZM,ZN,Fd,BX]);rw[<- qw,Ax,Ax] at h1;te FV h1);v k:∀ a b,W.coeff (ZQ a b)=c*(U₁.coeff a*U₂.coeff b):=(by i2 a b;rw[q2,coeff_C_mul,ZU])
 v u:∀ a∈U₁.support,∀ b∈U₂.support,ZQ a b∈W.support:=by
  intro a ha b l;rw[Ak,k]
  te HB p (HB (Ad ha)
   (Ad l))
 v qG:Z1 U₁<=Z1 W:=by
  obtain⟨y,qd⟩:=Ar (An t);v q8:1<=(U₂.coeff y).natAbs :=AQ (Aw (Ad qd));v z:1<=c.natAbs:=AQ (Aw p);unfold Z1;rw[Bm];i2 a ha
  calc (U₁.coeff a).natAbs ≤ c.natAbs*((U₁.coeff a).natAbs*(U₂.coeff y).natAbs):=by
          calc (U₁.coeff a).natAbs = 1*((U₁.coeff a).natAbs*1):=by rg
           _ ≤ c.natAbs*((U₁.coeff a).natAbs*(U₂.coeff y).natAbs) :=BQ z (CM _ q8)
   _ = (W.coeff (ZQ a y)).natAbs:=by rw[k,AX,AX]
   _ ≤ W.support.sup (λe => (W.coeff e).natAbs) :=Finset.le_sup (f:=λe=>(W.coeff e).natAbs) (u a ha y qd)
 v qF:Z1 U₂<=Z1 W:=by
  obtain⟨x,qe⟩:=Ar (An s);v q7:1<=(U₁.coeff x).natAbs :=AQ (Aw (Ad qe));v z:1<=c.natAbs:=AQ (Aw p);unfold Z1;rw[Bm];i2 b l
  calc (U₂.coeff b).natAbs ≤ c.natAbs*((U₁.coeff x).natAbs*(U₂.coeff b).natAbs):=by
          calc (U₂.coeff b).natAbs = 1*(1*(U₂.coeff b).natAbs):=by rg
           _ ≤ c.natAbs*((U₁.coeff x).natAbs*(U₂.coeff b).natAbs) :=BQ z (B9 _ q7)
   _ = (W.coeff (ZQ x b)).natAbs:=by rw[k,AX,AX]
   _ ≤ W.support.sup (λe => (W.coeff e).natAbs) :=Finset.le_sup (f:=λe=>(W.coeff e).natAbs) (u x qe b l)
 te ⟨U₁,U₂,c,s,t,p,q2,qG,qF,u⟩
lemma ZW {m:U}(P:T (O (m+2)) V)(hP:P≠0)(g:U)(qf:∀ e∈P.support,e (Aa (m+1))<=g) :∃ (k:U) (w:O k->T (O (m+1)) V) (q:O k->T (O 1) V), 1<=k∧k<=g+1 ∧ P=∑ l:O k,ZM (w l)*ZN (q l) ∧ LinearIndependent V w∧LinearIndependent V q:=by
 v qd:∃ k ≤ g+1,∃ (w:O k->T (O (m+1)) V)
   (q:O k->T (O 1) V),
   P=∑ l:O k,ZM (w l)*ZN (q l):=by
  tr ⟨g+1,HE _,?_⟩;let w:O (g+1)->T (O (m+1)) V:=λl =>∑ e∈P.support.filter (λe=>e (Aa (m+1))=l.val),monomial (ZO e) (P.coeff e);let q:O (g+1)->T (O 1) V:=λl =>(X (0:O 1))^l.val;tr ⟨w,q,?_⟩;ext e;rw[<- ZT e,coeff_sum]
  v qb:∀ l:O (g+1),(ZM (w l)*ZN (q l)).coeff (ZQ (ZO e) (ZP e)) =if e (Aa (m+1))=l.val then P.coeff e else 0:=by
   ti l;rw[ZU]
   v qi:(q l).coeff (ZP e)=if e (Aa (m+1))=l.val then 1 else 0:=by
    so[q,ZP,X_pow_eq_monomial,A8];bc h:e (Aa (m+1))=l.val
    ·sp[h]
    ·v q6:A0 (0:O 1) l.val≠A0 0 (e (Aa (m+1))):=λh'=>by
      v h0:=congr_arg (λt:O 1 →₀ U=>t 0) h';simp at h0;te h h0.symm
     sp[q6,h]
   rw[qi];bc s:e (Aa (m+1))=l.val
   ·rw[HQ s,HQ s,He];so[w,coeff_sum,A8];bc u:e∈P.support
    ·rw[Ac e]
     ·s0
     ·i3 b hb q3;rw[ite_eq_right_iff];ti q8;exfalso;ta q3;v r:b (Aa (m+1))=l.val:=(AJ hb).2;rw[<- ZT b,<- ZT e,q8];congr 1;sp[ZP,r,s]
     ·ti h;te HR (AT ⟨u,s⟩) h
    ·rw[Ay,A7 u];i2 b hb;rw[ite_eq_right_iff];ti q8;exfalso;ta u;v qk:b∈P.support:=(AJ hb).1;v r:b (Aa (m+1))=l.val:=(AJ hb).2;v q3:b=e:=(by rw[<- ZT b,<- ZT e,q8];congr 1;sp[ZP,r,s]);rwa [<- q3]
   ·rw[HP s,HP s,Hg]
  simp_rw [qb,ZT]
  bc u:e∈P.support
  ·let q0:O (g+1):=⟨e (Aa (m+1)),CZ (qf e u)⟩;rw[Ac q0]
   ·sp[q0]
   ·intro l _ q6;rw[ite_eq_right_iff];ti qj;exfalso;ta q6;te Fk qj.symm
   ·ti h;te HR (A5 q0) h
  ·rw[A7 u];symm;ta Ay;intro l _
   split_ifs <;> sp[A7 u]
 classical
 v hex':∃ k:U,∃ (w:O k->T (O (m+1)) V)
   (q:O k->T (O 1) V),
   P=∑ l:O k,ZM (w l)*ZN (q l):=by
  rcases qd with ⟨k,_,h⟩;te ⟨k,h⟩
 let k:=Nat.find hex';v q1:=F7 hex';rcases q1 with ⟨w,q,hP_eq⟩;v qa:k<=g+1:=(by rcases qd with ⟨k',hk',h'⟩;te (Gr hex' h').trans hk')
 v q7:1<=k:=by
  bk qm
  v h0:k=0:=by to
  v qc:∑ l:O k,ZM (w l)*ZN (q l)=0 :=Ay λl _=>HR l.isLt (by to);rw[qc] at hP_eq;te hP hP_eq
 v q2:LinearIndependent V w:=by
  bk d;rw[EB] at d
  push Not at d
  rcases d with ⟨c,hsum_c,i₀,hi₀⟩
  v y:w i₀=∑ j∈AV i₀,(-(c j/c i₀))•w j:=by
   v h1:c i₀•w i₀+∑ j∈AV i₀,c j•w j=0:=(by rw[Dc Bw (λj=>c j•w j) (A5 i₀)];te hsum_c)
   v h2:c i₀•w i₀=∑ j∈AV i₀,(-c j)•w j:=by
    rw[eq_neg_of_add_eq_zero_left h1,<- Fl]
    tr A3 rfl λj _=>by rw[neg_smul]
   v h3:=congr_arg ((c i₀)⁻¹•·) h2;rw[inv_smul_smul₀ hi₀,Gf] at h3;rw[h3]
   tr A3 rfl λj _=>by
    rw[smul_smul];congr 1;field_simp [hi₀]
  let f:O (k-1) ≃ {j:O k // j≠i₀} :=Fx (by sp[EX]);let φ':O (k-1)->T (O (m+1)) V:=λt=>w (f t).1;let ψ':O (k-1)->T (O 1) V:=λt =>q (f t).1+(-(c (f t).1/c i₀))•q i₀
  v z:P=∑ t:O (k-1),ZM (φ' t)*ZN (ψ' t):=by
   rw[hP_eq,<- Dc _ _ (A5 i₀),y,HL,BI,<- Av];v n:∀ j∈AV i₀,ZM ((-(c j/c i₀))•w j)*ZN (q i₀) +ZM (w j)*ZN (q j) =ZM (w j)*ZN (q j+(-(c j/c i₀))•q i₀):=(by intro j _;rw[D9,D9,HG,HH,HG];so[ZM,ZN,Ds,DV];rg);rw[A3 rfl n]
   rw[Finset.sum_subtype (AV i₀) (p:=λx=>x≠i₀) (λx=>by s0)]
   te (DA f (λt=>ZM (φ' t)*ZN (ψ' t))
    (λx=>ZM (w x.1)*ZN (q x.1+(-(c x.1/c i₀))•q i₀))
    (λ_=>rfl)).symm
  te Fm hex' (by to:k-1<k) ⟨φ',ψ',z⟩
 v q5:LinearIndependent V q:=by
  bk d;rw[EB] at d
  push Not at d
  rcases d with ⟨c,hsum_c,i₀,hi₀⟩
  v a:q i₀=∑ j∈AV i₀,(-(c j/c i₀))•q j:=by
   v h1:c i₀•q i₀+∑ j∈AV i₀,c j•q j=0:=(by rw[Dc Bw (λj=>c j•q j) (A5 i₀)];te hsum_c)
   v h2:c i₀•q i₀=∑ j∈AV i₀,(-c j)•q j:=by
    rw[eq_neg_of_add_eq_zero_left h1,<- Fl]
    tr A3 rfl λj _=>by rw[neg_smul]
   v h3:=congr_arg ((c i₀)⁻¹•·) h2;rw[inv_smul_smul₀ hi₀,Gf] at h3;rw[h3]
   tr A3 rfl λj _=>by
    rw[smul_smul];congr 1;field_simp [hi₀]
  let f:O (k-1) ≃ {j:O k // j≠i₀} :=Fx (by sp[EX]);let φ':O (k-1)->T (O (m+1)) V:=λt =>w (f t).1+(-(c (f t).1/c i₀))•w i₀;let ψ':O (k-1)->T (O 1) V:=λt=>q (f t).1
  v z:P=∑ t:O (k-1),ZM (φ' t)*ZN (ψ' t):=by
   rw[hP_eq,<- Dc _ _ (A5 i₀),a,HL,Al,<- Av];v n:∀ j∈AV i₀,ZM (w i₀)*ZN ((-(c j/c i₀))•q j) +ZM (w j)*ZN (q j) =ZM (w j+(-(c j/c i₀))•w i₀)*ZN (q j):=(by intro j _;rw[D9,D9,HG,HH,HG];so[ZM,ZN,Ds,DV];rg);rw[A3 rfl n]
   rw[Finset.sum_subtype (AV i₀) (p:=λx=>x≠i₀) (λx=>by s0)]
   te (DA f (λt=>ZM (φ' t)*ZN (ψ' t))
    (λx=>ZM (w x.1+(-(c x.1/c i₀))•w i₀)*ZN (q x.1))
    (λ_=>rfl)).symm
  te Fm hex' (by to:k-1<k) ⟨φ',ψ',z⟩
 te ⟨k,w,q,q7,qa,hP_eq,q2,q5⟩
lemma ZX {m:U}{R:Type*}[CommRing R](k:O (m+1) →₀ U)(q:O 1 →₀ U)(F:T (O (m+1)) R)(G:T (O 1) R) :Zd (ZQ k q) (ZM F*ZN G) = ZM (Zd k F)*ZN (Zd q G):=by
 ext e;rw[<- ZT e,Ze,ZU,Ze,Ze]
 v p:ZQ (ZO e) (ZP e)+ZQ k q =ZQ (ZO e+k) (ZP e+q):=by
  ext i;tr Fin.lastCases ?_ ?_ i
  ·sp[ZS]
  ·ti j;sp[ZR]
 rw[p,ZU]
 v w:(∏ i∈(ZQ k q).support,A9 (ZQ (ZO e) (ZP e) i+ZQ k q i) (ZQ k q i)) =(∏ j∈k.support,A9 (ZO e j+k j) (k j)) *(∏ j∈q.support,A9 (ZP e j+q j) (q j)):=by
  v f:∏ i∈(ZQ k q).support,A9 (ZQ (ZO e) (ZP e) i+ZQ k q i) (ZQ k q i) =∏ i:O (m+2),A9 (ZQ (ZO e) (ZP e) i+ZQ k q i) (ZQ k q i) :=AN (AM _) (λi _ hi=>by
   rw[Ae hi];s0)
  v g:∏ j∈k.support,A9 (ZO e j+k j) (k j) =∏ j:O (m+1),A9 (ZO e j+k j) (k j) :=AN (AM _) (λj _ hj=>by
   rw[Ae hj];s0)
  v b:∏ j∈q.support,A9 (ZP e j+q j) (q j) =∏ j:O 1,A9 (ZP e j+q j) (q j) :=AN (AM _) (λj _ hj=>by
   rw[Ae hj];s0)
  rw[f,g,b,DO,Fin.prod_univ_one];so[ZR,ZS]
 rw[w,CG];rg
def ZY:U->J->J
 | 0,σ => σ
 | m+1,σ => ZY m (σ^2/16)
def ZZ:U->J->J
 | 0,_ => 1
 | m+1,σ => min (σ/4) (ZZ m (σ^2/16))
lemma Y0 (m:U){q:J}(k:0<q):0<ZY m q:=by
 induction m generalizing q with
 | zero => te k
 | succ m ih => te ih (by tp)
lemma Y1 (m:U){q:J}(p:0<q)(j:q<=1/2):ZY m q<=q:=by
 induction m generalizing q with
 | zero => te HE _
 | succ m ih =>
  v b:0<q^2/16:=by tp
  v w:q^2/16<=1/2:=by tn
  v k:q^2/16<=q:=by tn
  te (ih b w).trans k
lemma Y2 (m:U){q:J}(k:0<q):0<ZZ m q:=by
 induction m generalizing q with
 | zero => sp[ZZ]
 | succ m ih => te lt_min (by tl) (ih (by tp))
lemma Y3 (m:U){q:J}(k:q<=1/2):ZZ m q<=1:=by
 cases m with
 | zero => sp[ZZ]
 | succ m => te (GW _ _).trans (by tl)
lemma Y4 {k:U}(g:O k->T (O 1) V)(z:LinearIndependent V g) :∃ q:O k->(O 1 →₀ U), (∀ j,q j 0<k) ∧ Dr (λj=>q j 0) ∧ (BJ λi j:O k=>Zd (q j) (g i)).det≠0:=by
 obtain⟨q,w,p⟩:=Zs g z;tr ⟨q,?_,?_,?_⟩
 ·ti j;v m:=w j;rw[E8 _ _ (λ_=>rfl),Ex] at m;te m
 ·i3 f d y;bk x;ta p
  v b:q f=q d:=Be λt=>by fc t;te y
  te Matrix.det_zero_of_row_eq x (funext λi=>by sp[b])
 ·ti u;ta p;rw[<- DY];te u
lemma Y5 (k:U)(hk:1<=k)(D θ₀:J)(l:0<D)(q6:0<θ₀)(qa:θ₀<=1)(qc:(k:J)<=2*D) :(k:J)*(θ₀^2/4)<=∑ j:O k,max 0 (θ₀ - (j.val:J)/D):=by
 bc w:((k-1:U):J)/D<=θ₀
 ·v g:∀ j:O k,max 0 (θ₀ - (j.val:J)/D)=θ₀ - (j.val:J)/D:=by
   ti j;ta max_eq_right
   v u:(j.val:J)<=((k-1:U):J):=by tm (by to:j.val<=k-1)
   have:(j.val:J)/D<=((k-1:U):J)/D:=H6 u l.le
   tl
  simp_rw [g,Bj,BC,Cm,BM,Ic,<- Cn]
  v d:∑ j:O k,(j.val:J)=(k:J)*((k-1:U):J)/2:=by
   v q:2*∑ j:O k,j.val=k*(k-1):=by
    rw[Fin.sum_univ_eq_sum_range (λx=>x) k]
    have:=EO k;tl
   v hr:(2:J)*∑ j:O k,(j.val:J)=(k:J)*((k-1:U):J):=(by tm q);tl
  rw[d,div_div,Hq];v q4:(0:J)<=(k:J):=Aq k
  v r:((k-1:U):J)/(2*D)<=θ₀/2:=by
   rw[show ((k-1:U):J)/(2*D)=(((k-1:U):J)/D)/2 by rg]
   tl
  v s:θ₀^2/4<=θ₀/2:=by tn
  v h3:(k:J)*(θ₀/2)<=(k:J)*θ₀ - (k:J)*(((k-1:U):J)/(2*D)):=(by tn);tn
 ·push Not at w
  let t:U:=Nat.floor (θ₀*D);v p:(t:J)<=θ₀*D:=Gx (by tp);v q5:θ₀*D<((t+1:U):J):=(by p0;te Nat.lt_floor_add_one (θ₀*D))
  v c:t+1<=k:=by
   v q2:θ₀*D<((k-1:U):J):=(Hs l).mp w;v r:(t:J)<((k-1:U):J):=GS p q2
   v s:t<k-1:=by tm r
   to
  v f:∑ j∈Finset.univ.filter (λj:O k=>j.val<=t),(θ₀ - (j.val:J)/D)<=∑ j:O k,max 0 (θ₀ - (j.val:J)/D):=by
   calc ∑ j∈Finset.univ.filter (λj:O k => j.val ≤ t),(θ₀ - (j.val:J)/D) ≤ ∑ j∈Finset.univ.filter (λj:O k => j.val ≤ t),max 0 (θ₀ - (j.val:J)/D) :=Ah λj _=>GV _ _
    _ ≤ ∑ j:O k,max 0 (θ₀ - (j.val:J)/D) :=Finset.sum_le_univ_sum_of_nonneg λj=>GU _ _
  v m:∑ j∈Finset.univ.filter (λj:O k=>j.val<=t),(θ₀ - (j.val:J)/D) =∑ n∈Br (t+1),(θ₀ - (n:J)/D):=by
   tr DZ (λj _=>j.val) ?_ ?_ ?_ ?_
   ·i2 j u;simp only [Bx,A5,true_and] at u;te Finset.mem_range.mpr (CZ u)
   ·intro a _ b _ q0;te Fk q0
   ·i2 n hn;rw[Bh] at hn
    te ⟨⟨n,by to⟩,by s0;to,rfl⟩
   ·intro _ _;rfl
  rw[m,Bj,BC,Finset.card_range,Ic,<- Cn] at f
  v y:∑ n∈Br (t+1),(n:J)=((t+1:U):J)*(t:J)/2:=by
   v q:2*∑ n∈Br (t+1),n=(t+1)*t:=by
    have:=EO (t+1)
    simp only [Nat.add_sub_cancel] at this;tl
   v hr:(2:J)*∑ n∈Br (t+1),(n:J)=((t+1:U):J)*(t:J):=(by v h':((2*∑ n∈Br (t+1),n:U):J)=(((t+1)*t:U):J) :=congr_arg FB q;push_cast at h' ⊢;te h');tl
  rw[y] at f;v q7:(t:J)/D<=θ₀:=(H8 l).mpr p;v z:(0:J)<=((t+1:U):J):=Aq _
  v q3:((t+1:U):J)*(θ₀/2)<=((t+1:U):J)*θ₀ - ((t+1:U):J)*(t:J)/2/D:=by
   rw[div_div,Hq]
   have:((t+1:U):J)*((t:J)/(2*D))<=((t+1:U):J)*(θ₀/2):=by
    ta GH _ z
    rw[show (t:J)/(2*D)=((t:J)/D)/2 by rg]
    tl
   tl
  v q1:(k:J)*(θ₀^2/4)<=((t+1:U):J)*(θ₀/2):=by
   v r:(k:J)*(θ₀/2)<=D*θ₀:=by tn
   v s:(k:J)*(θ₀/2)<=((t+1:U):J):=by tl
   v h3:(k:J)*(θ₀/2)*(θ₀/2)<=((t+1:U):J)*(θ₀/2) :=GI s (by tl);tl
  tl
set_option maxHeartbeats 400000 in
theorem Y6:∀ (m:U) (x:J),0<x->x<=1/2 ->∀ (d:O (m+1)->U),(∀ h,0<d h) ->∀ (u:O (m+1)->O 2->o),(∀ h,Z4 (u h))->(∀ h,u h 0≠0) ->∀ (P:T (O (m+1)) o),P≠0 ->(∀ e∈P.support,∀ h,e h<=d h) ->(∀ i:O m,(d i.succ:J)<=ZZ m x*(d i.castSucc:J)) ->(∀ h:O (m+1),I (Z1 P:J)+(3*((m+1)^2:U):J)*(d 0:J) <ZY m x*(d h:J)*I (Z0 (u h):J)) ->∃ α:O (m+1) →₀ U,(∑ h:O (m+1),(α h:J)/(d h:J))<x ∧Am (λh=>-(u h 1:V)/(u h 0:V))
     (Zd α (A4 (A6 V) P))≠0
 | 0,x,hσ0,hσ1,d,hd_pos,u,hu_prim,hu0,P,hP,hdeg,_,hH => by
  bk ql
  push Not at ql
  let k:U:=BT (x*(d 0:J));v kP:x*(d 0:J)<=(k:J):=Cp _
  v kW:∀ j<k,Am (λ_:O 1=>-(u 0 1:V)/(u 0 0:V))
     (Zd (A0 0 j) (A4 (A6 V) P))=0:=by
   i2 j hj
   v jc:(j:J)<x*(d 0:J):=by
    bk kU;push Not at kU
    have:k<=j:=Nat.ceil_le.mpr kU
    to
   v qa:(∑ h:O 1,((A0 (0:O 1) j) h:J)/(d h:J))<x:=(by rw[Ex];so[BH];v j7:(0:J)<(d 0:J):=Au (hd_pos 0);rwa [Ht j7])
   v kX:(λ_:O 1=>-(u 0 1:V)/(u 0 0:V)) =(λh:O 1=>-(u h 1:V)/(u h 0:V)):=funext λh=>by fc h;rfl
   rw[kX];te ql (A0 0 j) qa
  v kO:=ZF (hu_prim 0) (hu0 0) (d 0) P hP
   (λe he=>hdeg e he 0) k kW
  v kI:(0:J)<(Z0 (u 0):J):=(by v s:1<=Z0 (u 0):=(by unfold Z0;v q4:1<=(u 0 0).natAbs:=AQ (Aw (hu0 0));te q4.trans (Finset.le_sup (f:=λi=>(u 0 i).natAbs) (A5 (0:O 2))));tm (by to:0<Z0 (u 0)));v qF:(0:J)<(Z1 P:J):=(by obtain⟨e,he⟩:=Ar (An hP);v s:1<=Z1 P:=(by unfold Z1;v hc:1<=(P.coeff e).natAbs :=AQ (Aw (Ad he));te hc.trans (Finset.le_sup (f:=λe=>(P.coeff e).natAbs) he));tm (by to:0<Z1 P));v j0:(k:J)*I (Z0 (u 0):J)<=I (Z1 P:J):=(by v kM:((Z0 (u 0):J)^k)<=(Z1 P:J):=(by tm kO);v qy:=AS (H3 kI k) kM;rwa [Bt] at qy);v qb:0<=I (Z0 (u 0):J):=(by ta BL;v s:1<=Z0 (u 0):=(by unfold Z0;v q4:1<=(u 0 0).natAbs:=AQ (Aw (hu0 0));te q4.trans (Finset.le_sup (f:=λi=>(u 0 i).natAbs) (A5 (0:O 2))));tm s);v j5:=hH 0;simp only [ZY] at j5;v kc:x*(d 0:J)*I (Z0 (u 0):J)<=(k:J)*I (Z0 (u 0):J) :=GI kP qb
  v q9:(0:J)<=(3*(1^2:U):J)*(d 0:J):=by tp
  tl
 | m+1,x,hσ0,hσ1,d,hd_pos,u,hu_prim,hu0,P,hP,hdeg,hratio,hH => by
  bk ql
  push Not at ql
  let β:O (m+2)->V:=λh=>-(u h 1:V)/(u h 0:V);let P_rat:T (O (m+2)) V:=A4 (A6 V) P
  v qJ:P_rat≠0:=by
   ti h0;ta hP;ext e
   have:=congr_arg (λf=>f.coeff e) h0
   rw[Ax,Bg] at this;te Ci this
  v qB:∀ e∈P_rat.support,e (Aa (m+1))<=d (Aa (m+1)):=(by i2 e he;te hdeg e (D7 _ _ he) (Aa (m+1)));obtain⟨k,φ,ψ,r,jb,qU,kq,kA⟩ :=ZW P_rat qJ (d (Aa (m+1))) qB;obtain⟨q,kp,kh⟩:=Zs φ kq;obtain⟨p,ko,kl,ki⟩:=Y4 ψ kA;let M:Matrix (O k) (O k) (T (O (m+2)) o) :=BJ λi j=>Zd (ZQ (q i) (p j)) P;let W:T (O (m+2)) o:=M.det;let W_φ:T (O (m+1)) V :=(BJ λi l:O k=>Zd (q i) (φ l)).det;let W_ψ:T (O 1) V :=(BJ λl j:O k=>Zd (p j) (ψ l)).det
  v qI:A4 (A6 V) W=ZM W_φ*ZN W_ψ:=by
   v qY:A4 (A6 V) M.det =(BJ λi j:O k =>Zd (ZQ (q i) (p j)) P_rat).det:=(by rw[Ct];congr 1;ta FZ;i2 i j;so[M,DG,CH,C9,P_rat];ext e;rw[Ax,Ze,Ze,Ax,HG];s0);v k4:(BJ λi j:O k =>Zd (ZQ (q i) (p j)) P_rat) =(BJ λi l:O k=>ZM (Zd (q i) (φ l))) *(BJ λl j:O k=>ZN (Zd (p j) (ψ l))):=(by ta FZ;i2 i j;so[C9,Db];rw[qU,ZC];tr A3 rfl λl _=>?_;te ZX (q i) (p j) (φ l) (ψ l));rw[show W=M.det from rfl,qY,k4,Du];congr 1
   ·so[W_φ,AlgHom.map_det];rfl
   ·so[W_ψ,AlgHom.map_det];rfl
  v k0:W_φ≠0:=kh;v k6:W_ψ≠0:=(by ti h0;ta ki;te h0);obtain⟨U₁,U₂,c,q3,q2,kL,kv,kn,kk,q7⟩ :=ZV W W_φ k0 W_ψ k6 qI
  v qt:∀ i:O (m+1),d i.succ<=d i.castSucc:=by
   ti i;v hr:=hratio i;v je:ZZ (m+1) x<=1:=Y3 (m+1) hσ1;v kd:(0:J)<=(d i.castSucc:J):=Aq _
   have:(d i.succ:J)<=(d i.castSucc:J):=hr.trans (by tn)
   tm this
  v q1:∀ h:O (m+2),d h<=d 0:=by
   intro ⟨v,hv⟩
   induction v with
   | zero => te HE _
   | succ v ih =>
    v s:d ⟨v+1,hv⟩<=d ⟨v,by to⟩:=qt ⟨v,by to⟩
    te s.trans (ih (by to))
  v qH:∀ i j,∀ e∈(M i j).support,∀ h,e h<=d h:=by
   intro i j e he h;v hc:(M i j).coeff e≠0:=Ad he;simp only [M,C9,Ze] at hc;v j4:P.coeff (e+ZQ (q i) (p j))≠0:=right_ne_zero_of_mul hc
   have:=hdeg _ (B7 j4) h
   simp only [AG] at this;to
  v qO:∀ e∈W.support,∀ h,e h<=k*d h:=ZL d M qH
  v qR:∀ a∈U₁.support,∀ h:O (m+1),a h<=k*d h.castSucc:=by
   obtain⟨k1,qz⟩:=Ar (An q2);i3 a ha h
   have:=qO _ (q7 a ha k1 qz) h.castSucc
   rwa [ZR] at this
  v qQ:∀ b∈U₂.support,b 0<=k*d (Aa (m+1)):=by
   obtain⟨k7,qA⟩:=Ar (An q3);i2 b hb
   have:=qO _ (q7 k7 qA b hb) (Aa (m+1))
   rwa [ZS] at this
  v kZ:∀ i j,Z1 (M i j)<=2^(∑ h:O (m+2),d h)*Z1 P:=by
   i2 i j;v j9:P.totalDegree<=∑ h:O (m+2),d h:=(by unfold MvPolynomial.totalDegree;rw[Bm];i2 e he;rw[E8 _ _ (λ_=>rfl)];te Ah λh _=>hdeg e he h)
   te (Zm (ZQ (q i) (p j)) P).trans
    (B9 _ (Bo (by nn) j9))
  v kY:Z1 W<=k.factorial*(∏ h:O (m+2),(d h+1))^k *(2^(∑ h:O (m+2),d h)*Z1 P)^k :=ZK d _ M qH kZ
  v ke:I (Z1 W:J)<=(k:J)*(I (Z1 P:J)+(3*(m+2):U)*(d 0:J)):=by
   v qF:0<Z1 P:=(by obtain⟨e,he⟩:=Ar (An hP);v hc:1<=(P.coeff e).natAbs :=AQ (Aw (Ad he));te Dv Dh (hc.trans (Finset.le_sup (f:=λe=>(P.coeff e).natAbs) he)))
   v kJ:W≠0:=by
    ti h0
    have:=q7
    obtain⟨k7,qA⟩:=Ar (An q3);obtain⟨k1,qz⟩:=Ar (An q2);v kr:=q7 k7 qA k1 qz;rw[h0,MvPolynomial.support_zero] at kr;te E9 _ kr
   v kB:0<Z1 W:=(by obtain⟨e,he⟩:=Ar (An kJ);v hc:1<=(W.coeff e).natAbs :=AQ (Aw (Ad he));te Dv Dh (hc.trans (Finset.le_sup (f:=λe=>(W.coeff e).natAbs) he)))
   v km:k.factorial<=(2^(d 0))^k:=by
    v s:k.factorial<=k^k:=Nat.factorial_le_pow k
    v h2:k<=2^(d 0):=by
     v qv:d (Aa (m+1))<=d 0:=q1 (Aa (m+1))
     v jg:d 0+1<=2^(d 0):=by
      induction (d 0) with
      | zero => s0
      | succ n ih => rw[HZ];to
     to
    te s.trans (Bl h2 k)
   v qZ:(∏ h:O (m+2),(d h+1))<=2^(∑ h:O (m+2),d h):=by
    rw[<- C4];tr Dd λh _=>?_
    have:∀ n:U,n+1<=2^n:=λn=>by
     induction n with
     | zero => s0
     | succ n ih => rw[HZ];to
    te this (d h)
   v qr:∑ h:O (m+2),d h<=(m+2)*d 0:=by
    calc ∑ h:O (m+2),d h ≤ ∑ _h:O (m+2),d 0 :=Ah λh _=>q1 h
     _ = (m+2)*d 0:=by s0
   v ku:Z1 W<=(2^(3*(m+2)*d 0)*Z1 P)^k:=by
    calc Z1 W ≤ k.factorial*(∏ h:O (m+2),(d h+1))^k *(2^(∑ h:O (m+2),d h)*Z1 P)^k:=kY
     _ ≤ (2^(d 0))^k*(2^((m+2)*d 0))^k *(2^((m+2)*d 0)*Z1 P)^k:=by
            ta BQ
            ·ta BQ km;te Bl (qZ.trans (Bo (by nn) qr)) k
            ·te Bl (B9 _ (Bo (by nn) qr)) k
     _ = (2^(d 0+(m+2)*d 0+(m+2)*d 0)*Z1 P)^k:=by rw[Hn,Hn,I7,I7,I7];rg
     _ ≤ (2^(3*(m+2)*d 0)*Z1 P)^k:=by ta Bl;ta B9;ta Bo (by nn);tn
   v kf:(Z1 W:J)<=((2:J)^(3*(m+2)*d 0)*(Z1 P:J))^k:=(by tm ku);v qy:=AS (Au kB) kf;rw[Bt,Cr (by tp) (Au qF).ne',Bt] at qy
   v jd:I 2<=1:=by
    have:=Real.log_le_sub_one_of_pos (by nn:(0:J)<2)
    tl
   v ja:((3*(m+2)*d 0:U):J)*I 2<=((3*(m+2):U):J)*(d 0:J):=by
    p0
    v j3:(0:J)<=3*((m:J)+2)*(d 0:J):=by tp
    tn
   v qf:(0:J)<=(k:J):=Aq k
   calc I (Z1 W:J) ≤ (k:J)*(((3*(m+2)*d 0:U):J)*I 2+I (Z1 P:J)):=qy
    _ ≤ (k:J)*(I (Z1 P:J)+((3*(m+2):U):J)*(d 0:J)):=by ta GH _ qf;tl
  let σ':J:=x^2/16
  v qE:0<σ':=by tp
  v qw:σ'<=1/2:=by dsimp only [σ'];tn
  let g:O (m+1)->U:=λh=>k*d h.castSucc;let qc:O (m+1)->O 2->o:=λh=>u h.castSucc;v qo:I (Z1 U₁:J)<=I (Z1 W:J):=(by v qT:0<Z1 U₁:=(by obtain⟨a,ha⟩:=Ar (An q3);v hc:1<=(U₁.coeff a).natAbs :=AQ (Aw (Ad ha));te Dv Dh (hc.trans (Finset.le_sup (f:=λe=>(U₁.coeff e).natAbs) ha)));te AS (Au qT) (CS kn));v qp:I (Z1 U₂:J)<=I (Z1 W:J):=(by v qM:0<Z1 U₂:=(by obtain⟨b,hb⟩:=Ar (An q2);v hc:1<=(U₂.coeff b).natAbs :=AQ (Aw (Ad hb));te Dv Dh (hc.trans (Finset.le_sup (f:=λe=>(U₂.coeff e).natAbs) hb)));te AS (Au qM) (CS kk))
  v qi:∀ h:O (m+1),I (Z1 U₁:J)+(3*((m+1)^2:U):J)*(g 0:J) <ZY m σ'*(g h:J)*I (Z0 (qc h):J):=by
   ti h;v kT:=hH h.castSucc;v kH:ZY (m+1) x=ZY m σ':=rfl;rw[kH] at kT;v qj:(0:J)<(k:J):=Au r;v qu:((3*(m+2):U):J)+(3*((m+1)^2:U):J)<=(3*((m+2)^2:U):J):=(by p0;tn);v q9:(0:J)<=(d 0:J):=Aq _
   calc I (Z1 U₁:J)+(3*((m+1)^2:U):J)*(g 0:J) ≤ (k:J)*(I (Z1 P:J)+((3*(m+2):U):J)*(d 0:J)) +(3*((m+1)^2:U):J)*((k:J)*(d 0:J)):=by
            v kV:(g 0:J)=(k:J)*(d 0:J):=by sp[g]
            rw[kV];linarith [qo,ke]
    _ = (k:J)*(I (Z1 P:J) +(((3*(m+2):U):J)+(3*((m+1)^2:U):J))*(d 0:J)):=by rg
    _ ≤ (k:J)*(I (Z1 P:J) +(3*((m+2)^2:U):J)*(d 0:J)):=by
            ta GH _ qj.le
            have:(((3*(m+2):U):J)+(3*((m+1)^2:U):J))*(d 0:J)<=(3*((m+2)^2:U):J)*(d 0:J) :=GI qu q9
            tl
    _ < (k:J)*(ZY m σ'*(d h.castSucc:J)*I (Z0 (qc h):J)) :=Hu kT qj
    _ = ZY m σ'*(g h:J)*I (Z0 (qc h):J):=by so[g,CG];rg
  v qn:∀ i:O m,(g i.succ:J)<=ZZ m σ'*(g i.castSucc:J):=by
   ti i;v hr:=hratio i.castSucc;v k3:ZZ (m+1) x<=ZZ m σ':=GX _ _;v kd:(0:J)<=(d i.castSucc.castSucc:J):=Aq _;v qf:(0:J)<=(k:J):=Aq _;so[g,CG]
   v s:(d i.succ.castSucc:J)<=ZZ m σ'*(d i.castSucc.castSucc:J):=by
    v qL:i.castSucc.succ=i.succ.castSucc:=by ext;s0
    rw[qL] at hr;te hr.trans (GI k3 kd)
   calc (k:J)*(d i.succ.castSucc:J) ≤ (k:J)*(ZZ m σ'*(d i.castSucc.castSucc:J)) :=GH s qf
    _ = ZZ m σ'*((k:J)*(d i.castSucc.castSucc:J)):=by rg
  obtain⟨y,qN,qG⟩:=Y6 m σ' qE qw g
   (λh=>BU r (hd_pos h.castSucc)) qc
   (λh=>hu_prim h.castSucc) (λh=>hu0 h.castSucc)
   U₁ q3 qR qn qi
  let qm:O 1->U:=λ_=>k*d (Aa (m+1));let qh:O 1->O 2->o:=λ_=>u (Aa (m+1))
  v qg:∀ h:O 1,I (Z1 U₂:J)+(3*(1^2:U):J)*(qm 0:J) <ZY 0 σ'*(qm h:J)*I (Z0 (qh h):J):=by
   ti h;fc h;v qP:=hH (Aa (m+1));v kH:ZY (m+1) x=ZY m σ':=rfl;rw[kH] at qP;v kD:ZY m σ'<=σ':=Y1 m qE qw;v qj:(0:J)<(k:J):=Au r;v qv:(d (Aa (m+1)):J)<=(d 0:J) :=CS (q1 (Aa (m+1)));v qb:0<=I (Z0 (u (Aa (m+1))):J):=(by ta BL;v s:1<=Z0 (u (Aa (m+1))):=(by unfold Z0;v q4:1<=(u (Aa (m+1)) 0).natAbs :=AQ (Aw (hu0 (Aa (m+1))));te q4.trans (Finset.le_sup (f:=λi=>(u (Aa (m+1)) i).natAbs) (A5 (0:O 2))));tm s);v qu:((3*(m+2):U):J)+3<=(3*((m+2)^2:U):J):=(by p0;tn);v q9:(0:J)<=(d 0:J):=Aq _;so[ZY,qm,qh,CG]
   calc I (Z1 U₂:J)+(3*(1^2:U):J)*((k:J)*(d (Aa (m+1)):J)) ≤ (k:J)*(I (Z1 P:J)+((3*(m+2):U):J)*(d 0:J)) +3*((k:J)*(d 0:J)):=by
            v s:(3*(1^2:U):J)*((k:J)*(d (Aa (m+1)):J))<=3*((k:J)*(d 0:J)):=(by p0;tn);linarith [qp,ke]
    _ = (k:J)*(I (Z1 P:J) +(((3*(m+2):U):J)+3)*(d 0:J)):=by rg
    _ ≤ (k:J)*(I (Z1 P:J) +(3*((m+2)^2:U):J)*(d 0:J)):=by
            ta GH _ qj.le
            have:(((3*(m+2):U):J)+3)*(d 0:J)<=(3*((m+2)^2:U):J)*(d 0:J) :=GI qu q9
            tl
    _ < (k:J)*(ZY m σ'*(d (Aa (m+1)):J) *I (Z0 (u (Aa (m+1))):J)) :=Hu qP qj
    _ ≤ σ'*((k:J)*(d (Aa (m+1)):J)) *I (Z0 (u (Aa (m+1))):J):=by
            have:ZY m σ'*(d (Aa (m+1)):J) *I (Z0 (u (Aa (m+1))):J)<=σ'*(d (Aa (m+1)):J) *I (Z0 (u (Aa (m+1))):J):=by ta GI _ qb;te GI kD (Aq _)
            tn
  obtain⟨z,qd,qS⟩:=Y6 0 σ' qE qw qm
   (λ_=>BU r (hd_pos (Aa (m+1)))) qh
   (λ_=>hu_prim (Aa (m+1))) (λ_=>hu0 (Aa (m+1)))
   U₂ q2 (λb hb h=>by fc h;te qQ b hb)
   (λi=>E5 i) qg
  v qx:Am β
    (Zd (ZQ y z) (A4 (A6 V) W))≠0:=by
   v kG:A4 (A6 V) W =C (c:V)*(ZM (A4 (A6 V) U₁) *ZN (A4 (A6 V) U₂)):=(by rw[kv,HG,HG,CU];so[ZM,ZN,Fd,BX]);rw[kG,Zh,ZX,HG,eval_C,HG]
   v s:Am β (ZM (Zd y (A4 (A6 V) U₁))) =Am (λh=>-(qc h 1:V)/(qc h 0:V))
      (Zd y (A4 (A6 V) U₁)):=by
    unfold ZM;rw[F9];rfl
   v h2:Am β (ZN (Zd z (A4 (A6 V) U₂))) =Am (λh=>-(qh h 1:V)/(qh h 0:V))
      (Zd z (A4 (A6 V) U₂)):=by
    unfold ZN;rw[F9];rfl
   rw[s,h2];te HB (AB kL) (HB qG qS)
  v qC:(∑ h:O (m+2),((ZQ y z h:J)/(d h:J)))<2*(k:J)*σ':=by
   rw[DU,ZS]
   simp_rw [ZR]
   v q0:(0:J)<(k:J):=Au r;v s:∑ h:O (m+1),(y h:J)/(d h.castSucc:J)<(k:J)*σ':=(by v qV:=Hu qN q0;rw[Al] at qV;v qL:∑ h:O (m+1),(k:J)*((y h:J)/(g h:J)) =∑ h:O (m+1),(y h:J)/(d h.castSucc:J):=(by tr A3 rfl λh _=>?_;so[g,CG];field_simp [q0.ne']);rwa [qL] at qV);v h2:(z 0:J)/(d (Aa (m+1)):J)<(k:J)*σ':=(by rw[Ex] at qd;v qV:=Hu qd q0;simp only [qm,CG] at qV;v qL:(k:J)*((z 0:J)/((k:J)*(d (Aa (m+1)):J))) =(z 0:J)/(d (Aa (m+1)):J):=(by field_simp [q0.ne']);rwa [qL] at qV);tl
  v qk:Am β
    (Zd (ZQ y z) (A4 (A6 V) W))=0:=by
   let M_rat:Matrix (O k) (O k) (T (O (m+2)) V) :=BJ λi j=>Zd (ZQ (q i) (p j)) P_rat;v kF:A4 (A6 V) W=M_rat.det:=(by rw[show W=M.det from rfl,Ct];congr 1;ta FZ;i2 i j;so[M,M_rat,DG,CH,C9,P_rat];ext e;rw[Ax,Ze,Ze,Ax,HG];s0);rw[kF];let w:J:=x-(d (Aa (m+1)):J)/(d (Aa m).castSucc:J)
   v kS:3*x/4<=w:=by
    v hr:=hratio (Aa m);v k3:ZZ (m+1) x<=x/4:=GW _ _;v kR:(0:J)<(d (Aa m).castSucc:J):=Au (hd_pos _)
    v k2:(Aa m).succ=Aa (m+1):=by ext;s0
    rw[k2] at hr;v jf:(d (Aa (m+1)):J)/(d (Aa m).castSucc:J)<=x/4:=(by rw[H8 kR];te hr.trans (GI k3 kR.le));dsimp only [w];tl
   let q6:O k->O k->J:=λ_ j =>max 0 (w-(p j 0:J)/(d (Aa (m+1)):J))
   tr ZD β d M_rat q6 (2*(k:J)*σ') ?_ ?_
    (ZQ y z) qC
   ·
    intro i j α qW;bc kb:0<w-(p j 0:J)/(d (Aa (m+1)):J)
    ·dsimp only [q6] at qW;rw[max_eq_right kb.le] at qW
     v j2:(∑ h:O (m+1),(q i h:J)/(d h.castSucc:J))<=(d (Aa (m+1)):J)/(d (Aa m).castSucc:J):=by
      v kx:∀ h:O (m+1),d (Aa m).castSucc<=d h.castSucc:=by
       intro ⟨v,hv⟩
       v kc:∀ q8:U,∀ (t:U) (ht:t+q8=m),d ⟨m,by to⟩<=d ⟨t,by to⟩:=by
        ti q8
        induction q8 with
        | zero => i2 t ht;rw[show (⟨t,by to⟩:O (m+2)) = ⟨m,by to⟩ from Fk (by to)]
        | succ q8 ih =>
         i2 t ht
         v s:d ⟨t+1,by to⟩<=d ⟨t,by to⟩:=qt ⟨t,by to⟩
         te (ih (t+1) (by to)).trans s
       te kc (m-v) v (by to)
      v qs:(0:J)<(d (Aa m).castSucc:J):=Au (hd_pos _)
      calc ∑ h:O (m+1),(q i h:J)/(d h.castSucc:J) ≤ ∑ h:O (m+1),(q i h:J)/(d (Aa m).castSucc:J):=by
              tr Ah λh _=>?_
              te H7 (Aq _) qs
               (CS (kx h))
       _ = (∑ h:O (m+1),(q i h:J))/(d (Aa m).castSucc:J):=by rw[Cn]
       _ ≤ (d (Aa (m+1)):J)/(d (Aa m).castSucc:J):=by
              ta H6 _ qs.le;v jh:=kp i
              v k5:(∑ h:O (m+1),q i h)<=d (Aa (m+1)):=by
               have:(q i).sum (λ_ v=>v)=∑ h:O (m+1),q i h:=by rw[E8 _ _ (λ_=>rfl)]
               to
              tm k5
     v qa:(∑ h:O (m+2),((α+ZQ (q i) (p j)) h:J)/(d h:J))<x:=by
      v kt:(∑ h:O (m+2),((α+ZQ (q i) (p j)) h:J)/(d h:J)) =(∑ h:O (m+2),(α h:J)/(d h:J)) +(∑ h:O (m+1),(q i h:J)/(d h.castSucc:J)) +(p j 0:J)/(d (Aa (m+1)):J):=by
       v s:∀ h:O (m+2),((α+ZQ (q i) (p j)) h:J)/(d h:J) =(α h:J)/(d h:J)+(ZQ (q i) (p j) h:J)/(d h:J):=by ti h;so[AG,El,add_div]
       simp_rw [s,Av]
       rw[Fin.sum_univ_castSucc (f:=λh=>(ZQ (q i) (p j) h:J)/(d h:J))];so[ZR,ZS];rg
      rw[kt];dsimp only [w] at qW;tl
     so[M_rat,C9];rw[Zz,HG,eval_C,ql (α+ZQ (q i) (p j)) qa,Hg]
    ·push Not at kb
     dsimp only [q6] at qW;rw[max_eq_left kb] at qW
     v j3:0<=∑ h:O (m+2),(α h:J)/(d h:J) :=Eo λh _=>by tp
     tl
   ·
    intro π;v ks:∑ i:O k,q6 i (π i) =∑ j:O k,max 0 (w-(p j 0:J)/(d (Aa (m+1)):J)) :=DA π _ _ (λ_=>rfl);rw[ks];let k9:O k->O k:=λj=>⟨p j 0,ko j⟩;v kE:Function.Bijective k9 :=Finite.injective_iff_bijective.mp (λa b hab=>kl (congr_arg Fin.val hab));let kw:O k ≃ O k:=Equiv.ofBijective k9 kE
    v kj:∑ j:O k,max 0 (w-(p j 0:J)/(d (Aa (m+1)):J)) =∑ j:O k,max 0 (w-(j.val:J)/(d (Aa (m+1)):J)) :=DA kw _ _ (λj=>by sp[kw,k9])
    rw[kj];let D:J:=(d (Aa (m+1)):J);v kz:0<D:=Au (hd_pos (Aa (m+1)))
    v qD:0<w:=by tl
    v qK:w<=1:=by
     have:0<=(d (Aa (m+1)):J)/(d (Aa m).castSucc:J):=by tp
     dsimp only [w];tl
    v k8:(k:J)<=2*D:=(by v s:k<=2*d (Aa (m+1)):=(by have:=hd_pos (Aa (m+1));to);v h2:(k:J)<=(2*d (Aa (m+1)):U):=CS s;simpa [D] using h2);v j1:(k:J)*(w^2/4)<=∑ j:O k,max 0 (w-(j.val:J)/D) :=Y5 k r D w kz qD qK k8
    have h2σ':2*(k:J)*σ'<=(k:J)*(w^2/4):=by
     v qf:(0:J)<=(k:J):=Aq k
     v ji:9*x^2/16<=w^2:=by tn
     v h2:2*σ'<=w^2/4:=by dsimp only [σ'];tn
     tn
    tl
  te qx qk
def Y7 {m n:U}(u:O (m+1)->O n->o)(Q:T (O (m+1) × O n) V):Prop :=∀ x:O (m+1)->O n->V,(∀ h,∑ i:O n,(u h i:V)*x h i=0) ->Am (λp=>x p.1 p.2) Q=0
lemma Y8 {n:U}(hn:n=2∨n=3){u:O n->o}(hu:Z4 u) :∃ (q k:O n) (v:O 2->o), q≠k∧u q≠0∧Z4 v∧v 0≠0 ∧ (-(u k:V)/(u q:V)=-(v 1:V)/(v 0:V)) ∧ Z0 u<=(Z0 v)^2:=by
 v q7:(Bw:Finset (O n)).Nonempty:=(by rcases hn with rfl | rfl <;> te ⟨0,A5 0⟩);obtain⟨q,_,c⟩:=Fe Bw (λi:O n=>(u i).natAbs) q7
 v q4:Z0 u=(u q).natAbs:=by
  unfold Z0;ta le_antisymm
  ·rw[Bm];intro i _;te c i (A5 i)
  ·te Finset.le_sup (f:=λi=>(u i).natAbs) (A5 q)
 v qb:u q≠0:=(by ti h0;obtain⟨i,d⟩:=hu 2 AA;v hi:=c i (A5 i);rw[h0,Gg] at hi;v qE:u i=0:=D8 (DN hi);te d (by rw[qE];te dvd_zero _));v t:0<(u q).natAbs:=AD qb
 v qh:∀ (k:O n),
   let g:=Dn (u q).natAbs (u k).natAbs;let v:O 2->o:=![u q/(g:o),u k/(g:o)]
   Z4 v∧v 0≠0 ∧
   (-(u k:V)/(u q:V)=-(v 1:V)/(v 0:V)) ∧
   (u q).natAbs/g<=Z0 v:=by
  ti k;dsimp only
  set g:=Dn (u q).natAbs (u k).natAbs
  v s:0<g:=DH _ t;v q9:g∣(u q).natAbs:=Bi _ _;v q5:g∣(u k).natAbs:=Cd _ _;v qm:(g:o)∣u q:=AY q9;v qf:(g:o)∣u k:=AY q5;let v:O 2->o:=![u q/(g:o),u k/(g:o)];v y:(v 0).natAbs=(u q).natAbs/g:=(by so[v,AF];v h1:(g:o)*(u q/(g:o))=u q:=BB qm;v h2:=congr_arg Int.natAbs h1;rw[AX,Az] at h2;te Dz s (h2.trans (Bv q9).symm));v qc:(v 1).natAbs=(u k).natAbs/g:=(by so[v,B6,AF];v h1:(g:o)*(u k/(g:o))=u k:=BB qf;v h2:=congr_arg Int.natAbs h1;rw[AX,Az] at h2;te Dz s (h2.trans (Bv q5).symm))
  v a:v 0≠0:=by
   ti h0;rw[h0,Gg] at y
   have:=Bv q9
   rw[<- y,Hg] at this;to
  v z:Z4 v:=by
   i2 p hp;bk q3
   push Not at q3
   v qy:p∣(u q).natAbs/g:=by rw[<- y];te Dt (q3 0)
   v qB:p∣(u k).natAbs/g:=by rw[<- qc];te Dt (q3 1)
   v qp:g*p∣(u q).natAbs:=(by rw[<- Bv q9];te FC g qy);v qt:g*p∣(u k).natAbs:=(by rw[<- Bv q5];te FC g qB);v qo:g*p∣g:=Nat.dvd_gcd qp qt;v qa:g*p<=g:=Cv s qo;v qG:2<=p:=hp.two_le;tn
  v m:-(u k:V)/(u q:V)=-(v 1:V)/(v 0:V):=(by v qF:(u q:V)=(g:V)*(v 0:V):=(by have:=BB qm;tm this.symm);v qz:(u k:V)=(g:V)*(v 1:V):=(by have:=BB qf;tm this.symm);v qx:(g:V)≠0:=B8 (D0 s);v qv:(v 0:V)≠0:=AB a;rw[qF,qz];field_simp [qx,qv]);v hH:(u q).natAbs/g<=Z0 v:=(by rw[<- y];unfold Z0;te Finset.le_sup (f:=λi=>(v i).natAbs) (A5 (0:O 2)));te ⟨z,a,m,hH⟩
 rcases hn with rfl | rfl
 ·
  let k:O 2:=if q=0 then 1 else 0
  v qC:q≠k:=by fc q <;> decide
  v q5:Dn (u q).natAbs (u k).natAbs=1:=by
   bk q0;obtain⟨p,hp,x⟩:=CN q0;obtain⟨i,d⟩:=hu p hp
   v q1:i=q∨i=k:=by fc q <;> fc i <;> sp[k]
   rcases q1 with rfl | rfl
   ·te d (AY (x.trans (Bi _ _)))
   ·te d (AY (x.trans (Cd _ _)))
  obtain⟨z,a,m,hH⟩:=qh k
  v hH':(u q).natAbs<=Z0 ![u q/↑(Dn (u q).natAbs (u k).natAbs),u k/↑(Dn (u q).natAbs (u k).natAbs)]:=by
   calc (u q).natAbs = (u q).natAbs/Dn (u q).natAbs (u k).natAbs:=by
           rw[q5,Nat.div_one]
    _ ≤ _:=hH
  tr ⟨q,k,_,qC,qb,z,a,m,?_⟩;rw[q4]
  calc (u q).natAbs ≤ (u q).natAbs*(u q).natAbs:=Nat.le_mul_self _
   _ = (u q).natAbs^2:=(sq _).symm
   _ ≤ (Z0 _)^2:=Bl hH' 2
 ·
  let l:O 3:=if q=0 then 1 else 0;let r:O 3:=if q=2 then 1 else 2
  v q0:q≠l:=by fc q <;> decide
  v qw:q≠r:=by fc q <;> decide
  let b:=Dn (u q).natAbs (u l).natAbs;let w:=Dn (u q).natAbs (u r).natAbs
  v qu:Nat.Coprime b w:=by
   unfold Nat.Coprime;bk q0;obtain⟨p,hp,x⟩:=CN q0;obtain⟨i,d⟩:=hu p hp;v q1:i=q∨i=l∨i=r:=(by fc q <;> fc i <;> sp[l,r]);rcases q1 with rfl | rfl | rfl
   ·te d (AY
     ((x.trans (Bi _ _)).trans (Bi _ _)))
   ·te d (AY
     ((x.trans (Bi _ _)).trans (Cd _ _)))
   ·te d (AY
     ((x.trans (Cd _ _)).trans (Cd _ _)))
  v q6:b*w∣(u q).natAbs :=qu.mul_dvd_of_dvd_of_dvd (Bi _ _) (Bi _ _);v q2:b*w<=(u q).natAbs:=Cv t q6;bc qa:b<=w
  ·obtain⟨z,a,m,hH⟩:=qh l;v qe:0<b:=DH _ t;v qj:b*b<=b*((u q).natAbs/b):=(by rw[Bv (Bi _ _)];te (CM b qa).trans q2);v qn:b<=(u q).natAbs/b:=F3 qj qe;tr ⟨q,l,_,q0,qb,z,a,m,?_⟩;rw[q4]
   calc (u q).natAbs = b*((u q).natAbs/b):=(Bv (Bi _ _)).symm
    _ ≤ ((u q).natAbs/b)*((u q).natAbs/b):=B9 _ qn
    _ = ((u q).natAbs/b)^2:=(sq _).symm
    _ ≤ (Z0 _)^2:=Bl hH 2
  ·push Not at qa
   obtain⟨z,a,m,hH⟩:=qh r;v qd:0<w:=DH _ t;v ql:w*w<=w*((u q).natAbs/w):=(by rw[Bv (Bi _ _)];te (B9 w qa.le).trans q2);v qg:w<=(u q).natAbs/w:=F3 ql qd;tr ⟨q,r,_,qw,qb,z,a,m,?_⟩;rw[q4]
   calc (u q).natAbs = w*((u q).natAbs/w):=(Bv (Bi _ _)).symm
    _ ≤ ((u q).natAbs/w)*((u q).natAbs/w):=B9 _ qg
    _ = ((u q).natAbs/w)^2:=(sq _).symm
    _ ≤ (Z0 _)^2:=Bl hH 2
open MvPolynomial Finset BigOperators
private lemma Y9 {M:Type*}[AddCommMonoid M](f:O 2->M){a b:O 2}(q:a≠b) :∑ i:O 2,f i=f a+f b:=by
 fc a <;> fc b <;> try te HR rfl q
 ·sp[Bs]
 ·sp[Bs,Hc]
private lemma Ya {M:Type*}[AddCommMonoid M](f:O 3->M){a b c:O 3}(q:a≠b)(j:c≠a)(k:c≠b) :∑ i:O 3,f i=f a+f b+f c:=by
 fc a <;> fc b <;> fc c <;>first | te HR rfl q | te HR rfl j | te HR rfl k |
  (simp only [A2];ac_rfl)
private lemma Yb {M:Type*}[CommMonoid M](f:O 3->M){a b c:O 3}(q:a≠b)(j:c≠a)(k:c≠b) :∏ i:O 3,f i=f a*f b*f c:=by
 fc a <;> fc b <;> fc c <;>first | te HR rfl q | te HR rfl j | te HR rfl k |
  (simp only [Dj];ac_rfl)
private lemma Yc {k R j:Type*} [CommRing R] (q:k →₀ U)
  (s:Finset j) (f:j->T k R) :
  Zd q (∑ i∈s,f i)=∑ i∈s,Zd q (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => sp[Zf]
 | @insert a s ha ih =>
  rw[AP ha,Zg,ih,AP ha]
private lemma Yd {p R:Type*}[DecidableEq p][CommRing R](q e:p →₀ U)(c:R) :Zd q (monomial e c) = if q<=e then monomial (e-q) (c*(∏ i∈q.support,(A9 (e i) (q i):R))) else 0:=by
 ext m;rw[Ze,coeff_monomial];bc k:q<=e
 ·rw[HQ k,coeff_monomial];bc j:e=m+q
  ·subst j;rw[HQ rfl,I4,HQ rfl,Ha];congr 1;p0;ta AO rfl;intro i _;sp[AG]
  ·v b:e-q≠m:=by
    ti w;ta j;ext i;v g:=congr_arg (λf:p →₀ U=>f i) w;v d:=k i;simp only [B1] at g;so[AG];to
   rw[HP j,HP b,Hg]
 ·rw[HP k,HP]
  ·s0
  ·ti w;ta k;rw[w];te le_add_self
open Classical in
lemma Ye {b:Type*} [DecidableEq b] (s:Finset b)
  (g:b->Polynomial V) (y:b →₀ U) :
  (∏ h∈s,Ey (X h:T b V) (g h)).coeff y =if ∀ h,h ∉ s->y h=0 then ∏ h∈s,(g h).coeff (y h) else 0:=by
 induction s using Finset.induction_on generalizing y with
 | empty =>
  so[BW,BF]
  v q3:(0:b →₀ U)=y ↔ ∀ h,h ∉ (∅:Finset b)->y h=0:=by
   l0
   ·intro h i _;rw[<- h];rfl
   ·ti h;ext i;te (h i (E9 i)).symm
  bc h1:(0:b →₀ U)=y
  ·rw[HQ h1,HQ (q3.mp h1)]
  ·rw[HP h1,HP (λh2=>h1 (q3.mpr h2))]
 | @insert a s ha ih =>
  rw[Bb ha,Bq]
  v d:∀ (p:Polynomial V) (m:b →₀ U),(Ey (X a:T b V) p).coeff m =if m=A0 a (m a) then p.coeff (m a) else 0:=by
   i2 p m
   induction p using Polynomial.induction_on' with
   | add p q hp hq =>
    rw[HH,DP,hp,hq,Polynomial.coeff_add]
    split_ifs <;> s0
   | monomial k c =>
    rw[Polynomial.aeval_monomial,algebraMap_eq]
    v qd:(X a:T b V)^k=monomial (A0 a k) (1:V):=by
     rw[X,monomial_pow,I0]
     congr 2;te Be (λi=>by sp[AL])
    rw[qd,C_mul_monomial,He,coeff_monomial,Polynomial.coeff_monomial];bc hm:m=A0 a (m a)
    ·rw[HQ hm];bc hk:k=m a
     ·subst hk;rw[HQ hm.symm,BH]
     ·rw[HP]
      ·rw[DF (CA hk)]
      ·ti n
       have:=congr_arg (λf:b →₀ U=>f a) n
       simp only [BH] at this;te hk this
    ·rw[HP hm,HP];ti n;ta hm;rw[<- n,BH]
  let w:b →₀ U:=A0 a (y a);let j:b →₀ U:=y-w
  v u:w+j=y:=by
   ext i;so[AG,B1,w,j,AL]
   split_ifs with h
   ·subst h;to
   ·s0
  v q1:j a=0:=(by sp[j,w]);v z:∀ i,i≠a->j i=y i:=(by i2 i t;sp[j,w,t.symm]);rw[Ac (w,j)]
  ·rw[d,HQ (by sp[w]),ih j];so[w,BH]
   v q2:(∀ h,h ∉ s->j h=0) ↔ (∀ h,h ∉ insert a s->y h=0):=by
    l0
    ·i3 h i t;rw[CB,not_or] at t;rw[<- z i t.1];te h i t.2
    ·i3 h i t;bc l:i=a
     ·subst l;te q1
     ·rw[z i l];te h i (by sp[CB,l,t])
   bc h:∀ h,h ∉ insert a s->y h=0
   ·rw[HQ (q2.mpr h),HQ h,Bb ha];congr 1;ta AO rfl;i2 i t;v l:i≠a:=λn=>ha (n ▸ t);rw[z i l]
   ·rw[HP (λh'=>h (q2.mp h')),HP h,Hg]
  ·i3 x hx qe;rw[BA] at hx;rw[d,ih x.2];bc h1:x.1=A0 a (x.1 a)
   ·bc h2:∀ h,h ∉ s->x.2 h=0
    ·exfalso;ta qe;v q8:x.2 a=0:=h2 a ha
     v q9:x.1 a=y a:=by
      have:=congr_arg (λf:b →₀ U=>f a) hx
      simp only [AG,q8,Hi] at this;te this
     v r:x.1=w:=by rw[h1,q9]
     v q4:x.2=j:=by
      ext i
      have:=congr_arg (λf:b →₀ U=>f i) hx
      simp only [AG] at this;rw[r] at this;v qb:=congr_arg (λf:b →₀ U=>f i) u;simp only [AG] at qb;to
     te Prod.ext r q4
    ·rw[HP h2,Hg]
   ·rw[HP h1,Hh]
  ·ti qc;te HR (EL u) qc
lemma Yf (a b:V)(k s r:U) :((AE a+AE b*Cq)^k*Cq^s).coeff r = if s=r then a^k else if r<s then 0 else ((AE a+AE b*Cq)^k).coeff (r-s):=by
 bc q:r<s
 ·rw[HP (by to),HQ q];rw[EP];rw[HP (by to)]
 ·rw[EP,HQ (by to)];bc j:s=r
  ·subst j;rw[HQ rfl,Nat.sub_self,Polynomial.coeff_zero_eq_eval_zero];s0
  ·rw[HP j,HP q]
lemma Yg (m n:U)(hn:n=2∨n=3)(σ:J)(k6:0<σ)(ks:σ<=1/2)(d:O (m+1)->U)(k8:∀ h,0<d h)(u:O (m+1)->O n->o)(k3:∀ h,Z4 (u h))(P:T (O (m+1) × O n) o)(hP:P≠0)(qw:∀ e∈P.support,∀ h:O (m+1),(∑ i:O n,e (h,i))=d h)(qX:∀ i:O m,(d i.succ:J)<=ZZ m σ*(d i.castSucc:J))(hH:∀ h:O (m+1), I (Z1 P:J)+(3*((m+1)^2:U):J)*(d 0:J) < (ZY m σ/2)*(d h:J)*I (Z0 (u h):J)) :∃ β:(O (m+1) × O n) →₀ U, (∑ h:O (m+1),((∑ i:O n,β (h,i):U):J)/(d h:J))<σ ∧ ¬ Y7 u (Zd β (A4 (A6 V) P)):=by
 v kl:∀ h:O (m+1),∃ (i₀ i₁:O n) (v:O 2->o),i₀≠i₁∧u h i₀≠0∧Z4 v∧v 0≠0 ∧(-(u h i₁:V)/(u h i₀:V)=-(v 1:V)/(v 0:V)) ∧Z0 (u h)<=(Z0 v)^2 :=λh=>Y8 hn (k3 h)
 choose i₀ i₁ v hi_ne hu0 hv_prim hv0 hrat hH_sq using kl
 v k2:∀ h:O (m+1),I (Z0 (u h):J)<=2*I (Z0 (v h):J):=by
  ti h;v kD:0<Z0 (v h):=(by unfold Z0;v h0:0<(v h 0).natAbs:=AD (hv0 h);te GR h0 (Finset.le_sup (f:=λi=>(v h i).natAbs) (A5 0)))
  v kd:0<Z0 (u h):=by unfold Z0;v h0:0<(u h (i₀ h)).natAbs:=AD (hu0 h);te GR h0 (Finset.le_sup (f:=λi=>(u h i).natAbs) (A5 (i₀ h)))
  calc I (Z0 (u h):J) ≤ I ((Z0 (v h):J)^2):=by
          ta AS (Au kd);tm hH_sq h
   _ = 2*I (Z0 (v h):J):=by rw[Bt];rg
 v qm:∀ (S:Finset ((O (m+1) × O n) →₀ U)),S.Nonempty->S ⊆ P.support ->(∀ z∈S,∀ g∈S,(∀ h,z (h,i₀ h)=g (h,i₀ h))->z=g) ->
   let q1:((O (m+1) × O n) →₀ U)->(O (m+1) →₀ U) :=λe=>Af (λh=>e (h,i₀ h));let P_spec:T (O (m+1)) o :=∑ e∈S,monomial (q1 e) (P.coeff e)
   ∃ α:O (m+1) →₀ U,(∑ h:O (m+1),(α h:J)/(d h:J))<σ ∧Am (λh=>-(v h 1:V)/(v h 0:V))
     (Zd α (A4 (A6 V) P_spec))≠0:=by
  intro S qJ qt qn q1 P_spec;v qC:∀ e h,q1 e h=e (h,i₀ h):=λ_ _=>rfl;v qQ:Set.InjOn q1 ↑S:=(by intro z q9 g q8 qd;ta qn z q9 g q8;ti h;te congr_arg (λf:O (m+1) →₀ U=>f h) qd);v q4:∀ k:O (m+1) →₀ U,P_spec.coeff k=∑ e∈S,if q1 e=k then P.coeff e else 0:=(by ti k;so[P_spec,coeff_sum,coeff_monomial])
  v qc:∀ e∈S,P_spec.coeff (q1 e)=P.coeff e:=by
   i2 e he;rw[q4,Ac e]
   ·s0
   ·i3 e' kw y;rw[HP];ti qd;te y (qQ kw he qd)
   ·ti qa;te HR he qa
  v qN:P_spec≠0:=(by obtain⟨qp,qo⟩:=qJ;ti h0;v hc:=qc qp qo;rw[h0,Bg] at hc;te (Ad (qt qo)) hc.symm)
  v qG:∀ k∈P_spec.support,∀ h:O (m+1),k h<=d h:=by
   i3 k hk h;rw[Ak,q4] at hk;v qv:∃ e∈S,q1 e=k:=(by bk qy;push Not at qy;te hk (Ay (λe he=>HP (qy e he))));obtain⟨e,he,rfl⟩:=qv;rw[qC]
   calc e (h,i₀ h) ≤ ∑ i:O n,e (h,i) :=Finset.single_le_sum (f:=λi=>e (h,i)) (λ_ _=>BK _) (A5 (i₀ h))
    _ = d h:=qw e (qt he) h
  v qW:Z1 P_spec<=Z1 P:=(by unfold Z1;rw[Bm];i2 k hk;rw[Ak,q4] at hk;v qv:∃ e∈S,q1 e=k:=(by bk qy;push Not at qy;te hk (Ay (λe he=>HP (qy e he))));obtain⟨e,he,rfl⟩:=qv;rw[qc e he];te Finset.le_sup (f:=λm=>(P.coeff m).natAbs) (qt he));v qs:∀ h:O (m+1),I (Z1 P_spec:J)+(3*((m+1)^2:U):J)*(d 0:J) <ZY m σ*(d h:J)*I (Z0 (v h):J):=(by ti h;v qH:0<Z1 P_spec:=(by obtain⟨qp,qo⟩:=qJ;v hc:P_spec.coeff (q1 qp)≠0:=(by rw[qc qp qo];te Ad (qt qo));v kp:q1 qp∈P_spec.support:=B7 hc;v kt:0<(P_spec.coeff (q1 qp)).natAbs:=AD hc;unfold Z1;te GR kt (Finset.le_sup (f:=λk=>(P_spec.coeff k).natAbs) kp));v kA:I (Z1 P_spec:J)<=I (Z1 P:J) :=AS (Au qH) (CS qW);v kv:0<=ZY m σ:=GT (Y0 m k6);v ki:(0:J)<=(d h:J):=Aq _;v h1:(ZY m σ/2)*(d h:J)*I (Z0 (u h):J)<=ZY m σ*(d h:J)*I (Z0 (v h):J):=(by v h2:=GH (k2 h) (GM (by tl) ki);tl);linarith [hH h]);te Y6 m σ k6 ks d k8 v hv_prim hv0 P_spec qN qG qX qs
 rcases hn with rfl | rfl
 ·
  v qJ:P.support.Nonempty:=BE hP
  v qn:∀ z∈P.support,∀ g∈P.support,(∀ h,z (h,i₀ h)=g (h,i₀ h))->z=g:=by
   intro z q9 g q8 h0;ext ⟨h,i⟩;v hi:i=i₀ h∨i=i₁ h:=(by v y:=hi_ne h;fc i <;> revert y <;> generalize i₀ h=a <;> generalize i₁ h=b <;>fc a <;> fc b <;> decide);rcases hi with rfl | rfl
   ·te h0 h
   ·v h1:=qw z q9 h;v h2:=qw g q8 h;v kn:=Y9 (λj=>z (h,j)) (hi_ne h);v kg:=Y9 (λj=>g (h,j)) (hi_ne h)
    have:=h0 h
    to
  obtain⟨α,qx,qA⟩:=qm P.support qJ (Subset.refl _) qn;let β:(O (m+1) × O 2) →₀ U :=Af (λp=>if p.2=i₀ p.1 then α p.1 else 0);v w:∀ p,β p=if p.2=i₀ p.1 then α p.1 else 0:=λ_=>rfl;tr ⟨β,?_,?_⟩
  ·convert qx using 2 with h
   v qT:(∑ i:O 2,β (h,i))=α h:=by
    rw[Ac (i₀ h)]
    ·rw[w,HQ rfl]
    ·intro b _ hb;rw[w,HP hb]
    ·ti qa;te HR (A5 _) qa
   rw[qT]
  ·ti qS;ta qA;let x:O (m+1)->O 2->V :=λh i=>if i=i₀ h then -(u h (i₁ h):V)/(u h (i₀ h):V) else 1;v qB:∀ h,∑ i:O 2,(u h i:V)*x h i=0:=(by ti h;v y:=hi_ne h;v qV:(u h (i₀ h):V)≠0:=AB (hu0 h);v qP:=Y9 (λi=>(u h i:V)*x h i) y;rw[qP];so[x,ite_true,HP y.symm,He];field_simp [qV];rg)
   v qD:Am (λp=>x p.1 p.2)
     (Zd β (A4 (A6 V) P))=0:=qS x qB
   rw[<- qD]
   v qu:A4 (A6 V) P =∑ e∈P.support,monomial e (P.coeff e:V):=by
    conv_lhs=>rw[P.as_sum]
    rw[HL];ta A3 rfl;intro e _;rw[map_monomial];rfl
   v qf:A4 (A6 V)
     (∑ e∈P.support,monomial (Af (λh=>e (h,i₀ h))) (P.coeff e)) =
     ∑ e∈P.support,monomial (Af (λh=>e (h,i₀ h))) (P.coeff e:V):=by
    rw[HL];ta A3 rfl;intro e _;rw[map_monomial];rfl
   rw[qu,qf,Yc,Yc,HL,HL];ta A3 rfl;intro e _;rw[Yd,Yd]
   v q6:α<=Af (λh=>e (h,i₀ h)) ↔ β<=e:=by
    l0
    ·intro h ⟨h',i⟩;rw[w]
     split_ifs with hi
     ·dsimp only at hi ⊢;rw[hi];te h h'
     ·te BK _
    ·i2 h h'
     have:=h (h',i₀ h')
     rw[w,HQ rfl] at this;te this
   bc qb:α<=Af (λh=>e (h,i₀ h))
   ·rw[HQ qb,HQ (q6.mp qb),eval_monomial,eval_monomial];congr 1
    ·congr 1;tr EG (λh _=>(h,i₀ h)) ?_ ?_ ?_ ?_
     ·i2 h hh;rw[As] at hh ⊢;rw[w,HQ rfl];te hh
     ·intro ke _ kf _ qd;te (Prod.mk.inj qd).1
     ·i2 p hp;rw[As] at hp;v qR:p.2=i₀ p.1:=(by bk y;ta hp;rw[w,HP y])
      te ⟨p.1,by rw[As];ti h0;ta hp;rw[w,HQ qR];te h0,Prod.ext rfl qR.symm⟩
     ·intro h _;rw[w,HQ rfl];rfl
    ·rw[Finsupp.prod,Finsupp.prod];v qM:∀ (s:Finset (O (m+1) × O 2)),∏ p∈s,(x p.1 p.2)^((e - β) p) =∏ p∈s.filter (λp=>p.2=i₀ p.1),(x p.1 p.2)^((e - β) p):=(by ti s;symm;tr AN (Finset.filter_subset _ _) (λp _ hp=>?_);rw[Bx] at hp;v y:p.2≠i₀ p.1:=λh=>hp ⟨‹_›,h⟩;sp[x,y]);rw[qM];tr EG (λh _=>(h,i₀ h)) ?_ ?_ ?_ ?_
     ·i2 h hh;rw[Bx,As];rw[As,B1] at hh
      te ⟨by rw[B1,w,HQ rfl];te hh,rfl⟩
     ·intro ke _ kf _ qd;te (Prod.mk.inj qd).1
     ·i2 p hp;rw[Bx,As] at hp;tr ⟨p.1,?_,Prod.ext rfl hp.2.symm⟩;rw[As,B1];v h1:=hp.1;rw[B1,w,HQ hp.2] at h1;change e (p.1,i₀ p.1) - α p.1≠0;rw[<- hp.2];te h1
     ·intro h _;so[x,ite_true,B1,w];rw[hrat h];rfl
   ·rw[HP qb,HP (λh=>qb (q6.mpr h)),HI,HI]
 ·
  v qU:∀ h:O (m+1),∃ i₂:O 3,i₂≠i₀ h∧i₂≠i₁ h:=by
   ti h;v y:=hi_ne h
   generalize i₀ h=a at y ⊢;generalize i₁ h=b at y ⊢
   fc a <;> fc b <;> first | contradiction | te ⟨0,by decide⟩ | te ⟨1,by decide⟩ | te ⟨2,by decide⟩
  choose i₂ hi₂_ne0 hi₂_ne1 using qU
  let step:U->Finset ((O (m+1) × O 3) →₀ U)->Finset ((O (m+1) × O 3) →₀ U) :=λk S =>if hk:k<m+1 then
     if y:S.Nonempty then
      let h:O (m+1):=⟨k,hk⟩;let r:=(S.image (λe=>e (h,i₂ h))).min' (y.image _)
      S.filter (λe=>e (h,i₂ h)=r)
     else ∅
    else S
  let Sseq:U->Finset ((O (m+1) × O 3) →₀ U) :=Nat.rec P.support (λk S=>step k S)
  v q2:∀ k,(Sseq k).Nonempty:=by
   ti k
   induction k with
   | zero => te BE hP
   | succ k ih =>
    dsimp only [Sseq,step]
    split_ifs with hk
    ·set h:O (m+1):=⟨k,hk⟩
     set r:=((Sseq k).image (λe=>e (h,i₂ h))).min' (ih.image _)
     v k7:r∈(Sseq k).image (λe=>e (h,i₂ h)):=Finset.min'_mem _ _;obtain⟨e,he,ky⟩:=FK k7;te ⟨e,AT ⟨he,ky⟩⟩
    ·te ih
  v qO:∀ k,Sseq (k+1) ⊆ Sseq k:=by
   ti k;dsimp only [Sseq,step]
   split_ifs
   ·te Finset.filter_subset _ _
   ·te Finset.empty_subset _
   ·te Subset.refl _
  v qe:∀ {a b},a<=b->Sseq b ⊆ Sseq a:=by
   i3 a b kB
   induction kB with
   | refl => te Subset.refl _
   | @step k _ ih => te (qO k).trans ih
  let r:O (m+1) →₀ U :=Af (λh =>((Sseq h.1).image (λe=>e (h,i₂ h))).min' ((q2 h.1).image _));v kb:∀ h,r h=((Sseq h.1).image (λe=>e (h,i₂ h))).min' ((q2 h.1).image _) :=λ_=>rfl;let Sfinal:=Sseq (m+1);v qL:Sfinal.Nonempty:=q2 (m+1);v q0:Sfinal ⊆ P.support:=qe (BK (m+1));v l:∀ e∈Sfinal,∀ h:O (m+1),e (h,i₂ h)=r h:=(by i3 e he h;v qq:e∈Sseq (h.1+1):=qe (Nat.succ_le_of_lt h.2) he;dsimp only [Sseq,step] at qq;rw[dif_pos h.2,dif_pos (q2 h.1)] at qq;te (AJ qq).2)
  v qE:∀ e∈P.support,e ∉ Sfinal->∃ h:O (m+1),r h<e (h,i₂ h):=by
   i3 e he qa;v qv:∃ k ≤ m+1,e ∉ Sseq k:=⟨m+1,HE _,qa⟩
   letI:DecidablePred (λn=>n<=m+1∧e ∉ Sseq n):=Classical.decPred _
   let ql:=Nat.find qv;v q7:ql<=m+1∧e ∉ Sseq ql:=F7 qv
   v ko:0<ql:=by
    bk h0
    have:ql=0:=by to
    rw[this] at q7;te q7.2 he
   let k:=ql-1
   v qZ:k<m+1:=by to
   v k4:k+1=ql:=by to
   v k0:e∈Sseq k:=by
    bk y
    v kC:k<ql:=by to
    te Fm qv kC ⟨by to,y⟩
   v ka:e ∉ Sseq (k+1):=k4 ▸ q7.2;let h:O (m+1):=⟨k,qZ⟩;tr ⟨h,?_⟩;v kI:r h<=e (h,i₂ h):=(by rw[kb];te Finset.min'_le _ _ (Finset.mem_image_of_mem _ k0));v y:e (h,i₂ h)≠r h:=(by ti qd;ta ka;dsimp only [Sseq,step];rw[dif_pos qZ,dif_pos (q2 k)];te AT ⟨k0,qd⟩);to
  v qn:∀ z∈Sfinal,∀ g∈Sfinal,(∀ h,z (h,i₀ h)=g (h,i₀ h))->z=g:=by
   intro z q9 g q8 h0;ext ⟨h,i⟩;v hi:i=i₀ h∨i=i₁ h∨i=i₂ h:=(by v kk:=hi_ne h;v km:=hi₂_ne0 h;v kh:=hi₂_ne1 h;fc i <;> revert kk km kh <;>generalize i₀ h=a <;> generalize i₁ h=b <;> generalize i₂ h=c <;>fc a <;> fc b <;> fc c <;> decide);rcases hi with rfl | rfl | rfl
   ·te h0 h
   ·v h1:=qw z (q0 q9) h;v h2:=qw g (q0 q8) h;v kH:z (h,i₂ h)=g (h,i₂ h) :=(l z q9 h).trans (l g q8 h).symm;v kn:=Ya (λj=>z (h,j)) (hi_ne h) (hi₂_ne0 h) (hi₂_ne1 h);v kg:=Ya (λj=>g (h,j)) (hi_ne h) (hi₂_ne0 h) (hi₂_ne1 h)
    have:=h0 h
    to
   ·te (l z q9 h).trans (l g q8 h).symm
  obtain⟨α,qx,qA⟩:=qm Sfinal qL q0 qn;let β:(O (m+1) × O 3) →₀ U :=Af (λp=>if p.2=i₀ p.1 then α p.1 else 0);v w:∀ p,β p=if p.2=i₀ p.1 then α p.1 else 0:=λ_=>rfl;tr ⟨β,?_,?_⟩
  ·convert qx using 2 with h
   v qT:(∑ i:O 3,β (h,i))=α h:=by
    rw[Ac (i₀ h)]
    ·rw[w,HQ rfl]
    ·intro b _ hb;rw[w,HP hb]
    ·ti qa;te HR (A5 _) qa
   rw[qT]
  ·ti qS;ta qA;let a:O (m+1)->V:=λh=>-(u h (i₁ h):V)/(u h (i₀ h):V);let b:O (m+1)->V:=λh=>-(u h (i₂ h):V)/(u h (i₀ h):V)
   let qh:(O (m+1) × O 3)->T (O (m+1)) V:=λp =>if p.2=i₀ p.1 then C (a p.1)+C (b p.1)*X p.1
    else if p.2=i₁ p.1 then 1
    else X p.1
   let F:T (O (m+1)) V :=MvPolynomial.eval₂Hom C qh (Zd β (A4 (A6 V) P))
   v k5:F=0:=by
    ta MvPolynomial.funext;ti t;rw[HI]
    let x:O (m+1)->O 3->V:=λh i =>if i=i₀ h then a h+b h*t h
     else if i=i₁ h then 1
     else t h
    v qB:∀ h,∑ i:O 3,(u h i:V)*x h i=0:=(by ti h;v qV:(u h (i₀ h):V)≠0:=AB (hu0 h);rw[Ya (λi=>(u h i:V)*x h i) (hi_ne h) (hi₂_ne0 h) (hi₂_ne1 h)];simp only [x,ite_true,HP (hi_ne h).symm,HP (hi₂_ne0 h),HP (hi₂_ne1 h),a,b,He];field_simp [qV];rg)
    v k1:Am t F =Am (λp=>x p.1 p.2)
       (Zd β (A4 (A6 V) P)):=by
     dsimp only [F];rw[MvPolynomial.coe_eval₂Hom,MvPolynomial.hom_eval₂]
     change MvPolynomial.eval₂ ((Am t).comp C)
      (λp=>Am t (qh p)) _=_
     v hC:(Am t).comp C=RingHom.id V:=(by ext q;s0);rw[hC,MvPolynomial.eval₂_id];congr 2;funext p;so[qh,x]
     split_ifs <;> s0
    rw[k1];te qS x qB
   v kz:F.coeff r=0:=by rw[k5];s0
   rw[<- kz]
   v qu:A4 (A6 V) P =∑ e∈P.support,monomial e (P.coeff e:V):=by
    conv_lhs=>rw[P.as_sum]
    rw[HL];ta A3 rfl;intro e _;rw[map_monomial];rfl
   v qf:A4 (A6 V)
     (∑ e∈Sfinal,monomial (Af (λh=>e (h,i₀ h))) (P.coeff e)) =
     ∑ e∈Sfinal,monomial (Af (λh=>e (h,i₀ h))) (P.coeff e:V):=by
    rw[HL];ta A3 rfl;intro e _;rw[map_monomial];rfl
   v qk:∀ e:(O (m+1) × O 3) →₀ U,(e - β).prod (λp k=>(qh p)^k) =∏ h:O (m+1),Ey (X h:T (O (m+1)) V)
       ((AE (a h)+AE (b h)*Cq)^(e (h,i₀ h) - α h) *Cq^(e (h,i₂ h))):=by
    ti e;rw[Ez (e - β) (AM _) _ (λ_ _=>HY _)];rw[<- Finset.univ_product_univ,Finset.prod_product];ta AO rfl;intro h _;rw[Yb (λi=>(qh (h,i))^((e - β) (h,i))) (hi_ne h) (hi₂_ne0 h) (hi₂_ne1 h)];simp only [qh,ite_true,HP (hi_ne h).symm,HP (hi₂_ne0 h),HP (hi₂_ne1 h),I0,He,B1,w,Nat.sub_zero];sp[HG,HK,HH,Polynomial.aeval_C,Polynomial.aeval_X,algebraMap_eq]
   so[F,qu,qf,Yc,HL,coeff_sum];rw[<- Bn q0]
   ·ta A3 rfl;i2 e he;rw[Yd,Yd]
    v q6:α<=Af (λh=>e (h,i₀ h)) ↔ β<=e:=by
     l0
     ·intro h ⟨h',i⟩;rw[w]
      split_ifs with hi
      ·dsimp only at hi ⊢;rw[hi];te h h'
      ·te BK _
     ·i2 h h'
      have:=h (h',i₀ h')
      rw[w,HQ rfl] at this;te this
    bc qb:α<=Af (λh=>e (h,i₀ h))
    ·rw[HQ qb,HQ (q6.mp qb),eval_monomial,eval₂Hom_monomial,coeff_C_mul];rw[qk,Ye,HQ (λh hh=>HR (A5 h) hh)];congr 1
     ·congr 1;tr EG (λh _=>(h,i₀ h)) ?_ ?_ ?_ ?_
      ·i2 h hh;rw[As] at hh ⊢;rw[w,HQ rfl];te hh
      ·intro ke _ kf _ qd;te (Prod.mk.inj qd).1
      ·i2 p hp;rw[As] at hp;v qR:p.2=i₀ p.1:=(by bk y;ta hp;rw[w,HP y])
       te ⟨p.1,by rw[As];ti h0;ta hp;rw[w,HQ qR];te h0,Prod.ext rfl qR.symm⟩
      ·intro h _;rw[w,HQ rfl];rfl
     ·rw[Ez _ (AM _) _ (λ_ _=>HY _)];ta AO rfl;intro h _;rw[Yf,HQ (l e he h)];so[B1,a];rw[hrat h];rfl
    ·rw[HP qb,HP (λh=>qb (q6.mpr h)),HI,HI];s0
   ·i3 e he qa;rw[Yd];bc qb:β<=e
    ·rw[HQ qb,eval₂Hom_monomial,coeff_C_mul];rw[qk,Ye,HQ (λh hh=>HR (A5 h) hh)];obtain⟨kq,qY⟩:=qE e he qa;v kj:∏ h:O (m+1),((AE (a h)+AE (b h)*Cq)^(e (h,i₀ h) - α h) *Cq^(e (h,i₂ h))).coeff (r h)=0:=(by ta FO (A5 kq);rw[Yf,HP (by to),HQ qY]);rw[kj,Hg]
    ·rw[HP qb,HI];s0
end
section
open Finset BigOperators MvPolynomial
lemma Yh {M N:U}(A:Matrix (O M) (O N) o)(B H:U)(n:∀ i j,(A i j).natAbs<=B)(g:(2*N*B*H+1)^M<(H+1)^N) :∃ c:O N->o,c≠0∧(∀ j,(c j).natAbs<=H)∧∀ i,∑ j,A i j*c j=0:=by
 let S:Finset (O N->O (H+1)):=Bw;let T_:Finset (O M->O (2*N*B*H+1)):=Bw
 v a:S.card=(H+1)^N:=by sp[S]
 v l:T_.card=(2*N*B*H+1)^M:=by sp[T_]
 let q:o:=(N*B*H:U)
 v p:∀ (v:O N->O (H+1)) (i:O M),0<=(∑ j,A i j*(v j:o))+q ∧(∑ j,A i j*(v j:o))+q<(2*N*B*H+1:U):=by
  i2 v i
  v y:|∑ j,A i j*(v j:o)|<=q:=by
   calc |∑ j,A i j*(v j:o)| ≤ ∑ j:O N,|A i j*(v j:o)|:=AI _ _
    _ ≤ ∑ _j:O N,(B*H:o):=by ta Ah;intro j _;rw[H0];v b:|A i j|<=(B:o):=(by rw[<- Ap];tm n i j);v t:|(v j:o)|<=(H:o):=(by rw[Hw (Aq _)];tm Eg (v j).isLt);te GJ b t (GZ _) (Aq _)
    _ = q:=by sp[q,Hb]
  v m:=abs_le.mp y;l0
  ·tl
  ·push_cast [q] at m ⊢;tl
 let f:(O N->O (H+1))->(O M->O (2*N*B*H+1)):=λv i =>⟨((∑ j,A i j*(v j:o))+q).toNat,by
   have ⟨h0,b⟩:=p v i
   te Int.toNat_lt h0 |>.mpr b⟩
 v s:T_.card<S.card:=by rw[a,l];te g
 obtain⟨w,_,k,_,r,x⟩ :=Finset.exists_ne_map_eq_of_card_lt_of_maps_to s (λ_ _=>A5 _);tr ⟨λj=>(w j:o)-(k j:o),?_,?_,?_⟩
 ·ti hc;ta r;ext j;v hj:(w j:o)-(k j:o)=0:=congr_fun hc j;to
 ·ti j;dsimp only;v b:(w j:U)<=H:=Eg (w j).isLt;v t:(k j:U)<=H:=Eg (k j).isLt;to
 ·ti i;v u:(f w i:U)=(f k i:U):=congr_arg Fin.val (congr_fun x i);v d:=(p w i).1;v z:=(p k i).1
  v q1:(∑ j,A i j*(w j:o))+q=(∑ j,A i j*(k j:o))+q:=by
   have:=congr_arg (Nat.cast (R:=o)) u
   simp only [f] at this;rwa [FP d,FP z] at this
  calc ∑ j,A i j*((w j:o) - (k j:o)) = (∑ j,A i j*(w j:o)) - (∑ j,A i j*(k j:o)):=by
          simp_rw [mul_sub,Bj]
   _ = 0:=by tl
def Yi (n d:U):Finset (O n->U) :=(AH (λ_:O n=>Br (d+1))).filter
 (λe=>∑ i:O n,e i=d)
lemma Yj {n d:U}{e:O n->U} :e∈Yi n d ↔ ∑ i:O n,e i=d:=by simp only [Yi,Bx,AR,Bh,and_iff_right_iff_imp];i2 q i;v k:e i<=∑ j:O n,e j :=AU (λ_ _=>BK _) (A5 i);to
lemma Yk {n:U}(k:0<n)(d:U):(Yi n d).Nonempty:=by
 tr ⟨λi=>if i.val=0 then d else 0,?_⟩;rw[Yj];v j:(⟨0,k⟩:O n)∈(Bw:Finset (O n)):=A5 _;rw[Ac ⟨0,k⟩]
 ·s0
 ·intro b _ w;v q:b.val≠0:=λh=>w (Fk h);sp[q]
 ·ti h;te HR j h
lemma Yl (n d:U):(Yi n d).card<=(d+1)^n:=by
 calc (Yi n d).card ≤ (AH (λ_:O n => Br (d+1))).card :=Finset.card_filter_le _ _
  _ = (d+1)^n:=by s0
lemma Ym (n d:U)(i j:O n) :∑ e∈Yi n d,(e i:J)=∑ e∈Yi n d,(e j:J):=by
 let q:Ef (O n):=Equiv.swap i j;tr DZ (λe _=>e∘q) ?_ ?_ ?_ ?_
 ·i2 e w;rw[Yj] at w ⊢
  calc ∑ k:O n,e (q k) = ∑ k:O n,e k:=Gm q e
   _ = d:=w
 ·intro p _ b _ h;ext k
  have:=congr_fun h (q.symm k)
  simpa [Function.comp] using this
 ·i2 e w;tr ⟨e∘q.symm,?_,?_⟩
  ·rw[Yj] at w ⊢
   calc ∑ k:O n,e (q.symm k) = ∑ k:O n,e k:=Gm q.symm e
    _ = d:=w
  ·ext k;sp[Function.comp]
 ·intro e _;sp[q]
lemma Yn (n d:U)(g:0<n)(i:O n) :∑ e∈Yi n d,(e i:J)=((d:J)/(n:J))*((Yi n d).card:J):=by
 v q:(n:J)≠0:=B8 (by to)
 v p:(n:J)*∑ e∈Yi n d,(e i:J) =∑ j:O n,∑ e∈Yi n d,(e j:J):=by
  calc (n:J)*∑ e∈Yi n d,(e i:J) = ∑ _j:O n,∑ e∈Yi n d,(e i:J):=by s0
   _ = ∑ j:O n,∑ e∈Yi n d,(e j:J) :=A3 rfl (λj _=>Ym n d i j)
 v w:∑ j:O n,∑ e∈Yi n d,(e j:J) =(d:J)*((Yi n d).card:J):=by
  rw[Di]
  calc ∑ e∈Yi n d,∑ j:O n,(e j:J) = ∑ e∈Yi n d,(d:J):=by
         ta A3 rfl;i2 e k;rw[Yj] at k;tm k
   _ = (d:J)*((Yi n d).card:J):=by sp[Ha]
 v b:(n:J)*∑ e∈Yi n d,(e i:J)=(d:J)*((Yi n d).card:J) :=p.trans w;field_simp [q];tl
def Yo (n d:U)(c:O n->J)(e:O n->U):J :=(∑ i:O n,c i*(e i:J))/(d:J)-(∑ i:O n,c i)/(n:J)
lemma Yp (n d:U)(j:0<n)(p:0<d)(c:O n->J) :∑ e∈Yi n d,Yo n d c e=0:=by
 v q:(d:J)≠0:=B8 (by to);v k:(n:J)≠0:=B8 (by to);unfold Yo;rw[Bj,<- Cn,Di]
 v w:∑ i:O n,∑ e∈Yi n d,c i*(e i:J) =(∑ i:O n,c i)*((d:J)/(n:J))*((Yi n d).card:J):=by
  calc ∑ i:O n,∑ e∈Yi n d,c i*(e i:J) = ∑ i:O n,c i*∑ e∈Yi n d,(e i:J):=by
         ta A3 rfl;intro i _;rw[Al]
   _ = ∑ i:O n,c i*(((d:J)/(n:J))*((Yi n d).card:J)):=by ta A3 rfl;intro i _;rw[Yn n d j i]
   _ = (∑ i:O n,c i)*(((d:J)/(n:J))*((Yi n d).card:J)):=by rw[<- BI]
   _ = (∑ i:O n,c i)*((d:J)/(n:J))*((Yi n d).card:J):=by rg
 rw[w];so[BC,Ic];field_simp [q,k];rg
lemma Yq (n d:U)(b:0<n)(p:0<d)(c:O n->J)(B:J)(w:∀ i,|c i|<=B)(e:O n->U)(f:e∈Yi n d) : |Yo n d c e|<=2*B:=by
 v k:(0:J)<d:=Au p;v q:(0:J)<n:=Au b
 v j:∑ i:O n,(e i:J)=(d:J):=by tm Yj.mp f
 v z:|(∑ i:O n,c i*(e i:J))/(d:J)|<=B:=by
  rw[Hy,Hx k,H8 k]
  calc |∑ i:O n,c i*(e i:J)| ≤ ∑ i:O n,|c i*(e i:J)|:=AI _ _
   _ ≤ ∑ i:O n,B*(e i:J):=by ta Ah;intro i _;rw[H0,show |(e i:J)|=(e i:J) from Hw (Aq _)];te GI (w i) (Aq _)
   _ = B*(d:J):=by rw[<- Al,j]
 v g:|(∑ i:O n,c i)/(n:J)|<=B:=by
  rw[Hy,Hx q,H8 q]
  calc |∑ i:O n,c i| ≤ ∑ i:O n,|c i|:=AI _ _
   _ ≤ ∑ _i:O n,B:=Ah (λi _ => w i)
   _ = B*(n:J):=by sp[Ha]
 unfold Yo
 calc |(∑ i:O n,c i*(e i:J))/(d:J) - (∑ i:O n,c i)/(n:J)| ≤ |(∑ i:O n,c i*(e i:J))/(d:J)|+|(∑ i:O n,c i)/(n:J)| :=abs_sub _ _
  _ ≤ B+B:=add_le_add z g
  _ = 2*B:=by rg
def Yr (m n:U)(d:O (m+1)->U):Finset (O (m+1)->O n->U) :=AH (λh=>Yi n (d h))
lemma Ys {m n:U}{d:O (m+1)->U}{E:O (m+1)->O n->U} :E∈Yr m n d ↔ ∀ h,∑ i:O n,E h i=d h:=by sp[Yr,Yj]
lemma Yt (m n:U)(d:O (m+1)->U) :(Yr m n d).card=∏ h:O (m+1),(Yi n (d h)).card :=Fw _
lemma Yu (m n:U)(k:0<n)(d:O (m+1)->U) :(Yr m n d).Nonempty:=by v q:0<(Yr m n d).card:=(by rw[Yt];te EE (λh _=>Fa (Yk k (d h))));te Finset.card_pos.mp q
lemma Yv (m n:U)(d:O (m+1)->U)(q:∀ h,d h<=d 0) :(Yr m n d).card<=(d 0+1)^(n*(m+1)):=by
 rw[Yt]
 calc ∏ h:O (m+1),(Yi n (d h)).card ≤ ∏ _h:O (m+1),(d 0+1)^n:=by
        ta Dk;intro h _
        calc (Yi n (d h)).card ≤ (d h+1)^n:=Yl n (d h)
         _ ≤ (d 0+1)^n:=Bl (FD (q h) 1) n
  _ = ((d 0+1)^n)^(m+1):=by s0
  _ = (d 0+1)^(n*(m+1)):=by rw[<- Ho]
lemma Yw {q:Type*}[Fintype q][DecidableEq q]{w:q->Type*}(s:∀ i,Finset (w i))(g:∀ i,w i->J) :∑ E∈AH s,∏ i:q,g i (E i)=∏ i:q,∑ x∈s i,g i x:=by
 v d:∏ i:q,∑ x∈s i,g i x =∑ E∈AH s,∏ i:q,g i (E i):=by
  v k:∀ i,∑ x∈s i,g i x=∑ x:s i,g i x.1:=λi =>(Finset.sum_coe_sort (s i) (g i)).symm
  simp_rw [k]
  rw[Fintype.prod_sum];tr DZ (λf _=>λi=>(f i).1) ?_ ?_ ?_ ?_
  ·intro f _;rw[AR];ti i;te (f i).2
  ·intro p _ b _ h;funext i;te Subtype.ext (congr_fun h i)
  ·i2 E j;rw[AR] at j;te ⟨λi=>⟨E i,j i⟩,A5 _,rfl⟩
  ·intro f _;rfl
 te d.symm
lemma Yx (m n:U)(d:O (m+1)->U)(f:O (m+1)->(O n->U)->J)(K:J)(c:0<=K)(y:∀ h,∑ e∈Yi n (d h),f h e=0)(p:∀ h,∀ e∈Yi n (d h),|f h e|<=K) :∑ E∈Yr m n d,(∑ h:O (m+1),f h (E h))^2<= ((m+1:U):J)*K^2*((Yr m n d).card:J):=by
 v w:∑ E∈Yr m n d,(∑ h:O (m+1),f h (E h))^2 =∑ q:O (m+1),∑ k:O (m+1),∑ E∈Yr m n d,f q (E q)*f k (E k):=by
  v s:∀ E:O (m+1)->O n->U,(∑ h:O (m+1),f h (E h))^2 =∑ q:O (m+1),∑ k:O (m+1),f q (E q)*f k (E k):=by ti E;rw[sq,Finset.sum_mul_sum]
  simp_rw [s]
  rw[Di];ta A3 rfl;intro q _;rw[Di]
 rw[w]
 v b:∀ q k:O (m+1),q≠k ->∑ E∈Yr m n d,f q (E q)*f k (E k)=0:=by
  i3 q k j;let g:O (m+1)->(O n->U)->J:=λh e =>if h=q then f q e else if h=k then f k e else 1
  v z:∀ E:O (m+1)->O n->U,f q (E q)*f k (E k)=∏ h:O (m+1),g h (E h):=by
   ti E;v x:({q,k}:Finset (O (m+1))) ⊆ Bw:=AM _;rw[<- AN x]
   ·rw[Finset.prod_pair j];sp[g,j.symm]
   ·intro h _ u;simp only [CB,CC,not_or] at u;sp[g,u.1,u.2]
  simp_rw [z]
  unfold Yr;rw[Yw];ta FO (A5 q);so[g,ite_true];te y q
 calc ∑ q:O (m+1),∑ k:O (m+1),∑ E∈Yr m n d,f q (E q)*f k (E k) = ∑ q:O (m+1),∑ E∈Yr m n d,f q (E q)*f q (E q):=by
         ta A3 rfl;intro q _;rw[Ac q]
         ·intro k _ j;te b q k j.symm
         ·ti h;te HR (A5 q) h
  _ ≤ ∑ _h₁:O (m+1),∑ _E∈Yr m n d,K^2:=by
         ta Ah;intro q _;ta Ah;i2 E r;rw[<- sq];v t:E q∈Yi n (d q):=(Ff r) q;v l:=p q (E q) t
         calc f q (E q)^2 = |f q (E q)|^2:=(HA _).symm
          _ ≤ K^2:=by nlinarith [GZ (f q (E q))]
  _ = ((m+1:U):J)*K^2*((Yr m n d).card:J):=by so[BC,Cm,BM,Ic];rg
def Yy (m n:U)(d:O (m+1)->U)(c:O n->J)(q:J) :Finset (O (m+1)->O n->U) :=(Yr m n d).filter
 (λE=>((m+1:U):J)*q < |∑ h:O (m+1),Yo n (d h) c (E h)|)
lemma Yz (m n:U)(f:0<n)(d:O (m+1)->U)(k:∀ h,0<d h)(c:O n->J)(B τ:J)(s:0<=B)(u:∀ i,|c i|<=B)(g:0<τ)(x:24*B^2<=((m+1:U):J)*τ^2) :6*(Yy m n d c τ).card<=(Yr m n d).card:=by
 v q:(0:J)<((m+1:U):J):=by tp
 v w:(0:J)<((m+1:U):J)*τ:=GK q g
 v z:((Yy m n d c τ).card:J)*(((m+1:U):J)*τ)^2<=((m+1:U):J)*(2*B)^2*((Yr m n d).card:J):=by
  calc ((Yy m n d c τ).card:J)*(((m+1:U):J)*τ)^2 = ∑ _E∈Yy m n d c τ,(((m+1:U):J)*τ)^2:=by
          sp[Ha]
   _ ≤ ∑ E∈Yy m n d c τ,(∑ h:O (m+1),Yo n (d h) c (E h))^2:=by ta Ah;i2 E y;v r:=(AJ y).2;rw[<- HA (∑ h:O (m+1),Yo n (d h) c (E h))];tn
   _ ≤ ∑ E∈Yr m n d,(∑ h:O (m+1),Yo n (d h) c (E h))^2:=by ta CF (Finset.filter_subset _ _);intro _ _ _;te Hz _
   _ ≤ ((m+1:U):J)*(2*B)^2*((Yr m n d).card:J):=by
          te Yx m n d (λh e=>Yo n (d h) c e) (2*B) (by tl)
           (λh=>Yp n (d h) f (k h) c)
           (λh e he=>Yq n (d h) f (k h) c B u e he)
 v p:(6:J)*((Yy m n d c τ).card:J)<=((Yr m n d).card:J):=by
  v j:0<(((m+1:U):J)*τ)^2:=Ia w
  v b:(6:J)*((Yy m n d c τ).card:J)*(((m+1:U):J)*τ)^2<=((Yr m n d).card:J)*(((m+1:U):J)*τ)^2:=by
   calc (6:J)*((Yy m n d c τ).card:J)*(((m+1:U):J)*τ)^2 = 6*(((Yy m n d c τ).card:J)*(((m+1:U):J)*τ)^2):=by rg
    _ ≤ 6*(((m+1:U):J)*(2*B)^2*((Yr m n d).card:J)):=by tn
    _ = ((m+1:U):J)*(24*B^2)*((Yr m n d).card:J):=by rg
    _ ≤ ((m+1:U):J)*(((m+1:U):J)*τ^2)*((Yr m n d).card:J):=by v t:(0:J)<=((Yr m n d).card:J):=Aq _;te GI (GH x q.le) t
    _ = ((Yr m n d).card:J)*(((m+1:U):J)*τ)^2:=by rg
  te le_of_mul_le_mul_right b j
 tm p
def YA {q:Type*}(f:T q o):U :=∑ e∈f.support,(f.coeff e).natAbs
lemma YB {k:Type*}(f:T k o)(e:k →₀ U) :(f.coeff e).natAbs<=YA f:=by
 bc q:e∈f.support
 ·te Finset.single_le_sum (f:=λd=>(f.coeff d).natAbs) (λ_ _=>BK _) q
 ·rw[A7 q];s0
lemma YC {q:Type*}:YA (0:T q o)=0:=by sp[YA]
lemma YD {q:Type*}:YA (1:T q o)=1:=by sp[YA,MvPolynomial.support_one]
lemma YE {k:Type*}(e:k →₀ U)(a:o) :YA (monomial e a:T k o)=a.natAbs:=by
 classical
 bc q:a=0
 ·subst q;sp[YA]
 ·sp[YA,De,q,A8]
lemma YF {q:Type*}(a:o):YA (C a:T q o)=a.natAbs:=by rw[<- EQ];te YE 0 a
lemma YG {q:Type*}(v:q):YA (X v:T q o)=1:=by sp[YA,MvPolynomial.support_X]
lemma YH {k:Type*}(f g:T k o) :YA (f+g)<=YA f+YA g:=by
 classical
 unfold YA;v q:(f+g).support ⊆ f.support ∪ g.support:=MvPolynomial.support_add
 calc ∑ e∈(f+g).support,((f+g).coeff e).natAbs ≤ ∑ e∈f.support ∪ g.support,((f+g).coeff e).natAbs :=EN q
  _ ≤ ∑ e∈f.support ∪ g.support,((f.coeff e).natAbs+(g.coeff e).natAbs):=by ta Ah;intro e _;rw[DP];te Eq _ _
  _ = (∑ e∈f.support ∪ g.support,(f.coeff e).natAbs) +(∑ e∈f.support ∪ g.support,(g.coeff e).natAbs):=Av
  _ = (∑ e∈f.support,(f.coeff e).natAbs)+(∑ e∈g.support,(g.coeff e).natAbs):=by
        congr 1
        ·te (Bn Fb
         (λe _ he=>by rw[A7 he];s0)).symm
        ·te (Bn F4
         (λe _ he=>by rw[A7 he];s0)).symm
lemma YI {k q:Type*} (s:Finset q) (f:q->T k o) :
  YA (∑ i∈s,f i)<=∑ i∈s,YA (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => sp[YC]
 | insert a s ha ih =>
  rw[AP ha,AP ha];te (YH _ _).trans (E7 ih _)
lemma YJ {q:Type*}(e:q →₀ U)(a:o)(g:T q o) :YA (monomial e a*g)<=a.natAbs*YA g:=by
 conv_lhs=>rw[Bf g,Al]
 calc YA (∑ d∈g.support,monomial e a*monomial d (g.coeff d)) ≤ ∑ d∈g.support,YA (monomial e a*monomial d (g.coeff d)):=YI _ _
  _ = ∑ d∈g.support,a.natAbs*(g.coeff d).natAbs:=by ta A3 rfl;intro d _;rw[Eh,YE,AX]
  _ = a.natAbs*YA g:=by rw[<- Al];rfl
lemma YK {q:Type*}(f g:T q o) :YA (f*g)<=YA f*YA g:=by
 conv_lhs=>rw[Bf f,BI]
 calc YA (∑ e∈f.support,monomial e (f.coeff e)*g) ≤ ∑ e∈f.support,YA (monomial e (f.coeff e)*g):=YI _ _
  _ ≤ ∑ e∈f.support,(f.coeff e).natAbs*YA g :=Ah (λe _=>YJ e (f.coeff e) g)
  _ = YA f*YA g:=by rw[<- BI];rfl
lemma YL {q:Type*} (f:T q o) (k:U) :
  YA (f^k)<=(YA f)^k:=by
 induction k with
 | zero => sp[YD]
 | succ k ih =>
  rw[HZ,HZ];te (YK _ _).trans (B9 _ ih)
lemma YM {k q:Type*} (s:Finset q) (f:q->T k o) :
  YA (∏ i∈s,f i)<=∏ i∈s,YA (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => sp[YD]
 | insert a s ha ih =>
  rw[Bb ha,Bb ha];te (YK _ _).trans (CM _ ih)
def YN {R:Type*}[CommSemiring R]{m n:U}(M:Matrix (O n) (O n) R) :T (O (m+1) × O n) R →+* T (O (m+1) × O n) R :=MvPolynomial.eval₂Hom D1 (λp=>∑ j:O n,C (M p.2 j)*X (p.1,j))
lemma YO {R:Type*}[CommSemiring R]{m n:U}(M:Matrix (O n) (O n) R)(h:O (m+1))(i:O n) :YN (m:=m) M (X (h,i))=∑ j:O n,C (M i j)*X (h,j):=by sp[YN]
lemma YP {R:Type*}[CommSemiring R]{m n:U}(M:Matrix (O n) (O n) R)(a:R) :YN (m:=m) M (C a)=C a:=by sp[YN]
lemma YQ {R:Type*}[CommSemiring R]{m n:U}(M₁ M₂:Matrix (O n) (O n) R) :(YN (m:=m) M₁).comp (YN (m:=m) M₂)=YN (m:=m) (M₂*M₁):=by
 ta CO
 ·ti a;sp[YN]
 ·intro ⟨h,i⟩;simp only [BN,YO,HL,HG,YP,Db]
  simp_rw [Al,<- Hb,<- HG]
  rw[Di];ta A3 rfl;intro k _;rw[<- BI,<- HL]
lemma YR {R:Type*}[CommSemiring R]{m n:U}(c:R)(d:O (m+1)->U)(P:T (O (m+1) × O n) R)(q:∀ e∈P.support,∀ h:O (m+1),∑ i:O n,e (h,i)=d h) :YN (m:=m) (c•(1:Matrix (O n) (O n) R)) P =C (c^(∑ h:O (m+1),d h))*P:=by
 v g:∀ h i,YN (m:=m) (c•(1:Matrix (O n) (O n) R)) (X (h,i)) =C c*X (h,i):=by
  i2 h i;rw[YO,Ac i]
  ·s0
  ·intro j _ w;sp[EA,w.symm]
  ·ti b;te HR (A5 i) b
 conv_lhs=>rw[Bf P]
 conv_rhs=>rw[Bf P,Al]
 rw[HL];ta A3 rfl;i2 e f;rw[AZ,HG,YP,Finsupp.prod,HM]
 simp_rw [HK,g,I7,BV,<- HK,<- HM,C4]
 v k:∑ p∈e.support,e p=∑ h:O (m+1),d h:=(by rw[Bn (AM _) (λp _ hp=>Ae hp),C6];te A3 rfl (λh _=>q e f h));rw[k,<- Finsupp.prod];rg
lemma YS {R:Type*}[CommSemiring R]{m n:U}(M:Matrix (O n) (O n) R)(d:O (m+1)->U)(P:T (O (m+1) × O n) R)(q1:∀ e∈P.support,∀ h:O (m+1),∑ i:O n,e (h,i)=d h) :∀ f∈(YN (m:=m) M P).support,∀ h:O (m+1),∑ i:O n,f (h,i)=d h:=by
 v q2:∀ (z:O (m+1)) (x:O n),∀ f∈(YN (m:=m) M (X (z,x))).support,∀ h:O (m+1),∑ i:O n,f (h,i)=if h=z then 1 else 0:=by
  intro z x f w h;rw[YO] at w;obtain⟨j,_,q8⟩:=C5 (BO w);v hfj':f∈(monomial (A0 (z,j) 1) (M x j)).support:=(by simpa [AZ] using q8);v q3:f=A0 (z,j) 1:=(by bk g;rw[Ak,A8,HP (CA g)] at hfj';te hfj' rfl);rw[q3];bc c:h=z
  ·subst c;sp[AL]
  ·sp[AL,c,CA c]
 v u:∀ (A B:T (O (m+1) × O n) R) (y dB:O (m+1)->U),(∀ f∈A.support,∀ h,∑ i,f (h,i)=y h) ->(∀ f∈B.support,∀ h,∑ i,f (h,i)=dB h) ->∀ f∈(A*B).support,∀ h,∑ i,f (h,i)=y h+dB h:=(by intro A B y dB hA hB f w h;obtain⟨a,ha,b,hb,rfl⟩:=Ep (DD A B w);so[AG,Av];rw[hA a ha h,hB b hb h])
 v q5:∀ (A:T (O (m+1) × O n) R) (y:O (m+1)->U) (k:U),(∀ f∈A.support,∀ h,∑ i,f (h,i)=y h) ->∀ f∈(A^k).support,∀ h,∑ i,f (h,i)=k*y h:=by
  intro A y k hA
  induction k with
  | zero =>
   i3 f w h
   have:f=0:=by bk g;rw[Ak,HY,BF,HP (CA g)] at w;te w rfl
   subst this;s0
  | succ k ih =>
   rw[HZ];i3 f w h
   have:=u (A^k) A (λh=>k*y h) y ih hA f w h
   rw[this];rg
 v q0:∀ (e:(O (m+1) × O n) →₀ U) (a:R),∀ f∈(YN (m:=m) M (monomial e a)).support,∀ h,∑ i:O n,f (h,i)=∑ i:O n,e (h,i):=by
  i2 e a;rw[AZ,HG,YP,Finsupp.prod,HM]
  simp_rw [HK]
  v hC:∀ f∈(C a:T (O (m+1) × O n) R).support,∀ h,∑ i:O n,f (h,i)=0:=by
   i3 f w h
   have:f=0:=by bk g;rw[Ak,MvPolynomial.coeff_C,HP (CA g)] at w;te w rfl
   subst this;s0
  v hP:∀ (s:Finset (O (m+1) × O n)),∀ f∈(∏ p∈s,YN (m:=m) M (X p)^e p).support,∀ h,∑ i:O n,f (h,i)=∑ p∈s,if h=p.1 then e p else 0:=by
   ti s
   induction s using Finset.induction_on with
   | empty =>
    i3 f w h
    have:f=0:=by bk g;rw[BW,Ak,BF,HP (CA g)] at w;te w rfl
    subst this;s0
   | insert p s r ih =>
    i3 f w h;rw[Bb r] at w;rw[AP r]
    v l:=u (YN (m:=m) M (X p)^e p)
     (∏ q∈s,YN (m:=m) M (X q)^e q)
     (λh=>e p*(if h=p.1 then 1 else 0))
     (λh=>∑ q∈s,if h=q.1 then e q else 0)
     (q5 _ _ _ (q2 p.1 p.2)) ih f w h
    rw[l];split_ifs <;> rg
  i3 f w h
  have:=u _ _ (λ_=>0) (λh=>∑ p∈e.support,if h=p.1 then e p else 0)
   hC (hP e.support) f w h
  rw[this,Hj];v t:∑ p∈e.support,(if h=p.1 then e p else 0) =∑ p:O (m+1) × O n,if h=p.1 then e p else 0:=(by tr Bn (AM _) ?_;intro p _ r;rw[Ae r];s0);rw[t,C6];rw[Ac h]
  ·s0
  ·intro h' _ g;sp[g.symm]
  ·ti h';te HR (A5 h) h'
 i3 f w h;rw[Bf P,HL] at w;obtain⟨e,he,q7⟩:=C5 (BO w);rw[q0 e (P.coeff e) f q7 h,q1 e he h]
lemma YT {m n:U}(M:Matrix (O n) (O n) o)(C_M:U)(q:∀ i j,(M i j).natAbs<=C_M)(e:(O (m+1) × O n) →₀ U) :YA (YN (m:=m) M (monomial e 1))<=(n*C_M)^(∑ p∈e.support,e p):=by
 rw[AZ,HJ,Hf,Finsupp.prod,HM]
 simp_rw [HK]
 calc YA (∏ p∈e.support,YN (m:=m) M (X p)^e p) ≤ ∏ p∈e.support,YA (YN (m:=m) M (X p)^e p):=YM _ _
  _ ≤ ∏ p∈e.support,(YA (YN (m:=m) M (X p)))^e p :=Dk (λp _=>YL _ _)
  _ ≤ ∏ p∈e.support,(n*C_M)^e p:=by
        ta Dk;intro p _;ta Bl;rw[YO]
        calc YA (∑ j:O n,C (M p.2 j)*X (p.1,j)) ≤ ∑ j:O n,YA (C (M p.2 j)*X (p.1,j)):=YI _ _
         _ ≤ ∑ j:O n,YA (C (M p.2 j):T (O (m+1) × O n) o) *YA (X (p.1,j):T (O (m+1) × O n) o) :=Ah (λj _=>YK _ _)
         _ ≤ ∑ _j:O n,C_M:=by ta Ah;intro j _;rw[YF,YG,He];te q p.2 j
         _ = n*C_M:=by s0
  _ = (n*C_M)^(∑ p∈e.support,e p):=by rw[C4]
def YU {m n:U}(E:O (m+1)->O n->U) :(O (m+1) × O n) →₀ U :=Af (λp=>E p.1 p.2)
lemma YV {m n:U}(E:O (m+1)->O n->U)(p:O (m+1) × O n) :YU E p=E p.1 p.2:=rfl
lemma YW {m n:U}:Dr (@YU m n):=by
 intro E₁ E₂ h;ext h' i
 have:=DFunLike.congr_fun h (h',i)
 te this
lemma YX (m n:U)(hn:0<n)(L:Matrix (O n) (O n) o)(d:O (m+1)->U)(u:∀ h,0<d h)(qa:∀ h,d h<=d 0)(q1 c2 c3:O n->J)(B τ:J)(qi:0<=B)(qf:0<τ)(qn:∀ i,|q1 i|<=B)(qI:∀ i,|c2 i|<=B)(qH:∀ i,|c3 i|<=B)(hm:24*B^2<=((m+1:U):J)*τ^2) :let C_A:U:=CQ (λp:O n × O n=>(L.adjugate p.1 p.2).natAbs)+1
  ∃ P:T (O (m+1) × O n) o,P≠0 ∧(∀ e∈P.support,∀ h:O (m+1),∑ i:O n,e (h,i)=d h) ∧(Z1 P<=2*(d 0+1)^(n*(m+1))*(n*C_A)^((m+1)*d 0)) ∧(∀ e∈P.support,
    |∑ h:O (m+1),Yo n (d h) c2 (λi=>e (h,i))|<=((m+1:U):J)*τ) ∧
   (∀ e∈P.support,
    |∑ h:O (m+1),Yo n (d h) c3 (λi=>e (h,i))|<=((m+1:U):J)*τ) ∧
   (∀ f∈(YN (m:=m) L.adjugate P).support,
    |∑ h:O (m+1),Yo n (d h) q1 (λi=>f (h,i))|<=((m+1:U):J)*τ):=by
 ti C_A;let Mset:=Yr m n d;let BInf:=Yy m n d q1 τ;let B2:=Yy m n d c2 τ;let B3:=Yy m n d c3 τ;let b:=Mset \ (B2 ∪ B3);v qq:6*BInf.card<=Mset.card :=Yz m n hn d u q1 B τ qi qn qf hm;v qB:6*B2.card<=Mset.card :=Yz m n hn d u c2 B τ qi qI qf hm;v qE:6*B3.card<=Mset.card :=Yz m n hn d u c3 B τ qi qH qf hm;v qP:0<Mset.card:=Fa (Yu m n hn d)
 v qw:4*Mset.card<=6*b.card:=by
  v qz:B2 ∪ B3 ⊆ Mset :=Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  v h1:b.card=Mset.card-(B2 ∪ B3).card:=by rw[Finset.card_sdiff,Finset.inter_eq_left.mpr qz]
  v h2:(B2 ∪ B3).card<=B2.card+B3.card:=Finset.card_union_le B2 B3;to
 v qC:4*BInf.card<=b.card:=by to
 v qj:0<b.card:=by to
 let N:=b.card;let Meq:=BInf.card;let q:O N ≃ b:=(DC (Gb b)).symm;let t:O Meq ≃ BInf:=(DC (Gb BInf)).symm;let Amat:Matrix (O Meq) (O N) o:=λi j =>(YN (m:=m) L.adjugate (monomial (YU (q j).1) 1)).coeff (YU (t i).1);let Bmat:U:=(n*C_A)^((m+1)*d 0);v q2:0<Bmat:=(by ta H3;te BU hn (D2 _))
 v a:∀ i j,(Amat i j).natAbs<=Bmat:=by
  i2 i j
  v qO:∀ r s,(L.adjugate r s).natAbs<=C_A:=by
   i2 r s
   v qQ:(L.adjugate r s).natAbs<=CQ (λp:O n × O n=>(L.adjugate p.1 p.2).natAbs) :=Finset.le_sup (f:=λp:O n × O n=>(L.adjugate p.1 p.2).natAbs)
     (A5 (r,s))
   to
  v h1:=YB
   (YN (m:=m) L.adjugate (monomial (YU (q j).1) 1)) (YU (t i).1)
  v h2:=YT (m:=m) L.adjugate C_A qO (YU (q j).1)
  v qb:∑ p∈(YU (q j).1).support,YU (q j).1 p<=(m+1)*d 0:=by
   rw[Bn (AM _) (λp _ hp=>Ae hp),C6];v x:(q j).1∈Mset:=Cj (q j).2;v qh:=Ys.mp x
   calc ∑ h:O (m+1),∑ i:O n,YU (q j).1 (h,i) = ∑ h:O (m+1),d h :=A3 rfl (λh _=>qh h)
    _ ≤ ∑ _h:O (m+1),d 0:=Ah (λh _ => qa h)
    _ = (m+1)*d 0:=by s0
  v qy:1<=n*C_A:=BU hn (D2 _);te h1.trans (h2.trans (Bo qy qb))
 let H:U:=2*N*Bmat;v qN:0<H:=(by dsimp only [H];te BU (BU (by decide) qj) q2)
 v qv:(2*N*Bmat*H+1)^Meq<(H+1)^N:=by
  bc q5:Meq=0
  ·rw[q5,HY];te one_lt_pow₀ (by to) (by to)
  ·v qF:0<Meq:=AQ q5
   v qr:2*N*Bmat*H+1<(H+1)^2:=by dsimp only [H];tn
   calc (2*N*Bmat*H+1)^Meq < ((H+1)^2)^Meq:=Nat.pow_lt_pow_left qr q5
    _ = (H+1)^(2*Meq):=by rw[<- Ho]
    _ ≤ (H+1)^N:=Bo (by to) (by to)
 obtain⟨c,qo,q6,qe⟩:=Yh Amat Bmat H a qv;let P:T (O (m+1) × O n) o :=∑ j:O N,monomial (YU (q j).1) (c j);v l:∀ e,P.coeff e =∑ j:O N,if YU (q j).1=e then c j else 0:=(by ti e;so[P,Bk,A8])
 v g:∀ j:O N,P.coeff (YU (q j).1)=c j:=by
  ti j;rw[l,Ac j]
  ·s0
  ·intro k _ qK;rw[HP];ti qJ;te qK (q.injective (Subtype.ext (YW qJ)))
  ·ti h;te HR (A5 j) h
 v w:∀ e∈P.support,∃ j:O N,e=YU (q j).1:=by
  i2 e y;rw[Ak,l] at y;bk q9
  push Not at q9
  ta y;ta Ay;intro j _;rw[HP (CA (q9 j))]
 tr ⟨P,?_,?_,?_,?_,?_,?_⟩
 ·
  ti qL;ta qo;ext j
  have:=g j
  rw[qL,Bg] at this;te this.symm
 ·
  i3 e y h;obtain⟨j,rfl⟩:=w e y;te Ys.mp (Cj (q j).2) h
 ·
  v qs:H<=2*(d 0+1)^(n*(m+1))*Bmat:=by
   v qx:N<=(d 0+1)^(n*(m+1)):=by
    calc N = b.card:=rfl
     _ ≤ Mset.card:=FQ Cj
     _ ≤ (d 0+1)^(n*(m+1)):=Yv m n d qa
   dsimp only [H];te B9 Bmat (CM 2 qx)
  tr (Gq ?_).trans qs;i2 e y;obtain⟨j,rfl⟩:=w e y;rw[g j];te q6 j
 ·
  i2 e y;obtain⟨j,rfl⟩:=w e y;v q7:(q j).1 ∉ B2:=(by v x:=(FR (q j).2).2;te λh=>x (Fy B3 h));v hM:(q j).1∈Mset:=Cj (q j).2;bk z
  push Not at z
  te q7 (AT ⟨hM,z⟩)
 ·
  i2 e y;obtain⟨j,rfl⟩:=w e y;v q7:(q j).1 ∉ B3:=(by v x:=(FR (q j).2).2;te λh=>x (Fn B2 h));v hM:(q j).1∈Mset:=Cj (q j).2;bk z
  push Not at z
  te q7 (AT ⟨hM,z⟩)
 ·
  i2 f hf;v qk:∀ e∈P.support,∀ h:O (m+1),∑ i:O n,e (h,i)=d h:=(by i3 e y h;obtain⟨j,rfl⟩:=w e y;te Ys.mp (Cj (q j).2) h);v ql:=YS L.adjugate d P qk f hf;let Ffun:O (m+1)->O n->U:=λh i=>f (h,i)
  v qp:YU Ffun=f:=by ext p;rfl
  v qg:Ffun∈Mset:=Ys.mpr ql;bk z
  push Not at z
  v q3:Ffun∈BInf:=AT ⟨qg,z⟩;let q4:O Meq:=t.symm ⟨Ffun,q3⟩;v q8:(t q4).1=Ffun:=congr_arg Subtype.val (t.apply_symm_apply ⟨Ffun,q3⟩);v q0:(YN (m:=m) L.adjugate P).coeff f=0:=(by v h1:(YN (m:=m) L.adjugate P).coeff f =∑ j:O N,Amat q4 j*c j:=(by so[P,HL,Bk];ta A3 rfl;intro j _;v qc:monomial (YU (q j).1) (c j) =C (c j)*monomial (YU (q j).1) 1:=(by rw[BD,He]);rw[qc,HG,YP,Bc,Ha];congr 1;dsimp only [Amat];rw[q8,qp]);rw[h1];te qe q4);te (Ad hf) q0
def YY {R:Type*}[CommSemiring R]{m n:U}(L:Matrix (O n) (O n) R)(q k:(O (m+1) × O n) →₀ U):R :=(YN (m:=m) L (monomial k 1)).coeff q
lemma YZ {R:Type*}[CommSemiring R]{m n:U}(L:Matrix (O n) (O n) R)(w k:(O (m+1) × O n) →₀ U)(h:∃ q:O (m+1),∑ i:O n,k (q,i)≠∑ i:O n,w (q,i)) :YY L w k=0:=by
 obtain⟨q,p⟩:=h;unfold YY;bk f;v g:w∈(YN (m:=m) L (monomial k (1:R))).support :=B7 f
 v b:∀ e∈(monomial k (1:R):T (O (m+1) × O n) R).support,∀ j:O (m+1),∑ i:O n,e (j,i)=∑ i:O n,k (j,i):=by
  i3 e d j
  have:e=k:=Finset.mem_singleton.mp (BY d)
  rw[this]
 have:=YS L (λj=>∑ i:O n,k (j,i))
  (monomial k (1:R)) b w g q
 te p this.symm
lemma X0 {m n:U}(L:Matrix (O n) (O n) o)(C_L:U)(w:∀ i j,(L i j).natAbs<=C_L)(k q:(O (m+1) × O n) →₀ U) :(YY L k q).natAbs<=(n*C_L)^(∑ p∈q.support,q p) :=(YB _ _).trans (YT L C_L w q)
private lemma X1 {b:Type*}[DecidableEq b](k e:b →₀ U)(a:o) :Zd k (monomial e a) = if k<=e then monomial (e-k) (a*∏ p∈e.support,(A9 (e p) (k p):o)) else 0:=by
 ext d;so[Zd,Bk,A8];bc q:k<=e
 ·rw[HQ q,A8];bc j:a=0
  ·subst j;s0
  ·rw[De,HP j,E0];so[q,ite_true,A8,ite_true]
   split_ifs with hd
   ·rw[Ha,Gs];congr 1;tr AN ?_ ?_
    ·i2 p w;rw[As] at w ⊢
     have:=q p;to
    ·intro p _ w;rw[Ae w,Nat.choose_zero_right,Gv]
   ·rfl
 ·rw[HP q,Bg];bc j:a=0
  ·subst j;s0
  ·rw[De,HP j,E0,HP q];s0
private lemma X2 {q j:Type*} [DecidableEq q]
  (k:q →₀ U) (s:Finset j) (f:j->T q o) :
  Zd k (∑ i∈s,f i)=∑ i∈s,Zd k (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => sp[Zd]
 | insert a s ha ih =>
  rw[AP ha,AP ha,Zg,ih]
lemma X3 {m n:U}(L:Matrix (O n) (O n) o)(c:(O (m+1) × O n) →₀ U)(f:T (O (m+1) × O n) o) :let Γ:Finset ((O (m+1) × O n) →₀ U) :=(Yr m n (λh=>∑ i:O n,c (h,i))).image YU
  Zd c (YN (m:=m) L f) =∑ q∈Γ,C (YY L c q)*YN (m:=m) L (Zd q f):=by
 intro Γ;let b:=O (m+1) × O n;let x:T b o →+* T b (T b o) :=MvPolynomial.eval₂Hom (FS D1) (λp=>C (X p)+X p)
 v z:∀ (g:T b o) (q:b →₀ U),(x g).coeff q=Zd q g:=by
  v qa:∀ (e:b →₀ U) (a:o) (q:b →₀ U),(x (monomial e a)).coeff q=Zd q (monomial e a):=by
   i3 e a q
   conv_lhs=>rw[AZ,HG]
   v hC:x (C a)=C (C a):=by sp[x]
   rw[hC,Bc,Finsupp.prod,HM]
   v hX:∀ p:b,x (X p)=C (X p)+X p:=λp=>by sp[x]
   simp_rw [HK,hX]
   v qm:∀ (s:Finset b),∏ p∈s,(C (X p)+X p:T b (T b o))^e p =∑ d∈AH (λp:b=>Br (if p∈s then e p+1 else 1)),monomial (Af d)
       (∏ p∈s,C ((A9 (e p) (d p):o))*X p^(e p-d p)):=by
    ti s
    induction s using Finset.induction_on with
    | empty =>
     so[BW,E9,ite_false]
     v qd:AH (λ_:b=>Br 1)={0}:=by
      ext d;so[AR,Bh,CC];l0
      ·ti h;ext p;te Nat.lt_one_iff.mp (h p)
      ·ti h;subst h;ti p;te Dh
     rw[qd,E0]
     v h0:Af (0:b->U)=0:=by ext p;rfl
     rw[h0,EQ,HJ]
    | insert p₀ s hp₀ ih =>
     rw[Bb hp₀,ih,Hc (C (X p₀)) (X p₀),add_pow]
     simp_rw [BI,Al]
     rw[Finset.sum_sigma'];tr DZ (λ⟨k,d⟩ _=>CT d p₀ k) ?_ ?_ ?_ ?_
     ·intro ⟨k,d⟩ hmem;rw[DI,Bh,AR] at hmem;rw[AR];ti p;bc w:p=p₀
      ·subst w;sp[CD,hmem.1]
      ·sp[C7 w,CB,w,hmem.2 p]
     ·intro ⟨k₁,δ₁⟩ h1 ⟨k₂,δ₂⟩ h2 r;rw[DI,Bh,AR] at h1 h2;v hk:k₁=k₂:=(by have:=congr_fun r p₀;simpa [CD] using this)
      v t:δ₁=δ₂:=by
       ext p;bc w:p=p₀
       ·subst w;v h1':=h1.2 p;simp[hp₀] at h1';v h2':=h2.2 p;simp[hp₀] at h2';to
       ·have:=congr_fun r p;simpa [C7 w] using this
      subst hk;subst t;rfl
     ·i2 d t;rw[AR] at t;tr ⟨⟨d p₀,CT d p₀ 0⟩,?_,?_⟩
      ·rw[DI,Bh,AR]
       tr ⟨by have:=t p₀;simpa [CB] using this,?_⟩
       ti p;bc w:p=p₀
       ·subst w;sp[hp₀]
       ·have:=t p;simpa [C7 w,CB,w] using this
      ·ext p;bc w:p=p₀
       ·subst w;sp[CD]
       ·sp[C7 w]
     ·intro ⟨k,d⟩ hmem;rw[DI,Bh,AR] at hmem
      v q9:d p₀=0:=by have:=hmem.2 p₀;simp[hp₀] at this;te this
      v qk:Af (CT d p₀ k) =A0 p₀ k+Af d:=by
       ext p;change CT d p₀ k p=A0 p₀ k p+d p;bc w:p=p₀
       ·subst w;sp[CD,q9]
       ·sp[C7 w,AL,CA w]
      dsimp only;rw[qk,Bb hp₀,CD];v qb:∏ p∈s,C ((A9 (e p) (CT d p₀ k p):o)) *X p^(e p-CT d p₀ k p) =∏ p∈s,C ((A9 (e p) (d p):o))*X p^(e p-d p):=(by ta AO rfl;i2 p w;v q4:p≠p₀:=λh=>hp₀ (h ▸ w);sp[C7 q4]);rw[qb];v qn:(X p₀:T b (T b o))^k =monomial (A0 p₀ k) 1:=(by rw[MvPolynomial.X_pow_eq_monomial]);v qo:(C (X p₀):T b (T b o))^(e p₀ - k) =C (X p₀^(e p₀ - k)):=(HK D1 _ _).symm;v qp:((A9 (e p₀) k:U):T b (T b o)) =C (C ((A9 (e p₀) k:o))):=(by sp[map_natCast]);rw[qn,qo,qp];rw[Ha (monomial (A0 p₀ k) (1:T b o)),BD,He];rw[Hb,BD,Eh];congr 1;rg
   rw[qm e.support,Bk]
   simp_rw [A8]
   rw[X1];bc q6:q<=e
   ·rw[HQ q6];let u:b->U:=λp=>q p
    v q1:u∈AH
      (λp:b=>Br (if p∈e.support then e p+1 else 1)):=by
     rw[AR];ti p;rw[Bh];v qs:q p<=e p:=q6 p;dsimp only [u];bc w:p∈e.support
     ·rw[HQ w];to
     ·rw[HP w];v qj:e p=0:=Ae w;to
    rw[Ac u]
    ·v qi:Af u=q:=by ext p;rfl
     rw[HQ qi,AZ,HG,BV,<- HM,Finsupp.prod]
     v q3:(e-q).support ⊆ e.support:=by
      i2 p w;rw[As] at w ⊢
      have:(e-q) p=e p-q p:=rfl
      to
     rw[AN q3 (λp _ w=>by
      rw[Ae w,HY])]
     v q8:∀ p,(e-q) p=e p-u p:=λ_=>rfl
     simp_rw [q8];rg
    ·intro d _ q4;rw[HP];ti r;ta q4;ext p
     have:=DFunLike.congr_fun r p
     te this
    ·ti h;te HR q1 h
   ·rw[HP q6]
    v qh:∀ d∈AH
      (λp:b=>Br (if p∈e.support then e p+1 else 1)),
      Af d≠q:=by
     i3 d t r;ta q6;ti p;v q5:=(Ff t) p;rw[Bh] at q5;v qv:q p=d p:=(DFunLike.congr_fun r p).symm;bc w:p∈e.support
     ·rw[HQ w] at q5;to
     ·rw[HP w] at q5;v qj:e p=0:=Ae w;to
    rw[Ay (λd t=>HP (qh d t)),Hg]
  i2 g q
  conv_lhs=>rw[Bf g,HL,Bk]
  conv_rhs=>rw[Bf g,X2]
  te A3 rfl (λe _=>qa e (g.coeff e) q)
 let Ψ:T b (T b o) →+* T b (T b o) :=MvPolynomial.eval₂Hom (FS (YN (m:=m) L))
   (λp=>A4 D1 (YN (m:=m) L (X p)))
 v qe:Ψ.comp x=x.comp (YN (m:=m) L):=by
  ta CO
  ·ti a;sp[x,Ψ,YP]
  ·intro ⟨h,i⟩;simp only [BN,x,Ψ,MvPolynomial.eval₂Hom_X',HH,MvPolynomial.eval₂Hom_C];rw[YO,HL,HL,HL,<- Av];ta A3 rfl;intro j _;simp only [HG,CU,G1,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',BN];rw[Hd]
 v q7:∀ (q:b →₀ U) (g:T b o),(Ψ (monomial q g)).coeff c=C (YY L c q)*YN (m:=m) L g:=by
  i2 q g;rw[AZ,HG]
  v hC:Ψ (C g)=C (YN (m:=m) L g):=by sp[Ψ]
  rw[hC,Bc];v qf:Ψ (q.prod λp k=>X p^k) =A4 D1 (YN (m:=m) L (monomial q 1)):=(by rw[AZ,HJ,Hf,Finsupp.prod,Finsupp.prod,HM,HM,HM];ta AO rfl;intro p _;rw[HK,HK,HK];sp[Ψ]);rw[qf,Ax,Ha];rfl
 v r:(x (YN (m:=m) L f)).coeff c=(Ψ (x f)).coeff c:=by
  have:=DB qe f
  te congr_arg (λP=>P.coeff c) this.symm
 rw[z] at r;rw[r]
 conv_lhs=>rw[Bf (x f),HL,Bk]
 simp_rw [q7,z]
 v q0:∀ q,q ∉ Γ ->C (YY L c q)*YN (m:=m) L (Zd q f)=0:=by
  i2 q l
  v q4:∃ h₀:O (m+1),∑ i:O n,q (h₀,i)≠∑ i:O n,c (h₀,i):=by
   bk qc
   push Not at qc
   ta l;rw[Da];tr ⟨λh i=>q (h,i),Ys.mpr qc,?_⟩;ext p;rfl
  rw[YZ L c q q4,HI,Hh]
 v y:∀ q,q ∉ (x f).support ->C (YY L c q)*YN (m:=m) L (Zd q f)=0:=(by i2 q l;rw[MvPolynomial.notMem_support_iff,z] at l;rw[l,HI,Hg])
 rw[Bn (Finset.subset_union_left (s₂:=Γ))
  (λq _ l=>y q l)]
 rw[<- Bn (Finset.subset_union_right (s₁:=(x f).support))
  (λq _ l=>q0 q l)]
end
section
open Finset BigOperators MvPolynomial
def X4 (p:U)(z:o):J :=if z=0 then 0 else (p:J)^(-(z.natAbs.factorization p:o))
lemma X5 (p:U):X4 p 0=0:=by sp[X4]
lemma X6 (p:U)(z:o):0<=X4 p z:=by
 unfold X4
 split_ifs
 ·te HF
 ·te zpow_nonneg (Aq p) _
lemma X7 {p:U}(j:1<=p)(z:o):X4 p z<=1:=by
 unfold X4
 split_ifs
 ·te zero_le_one
 ·v k:(1:J)<=(p:J):=by tm j
  v q:(-(z.natAbs.factorization p:o))<=0:=by to
  calc (p:J)^(-(z.natAbs.factorization p:o)) ≤ (p:J)^(0:o):=zpow_le_zpow_right₀ k q
   _ = 1:=zpow_zero _
lemma X8 (p:U)(z:o):X4 p (-z)=X4 p z:=by
 unfold X4;bc q:z=0
 ·subst q;s0
 ·sp[q,Gn]
lemma X9 {p:U}(f:p.Prime)(a b:o) :X4 p (a*b)=X4 p a*X4 p b:=by
 bc j:a=0
 ·subst j;sp[X4]
 bc w:b=0
 ·subst w;sp[X4]
 v g:a*b≠0:=HB j w;v q:a.natAbs≠0:=Aw j;v k:b.natAbs≠0:=Aw w;so[X4,g,j,w,ite_false,AX];rw[Fz q k,AG,El,neg_add,zpow_add₀ (B8 f.ne_zero)]
lemma Xa {p:U}(u:p.Prime)(a b:o) :X4 p (a+b)<=max (X4 p a) (X4 p b):=by
 bc x:a=0
 ·subst x;sp[X5,X6]
 bc m:b=0
 ·subst m;sp[X5,X6]
 bc d:a+b=0
 ·rw[d,X5];te le_max_of_le_left (X6 p a)
 set va:=a.natAbs.factorization p
 set vb:=b.natAbs.factorization p
 set vab:=(a+b).natAbs.factorization p
 v q:min va vb<=vab:=(by v f:p^min va vb∣a.natAbs :=(Gh p (GW va vb)).trans (Cu a.natAbs p);v z:p^min va vb∣b.natAbs :=(Gh p (GX va vb)).trans (Cu b.natAbs p);v j:((p^min va vb:U):o)∣a:=AY f;v w:((p^min va vb:U):o)∣b:=AY z;v k:((p^min va vb:U):o)∣a+b:=dvd_add j w;v g:p^min va vb∣(a+b).natAbs:=Dt k;te (u.pow_dvd_iff_le_factorization (Aw d)).mp g);so[X4,d,x,m,ite_false]
 v y:(1:J)<=(p:J):=by tm u.one_lt.le
 rcases le_total va vb with hle | hle
 ·ta le_max_of_le_left
  v t:va<=vab:=by simpa [min_eq_left hle] using q
  te zpow_le_zpow_right₀ y (by to)
 ·ta le_max_of_le_right
  v t:vb<=vab:=by simpa [min_eq_right hle] using q
  te zpow_le_zpow_right₀ y (by to)
lemma Xb {p:U} (w:p.Prime) {j:Type*} (s:Finset j) (f:j->o)
  (M:J) (q:0<=M) (k:∀ i∈s,X4 p (f i)<=M) :
  X4 p (∑ i∈s,f i)<=M:=by
 classical
 induction s using Finset.induction_on with
 | empty => sp[X5,q]
 | insert a s ha ih =>
  rw[AP ha];tr (Xa w _ _).trans (GY ?_ ?_)
  ·te k a (C1 a s)
  ·te ih (λi hi=>k i (Cf hi))
lemma Xc (z:o)(d:z≠0) :(1:J)<=|(z:J)| * X4 2 z*X4 3 z:=by
 so[X4,d,ite_false]
 set a:=z.natAbs.factorization 2
 set b:=z.natAbs.factorization 3
 v m:2^a∣z.natAbs:=Cu z.natAbs 2;v x:3^b∣z.natAbs:=Cu z.natAbs 3;v g:Nat.Coprime (2^a) (3^b):=Nat.Coprime.pow a b (by decide);v f:2^a*3^b∣z.natAbs:=g.mul_dvd_of_dvd_of_dvd m x;v w:0<z.natAbs:=AD d;v y:2^a*3^b<=z.natAbs:=Cv w f
 v p:((2:J)^a)*((3:J)^b)<=|(z:J)|:=by
  v q:((2^a*3^b:U):J)<=(z.natAbs:J):=by tm y
  v u:(z.natAbs:J)=|(z:J)|:=(by rw[<- AW,<- Ap,Ai]);push_cast at q;tl
 v k:(0:J)<(2:J)^a:=by tp
 v j:(0:J)<(3:J)^b:=by tp
 rw[H4,H5,H4,H5]
 calc (1:J) = ((2:J)^a*(3:J)^b)*((2:J)^a)⁻¹*((3:J)^b)⁻¹:=by
        f0
  _ ≤ |(z:J)| * ((2:J)^a)⁻¹*((3:J)^b)⁻¹:=by ta GI;ta GI p (inv_nonneg.mpr k.le);te inv_nonneg.mpr j.le
lemma Xd {p:U}(x:p.Prime){z:o}(g:z≠0) :(1:J)/|(z:J)|<=X4 p z:=by
 so[X4,g,ite_false]
 set a:=z.natAbs.factorization p
 v d:p^a∣z.natAbs:=Cu z.natAbs p;v w:0<z.natAbs:=AD g;v f:p^a<=z.natAbs:=Cv w d
 v b:(p:J)^a<=|(z:J)|:=by
  v k:((p^a:U):J)<=(z.natAbs:J):=by tm f
  v y:(z.natAbs:J)=|(z:J)|:=(by rw[<- AW,<- Ap,Ai]);push_cast at k;tl
 v q:(0:J)<(p:J)^a:=by
  have:(0:J)<(p:J):=Au x.pos
  tp
 v j:(0:J) < |(z:J)|:=abs_pos.mpr (AB g);rw[H4,H5,HV];te inv_anti₀ q b
def Xe {R:Type*}[CommSemiring R]{m n:U}(y z:O (m+1)->O n->R) :T (O (m+1) × O n) R →+* T (O (m+1) × O 2) R :=MvPolynomial.eval₂Hom D1
 (λp=>C (y p.1 p.2)*X (p.1,(0:O 2))+C (z p.1 p.2)*X (p.1,(1:O 2)))
lemma Xf {R:Type*}[CommSemiring R]{m n:U}(L:Matrix (O n) (O n) R)(y z:O (m+1)->O n->R) :(Xe y z).comp (YN (m:=m) L) =Xe (λh=>L.mulVec (y h)) (λh=>L.mulVec (z h)):=by
 ta CO
 ·ti a;sp[Xe,YN]
 ·intro ⟨h,i⟩;simp only [BN,YO,HL,HG,Xe,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',Matrix.mulVec,dotProduct]
  simp_rw [Hd,Av,<- Hb,<- HG,<- BI]
lemma Xg {p:U}(w:p.Prime){b:Type*}(f g:T b o)(Mf Mg:J)(q:0<=Mf)(k:0<=Mg)(d:∀ e,X4 p (f.coeff e)<=Mf)(z:∀ e,X4 p (g.coeff e)<=Mg)(e:b →₀ U) :X4 p ((f*g).coeff e)<=Mf*Mg:=by
 classical
 rw[Bq];tr Xb w _ _ (Mf*Mg) (GM q k) ?_;intro j _;rw[X9 w];te GJ (d j.1) (z j.2) (X6 p _) q
lemma Xh {p:U} (j:p.Prime) {w:Type*}
  (f:T w o) (M:J) (q:0<=M)
  (b:∀ e,X4 p (f.coeff e)<=M) (k:U) (e:w →₀ U) :
  X4 p ((f^k).coeff e)<=M^k:=by
 induction k generalizing e with
 | zero =>
  rw[HY,HY];te X7 j.one_lt.le _
 | succ k ih =>
  rw[HZ,HZ];te Xg j (f^k) f (M^k) M (H2 q k) q ih b e
lemma Xi {p:U} (w:p.Prime) {b k:Type*}
  (s:Finset k) (f:k->T b o) (M:k->J)
  (q:∀ i∈s,0<=M i)
  (j:∀ i∈s,∀ e,X4 p ((f i).coeff e)<=M i) (e:b →₀ U) :
  X4 p ((∏ i∈s,f i).coeff e)<=∏ i∈s,M i:=by
 classical
 induction s using Finset.induction_on generalizing e with
 | empty =>
  rw[BW,BW];te X7 w.one_lt.le _
 | insert a s ha ih =>
  rw[Bb ha,Bb ha]
  tr Xg w (f a) (∏ i∈s,f i) (M a) (∏ i∈s,M i)
   (q a (C1 a s))
   (Dw (λi hi=>q i (Cf hi)))
   (j a (C1 a s))
   (λe'=>ih (λi hi=>q i (Cf hi))
    (λi hi=>j i (Cf hi)) e') e
lemma Xj {p:U}(b:p.Prime){m n:U}(y z:O (m+1)->O n->o)(M:O (m+1)->O n->J)(j:∀ h i,0<=M h i)(t:∀ h i,X4 p (y h i)<=M h i)(r:∀ h i,X4 p (z h i)<=M h i)(e:(O (m+1) × O n) →₀ U)(a:o)(w:(O (m+1) × O 2) →₀ U) :X4 p ((Xe y z (monomial e a)).coeff w)<= ∏ h:O (m+1),∏ i:O n,(M h i)^(e (h,i)):=by
 rw[AZ,HG]
 v s:Xe y z (C a)=C a:=by sp[Xe]
 rw[s,Bc,X9 b];v u:X4 p a<=1:=X7 b.one_lt.le a
 v g:X4 p ((Xe y z (e.prod λq k=>X q^k)).coeff w)<=∏ h:O (m+1),∏ i:O n,(M h i)^(e (h,i)):=by
  rw[Finsupp.prod,HM]
  simp_rw [HK]
  v f:X4 p ((∏ q∈e.support,Xe y z (X q)^e q).coeff w)<=∏ q∈e.support,(M q.1 q.2)^(e q):=by
   tr Xi b e.support
    (λq=>Xe y z (X q)^e q) (λq=>(M q.1 q.2)^(e q))
    (λq _=>H2 (j q.1 q.2) _) ?_ w
   intro q _ d;tr Xh b (Xe y z (X q)) (M q.1 q.2) (j q.1 q.2) ?_ (e q) d;ti l;simp only [Xe,MvPolynomial.eval₂Hom_X',DP,Bc,MvPolynomial.coeff_X'];tr (Xa b _ _).trans (GY ?_ ?_)
   ·split_ifs
    ·rw[He];te t q.1 q.2
    ·rw[Hg,X5];te j q.1 q.2
   ·split_ifs
    ·rw[He];te r q.1 q.2
    ·rw[Hg,X5];te j q.1 q.2
  v x:∏ q∈e.support,(M q.1 q.2)^(e q) =∏ h:O (m+1),∏ i:O n,(M h i)^(e (h,i)):=by
   rw[AN (AM _) (λq _ hq=>by
    rw[Ae hq,HY])]
   te Fo _
  rwa [x] at f
 calc X4 p a*X4 p ((Xe y z (e.prod λq k => X q^k)).coeff w) ≤ 1*(∏ h:O (m+1),∏ i:O n,(M h i)^(e (h,i))) :=GJ u g (X6 p _) zero_le_one
  _ = ∏ h:O (m+1),∏ i:O n,(M h i)^(e (h,i)):=Hf _
lemma Xk {m n:U}(y z:O (m+1)->O n->o)(M:O (m+1)->O n->J)(l:∀ h i,0<=M h i)(x:∀ h i,|(y h i:J)|<=M h i)(s:∀ h i,|(z h i:J)|<=M h i)(e:(O (m+1) × O n) →₀ U)(j:(O (m+1) × O 2) →₀ U) : |((Xe y z (monomial e 1)).coeff j:J)|<= ∏ h:O (m+1),∏ i:O n,(2*M h i)^(e (h,i)):=by
 v r:|((Xe y z (monomial e 1)).coeff j:J)|<=(YA (Xe y z (monomial e 1)):J):=by
  v k:=YB (Xe y z (monomial e 1)) j
  v b:(((Xe y z (monomial e 1)).coeff j).natAbs:J) =
    |((Xe y z (monomial e 1)).coeff j:J)|:=by
   rw[<- AW,<- Ap,Ai]
  rw[<- b];tm k
 tr r.trans ?_;rw[AZ,HJ,Hf,Finsupp.prod,HM]
 simp_rw [HK]
 v t:(YA (∏ q∈e.support,Xe y z (X q)^e q):J)<=∏ q∈e.support,(YA (Xe y z (X q)):J)^(e q):=by
  v k:YA (∏ q∈e.support,Xe y z (X q)^e q)<=∏ q∈e.support,(YA (Xe y z (X q)))^(e q) :=(YM _ _).trans
    (Dk (λq _=>YL _ _))
  tm k
 tr t.trans ?_
 v u:∏ q∈e.support,(YA (Xe y z (X q)):J)^(e q)<=∏ q∈e.support,(2*M q.1 q.2)^(e q):=by
  gcongr with q _
  v g:YA (Xe y z (X q))<=(y q.1 q.2).natAbs+(z q.1 q.2).natAbs:=by
   so[Xe,MvPolynomial.eval₂Hom_X'];tr (YH _ _).trans (Gl ?_ ?_)
   ·calc YA (C (y q.1 q.2)*X (q.1,(0:O 2)))
      ≤ YA (C (y q.1 q.2):T (O (m+1) × O 2) o) *YA (X (q.1,(0:O 2)):T (O (m+1) × O 2) o) :=YK _ _
     _ = (y q.1 q.2).natAbs:=by rw[YF,YG,He]
   ·calc YA (C (z q.1 q.2)*X (q.1,(1:O 2)))
      ≤ YA (C (z q.1 q.2):T (O (m+1) × O 2) o) *YA (X (q.1,(1:O 2)):T (O (m+1) × O 2) o) :=YK _ _
     _ = (z q.1 q.2).natAbs:=by rw[YF,YG,He]
  v d:(YA (Xe y z (X q)):J)<=
    |(y q.1 q.2:J)|+|(z q.1 q.2:J)|:=by
   v w:((y q.1 q.2).natAbs:J)=|(y q.1 q.2:J)|:=(by rw[<- AW,<- Ap,Ai]);v p:((z q.1 q.2).natAbs:J)=|(z q.1 q.2:J)|:=(by rw[<- AW,<- Ap,Ai]);rw[<- w,<- p];tm g
  linarith [x q.1 q.2,s q.1 q.2]
 v f:∏ q∈e.support,(2*M q.1 q.2)^(e q) =∏ h:O (m+1),∏ i:O n,(2*M h i)^(e (h,i)):=by
  rw[AN (AM _) (λq _ hq=>by
   rw[Ae hq,HY])]
  te Fo _
 rwa [f] at u
lemma Xl (m n:U)(hn:0<n)(d:O (m+1)->U)(w:∀ h,0<d h)(Q:O (m+1)->J)(q2:∀ h,1<Q h)(D θ:J)(hD:0<D)(q4:0<=θ)(r:∀ h,(1 - θ)*D<=(d h:J)*I (Q h))(p:∀ h,(d h:J)*I (Q h)<=D)(c:O n->J)(B τ σ:J)(q1:0<=B)(hc:∀ i,|c i|<=B)(e q:(O (m+1) × O n) →₀ U)(s:q<=e)(x:∀ h,∑ i:O n,e (h,i)=d h)(z:|∑ h:O (m+1),Yo n (d h) c (λi=>e (h,i))|<= ((m+1:U):J)*τ)(y:∑ h:O (m+1),((∑ i:O n,q (h,i):U):J)/(d h:J)<=σ) :∏ h:O (m+1),∏ i:O n,((Q h)^(c i))^(e (h,i)-q (h,i))<= AK (D*((((m+1:U):J)/(n:J))*(∑ i:O n,c i) + ((m+1:U):J)*τ+((m+1:U):J)*B*θ+B*σ)):=by
 v f:∀ h,0<Q h:=λh=>by linarith [q2 h]
 v j:∀ h,0<I (Q h):=λh=>Ce (q2 h);v q5:∏ h:O (m+1),∏ i:O n,((Q h)^(c i))^(e (h,i)-q (h,i)) =AK (∑ h:O (m+1),(∑ i:O n,c i*((e (h,i)-q (h,i):U):J))*I (Q h)):=(by rw[Gy];ta AO rfl;intro h _;rw[BI,Gy];ta AO rfl;intro i _;rw[<- Er,<- Cw (f h).le,B0 (f h)];congr 1;rg);rw[q5];ta Dl
 v u:∀ h:O (m+1),(∑ i:O n,c i*((e (h,i)-q (h,i):U):J))*I (Q h) =(∑ i:O n,c i*(e (h,i):J))*I (Q h) -
   (∑ i:O n,c i*(q (h,i):J))*I (Q h):=by
  ti h
  v q3:∀ i:O n,((e (h,i)-q (h,i):U):J) =(e (h,i):J)-(q (h,i):J):=by ti i;te Nat.cast_sub (s (h,i))
  simp_rw [q3,mul_sub,Bj,sub_mul]
 simp_rw [u,Bj]
 v q7:∑ h:O (m+1),(∑ i:O n,c i*(e (h,i):J))*I (Q h)<=D*((((m+1:U):J)/(n:J))*(∑ i:O n,c i) +((m+1:U):J)*τ+((m+1:U):J)*B*θ):=by
  v a:∀ h:O (m+1),(∑ i:O n,c i*(e (h,i):J))*I (Q h)<=D*((∑ i:O n,c i*(e (h,i):J))/(d h:J))+D*B*θ:=by
   ti h;v k:(0:J)<(d h:J):=Au (w h)
   set avg:=(∑ i:O n,c i*(e (h,i):J))/(d h:J)
   v b:|avg|<=B:=by
    rw[Hy,Hx k,H8 k]
    calc |∑ i:O n,c i*(e (h,i):J)| ≤ ∑ i:O n,|c i*(e (h,i):J)|:=AI _ _
     _ ≤ ∑ i:O n,B*(e (h,i):J):=by
            ta Ah;intro i _
            rw[H0,show |(e (h,i):J)|=(e (h,i):J) from
             Hw (Aq _)]
            te GI (hc i) (Aq _)
     _ = B*(d h:J):=by rw[<- Al];congr 1;tm x h
   v g:(∑ i:O n,c i*(e (h,i):J))*I (Q h) =((d h:J)*I (Q h))*avg:=(by dsimp only [avg];field_simp [k.ne']);rw[g]
   v q0:|((d h:J)*I (Q h)-D)*avg|<=D*B*θ:=by
    rw[H0]
    v h1:|(d h:J)*I (Q h)-D|<=θ*D:=by rw[H1];l0 <;> linarith [r h,p h]
    calc |(d h:J)*I (Q h) - D| * |avg| ≤ (θ*D)*B:=GJ h1 b (GZ _) (GM q4 hD.le)
     _ = D*B*θ:=by rg
   linarith [(abs_le.mp q0).2]
  calc ∑ h:O (m+1),(∑ i:O n,c i*(e (h,i):J))*I (Q h) ≤ ∑ h:O (m+1),(D*((∑ i:O n,c i*(e (h,i):J))/(d h:J)) +D*B*θ):=Ah (λh _=>a h)
   _ = D*(∑ h:O (m+1),(∑ i:O n,c i*(e (h,i):J))/(d h:J)) +((m+1:U):J)*(D*B*θ):=by rw[Av,<- Al,BC,Cm,BM,Ic]
   _ ≤ D*((((m+1:U):J)/(n:J))*(∑ i:O n,c i)+((m+1:U):J)*τ) +((m+1:U):J)*(D*B*θ):=by
          gcongr;v l:∑ h:O (m+1),Yo n (d h) c (λi=>e (h,i))<=((m+1:U):J)*τ:=(abs_le.mp z).2;unfold Yo at l;rw[Bj,BC,Cm,BM,Ic] at l
          linarith [show ((m+1:U):J)*((∑ i:O n,c i)/(n:J)) =(((m+1:U):J)/(n:J))*(∑ i:O n,c i) by rg]
   _ = D*((((m+1:U):J)/(n:J))*(∑ i:O n,c i) +((m+1:U):J)*τ+((m+1:U):J)*B*θ):=by rg
 v q6:-(∑ h:O (m+1),(∑ i:O n,c i*(q (h,i):J))*I (Q h))<=D*(B*σ):=by
  calc -(∑ h:O (m+1),(∑ i:O n,c i*(q (h,i):J))*I (Q h)) ≤ |∑ h:O (m+1),(∑ i:O n,c i*(q (h,i):J))*I (Q h)| :=neg_le_abs _
   _ ≤ ∑ h:O (m+1),|(∑ i:O n,c i*(q (h,i):J))*I (Q h)| :=AI _ _
   _ ≤ ∑ h:O (m+1),(D*B)*(((∑ i:O n,q (h,i):U):J)/(d h:J)):=by
          ta Ah;intro h _;v k:(0:J)<(d h:J):=Au (w h);rw[H0,Hx (j h)]
          v t:|∑ i:O n,c i*(q (h,i):J)|<=B*((∑ i:O n,q (h,i):U):J):=by
           calc |∑ i:O n,c i*(q (h,i):J)| ≤ ∑ i:O n,|c i*(q (h,i):J)|:=AI _ _
            _ ≤ ∑ i:O n,B*(q (h,i):J):=by
                 ta Ah;intro i _
                 rw[H0,show |(q (h,i):J)|=(q (h,i):J) from
                 Hw (Aq _)]
                 te GI (hc i) (Aq _)
            _ = B*((∑ i:O n,q (h,i):U):J):=by rw[<- Al,Gz]
          calc |∑ i:O n,c i*(q (h,i):J)| * I (Q h) ≤ (B*((∑ i:O n,q (h,i):U):J))*I (Q h) :=GI t (j h).le
           _ = ((d h:J)*I (Q h))*B *(((∑ i:O n,q (h,i):U):J)/(d h:J)):=by field_simp [k.ne']
           _ ≤ (D*B)*(((∑ i:O n,q (h,i):U):J)/(d h:J)):=by ta GI _ (by tp);te GI (p h) q1
   _ = (D*B)*∑ h:O (m+1),(((∑ i:O n,q (h,i):U):J)/(d h:J)):=by rw[<- Al]
   _ ≤ (D*B)*σ:=GH y (GM hD.le q1)
   _ = D*(B*σ):=by rg
 tl
lemma Xm {k j:Type*} (q:k →₀ U) (s:Finset j) (f:j->T k o) :
  Zd q (∑ i∈s,f i)=∑ i∈s,Zd q (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => sp[Zf]
 | insert a s ha ih => rw[AP ha,Zg,ih,AP ha]
lemma Xn {f:Type*}(k e:f →₀ U)(a:o) :Zd k (monomial e a) = if k<=e then monomial (e-k) (a*∏ q∈k.support,(A9 (e q) (k q):o)) else 0:=by
 classical
 ext d;rw[Ze,A8];bc w:k<=e
 ·rw[HQ w,A8];bc b:e-k=d
  ·subst b;v j:e=(e-k)+k:=(I3 w).symm;rw[HQ j,HQ rfl,Ha];congr 1;p0;ta AO rfl;intro q _;v g:(⇑e - ⇑k) q+k q=e q:=FW (w q);rw[g]
  ·v p:e≠d+k:=by
    ti j;ta b;rw[j,I4]
   sp[p,b]
 ·rw[HP w,Bg];v p:e≠d+k:=(by ti j;ta w;rw[j];te I2 HF);sp[p]
lemma Xo {m n:U}(u y z:O (m+1)->O n->o)(j:∀ h (x:O n->V),(∑ i:O n,(u h i:V)*x i=0) ->∃ s t:V,∀ i:O n,x i=s*(y h i:V)+t*(z h i:V))(G:T (O (m+1) × O n) o)(r:¬ Y7 u (A4 (A6 V) G)) :Xe y z G≠0:=by
 ti g;ta r;i2 x d;v k:∀ h,∃ s t:V,∀ i:O n,x h i=s*(y h i:V)+t*(z h i:V) :=λh=>j h (x h) (d h)
 choose s t k using k
 let w:T (O (m+1) × O 2) o →+* V :=MvPolynomial.eval₂Hom (A6 V) (λq=>if q.2=0 then s q.1 else t q.1)
 v b:w.comp (Xe y z) =(Am (λp:O (m+1) × O n=>x p.1 p.2)).comp
   (A4 (A6 V)):=by
  ta CO
  ·ti a;sp[w,Xe]
  ·intro ⟨h,i⟩;simp only [BN,Xe,w,MvPolynomial.eval₂Hom_X',HH,HG,MvPolynomial.eval₂Hom_C,G1,MvPolynomial.eval_X];sp[k h i];rg
 v l:w (Xe y z G)=0:=by rw[g,HI]
 v f:=DB b G;simp only [BN] at f;rw[<- f,l]
lemma Xp {p:U}(w:p.Prime){m n:U}(y z:O (m+1)->O n->o)(Q:O (m+1)->J)(u:∀ h,1<Q h)(c:O n->J)(f:∀ h i,X4 p (y h i)<=Q h^c i)(d:∀ h i,X4 p (z h i)<=Q h^c i)(P:T (O (m+1) × O n) o)(k:(O (m+1) × O n) →₀ U)(Emax:J)(g:∀ e∈P.support,k<=e ->∏ h:O (m+1),∏ i:O n,((Q h)^(c i))^(e (h,i)-k (h,i))<=AK Emax)(j:(O (m+1) × O 2) →₀ U) :X4 p ((Xe y z (Zd k P)).coeff j)<=AK Emax:=by
 classical
 v b:Xe y z (Zd k P) =∑ e∈P.support,if k<=e then
    C (P.coeff e*(∏ q∈k.support,(A9 (e q) (k q):o))) *Xe y z (monomial (e-k) 1)
   else 0:=by
  conv_lhs=>rw[Bf P,Xm,HL]
  ta A3 rfl;intro e _;rw[Xn]
  split_ifs with hle
  ·rw[<- He (_*_),<- BD,HG];sp[Xe]
  ·s0
 rw[b,Bk];tr Xb w _ _ (AK Emax) (CI _).le ?_;i2 e x
 split_ifs with hle
 ·rw[Bc,X9 w]
  calc X4 p (P.coeff e*∏ q∈k.support,(A9 (e q) (k q):o)) *X4 p ((Xe y z (monomial (e-k) 1)).coeff j) ≤ 1*X4 p ((Xe y z (monomial (e - k) 1)).coeff j) :=GI (X7 w.one_le _) (X6 p _)
   _ = X4 p ((Xe y z (monomial (e - k) 1)).coeff j):=Hf _
   _ ≤ ∏ h:O (m+1),∏ i:O n,(Q h^c i)^((e - k) (h,i)) :=Xj w y z (λh i=>Q h^c i)
          (λh i=>(Ag (by linarith [u h]) _).le) f d (e-k) 1 j
   _ ≤ AK Emax:=g e x hle
 ·sp[X5,(CI _).le]
lemma Xq {m n:U}(d:O (m+1)->U)(e k:(O (m+1) × O n) →₀ U)(j:∀ h:O (m+1),∑ i:O n,e (h,i)=d h) :(∏ q∈k.support,(A9 (e q) (k q):U))<=2^(∑ h:O (m+1),d h):=by
 calc ∏ q∈k.support,A9 (e q) (k q) ≤ ∏ q∈k.support,2^(e q) :=Dd (λq _=>Fv (e q) (k q))
  _ ≤ ∏ q:O (m+1) × O n,2^(e q):=by ta Finset.prod_le_prod_of_subset_of_one_le' (AM _);intro q _ _;te Nat.one_le_pow _ _ (by nn)
  _ = 2^(∑ q:O (m+1) × O n,e q):=by rw[C4]
  _ = 2^(∑ h:O (m+1),d h):=by congr 1;rw[C6];te A3 rfl (λh _=>j h)
lemma Xr {m n:U}(w j:O (m+1)->O n->o)(Q:O (m+1)->J)(hQ:∀ h,1<Q h)(c:O n->J)(q0:∀ h i,|(w h i:J)|<=Q h^c i)(q1:∀ h i,|(j h i:J)|<=Q h^c i)(d:O (m+1)->U)(Ptilde:T (O (m+1) × O n) o)(z:∀ f∈Ptilde.support,∀ h:O (m+1),∑ i:O n,f (h,i)=d h)(k:(O (m+1) × O n) →₀ U)(Emax:J)(hE:∀ f∈Ptilde.support,k<=f ->∏ h:O (m+1),∏ i:O n,((Q h)^(c i))^(f (h,i)-k (h,i))<=AK Emax)(b:(O (m+1) × O 2) →₀ U) : |((Xe w j (Zd k Ptilde)).coeff b:J)|<= (YA Ptilde:J)*(4:J)^(∑ h:O (m+1),d h)*AK Emax:=by
 classical
 v r:Xe w j (Zd k Ptilde) =∑ f∈Ptilde.support,if k<=f then
    C (Ptilde.coeff f*(∏ q∈k.support,(A9 (f q) (k q):o))) *Xe w j (monomial (f-k) 1)
   else 0:=by
  conv_lhs=>rw[Bf Ptilde,Xm,HL]
  ta A3 rfl;intro f _;rw[Xn]
  split_ifs with hle
  ·rw[<- He (_*_),<- BD,HG];sp[Xe]
  ·s0
 rw[r,Bk,D3]
 calc |∑ f∈Ptilde.support,((if k ≤ f then
          C (Ptilde.coeff f*∏ q∈k.support,(A9 (f q) (k q):o)) *Xe w j (monomial (f-k) 1)
         else 0).coeff b:J)|
  ≤ ∑ f∈Ptilde.support,|((if k ≤ f then
          C (Ptilde.coeff f*∏ q∈k.support,(A9 (f q) (k q):o)) *Xe w j (monomial (f-k) 1)
         else 0).coeff b:J)|:=AI _ _
  _ ≤ ∑ f∈Ptilde.support,((Ptilde.coeff f).natAbs:J)*((4:J)^(∑ h:O (m+1),d h)*AK Emax):=by
         ta Ah;i2 f s
         split_ifs with hle
         ·rw[Bc,B4,H0,B4,H0];v g:|(Ptilde.coeff f:J)|=((Ptilde.coeff f).natAbs:J):=(by rw[<- AW,<- Ap,Ai]);rw[g,Hb];ta GH _ (Aq _);v q2:|((∏ q∈k.support,(A9 (f q) (k q):o):o):J)|<=(2:J)^(∑ h:O (m+1),d h):=(by v l:=Xq d f k (z f s);v t:(0:J)<=((∏ q∈k.support,A9 (f q) (k q):U):J) :=Aq _;v x:((∏ q∈k.support,(A9 (f q) (k q):o):o):J) =((∏ q∈k.support,A9 (f q) (k q):U):J):=(by p0;rfl);rw[x,Hw t];tm l)
          v u:|((Xe w j (monomial (f-k) 1)).coeff b:J)|<=(2:J)^(∑ h:O (m+1),d h)*AK Emax:=by
           v h1:=Xk w j (λh i=>Q h^c i)
            (λh i=>(Ag (by linarith [hQ h]) _).le) q0 q1 (f-k) b
           tr h1.trans ?_
           simp_rw [I7,BV]
           v y:(∏ h:O (m+1),∏ i:O n,(2:J)^((f-k) (h,i)))<=(2:J)^(∑ h:O (m+1),d h):=by
            simp_rw [C4]
            v p:∑ h:O (m+1),∑ i:O n,(f-k) (h,i)<=∑ h:O (m+1),d h:=(by ta Ah;intro h _;rw[<- z f s h];te Ah (λi _=>Nat.sub_le _ _));te Hl (by nn) p
           v a:(∏ h:O (m+1),∏ i:O n,(Q h^c i)^((f-k) (h,i)))<=AK Emax:=hE f s hle;te GJ y a (Dw (λh _=>Dw (λi _=>H2 (Ag (by linarith [hQ h]) _).le _))) (by tp)
          calc |((∏ q∈k.support,(A9 (f q) (k q):o):o):J)| *
                |((Xe w j (monomial (f-k) 1)).coeff b:J)|
           ≤ (2:J)^(∑ h:O (m+1),d h) *((2:J)^(∑ h:O (m+1),d h)*AK Emax) :=GJ q2 u (GZ _) (by tp)
           _ = (4:J)^(∑ h:O (m+1),d h)*AK Emax:=by rw[<- Hb,<- I7];nn
         ·s0;tp
  _ = (YA Ptilde:J)*(4:J)^(∑ h:O (m+1),d h)*AK Emax:=by rw[<- BI,<- Hb];congr 1;unfold YA;p0;rfl
lemma Xs {m n:U}(M:Matrix (O n) (O n) o)(C_M:U)(b:0<n*C_M)(x:∀ i j,(M i j).natAbs<=C_M)(d:O (m+1)->U)(w:∀ h,d h<=d 0)(P:T (O (m+1) × O n) o)(g:∀ e∈P.support,∀ h:O (m+1),∑ i:O n,e (h,i)=d h) :YA (YN (m:=m) M P)<=P.support.card*Z1 P*(n*C_M)^((m+1)*d 0):=by
 conv_lhs=>rw[Bf P,HL]
 tr (YI _ _).trans ?_
 calc ∑ e∈P.support,YA (YN (m:=m) M (monomial e (P.coeff e))) ≤ ∑ _e∈P.support,Z1 P*(n*C_M)^((m+1)*d 0):=by
        ta Ah;i2 e y;rw[<- He (P.coeff e),<- BD,HG,YP];tr (YK _ _).trans ?_;rw[YF];v k:(P.coeff e).natAbs<=Z1 P :=Finset.le_sup (f:=λe=>(P.coeff e).natAbs) y
        v z:YA (YN (m:=m) M (monomial e 1))<=(n*C_M)^((m+1)*d 0):=by
         v u:=YT M C_M x e
         v q:∑ p∈e.support,e p<=(m+1)*d 0:=by
          rw[Bn (AM _) (λp _ hp=>Ae hp),C6]
          calc ∑ h:O (m+1),∑ i:O n,e (h,i) = ∑ h:O (m+1),d h:=A3 rfl (λh _ => g e y h)
           _ ≤ ∑ _h:O (m+1),d 0:=Ah (λh _ => w h)
           _ = (m+1)*d 0:=by s0
         te u.trans (Bo b q)
        te BQ k z
  _ = P.support.card*Z1 P*(n*C_M)^((m+1)*d 0):=by rw[BC,I1,Hb]
set_option maxHeartbeats 800000 in
theorem Xt (n:U) (hn:n=2∨n=3) (L:Matrix (O n) (O n) o) (hL:L.det≠0) (q1 c2 c3:O n->J) (B η:J) (hB:1<=B) (jx:0<η) (k2:∀ i,|q1 i|<=B) (kR:∀ i,|c2 i|<=B) (kQ:∀ i,|c3 i|<=B) (kp:∑ i:O n,(q1 i+c2 i+c3 i)<=-η) (α C0:J) (jv:0<α) (jH:0<=C0) :∃ (m:U) (Qmin a:J),1<Qmin∧1<a ∧ ∀ (Q:O (m+1)->J) (u y z:O (m+1)->O n->o), (∀ h,Qmin<=Q h) ->(∀ i:O m,a*I (Q i.castSucc)<=I (Q i.succ)) ->(∀ h,Z4 (u h)) ->(∀ h,α*I (Q h)-C0<=I (Z0 (u h):J)) ->(∀ h (x:O n->V),(∑ i:O n,(u h i:V)*x i=0) ->∃ s t:V,∀ i:O n,x i=s*(y h i:V)+t*(z h i:V)) ->(∀ h i,|((L.mulVec (y h)) i:J)|<=Q h^q1 i) ->(∀ h i,|((L.mulVec (z h)) i:J)|<=Q h^q1 i) ->(∀ h i,X4 2 (y h i)<=Q h^c2 i) ->(∀ h i,X4 2 (z h i)<=Q h^c2 i) ->(∀ h i,X4 3 (y h i)<=Q h^c3 i) ->(∀ h i,X4 3 (z h i)<=Q h^c3 i) ->False:=by
 v r:0<n:=by to
 v qz:(n:J)<=3:=by rcases hn with rfl | rfl <;> nn
 v qb:(0:J)<(n:J):=Au r
 v qa:0<B:=by tl
 let τ:J:=η/36;let b:J:=min (1/2) (η/(36*B));let g:J:=min (1/2) (η/(36*B))
 v qF:0<τ:=by tp
 v q5:0<b:=lt_min (by nn) (by tp);v jg:b<=1/2:=GW _ _;v qo:0<g:=lt_min (by nn) (by tp);v kj:g<=1/2:=GW _ _;let m:U:=BT (24*B^2/τ^2)
 v kf:24*B^2<=((m+1:U):J)*τ^2:=by
  v h1:24*B^2/τ^2<=(m:J):=Cp _
  v h2:(m:J)<=((m+1:U):J):=by p0;tl
  v h3:24*B^2/τ^2<=((m+1:U):J):=h1.trans h2;v jb:0<τ^2:=Ia qF;te (H8 jb).mp h3
 v qp:(0:J)<((m+1:U):J):=by tp
 let C_A:U:=CQ (λp:O n × O n=>(L.adjugate p.1 p.2).natAbs)+1;let C_L:U:=CQ (λp:O n × O n=>(L p.1 p.2).natAbs)+1;v qh:0<C_A:=D2 _;v qE:0<C_L:=D2 _
 v kk:∀ i j,(L.adjugate i j).natAbs<=C_A:=λi j =>Es (Finset.le_sup (f:=λp:O n × O n=>(L.adjugate p.1 p.2).natAbs)
   (A5 (i,j)))
 v km:∀ i j,(L i j).natAbs<=C_L:=λi j =>Es (Finset.le_sup (f:=λp:O n × O n=>(L p.1 p.2).natAbs)
   (A5 (i,j)))
 v jd:0<ZY m g:=Y0 m qo;v qG:0<ZZ m g:=Y2 m qo;let K_P:J:=I 2+(n*(m+1):U)*I 2 +((m+1:U):J)*I ((n*C_A:U):J)+(3*((m+1)^2:U):J)
 v kb:0<K_P:=by
  v h1:0<I 2:=Ce (by nn)
  v h2:1<=((n*C_A:U):J):=by tm BU r qh
  v h3:0<=I ((n*C_A:U):J):=BL h2
  v h4:(0:J)<(3*((m+1)^2:U):J):=by tp
  tp
 let K_comb:J:=I 2+3*(n*(m+1):U)*I 2 +((m+1:U):J)*(I ((n*C_L:U):J)+2*I ((n*C_A:U):J)+I 4);v qK:0<K_comb:=(by v h1:0<I 2:=Ce (by nn);v h2:0<=I ((n*C_L:U):J) :=BL (by tm BU r qE);v h3:0<=I ((n*C_A:U):J) :=BL (by tm BU r qh);v h4:0<=I 4:=BL (by nn);tp);let a:J:=max 2 (2/((1-b)*ZZ m g));v j4:2<=a:=GU _ _
 v qA:1<a:=by tl
 let Lmin:J:=max (max 1 (2*C0/α))
  (max (8*K_P/(ZY m g*α*(1-b))+1)
     (8*(n:J)*K_comb/(((m+1:U):J)*η)+1))
 v qv:0<Lmin:=by
  have:1<=Lmin:=GQ (GU _ _) (GU _ _)
  tl
 let Qmin:J:=AK Lmin;v qu:1<Qmin:=DJ qv;tr ⟨m,Qmin,a,qu,qA,?_⟩;intro Q u y z k0 qO ka j7 kJ kH kC jf jk jt jo;v q9:∀ h,1<Q h:=λh=>GR qu (k0 h)
 v qc:∀ h,Lmin<=I (Q h):=λh=>by
  rw[<- Do Lmin];te AS (CI _) (k0 h)
 v w:∀ h,0<I (Q h):=λh=>GR qv (qc h)
 v qd:∀ q3 qg:O (m+1),q3<=qg->I (Q q3)<=I (Q qg):=by
  i3 q3 qg qj
  v step:∀ k:U,(hk:k<m) ->I (Q ⟨k,by to⟩)<=I (Q ⟨k+1,by to⟩):=by
   i2 k hk;v h1:=qO ⟨k,hk⟩
   v h2:I (Q ⟨k,by to⟩)<=a*I (Q ⟨k,by to⟩) :=HO (w _).le qA.le
   te h2.trans h1
  v j8:∀ j:U,∀ (hj:q3.val+j<=m),I (Q q3)<=I (Q ⟨q3.val+j,by to⟩):=by
   ti j
   induction j with
   | zero => intro _;te HF
   | succ j ih =>
    ti hj;te (ih (by to)).trans (step (q3.val+j) (by to))
  v kG:q3.val+(qg.val-q3.val)=qg.val:=Nat.add_sub_cancel' qj;v kT:=j8 (qg.val-q3.val) (by to)
  v ja:(⟨q3.val+(qg.val-q3.val),by to⟩:O (m+1))=qg:=Fk kG
  rwa [ja] at kT
 let D:J:=(2/b)*I (Q (Aa m));v q2:0<D:=GK (GO (by nn) q5) (w _);let d:O (m+1)->U:=λh=>Nat.floor (D/I (Q h))
 v qn:∀ h,2/b<=D/I (Q h):=λh=>by
  v qj:I (Q h)<=I (Q (Aa m)):=qd h (Aa m) (GF h);dsimp only [D];rw[Hq];te HN (by tp) ((one_le_div (w h)).mpr qj)
 v c:∀ h,0<d h:=λh=>by
  v h1:(2:J)<=D/I (Q h):=by
   have:(2:J)<=2/b:=by rw[H9 q5];tl
   te this.trans (qn h)
  te Nat.floor_pos.mpr (by tl)
 v qm:∀ h,d h<=d 0:=λh=>by
  ta Nat.floor_mono;te H7 q2.le (w 0) (qd 0 h (Fin.zero_le h))
 v q7:∀ h,(d h:J)*I (Q h)<=D:=λh =>(H9 (w h)).mp (Gx (GN q2.le (w h).le))
 v qf:∀ h,(1-b)*D<=(d h:J)*I (Q h):=λh=>by
  v ju:D/I (Q h)-1<(d h:J):=Nat.sub_one_lt_floor _
  v ks:D-I (Q h)<(d h:J)*I (Q h):=by
   have:=Hv ju (w h)
   rw[sub_mul,HS _ (w h).ne',Hf] at this;te this
  v k8:I (Q h)<=b*D:=(by v qj:I (Q h)<=I (Q (Aa m)):=qd h (Aa m) (GF h);v jD:b*D=2*I (Q (Aa m)):=(by dsimp only [D];field_simp [q5.ne']);linarith [w (Aa m)]);tl
 v k5:∀ i:O m,(d i.succ:J)<=ZZ m g*(d i.castSucc:J):=by
  ti i;v h1:(d i.succ:J)*I (Q i.succ)<=D:=q7 i.succ;v h2:(1-b)*D<=(d i.castSucc:J)*I (Q i.castSucc):=qf i.castSucc;v h3:a*I (Q i.castSucc)<=I (Q i.succ):=qO i
  v qM:0<1-b:=by tl
  v kh:2/((1-b)*ZZ m g)<=a:=GV _ _;v kD:(d i.succ:J)*(a*I (Q i.castSucc))<=D :=(GH h3 (Aq _)).trans h1
  v jB:(d i.succ:J)*(a*(1-b)*I (Q i.castSucc))<=(d i.castSucc:J)*I (Q i.castSucc):=by
   calc (d i.succ:J)*(a*(1 - b)*I (Q i.castSucc)) = (1 - b)*((d i.succ:J)*(a*I (Q i.castSucc))):=by rg
    _ ≤ (1 - b)*D:=GH kD qM.le
    _ ≤ (d i.castSucc:J)*I (Q i.castSucc):=h2
  v kM:(d i.succ:J)*(a*(1-b))<=(d i.castSucc:J) :=le_of_mul_le_mul_right (by tl) (w i.castSucc)
  v ql:1<=ZZ m g*(a*(1-b)):=by
   have:2<=a*((1-b)*ZZ m g) :=(H8 (GK qM qG)).mp kh
   tl
  calc (d i.succ:J) = (d i.succ:J)*1:=(He _).symm
   _ ≤ (d i.succ:J)*(ZZ m g*(a*(1 - b))) :=GH ql (Aq _)
   _ = ZZ m g*((d i.succ:J)*(a*(1 - b))):=by rg
   _ ≤ ZZ m g*(d i.castSucc:J) :=GH kM qG.le
 obtain⟨P,k1,q6,kv,kx,kI,ki⟩ :=YX m n r L d c qm q1 c2 c3 B τ qa.le qF
   k2 kR kQ kf
 v j0:(0:J)<(d 0:J):=Au (c 0)
 v qD:(1:J)<=(d 0:J):=by tm c 0
 v kW:((d 0+1:U):J)<=(2:J)^(d 0):=by
  v qQ:∀ k:U,0<k->k+1<=2^k:=by
   ti k
   induction k with
   | zero => to
   | succ k ih =>
    intro _;bc hk:k=0
    ·subst hk;nn
    ·have:=ih (by to);rw[HZ];to
  v j3:d 0+1<=2^(d 0):=qQ (d 0) (c 0);tm j3
 v ko:I (Z1 P:J)+(3*((m+1)^2:U):J)*(d 0:J)<=K_P*(d 0:J):=by
  v k4:(0:J)<(Z1 P:J):=by
   have:0<Z1 P:=by obtain⟨e,he⟩:=BE k1;v j5:0<(P.coeff e).natAbs :=AD (Ad he);te GR j5 (Finset.le_sup (f:=λe=>(P.coeff e).natAbs) he)
   te Au this
  v kK:(Z1 P:J)<=2*((d 0+1:U):J)^(n*(m+1))*((n*C_A:U):J)^((m+1)*d 0):=(by tm kv);v kr:(Z1 P:J)<=2*((2:J)^(d 0))^(n*(m+1))*((n*C_A:U):J)^((m+1)*d 0):=(by tr kK.trans ?_;gcongr)
  v k8:I (Z1 P:J)<=I 2+(n*(m+1):U)*(d 0:J)*I 2 +((m+1:U):J)*(d 0:J)*I ((n*C_A:U):J):=by
   v jC:(0:J)<2:=by nn
   v jc:(0:J)<((n*C_A:U):J):=Au (BU r qh)
   calc I (Z1 P:J) ≤ I (2*((2:J)^(d 0))^(n*(m+1)) *((n*C_A:U):J)^((m+1)*d 0)):=AS k4 kr
    _ = I 2+(n*(m+1):U)*((d 0:J)*I 2) +(((m+1)*d 0:U):J)*I ((n*C_A:U):J):=by rw[Cr (by tp) (by tp),Cr (by tp) (by tp),Bt,Bt,Bt]
    _ = I 2+(n*(m+1):U)*(d 0:J)*I 2 +((m+1:U):J)*(d 0:J)*I ((n*C_A:U):J):=by p0;rg
  v qY:I 2<=I 2*(d 0:J) :=HN (Ce (by nn)).le qD;dsimp only [K_P];tl
 v ke:∀ h:O (m+1),I (Z1 P:J)+(3*((m+1)^2:U):J)*(d 0:J) <(ZY m g/2)*(d h:J)*I (Z0 (u h):J):=by
  ti h
  v qM:0<1-b:=by tl
  v jy:C0<=(α/2)*I (Q h):=by
   v jj:2*C0/α<=Lmin:=GQ (GV _ _) (GU _ _);v jl:2*C0/α<=I (Q h):=jj.trans (qc h)
   have:=(H8 jv).mp jl
   tl
  v ku:(α/2)*I (Q h)<=I (Z0 (u h):J):=(by linarith [j7 h]);v qS:8*K_P/(ZY m g*α*(1-b))<I (Q 0):=(by v h1:8*K_P/(ZY m g*α*(1-b))+1<=Lmin :=GQ (GU _ _) (GV _ _);linarith [qc 0])
  v qU:0<ZY m g*α*(1-b):=by tp
  v kt:K_P/I (Q 0)<ZY m g*α*(1-b)/8:=by rw[Ht (w 0)];v h1:=(Ht qU).mp qS;tl
  calc I (Z1 P:J)+(3*((m+1)^2:U):J)*(d 0:J) ≤ K_P*(d 0:J):=ko
   _ ≤ K_P*(D/I (Q 0)) :=GH ((H9 (w 0)).mpr (q7 0)) kb.le
   _ = (K_P/I (Q 0))*D:=by rg
   _ < (ZY m g*α*(1 - b)/8)*D :=Hv kt q2
   _ ≤ (ZY m g*α/4)*((1 - b)*D):=by tn
   _ ≤ (ZY m g*α/4)*((d h:J)*I (Q h)) :=GH (qf h) (by tp)
   _ = (ZY m g/2)*(d h:J)*((α/2)*I (Q h)):=by rg
   _ ≤ (ZY m g/2)*(d h:J)*I (Z0 (u h):J):=by ta GH ku (by tp)
 obtain⟨l,qq,qR⟩ :=Yg m n hn g qo kj d c u ka P k1 q6 k5 ke;v k3:¬ Y7 u (A4 (A6 V) (Zd l P)):=(by rw[<- Zj];te qR);v k9:Xe y z (Zd l P)≠0 :=Xo u y z kJ _ k3;obtain⟨μ,js⟩:=BE k9
 set A:o:=(Xe y z (Zd l P)).coeff μ
 v kB:A≠0:=Ad js;let E2:J:=D*((((m+1:U):J)/(n:J))*(∑ i:O n,c2 i) +((m+1:U):J)*τ+((m+1:U):J)*B*b+B*g);let E3:J:=D*((((m+1:U):J)/(n:J))*(∑ i:O n,c3 i) +((m+1:U):J)*τ+((m+1:U):J)*B*b+B*g);let EInf:J:=D*((((m+1:U):J)/(n:J))*(∑ i:O n,q1 i) +((m+1:U):J)*τ+((m+1:U):J)*B*b+B*g)
 v jr:X4 2 A<=AK E2 :=Xp AA y z Q q9 c2 jf jk P l E2
   (λe he qj=>Xl m n r d c Q q9 D b q2 q5.le
    qf q7 c2 B τ g qa.le kR e l qj (q6 e he) (kx e he) qq.le) μ
 v jh:X4 3 A<=AK E3 :=Xp At y z Q q9 c3 jt jo P l E3
   (λe he qj=>Xl m n r d c Q q9 D b q2 q5.le
    qf q7 c3 B τ g qa.le kQ e l qj (q6 e he) (kI e he) qq.le) μ
 let Ptilde:=YN (m:=m) L.adjugate P;v qk:∀ f∈Ptilde.support,∀ h:O (m+1),∑ i:O n,f (h,i)=d h :=YS L.adjugate d P q6;v kd:YN (m:=m) L Ptilde =C (L.det^(∑ h:O (m+1),d h))*P:=(by v qZ:=DB (YQ (m:=m) L L.adjugate) P;simp only [BN] at qZ;rw[qZ,BZ,YR L.det d P q6]);let Γ:Finset ((O (m+1) × O n) →₀ U) :=(Yr m n (λh=>∑ i:O n,l (h,i))).image YU
 v qC:C (L.det^(∑ h:O (m+1),d h))*Xe y z (Zd l P) =∑ γ∈Γ,C (YY L l γ) *Xe (λh=>L.mulVec (y h)) (λh=>L.mulVec (z h)) (Zd γ Ptilde):=by
  v h1:Zd l (C (L.det^(∑ h:O (m+1),d h))*P) =C (L.det^(∑ h:O (m+1),d h))*Zd l P:=(by te Zh l _ P);v h2:Zd l (YN (m:=m) L Ptilde) =∑ γ∈Γ,C (YY L l γ)*YN (m:=m) L (Zd γ Ptilde) :=X3 L l Ptilde;rw[kd,h1] at h2;v h3:=congrArg (Xe y z) h2
  rw[HG,show Xe y z (C (L.det^(∑ h:O (m+1),d h))) =C (L.det^(∑ h:O (m+1),d h)) by sp[Xe],HL] at h3
  rw[h3];ta A3 rfl;intro γ _
  rw[HG,show Xe y z (C (YY L l γ)) =C (YY L l γ) by sp[Xe]]
  v hc:=DB (Xf L y z) (Zd γ Ptilde);simp only [BN] at hc;rw[hc]
 v qw:=congrArg (λq=>q.coeff μ) qC;rw[Bc,Bk] at qw
 v qN:|(A:J)|<=|((L.det^(∑ h:O (m+1),d h)*A:o):J)|:=by
  rw[B4,H0,Int.cast_pow,abs_pow]
  v kz:(1:J)<=|(L.det:J)|:=by
   have:(1:U)<=L.det.natAbs:=AD hL
   v qX:(L.det.natAbs:J)=|(L.det:J)|:=(by rw[<- AW,<- Ap,Ai]);rw[<- qX];tm this
  te HO (GZ _) (Hm kz)
 v qx:∀ h:O (m+1),∑ i:O n,l (h,i)<=d h:=by
  ti h
  v kV:((∑ i:O n,l (h,i):U):J)/(d h:J)<=∑ h':O (m+1),((∑ i:O n,l (h',i):U):J)/(d h':J) :=Finset.single_le_sum (f:=λh':O (m+1)=>((∑ i:O n,l (h',i):U):J)/(d h':J))
    (λh' _=>GN (Aq _) (Aq _)) (A5 h)
  v j6:((∑ i:O n,l (h,i):U):J)/(d h:J)<1:=by tl
  v kX:((∑ i:O n,l (h,i):U):J)<(d h:J) :=(div_lt_one (Au (c h))).mp j6;te Nat.le_of_lt (by tm kX)
 v qP:∑ h:O (m+1),d h<=(m+1)*d 0:=by
  calc ∑ h:O (m+1),d h ≤ ∑ _h:O (m+1),d 0:=Ah (λh _ => qm h)
   _ = (m+1)*d 0:=by s0
 v qV:Γ.card<=(d 0+1)^(n*(m+1)):=by
  calc Γ.card ≤ (Yr m n (λh => ∑ i:O n,l (h,i))).card:=Finset.card_image_le
   _ ≤ ∏ h:O (m+1),((∑ i:O n,l (h,i))+1)^n:=by rw[Yt];te Dd (λh _=>Yl n _)
   _ ≤ ∏ _h:O (m+1),(d 0+1)^n:=by ta Dd;intro h _;te Bl (FD ((qx h).trans (qm h)) 1) n
   _ = (d 0+1)^(n*(m+1)):=by rw[G6,Cm,BM,<- Ho]
 v k6:P.support.card<=(d 0+1)^(n*(m+1)):=by
  v kS:P.support ⊆ (Yr m n d).image YU:=by
   i2 e he;rw[Da];tr ⟨λh i=>e (h,i),?_,?_⟩
   ·rw[Ys];te λh=>q6 e he h
   ·ext ⟨h,i⟩;te YV _ _
  te (FQ kS).trans
   (Finset.card_image_le.trans (Yv m n d qm))
 v kA:(YA Ptilde:J)<=2*((2:J)^(d 0))^(2*(n*(m+1))) *(((n*C_A:U):J)^(2*((m+1)*d 0))):=by
  v h1:=Xs L.adjugate C_A (BU r qh) kk d qm P q6;v h2:P.support.card*Z1 P*(n*C_A)^((m+1)*d 0)<=(d 0+1)^(n*(m+1))*(2*(d 0+1)^(n*(m+1))*(n*C_A)^((m+1)*d 0)) *(n*C_A)^((m+1)*d 0) :=B9 _ (BQ k6 kv)
  v h3:(YA Ptilde:J)<=2*(((d 0+1:U):J)^(n*(m+1)))^2 *(((n*C_A:U):J)^((m+1)*d 0))^2:=by
   v jA:(YA Ptilde:J)<=((d 0+1:U):J)^(n*(m+1)) *(2*((d 0+1:U):J)^(n*(m+1))*((n*C_A:U):J)^((m+1)*d 0)) *((n*C_A:U):J)^((m+1)*d 0):=by tm h1.trans h2
   tl
  tr h3.trans ?_;rw[<- Ho,<- Ho,Ha (n*(m+1)) 2,Ha ((m+1)*d 0) 2];gcongr
 v ky:|(A:J)|<=AK (K_comb*(d 0:J)+EInf):=by
  v qI:|((L.det^(∑ h:O (m+1),d h)*A:o):J)|<=(Γ.card:J)*(((n*C_L:U):J)^((m+1)*d 0) *((YA Ptilde:J)*(4:J)^((m+1)*d 0)*AK EInf)):=by
   rw[qw,D3];tr (AI _ _).trans ?_
   calc ∑ γ∈Γ,|((C (YY L l γ) *Xe (λh=>L.mulVec (y h)) (λh=>L.mulVec (z h))
              (Zd γ Ptilde)).coeff μ:J)|
    ≤ ∑ _γ∈Γ,(((n*C_L:U):J)^((m+1)*d 0) *((YA Ptilde:J)*(4:J)^((m+1)*d 0)*AK EInf)):=by
            ta Ah;intro γ kP;rw[Bc,B4,H0]
            v qH:∀ h:O (m+1),∑ i:O n,γ (h,i)=∑ i:O n,l (h,i):=by
             rw[Da] at kP;obtain⟨E,kl,rfl⟩:=kP;ti h
             have:=(Ys.mp kl) h
             simpa [YV] using this
            v kU:|((YY L l γ:o):J)|<=((n*C_L:U):J)^((m+1)*d 0):=by
             v h1:=X0 L C_L km l γ
             v kc:∑ p∈γ.support,γ p<=(m+1)*d 0:=by
              rw[Bn (AM _) (λp _ hp=>Ae hp),C6]
              calc ∑ h:O (m+1),∑ i:O n,γ (h,i) = ∑ h:O (m+1),∑ i:O n,l (h,i):=A3 rfl (λh _ => qH h)
               _ ≤ ∑ h:O (m+1),d h:=Ah (λh _ => qx h)
               _ ≤ (m+1)*d 0:=qP
             v h2:(YY L l γ).natAbs<=(n*C_L)^((m+1)*d 0) :=h1.trans (Bo (BU r qE) kc);v qX:((YY L l γ).natAbs:J)=|((YY L l γ:o):J)|:=(by rw[<- AW,<- Ap,Ai]);rw[<- qX];tm h2
            v kg:∑ h:O (m+1),((∑ i:O n,γ (h,i):U):J)/(d h:J)<=g:=by
             have:∑ h:O (m+1),((∑ i:O n,γ (h,i):U):J)/(d h:J) =∑ h:O (m+1),((∑ i:O n,l (h,i):U):J)/(d h:J) :=A3 rfl (λh _=>by rw[qH h])
             rw[this];te qq.le
            v j9:=Xr
             (λh=>L.mulVec (y h)) (λh=>L.mulVec (z h)) Q q9 q1 kH kC
             d Ptilde qk γ EInf
             (λf hf qj=>Xl m n r d c Q q9 D b q2 q5.le
              qf q7 q1 B τ g qa.le k2 f γ qj (qk f hf) (ki f hf) kg) μ
            v kL:|((Xe (λh=>L.mulVec (y h)) (λh=>L.mulVec (z h))
              (Zd γ Ptilde)).coeff μ:J)|<=
              (YA Ptilde:J)*(4:J)^((m+1)*d 0)*AK EInf:=by
             tr j9.trans ?_;gcongr;nn
            te GJ kU kL (GZ _) (by tp)
    _ = (Γ.card:J)*(((n*C_L:U):J)^((m+1)*d 0) *((YA Ptilde:J)*(4:J)^((m+1)*d 0)*AK EInf)):=by rw[BC,Ic]
  v jz:(Γ.card:J)<=((2:J)^(d 0))^(n*(m+1)):=by
   calc (Γ.card:J) ≤ ((d 0+1:U):J)^(n*(m+1)):=by tm qV
    _ ≤ ((2:J)^(d 0))^(n*(m+1)):=by gcongr
  v kY:|(A:J)|<=(2*((2:J)^(d 0))^(3*(n*(m+1))) *((n*C_L:U):J)^((m+1)*d 0) *((n*C_A:U):J)^(2*((m+1)*d 0)) *(4:J)^((m+1)*d 0))*AK EInf:=by
   tr qN.trans (qI.trans ?_);v ks:(Γ.card:J)*(((n*C_L:U):J)^((m+1)*d 0) *((YA Ptilde:J)*(4:J)^((m+1)*d 0)*AK EInf))<=((2:J)^(d 0))^(n*(m+1))*(((n*C_L:U):J)^((m+1)*d 0) *((2*((2:J)^(d 0))^(2*(n*(m+1))) *((n*C_A:U):J)^(2*((m+1)*d 0))) *(4:J)^((m+1)*d 0)*AK EInf)):=(by gcongr);tr ks.trans_eq ?_
   v kE:((2:J)^(d 0))^(n*(m+1))*((2:J)^(d 0))^(2*(n*(m+1))) =((2:J)^(d 0))^(3*(n*(m+1))):=by rw[<- Hn];congr 1;rg
   linear_combination (2*((n*C_L:U):J)^((m+1)*d 0) *((n*C_A:U):J)^(2*((m+1)*d 0))*(4:J)^((m+1)*d 0)*AK EInf)*kE
  tr kY.trans ?_;rw[Fp];ta GI _ (CI _).le;rw[<- Real.log_le_iff_le_exp (by tp)];v k7:I (2*((2:J)^(d 0))^(3*(n*(m+1))) *((n*C_L:U):J)^((m+1)*d 0) *((n*C_A:U):J)^(2*((m+1)*d 0)) *(4:J)^((m+1)*d 0)) =I 2+3*(n*(m+1):U)*(d 0:J)*I 2 +((m+1:U):J)*(d 0:J)*(I ((n*C_L:U):J) +2*I ((n*C_A:U):J)+I 4):=(by rw[Cr (by tp) (by tp),Cr (by tp) (by tp),Cr (by tp) (by tp),Cr (by tp) (by tp),Bt,Bt,Bt,Bt,Bt];p0;rg);rw[k7];v qY:I 2<=I 2*(d 0:J) :=HN (Ce (by nn)).le qD;dsimp only [K_comb];tl
 v ql:(1:J)<=|(A:J)| * X4 2 A*X4 3 A:=Xc A kB
 v qT:|(A:J)| * X4 2 A*X4 3 A<=AK (K_comb*(d 0:J)+EInf+E2+E3):=by
  calc |(A:J)| * X4 2 A*X4 3 A ≤ AK (K_comb*(d 0:J)+EInf)*AK E2*AK E3:=by
           ta GJ _ jh (X6 3 A) (by tp);te GJ ky jr (X6 2 A) (by tp)
   _ = AK (K_comb*(d 0:J)+EInf+E2+E3):=by rw[<- Fp,<- Fp]
 v kZ:0<=K_comb*(d 0:J)+EInf+E2+E3 :=Real.exp_le_exp.mp (by rw[Real.exp_zero];te ql.trans qT)
 v jq:EInf+E2+E3<=-D*((((m+1:U):J)/(n:J))*(η/4)):=by
  v qJ:(∑ i:O n,q1 i)+(∑ i:O n,c2 i)+(∑ i:O n,c3 i) =∑ i:O n,(q1 i+c2 i+c3 i):=(by simp_rw [Av])
  v jm:3*((m+1:U):J)*τ<=(((m+1:U):J)/(n:J))*(η/4):=by
   v h1:3*τ=η/12:=by dsimp only [τ];rg
   v h2:(1:J)/3<=1/(n:J):=one_div_le_one_div_of_le qb qz
   v h3:((m+1:U):J)*(η/12)=(((m+1:U):J)*(1/3))*(η/4):=by rg
   calc 3*((m+1:U):J)*τ = ((m+1:U):J)*(3*τ):=by rg
    _ = (((m+1:U):J)*(1/3))*(η/4):=by rw[h1,h3]
    _ ≤ (((m+1:U):J)*(1/(n:J)))*(η/4):=by gcongr
    _ = (((m+1:U):J)/(n:J))*(η/4):=by rg
  v ji:3*((m+1:U):J)*B*b<=(((m+1:U):J)/(n:J))*(η/4):=by
   v j2:b<=η/(36*B):=GX _ _
   v h1:3*B*b<=η/12:=by
    have:=GH j2 (show (0:J)<=3*B by tp)
    v kO:3*B*(η/(36*B))=η/12:=by field_simp [qa.ne'];rg
    tl
   v h2:(1:J)/3<=1/(n:J):=one_div_le_one_div_of_le qb qz
   calc 3*((m+1:U):J)*B*b = ((m+1:U):J)*(3*B*b):=by rg
    _ ≤ ((m+1:U):J)*(η/12):=GH h1 qp.le
    _ = (((m+1:U):J)*(1/3))*(η/4):=by rg
    _ ≤ (((m+1:U):J)*(1/(n:J)))*(η/4):=by gcongr
    _ = (((m+1:U):J)/(n:J))*(η/4):=by rg
  v jn:3*B*g<=(((m+1:U):J)/(n:J))*(η/4):=by
   v j1:g<=η/(36*B):=GX _ _
   v h1:3*B*g<=η/12:=by
    have:=GH j1 (show (0:J)<=3*B by tp)
    v kO:3*B*(η/(36*B))=η/12:=by field_simp [qa.ne'];rg
    tl
   v h2:(1:J)<=((m+1:U):J):=by tm D2 m
   v h3:(1:J)/3<=1/(n:J):=one_div_le_one_div_of_le qb qz
   calc 3*B*g ≤ η/12:=h1
    _ = 1*(1/3)*(η/4):=by rg
    _ ≤ ((m+1:U):J)*(1/(n:J))*(η/4):=by gcongr
    _ = (((m+1:U):J)/(n:J))*(η/4):=by rg
  v je:(((m+1:U):J)/(n:J))*(∑ i:O n,(q1 i+c2 i+c3 i))<= -(((m+1:U):J)/(n:J))*η:=by
   have:=GH kp (GN qp.le qb.le)
   tl
  v kn:(((m+1:U):J)/(n:J)) *((∑ i:O n,q1 i)+(∑ i:O n,c2 i)+(∑ i:O n,c3 i)) +3*((m+1:U):J)*τ+3*((m+1:U):J)*B*b+3*B*g<= -((((m+1:U):J)/(n:J))*(η/4)):=by rw[qJ];tl
  calc EInf+E2+E3 = D*((((m+1:U):J)/(n:J)) *((∑ i:O n,q1 i)+(∑ i:O n,c2 i)+(∑ i:O n,c3 i)) +3*((m+1:U):J)*τ+3*((m+1:U):J)*B*b+3*B*g):=by
           dsimp only [EInf,E2,E3];rg
   _ ≤ D*(-((((m+1:U):J)/(n:J))*(η/4))) :=GH kn q2.le
   _ = -D*((((m+1:U):J)/(n:J))*(η/4)):=by rg
 v kN:K_comb*(d 0:J)<D*((((m+1:U):J)/(n:J))*(η/8)):=by
  v qL:8*(n:J)*K_comb/(((m+1:U):J)*η)<I (Q 0):=(by v h1:8*(n:J)*K_comb/(((m+1:U):J)*η)+1<=Lmin :=GQ (GV _ _) (GV _ _);linarith [qc 0]);v h1:=(Ht (GK qp jx)).mp qL
  v kq:K_comb/I (Q 0)<(((m+1:U):J)/(n:J))*(η/8):=by
   rw[Ht (w 0)]
   have:8*(n:J)*K_comb<(n:J)*((((m+1:U):J)/(n:J))*(η/8)*I (Q 0)*8):=by
    v kO:(n:J)*((((m+1:U):J)/(n:J))*(η/8)*I (Q 0)*8) =I (Q 0)*(((m+1:U):J)*η):=by field_simp [qb.ne']
    tl
   tn
  calc K_comb*(d 0:J) ≤ K_comb*(D/I (Q 0)) :=GH ((H9 (w 0)).mpr (q7 0)) qK.le
   _ = (K_comb/I (Q 0))*D:=by rg
   _ < ((((m+1:U):J)/(n:J))*(η/8))*D :=Hv kq q2
   _ = D*((((m+1:U):J)/(n:J))*(η/8)):=by rg
 v kw:0<D*((((m+1:U):J)/(n:J))*(η/8)):=by tp
 tl
def Xu (y z:O 3->o):O 3->o :=![y 1*z 2-y 2*z 1,y 2*z 0-y 0*z 2,y 0*z 1-y 1*z 0]
lemma Xv (y z:O 3->o):∑ i:O 3,Xu y z i*y i=0:=by sp[A2,Xu];rg
lemma Xw (y z:O 3->o):∑ i:O 3,Xu y z i*z i=0:=by sp[A2,Xu];rg
lemma Xx (L:Matrix (O 3) (O 3) o)(y z:O 3->o) :Xu (L.mulVec y) (L.mulVec z)=L.adjugate.transpose.mulVec (Xu y z):=by ext i;fc i <;>sp[Xu,Matrix.mulVec,dotProduct,A2,Matrix.adjugate_fin_three] <;>rg
lemma Xy {u y z:O 3->o}(hu:Z4 u)(hy:∑ i:O 3,u i*y i=0)(hz:∑ i:O 3,u i*z i=0)(qc:Xu y z≠0) :∃ k:o,k≠0∧Xu y z=λi=>k*u i:=by
 v hy':u 0*y 0+u 1*y 1+u 2*y 2=0:=by simpa [A2] using hy
 v hz':u 0*z 0+u 1*z 1+u 2*z 2=0:=by simpa [A2] using hz
 v w:∀ i j:O 3,Xu y z i*u j=Xu y z j*u i:=by
  i2 i j;fc i <;> fc j <;> sp[Xu]
  ·linear_combination z 2*hy'-y 2*hz'
  ·linear_combination -z 1*hy'+y 1*hz'
  ·linear_combination -z 2*hy'+y 2*hz'
  ·linear_combination z 0*hy'-y 0*hz'
  ·linear_combination z 1*hy'-y 1*hz'
  ·linear_combination -z 0*hy'+y 0*hz'
 let q:=Dn (u 1).natAbs (u 2).natAbs
 v q2:Dn (u 0).natAbs q=1:=by
  bk qa;rcases Nat.eq_zero_or_pos (Dn (u 0).natAbs q) with r | hpos
  ·obtain⟨i,g⟩:=hu 2 AA;v q8:(u 0).natAbs=0:=(D4 r).1;v a:q=0:=(D4 r).2;v qb:(u 1).natAbs=0:=(D4 a).1;v q9:(u 2).natAbs=0:=(D4 a).2;fc i
   ·te g (by change (2:o)∣u 0;rw[D8 q8];te dvd_zero _)
   ·te g (by change (2:o)∣u 1;rw[D8 qb];te dvd_zero _)
   ·te g (by change (2:o)∣u 2;rw[D8 q9];te dvd_zero _)
  ·obtain⟨p,hp,q1⟩:=CN qa;obtain⟨i,g⟩:=hu p hp;v q7:p∣(u 0).natAbs:=q1.trans (Bi _ _);v q0:p∣q:=q1.trans (Cd _ _);v q6:p∣(u 1).natAbs:=q0.trans (Bi _ _);v q5:p∣(u 2).natAbs:=q0.trans (Cd _ _);fc i
   ·te g (AY q7)
   ·te g (AY q6)
   ·te g (AY q5)
 v m:(1:o)=(u 0).natAbs*FE (u 0).natAbs q +q*EY (u 0).natAbs q:=by
  have:=G7 (u 0).natAbs q
  rw[q2] at this;tm this
 v d:(q:o)=(u 1).natAbs*FE (u 1).natAbs (u 2).natAbs +(u 2).natAbs*EY (u 1).natAbs (u 2).natAbs :=G7 (u 1).natAbs (u 2).natAbs;let b:o->o:=λt=>if 0<=t then 1 else -1
 v f:∀ t:o,(t.natAbs:o)=b t*t:=λt=>by
  dsimp only [b];split_ifs with h
  ·rw[Hf];te Int.natAbs_of_nonneg h
  ·rw[neg_one_mul];te Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)
 let n:o:=b (u 0)*FE (u 0).natAbs q;let l:o:=b (u 1)*FE (u 1).natAbs (u 2).natAbs*EY (u 0).natAbs q;let s:o:=b (u 2)*EY (u 1).natAbs (u 2).natAbs*EY (u 0).natAbs q;v c:n*u 0+l*u 1+s*u 2=1:=(by rw[f (u 0)] at m;rw[f (u 1),f (u 2)] at d;rw[d] at m;dsimp only [n,l,s];tl);let k:o:=n*Xu y z 0+l*Xu y z 1+s*Xu y z 2
 v x:Xu y z=λi=>k*u i:=by
  ext i;dsimp only [k];v r:=w 0 i;v h1:=w 1 i;v h2:=w 2 i
  linear_combination Xu y z i*(-c)+n*(-r)+l*(-h1)+s*(-h2)
 tr ⟨k,?_,x⟩;ti q4;ta qc;rw[x,q4];ext i;s0
lemma Xz {u y z:O 3->o}
  (a:Z4 u)
  (l:∑ i:O 3,u i*y i=0)
  (c:∑ i:O 3,u i*z i=0)
  (r:Xu y z≠0) :
  ∀ x:O 3->V,(∑ i:O 3,(u i:V)*x i=0) ->∃ s t:V,∀ i:O 3,x i=s*(y i:V)+t*(z i:V):=by
 obtain⟨k,q2,n⟩:=Xy a l c r;v d:∃ p:O 3,Xu y z p≠0:=(by bk f;push_neg at f;te r (funext f));obtain⟨p,j⟩:=d
 v q:(u p:V)≠0:=by
  v h1:k*u p≠0:=by rw[<- congrFun n p];te j
  te AB (right_ne_zero_of_mul h1)
 v g:(u 0:V)*y 0+(u 1:V)*y 1+(u 2:V)*y 2=0:=by
  have:=congrArg (Int.cast (R:=V)) l
  simpa [A2] using this
 v b:(u 0:V)*z 0+(u 1:V)*z 1+(u 2:V)*z 2=0:=by
  have:=congrArg (Int.cast (R:=V)) c
  simpa [A2] using this
 i2 x hx
 v m:(u 0:V)*x 0+(u 1:V)*x 1+(u 2:V)*x 2=0:=by simpa [A2] using hx
 match p,j,q with
 | 0,j,q =>
  v w:((y 1:V)*z 2-(y 2:V)*z 1)≠0:=by
   have:(Xu y z 0:V)≠0:=AB j
   simpa [Xu] using this
  tr ⟨(x 1*(z 2:V)-x 2*(z 1:V))/((y 1:V)*z 2-(y 2:V)*z 1),((y 1:V)*x 2-(y 2:V)*x 1)/((y 1:V)*z 2-(y 2:V)*z 1),?_⟩
  ti i;match i with
  | 0 =>
   ta I5 q;rw[Hd,<- Hb,<- Hb,mul_div_assoc',mul_div_assoc',Hr,Hr,<- add_div,eq_div_iff w]
   linear_combination ((y 1:V)*z 2-(y 2:V)*z 1)*m -
    (x 1*(z 2:V)-x 2*(z 1:V))*g-((y 1:V)*x 2-(y 2:V)*x 1)*b
  | 1 => rw[Hr,Hr,<- add_div,eq_div_iff w];rg
  | 2 => rw[Hr,Hr,<- add_div,eq_div_iff w];rg
 | 1,j,q =>
  v w:((y 2:V)*z 0-(y 0:V)*z 2)≠0:=by
   have:(Xu y z 1:V)≠0:=AB j
   simpa [Xu] using this
  tr ⟨(x 2*(z 0:V)-x 0*(z 2:V))/((y 2:V)*z 0-(y 0:V)*z 2),((y 2:V)*x 0-(y 0:V)*x 2)/((y 2:V)*z 0-(y 0:V)*z 2),?_⟩
  ti i;match i with
  | 0 => rw[Hr,Hr,<- add_div,eq_div_iff w];rg
  | 1 =>
   ta I5 q;rw[Hd,<- Hb,<- Hb,mul_div_assoc',mul_div_assoc',Hr,Hr,<- add_div,eq_div_iff w]
   linear_combination ((y 2:V)*z 0-(y 0:V)*z 2)*m -
    (x 2*(z 0:V)-x 0*(z 2:V))*g-((y 2:V)*x 0-(y 0:V)*x 2)*b
  | 2 => rw[Hr,Hr,<- add_div,eq_div_iff w];rg
 | 2,j,q =>
  v w:((y 0:V)*z 1-(y 1:V)*z 0)≠0:=by
   have:(Xu y z 2:V)≠0:=AB j
   simpa [Xu] using this
  tr ⟨(x 0*(z 1:V)-x 1*(z 0:V))/((y 0:V)*z 1-(y 1:V)*z 0),((y 0:V)*x 1-(y 1:V)*x 0)/((y 0:V)*z 1-(y 1:V)*z 0),?_⟩
  ti i;match i with
  | 0 => rw[Hr,Hr,<- add_div,eq_div_iff w];rg
  | 1 => rw[Hr,Hr,<- add_div,eq_div_iff w];rg
  | 2 =>
   ta I5 q;rw[Hd,<- Hb,<- Hb,mul_div_assoc',mul_div_assoc',Hr,Hr,<- add_div,eq_div_iff w]
   linear_combination ((y 0:V)*z 1-(y 1:V)*z 0)*m -
    (x 0*(z 1:V)-x 1*(z 0:V))*g-((y 0:V)*x 1-(y 1:V)*x 0)*b
def XA (L:Matrix (O 3) (O 3) o):Finset (O 3->o):=by
 classical
 te ((Bw:Finset (O 3 × O 3)).image (λp =>Xu (Fg p.1 (1:o)) (λi=>L.adjugate.transpose p.2 i))).filter (λa=>a≠0)
lemma XB (L:Matrix (O 3) (O 3) o){a:O 3->o}(q:a∈XA L):a≠0:=by
 classical
 unfold XA at q;te (AJ q).2
lemma XC {u x:O 3->o} (y:u≠0) (m:∀ i,x i≠0)
  (z:∑ i:O 3,u i*x i=0) {i j:O 3} (f:i≠j)
  (w:u i=0) (q:u j=0):False:=by
 v d:u 0*x 0+u 1*x 1+u 2*x 2=0:=by simpa [A2] using z
 v p:∀ (b:u 0=0) (g:u 1=0),False:=λb g=>by
  v p:u 2=0:=(mul_eq_zero.mp (by rw[b,g] at d;tl:u 2*x 2=0)).resolve_right (m 2);te y (funext λk=>match k with | 0=>b | 1=>g | 2=>p)
 v g:∀ (b:u 0=0) (p:u 2=0),False:=λb p=>by
  v g:u 1=0:=(mul_eq_zero.mp (by rw[b,p] at d;tl:u 1*x 1=0)).resolve_right (m 1);te y (funext λk=>match k with | 0=>b | 1=>g | 2=>p)
 v b:∀ (g:u 1=0) (p:u 2=0),False:=λg p=>by
  v b:u 0=0:=(mul_eq_zero.mp (by rw[g,p] at d;tl:u 0*x 0=0)).resolve_right (m 0);te y (funext λk=>match k with | 0=>b | 1=>g | 2=>p)
 match i,j,f,w,q with
 | 0,1,_,w,q => te p w q
 | 1,0,_,w,q => te p q w
 | 0,2,_,w,q => te g w q
 | 2,0,_,w,q => te g q w
 | 1,2,_,w,q => te b w q
 | 2,1,_,w,q => te b q w
 | 0,0,f,_,_ | 1,1,f,_,_ | 2,2,f,_,_ => te f rfl
lemma XD {p:U} (g:p.Prime) (y z:O 3->o) (Q:J) (w:0<Q)
  (c:O 3->J) (f:∀ i,X4 p (y i)<=Q^c i)
  (d:∀ i,X4 p (z i)<=Q^c i) (j:O 3) :
  X4 p (Xu y z j)<=Q^((∑ i:O 3,c i)-c j):=by
 v q:∀ a b:O 3,X4 p (y a*z b-y b*z a)<=Q^(c a+c b):=by i2 a b;v x:X4 p (y a*z b)<=Q^(c a+c b):=(by rw[X9 g,Ao w];te GJ (f a) (d b) (X6 p _) (Ag w _).le);v m:X4 p (-(y b*z a))<=Q^(c a+c b):=(by rw[X8,X9 g,Hc (c a) (c b),Ao w];te GJ (f b) (d a) (X6 p _) (Ag w _).le);rw[HU];te (Xa g _ _).trans (GY x m)
 match j with
 | 0 =>
  v k:(∑ i:O 3,c i)-c 0=c 1+c 2:=by sp[A2];rg
  rw[k];te q 1 2
 | 1 =>
  v k:(∑ i:O 3,c i)-c 1=c 2+c 0:=by sp[A2];rg
  rw[k];te q 2 0
 | 2 =>
  v k:(∑ i:O 3,c i)-c 2=c 0+c 1:=by sp[A2]
  rw[k];te q 0 1
lemma XE (y z:O 3->o) (Q:J) (w:0<Q)
  (c:O 3->J) (p:∀ i,|(y i:J)|<=Q^c i)
  (g:∀ i,|(z i:J)|<=Q^c i) (j:O 3) :
  |(Xu y z j:J)|<=2*Q^((∑ i:O 3,c i)-c j):=by
 v q:∀ a b:O 3,|((y a*z b-y b*z a:o):J)|<=2*Q^(c a+c b):=by
  i2 a b;p0;v f:|(y a:J)*(z b:J)|<=Q^(c a+c b):=(by rw[H0,Ao w];te GJ (p a) (g b) (GZ _) (Ag w _).le)
  v d:|(y b:J)*(z a:J)|<=Q^(c a+c b):=by rw[H0,Hc (c a) (c b),Ao w];te GJ (p b) (g a) (GZ _) (Ag w _).le
  calc |(y a:J)*(z b:J) - (y b:J)*(z a:J)| ≤ |(y a:J)*(z b:J)|+|(y b:J)*(z a:J)|:=abs_sub _ _
   _ ≤ Q^(c a+c b)+Q^(c a+c b):=add_le_add f d
   _ = 2*Q^(c a+c b):=by rg
 match j with
 | 0 =>
  v k:(∑ i:O 3,c i)-c 0=c 1+c 2:=by sp[A2];rg
  rw[k];te q 1 2
 | 1 =>
  v k:(∑ i:O 3,c i)-c 1=c 2+c 0:=by sp[A2];rg
  rw[k];te q 2 0
 | 2 =>
  v k:(∑ i:O 3,c i)-c 2=c 0+c 1:=by sp[A2]
  rw[k];te q 0 1
set_option maxHeartbeats 800000 in
theorem XF (L:Matrix (O 3) (O 3) o) (hL:L.det≠0) (q s m:O 3->J) (η:J) (kK:0<η) (kw:∑ i:O 3,(q i+s i+m i)<=-η) :∃ Q0:J,1<Q0 ∧ ∀ (Q:J) (x u y z:O 3->o), Q0<=Q ->(∀ i,x i≠0) ->(∀ i,(L.mulVec x) i≠0) ->Z4 u ->(∑ i:O 3,u i*x i=0) ->(∑ i:O 3,u i*y i=0) ->(∑ i:O 3,u i*z i=0) ->Xu y z≠0 ->(∀ i,|((L.mulVec y) i:J)|<=Q^q i) ->(∀ i,|((L.mulVec z) i:J)|<=Q^q i) ->(∀ i,X4 2 (y i)<=Q^s i) ->(∀ i,X4 2 (z i)<=Q^s i) ->(∀ i,X4 3 (y i)<=Q^m i) ->(∀ i,X4 3 (z i)<=Q^m i) ->(∃ a∈XA L,∑ i:O 3,a i*x i=0) ∨ (η/12)*I Q-I 2/2<=I (Z0 u:J):=by
 let C_A:U:=(∑ i:O 3,∑ j:O 3,(L.adjugate i j).natAbs)+1;v qi:(0:J)<(C_A:J):=Au (D2 _)
 v qp:∀ i j:O 3,|(L.adjugate i j:J)|<=(C_A:J):=λi j=>by
  v h1:(L.adjugate i j).natAbs<=C_A:=by
   v ha:(L.adjugate i j).natAbs<=∑ j':O 3,(L.adjugate i j').natAbs :=Finset.single_le_sum (f:=λj':O 3=>(L.adjugate i j').natAbs)
     (λ_ _=>BK _) (A5 j)
   v hb:∑ j':O 3,(L.adjugate i j').natAbs<=∑ i':O 3,∑ j':O 3,(L.adjugate i' j').natAbs :=Finset.single_le_sum (f:=λi':O 3=>∑ j':O 3,(L.adjugate i' j').natAbs)
     (λ_ _=>BK _) (A5 i)
   te Es (ha.trans hb)
  v qb:((L.adjugate i j).natAbs:J)=|(L.adjugate i j:J)|:=(by rw[<- AW,<- Ap,Ai]);rw[<- qb];tm h1
 let Q0:J:=AK (6*I (4*(C_A:J))/(5*η)+1)
 v kk:(1:J)<4*(C_A:J):=by
  have:(1:J)<=(C_A:J):=by tm D2 _
  tl
 v qw:1<Q0:=DJ (by
  have:0<I (4*(C_A:J)):=Ce kk
  tp)
 tr ⟨Q0,qw,?_⟩;intro Q x u y z qR qY qH qh qO kC kD qW qf qo qG qU qJ qV;v qn:u≠0:=(by ti h0;obtain⟨i,hi⟩:=qh 2 AA;te hi (by rw[h0];s0));v d:1<Q:=GR qw qR
 v g:0<Q:=by tl
 v qc:(3*(C_A:J))*Q^(-(5*η/6))<1:=by
  v kd:6*I (4*(C_A:J))/(5*η)<I Q:=(by v h1:6*I (4*(C_A:J))/(5*η)+1<=I Q:=(by rw[<- Do (6*I (4*(C_A:J))/(5*η)+1)];te AS (CI _) qR);tl)
  v h1:I (4*(C_A:J))<(5*η/6)*I Q:=by
   v qr:=(Ht (show (0:J)<5*η by tp)).mp kd
   tl
  v h2:4*(C_A:J)<Q^(5*η/6):=by
   rw[B0 g,<- BP (show (0:J)<4*(C_A:J) by tp)]
   te FT (by tl)
  v h3:3*(C_A:J)<Q^(5*η/6):=by tl
  rw[Ch g.le,mul_inv_lt_iff₀ (Ag g _)];tl
 v qA:(1:J)<=|(L.det:J)|:=by
  have:(1:U)<=L.det.natAbs:=AD hL
  v qb:(L.det.natAbs:J)=|(L.det:J)|:=(by rw[<- AW,<- Ap,Ai]);rw[<- qb];tm this
 let w:O 3->o:=L.adjugate.transpose.mulVec u
 v qE:w≠0:=by
  ti ky
  v h1:L.transpose.mulVec w=0:=by rw[ky,Dx]
  v h2:L.transpose*L.adjugate.transpose=L.det•1:=(by rw[<- FF,BZ,FA,FG]);v h3:L.transpose.mulVec w=L.det•u:=(by dsimp only [w];rw[Ba,h2,Cs,By]);rw[h3] at h1;ta qn;ext i;v hi:=congrFun h1 i;simp only [Bp,I1,Bz] at hi;te (mul_eq_zero.mp hi).resolve_left hL
 v kj:∑ i:O 3,w i*(L.mulVec x) i=0:=by
  v h1:∑ i:O 3,w i*(L.mulVec x) i=∑ j:O 3,u j*((L.adjugate*L).mulVec x) j:=(by sp[w,Matrix.mulVec,dotProduct,Db,A2];rg);rw[h1,BZ,Cs,By];so[Bp,I1]
  calc ∑ j:O 3,u j*(L.det*x j) = L.det*∑ j:O 3,u j*x j:=by
          rw[Al];ta A3 rfl;intro j _;rg
   _ = 0:=by rw[qO,Hg]
 v ki:∃ j:O 3,w j≠0:=(by bk h;push_neg at h;te qE (funext h));v qX:∃ j:O 3,u j≠0:=(by bk h;push_neg at h;te qn (funext h))
 v q4:∀ (v:O 3->o) (c:O 3->J),(∃ j,v j≠0) ->∃ qC:O 3,v qC≠0∧∀ j,v j≠0->c j<=c qC:=by
  i3 v c hv
  classical
  let S:=Finset.univ.filter (λj:O 3=>v j≠0);v kn:S.Nonempty:=(by obtain⟨j,hj⟩:=hv;te ⟨j,AT ⟨A5 j,hj⟩⟩);obtain⟨qC,k9,qM⟩:=Fe S c kn;te ⟨qC,(AJ k9).2,λj hj =>qM j (AT ⟨A5 j,hj⟩)⟩
 obtain⟨b,k0,q1⟩:=q4 w q ki;obtain⟨j2,qS,q8⟩:=q4 u s qX;obtain⟨j3,kf,q9⟩:=q4 u m qX;bc ke:η/6<=η+q b+s j2+m j3
 ·
  right;obtain⟨k,kx,ka⟩:=Xy qh kC kD qW;v ks:Xu (L.mulVec y) (L.mulVec z)=λi=>k*w i:=(by rw[Xx,ka];ext i;dsimp only [w];so[Matrix.mulVec,dotProduct,Al];ta A3 rfl;intro j _;rg)
  v qy:(0:J)<(Z0 u:J):=by
   have:0<Z0 u:=by v kr:0<(u j2).natAbs:=AD qS;te GR kr (Finset.le_sup (f:=λi=>(u i).natAbs) (A5 j2))
   te Au this
  v kc:|(k:J)|<=2*Q^((∑ i:O 3,q i)-q b):=by
   v kE:(1:J)<=|(w b:J)|:=by
    have:(1:U)<=(w b).natAbs:=AD k0
    v qb:((w b).natAbs:J)=|(w b:J)|:=(by rw[<- AW,<- Ap,Ai]);rw[<- qb];tm this
   calc |(k:J)| ≤ |(k:J)| * |(w b:J)|:=HN (GZ _) kE
    _ = |((k*w b:o):J)|:=by rw[B4,H0]
    _ = |(Xu (L.mulVec y) (L.mulVec z) b:J)|:=by rw[<- congrFun ks b]
    _ ≤ 2*Q^((∑ i:O 3,q i) - q b):=XE _ _ Q g q qf qo b
  v qt:∀ (p:U) (hp:p.Prime) (c:O 3->J) (j:O 3),u j≠0->(∀ i,X4 p (y i)<=Q^c i)->(∀ i,X4 p (z i)<=Q^c i) ->X4 p k<=(Z0 u:J)*Q^((∑ i:O 3,c i)-c j):=by
   intro p hp c j qx hyp kF;v h1:(1:J)/(Z0 u:J)<=X4 p (u j):=(by v kh:|(u j:J)|<=(Z0 u:J):=(by v qb:((u j).natAbs:J)=|(u j:J)|:=(by rw[<- AW,<- Ap,Ai]);rw[<- qb];tm Finset.le_sup (f:=λi=>(u i).natAbs) (A5 j));v k2:(0:J) < |(u j:J)|:=abs_pos.mpr (AB qx);te (one_div_le_one_div qy k2).mpr kh |>.trans (Xd hp qx))
   v qr:X4 p k*(1/(Z0 u:J))<=Q^((∑ i:O 3,c i)-c j):=by
    calc X4 p k*(1/(Z0 u:J)) ≤ X4 p k*X4 p (u j):=GH h1 (X6 p _)
     _ = X4 p (k*u j):=(X9 hp k (u j)).symm
     _ = X4 p (Xu y z j):=by rw[<- congrFun ka j]
     _ ≤ Q^((∑ i:O 3,c i) - c j):=XD hp y z Q g c hyp kF j
   rw[mul_one_div,H8 qy] at qr;tl
  v kG:=qt 2 AA s j2 qS qG qU;v kv:=qt 3 At m j3 kf qJ qV;v n:(1:J)<=|(k:J)| * X4 2 k*X4 3 k:=Xc k kx
  v r:|(k:J)| * X4 2 k*X4 3 k<=2*(Z0 u:J)^2*Q^(-(η/6)):=by
   v k1:((∑ i:O 3,q i)-q b)+((∑ i:O 3,s i)-s j2) +((∑ i:O 3,m i)-m j3)<=-(η/6):=by
    v kt:(∑ i:O 3,q i)+(∑ i:O 3,s i)+(∑ i:O 3,m i) =∑ i:O 3,(q i+s i+m i):=by simp_rw [Av]
    tl
   calc |(k:J)| * X4 2 k*X4 3 k ≤ (2*Q^((∑ i:O 3,q i) - q b)) *((Z0 u:J)*Q^((∑ i:O 3,s i)-s j2)) *((Z0 u:J)*Q^((∑ i:O 3,m i)-m j3)):=by
           ta GJ _ kv (X6 3 k) (by tp);te GJ kc kG (X6 2 k) (by tp)
    _ = 2*(Z0 u:J)^2 *(Q^((∑ i:O 3,q i)-q b) *Q^((∑ i:O 3,s i)-s j2) *Q^((∑ i:O 3,m i)-m j3)):=by rg
    _ = 2*(Z0 u:J)^2 *Q^(((∑ i:O 3,q i)-q b)+((∑ i:O 3,s i)-s j2) +((∑ i:O 3,m i)-m j3)):=by rw[<- Ao g,<- Ao g]
    _ ≤ 2*(Z0 u:J)^2*Q^(-(η/6)):=by ta GH _ (by tp);te A1 d.le k1
  v qz:0<=I (2*(Z0 u:J)^2*Q^(-(η/6))):=(by rw[<- GA];te AS zero_lt_one (n.trans r));rw[Cr (by tp) (by tp),Cr (by tp) (by tp),Bt,Fc g] at qz;push_cast at qz;tl
 ·
  push_neg at ke
  v qD:q b+s j2+m j3 < -(5*η/6):=by tl
  v ql:∀ (j:O 3),(∀ i≠j,y i=0)->(∀ i≠j,z i=0)->False:=(by i3 j k8 kA;ta qW;ext i;fc j <;> fc i <;>sp[Xu,k8,kA]);bc q7:∀ j:O 3,u j≠0
  ·bc l:∀ k:O 3,w k≠0
   ·
    exfalso
    v k8:∀ i:O 3,y i=0:=by
     ti i;bk qs;v q6:L.det*y i=∑ a:O 3,L.adjugate i a*(L.mulVec y) a:=(by v h1:=congrFun (by rw[Ba,BZ,Cs,By]:L.adjugate.mulVec (L.mulVec y)=L.det•y) i;simpa [Matrix.mulVec,dotProduct] using h1.symm)
     v qd:|(y i:J)|<=(3*(C_A:J))*Q^q b:=by
      calc |(y i:J)| ≤ |(L.det:J)| * |(y i:J)|:=HO (GZ _) qA
       _ = |((L.det*y i:o):J)|:=by rw[B4,H0]
       _ = |∑ a:O 3,(L.adjugate i a:J)*((L.mulVec y) a:J)|:=by rw[q6,D3];simp_rw [B4]
       _ ≤ ∑ a:O 3,|(L.adjugate i a:J)*((L.mulVec y) a:J)| :=AI _ _
       _ ≤ ∑ _a:O 3,(C_A:J)*Q^q b:=by
              ta Ah;intro a _;rw[H0]
              te GJ (qp i a)
               ((qf a).trans (A1 d.le (q1 a (l a))))
               (GZ _) qi.le
       _ = (3*(C_A:J))*Q^q b:=by sp[A2];rg
     v h2:X4 2 (y i)<=Q^s j2 :=(qG i).trans (A1 d.le (q8 i (q7 i)));v h3:X4 3 (y i)<=Q^m j3 :=(qJ i).trans (A1 d.le (q9 i (q7 i)));v n:=Xc (y i) qs
     v r:|(y i:J)| * X4 2 (y i)*X4 3 (y i)<1:=by
      calc |(y i:J)| * X4 2 (y i)*X4 3 (y i) ≤ ((3*(C_A:J))*Q^q b)*Q^s j2*Q^m j3:=by
              ta GJ _ h3 (X6 3 _) (by tp);te GJ qd h2 (X6 2 _) (by tp)
       _ = (3*(C_A:J))*Q^(q b+s j2+m j3):=by rw[Hb,Hb,<- Ao g,<- Ao g];rg
       _ ≤ (3*(C_A:J))*Q^(-(5*η/6)):=by ta GH _ (by tp);te A1 d.le qD.le
       _ < 1:=qc
     tl
    ta qW;ext i;fc i <;> sp[Xu,k8]
   ·
    exfalso
    push_neg at l
    obtain⟨k,qQ⟩:=l
    v qu:∀ (v:O 3->o),(∀ a,|((L.mulVec v) a:J)|<=Q^q a) ->(∀ i,X4 2 (v i)<=Q^s i) ->(∀ i,X4 3 (v i)<=Q^m i) ->∀ a≠k,(L.mulVec v) a=0:=by
     intro v qg qL qI a qP;bk qs;v k4:w a≠0:=λh0=>XC qE qH kj qP h0 qQ;v qd:|((L.mulVec v) a:J)|<=Q^q b :=(qg a).trans (A1 d.le (q1 a k4))
     v k6:∀ (p:U) (hp:p.Prime) (c:O 3->J) (jp:O 3),(∀ i,u i≠0->c i<=c jp)->(∀ i,X4 p (v i)<=Q^c i) ->X4 p ((L.mulVec v) a)<=Q^c jp:=by
      intro p hp c jp kb kB;so[Matrix.mulVec,dotProduct];tr Xb hp _ _ (Q^c jp) (Ag g _).le ?_;intro i _;rw[X9 hp]
      calc X4 p (L a i)*X4 p (v i) ≤ 1*X4 p (v i):=GI (X7 hp.one_le _) (X6 p _)
       _ = X4 p (v i):=Hf _
       _ ≤ Q^c i:=kB i
       _ ≤ Q^c jp:=A1 d.le (kb i (q7 i))
     v h2:=k6 2 AA s j2 q8 qL;v h3:=k6 3 At m j3 q9 qI;v n:=Xc ((L.mulVec v) a) qs
     v r:|((L.mulVec v) a:J)| * X4 2 ((L.mulVec v) a)*X4 3 ((L.mulVec v) a)<1:=by
      calc |((L.mulVec v) a:J)| * X4 2 ((L.mulVec v) a)*X4 3 ((L.mulVec v) a) ≤ Q^q b*Q^s j2*Q^m j3:=by
              ta GJ _ h3 (X6 3 _) (by tp);te GJ qd h2 (X6 2 _) (by tp)
       _ = Q^(q b+s j2+m j3):=by rw[<- Ao g,<- Ao g]
       _ < Q^(0:J):=Real.rpow_lt_rpow_of_exponent_lt d (by tl)
       _ = 1:=E1 _
     tl
    v kp:=qu y qf qG qJ;v kq:=qu z qo qU qV;v qZ:Xu (L.mulVec y) (L.mulVec z)=0:=(by ext i;fc k <;> fc i <;> sp[Xu,kp,kq]);rw[Xx] at qZ;v qr:L.transpose.mulVec (L.adjugate.transpose.mulVec (Xu y z))=0:=(by rw[qZ,Dx]);v h2:L.transpose*L.adjugate.transpose=L.det•1:=(by rw[<- FF,BZ,FA,FG]);rw[Ba,h2,Cs,By] at qr;ta qW;ext i;v hi:=congrFun qr i;simp only [Bp,I1,Bz] at hi;te (mul_eq_zero.mp hi).resolve_left hL
  ·
   push_neg at q7
   obtain⟨j,qx⟩:=q7;bc l:∀ k:O 3,w k≠0
   ·
    exfalso
    v q3:∀ (v:O 3->o),(∀ a,|((L.mulVec v) a:J)|<=Q^q a) ->(∀ i,X4 2 (v i)<=Q^s i) ->(∀ i,X4 3 (v i)<=Q^m i) ->∀ i≠j,v i=0:=by
     intro v qg qL qI i qk;bk qs;v qK:u i≠0:=λh0=>XC qn qY qO qk h0 qx;v q6:L.det*v i=∑ a:O 3,L.adjugate i a*(L.mulVec v) a:=(by v h1:=congrFun (by rw[Ba,BZ,Cs,By]:L.adjugate.mulVec (L.mulVec v)=L.det•v) i;simpa [Matrix.mulVec,dotProduct] using h1.symm)
     v qd:|(v i:J)|<=(3*(C_A:J))*Q^q b:=by
      calc |(v i:J)| ≤ |(L.det:J)| * |(v i:J)|:=HO (GZ _) qA
       _ = |((L.det*v i:o):J)|:=by rw[B4,H0]
       _ = |∑ a:O 3,(L.adjugate i a:J)*((L.mulVec v) a:J)|:=by rw[q6,D3];simp_rw [B4]
       _ ≤ ∑ a:O 3,|(L.adjugate i a:J)*((L.mulVec v) a:J)| :=AI _ _
       _ ≤ ∑ _a:O 3,(C_A:J)*Q^q b:=by
              ta Ah;intro a _;rw[H0]
              te GJ (qp i a)
               ((qg a).trans (A1 d.le (q1 a (l a))))
               (GZ _) qi.le
       _ = (3*(C_A:J))*Q^q b:=by sp[A2];rg
     v h2:X4 2 (v i)<=Q^s j2 :=(qL i).trans (A1 d.le (q8 i qK));v h3:X4 3 (v i)<=Q^m j3 :=(qI i).trans (A1 d.le (q9 i qK));v n:=Xc (v i) qs
     v r:|(v i:J)| * X4 2 (v i)*X4 3 (v i)<1:=by
      calc |(v i:J)| * X4 2 (v i)*X4 3 (v i) ≤ ((3*(C_A:J))*Q^q b)*Q^s j2*Q^m j3:=by
              ta GJ _ h3 (X6 3 _) (by tp);te GJ qd h2 (X6 2 _) (by tp)
       _ = (3*(C_A:J))*Q^(q b+s j2+m j3):=by rw[Hb,Hb,<- Ao g,<- Ao g];rg
       _ ≤ (3*(C_A:J))*Q^(-(5*η/6)):=by ta GH _ (by tp);te A1 d.le qD.le
       _ < 1:=qc
     tl
    te ql j (q3 y qf qG qJ) (q3 z qo qU qV)
   ·
    push_neg at l
    obtain⟨k,qQ⟩:=l;let rk:O 3->o:=λi=>L.adjugate.transpose k i;let qe:O 3->o:=Xu (Fg j (1:o)) rk;bc qT:qe≠0
    ·
     left
     v k3:qe∈XA L:=by
      classical
      unfold XA;rw[Bx,Da];te ⟨⟨(j,k),A5 _,rfl⟩,qT⟩
     v ku:∑ i:O 3,u i*(Fg j (1:o):O 3->o) i=0:=by
      rw[Ac j]
      ·sp[qx]
      ·intro i _ qk;sp[Dq qk]
      ·ti h;te HR (A5 j) h
     v kz:∑ i:O 3,u i*rk i=0:=by
      have:∑ i:O 3,u i*rk i=w k:=by dsimp only [w,rk,Matrix.mulVec,dotProduct];te A3 rfl (λi _=>Ha _ _)
      rw[this,qQ]
     obtain⟨k5,_,kg⟩:=Xy qh ku kz qT;tr ⟨qe,k3,?_⟩
     calc ∑ i:O 3,qe i*x i = ∑ i:O 3,(k5*u i)*x i:=by
             ta A3 rfl;intro i _;dsimp only [qe];rw[congrFun kg i]
      _ = k5*∑ i:O 3,u i*x i:=by rw[Al];ta A3 rfl;intro i _;rg
      _ = 0:=by rw[qO,Hg]
    ·
     exfalso
     push_neg at qT
     v km:∀ i≠j,L.adjugate i k=0:=by
      i2 i qk;v qj:∀ t:O 3,Xu (Fg j (1:o)) rk t=0:=λt=>congrFun qT t;fc j <;> fc i
      all_goals try te HR rfl qk
      ·have:=qj 2;simpa [Xu,rk] using this
      ·have:=qj 1;simpa [Xu,rk] using this
      ·have:=qj 2;simpa [Xu,rk] using this
      ·have:=qj 0;simpa [Xu,rk] using this
      ·have:=qj 1;simpa [Xu,rk] using this
      ·have:=qj 0;simpa [Xu,rk] using this
     v q3:∀ (v:O 3->o),(∀ a,|((L.mulVec v) a:J)|<=Q^q a) ->(∀ i,X4 2 (v i)<=Q^s i) ->(∀ i,X4 3 (v i)<=Q^m i) ->∀ i≠j,v i=0:=by
      intro v qg qL qI i qk;bk qs;v qK:u i≠0:=λh0=>XC qn qY qO qk h0 qx;v q6:L.det*v i=∑ a:O 3,L.adjugate i a*(L.mulVec v) a:=(by v h1:=congrFun (by rw[Ba,BZ,Cs,By]:L.adjugate.mulVec (L.mulVec v)=L.det•v) i;simpa [Matrix.mulVec,dotProduct] using h1.symm)
      v qd:|(v i:J)|<=(3*(C_A:J))*Q^q b:=by
       calc |(v i:J)| ≤ |(L.det:J)| * |(v i:J)|:=HO (GZ _) qA
        _ = |((L.det*v i:o):J)|:=by rw[B4,H0]
        _ = |∑ a:O 3,(L.adjugate i a:J)*((L.mulVec v) a:J)|:=by rw[q6,D3];simp_rw [B4]
        _ ≤ ∑ a:O 3,|(L.adjugate i a:J)*((L.mulVec v) a:J)| :=AI _ _
        _ ≤ ∑ _a:O 3,(C_A:J)*Q^q b:=by
               ta Ah;intro a _;bc qP:a=k
               ·subst qP;rw[km i qk];s0;tp
               ·v k4:w a≠0:=λh0=>XC qE qH kj qP h0 qQ;rw[H0]
                te GJ (qp i a)
                 ((qg a).trans (A1 d.le (q1 a k4)))
                 (GZ _) qi.le
        _ = (3*(C_A:J))*Q^q b:=by sp[A2];rg
      v h2:X4 2 (v i)<=Q^s j2 :=(qL i).trans (A1 d.le (q8 i qK));v h3:X4 3 (v i)<=Q^m j3 :=(qI i).trans (A1 d.le (q9 i qK));v n:=Xc (v i) qs
      v r:|(v i:J)| * X4 2 (v i)*X4 3 (v i)<1:=by
       calc |(v i:J)| * X4 2 (v i)*X4 3 (v i) ≤ ((3*(C_A:J))*Q^q b)*Q^s j2*Q^m j3:=by
               ta GJ _ h3 (X6 3 _) (by tp);te GJ qd h2 (X6 2 _) (by tp)
        _ = (3*(C_A:J))*Q^(q b+s j2+m j3):=by rw[Hb,Hb,<- Ao g,<- Ao g];rg
        _ ≤ (3*(C_A:J))*Q^(-(5*η/6)):=by ta GH _ (by tp);te A1 d.le qD.le
        _ < 1:=qc
      tl
     te ql j (q3 y qf qG qJ) (q3 z qo qU qV)
end
section
open BigOperators Matrix MeasureTheory
def XG (a b:O 3->J):O 3->J :=![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
lemma XH (a b:O 3->J):∑ i:O 3,XG a b i*a i=0:=by sp[XG,A2];rg
lemma XI (a b:O 3->J):∑ i:O 3,XG a b i*b i=0:=by sp[XG,A2];rg
lemma XJ (a b:O 3->J) :∑ i:O 3,(XG a b i)^2 = (∑ i:O 3,(a i)^2)*(∑ i:O 3,(b i)^2) - (∑ i:O 3,a i*b i)^2:=by sp[XG,A2];rg
lemma XK {a b:O 3->J}(p:a≠0)(g:∀ c:J,b≠c•a):XG a b≠0:=by ti k;v z:a 1*b 2=a 2*b 1:=sub_eq_zero.mp (by simpa [XG] using congr_fun k 0);v d:a 2*b 0=a 0*b 2:=sub_eq_zero.mp (by simpa [XG] using congr_fun k 1);v f:a 0*b 1=a 1*b 0:=sub_eq_zero.mp (by simpa [XG] using congr_fun k 2);v w:∃ i:O 3,a i≠0:=(by bk q;push_neg at q;te p (funext q));rcases w with ⟨i,hi⟩;ta g (b i/a i);ext j;so[Bp,I1];fc i <;> fc j <;> simp at hi ⊢ <;> field_simp [hi] <;> tl
lemma XL (T_:Matrix (O 3) (O 3) J)(hT:T_.det≠0)(r:J)(hr:0<r)(q6:∀ z:O 3->o,z≠0->∃ i:O 3,r<=|(T_.mulVec (λj=>(z j:J))) i|) :r^3<=|T_.det|:=by
 bk q9
 push_neg at q9
 let b:=Pi.basisFun J (O 3);let L0:Submodule o (O 3->J):=CY o (Set.range b);let L:AddSubgroup (O 3->J):=L0.toAddSubgroup;let F:=ZSpan.fundamentalDomain b;v c:IsAddFundamentalDomain L F volume:=ZSpan.isAddFundamentalDomain b volume
 v q0:volume F=1:=by
  rw[ZSpan.volume_fundamentalDomain]
  v q2:(BJ b).det=1:=by
   have:BJ b=(1:Matrix (O 3) (O 3) J):=by ext i j;sp[b,G8,EA,Gi,eq_comm]
   rw[this,Go]
  sp[q2]
 let f:(O 3->J) →ₗ[J] (O 3->J):=Matrix.toLin' T_;let d:Set (O 3->J):=Set.pi Set.univ (λ_:O 3=>Set.Ioo (-r) r);let S:Set (O 3->J):=f ⁻¹' d
 v m:∀ x∈S,-x∈S:=by
  intro x t i _;v hi:=t i (GB i);simp only [GG] at hi ⊢
  v q3:f (-x) i=-(f x i):=by rw[map_neg];rfl
  rw[q3];l0 <;> tl
 v u:Convex J S:=(by v q:Convex J d:=convex_pi (λ_ _=>convex_Ioo (-r) r);te q.linear_preimage f);v g:volume d=ENNReal.ofReal ((2*r)^3):=(by change (Measure.pi λ_:O 3=>(volume:Measure J)) (Set.univ.pi _)=_;rw[Measure.pi_pi];simp only [Real.volume_Ioo,sub_neg_eq_add,<- two_mul,G6,Cm,BM];rw[<- ENNReal.ofReal_pow (by tp)]);v k:LinearMap.det f=T_.det:=LinearMap.det_toLin' T_;v a:volume S=ENNReal.ofReal (|T_.det|⁻¹*(2*r)^3):=(by rw[Measure.addHaar_preimage_linearMap volume (by rw[k];te hT) d,k,g,abs_inv,<- ENNReal.ofReal_mul (by tp)])
 v y:volume F*2^BR J (O 3->J)<volume S:=by
  rw[q0,Hf,Module.finrank_pi,BM,a]
  v q4:(2:ENNReal)^3=ENNReal.ofReal 8:=by nn
  rw[q4];ta ENNReal.ofReal_lt_ofReal_iff (by tp) |>.mpr;v p:0 < |T_.det|:=abs_pos.mpr hT;rw[inv_mul_eq_div,Hs p];tn
 haveI:Countable L:=by
  v q1:Function.Surjective (λz:O 3->o =>(⟨∑ i:O 3,z i•b i,Submodule.sum_mem _ (λi _=>Submodule.smul_mem _ _ (Cy (Set.mem_range_self i)))⟩:L)):=by
   rintro ⟨x,t⟩
   change x∈L0 at t;rw[DW] at t;rcases t with ⟨z,hz⟩;te ⟨z,Subtype.ext hz⟩
  te q1.countable
 obtain⟨⟨x,s⟩,hxne,hxS⟩ :=exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure (L:=L) c m u y;v n:∃ z:O 3->o,x=λj=>(z j:J):=(by change x∈L0 at s;rw[DW] at s;rcases s with ⟨z,hz⟩;tr ⟨z,?_⟩;ext j;rw[<- hz];sp[b,G8,Gi]);rcases n with ⟨z,rfl⟩;v l:z≠0:=(by ti h0;ta hxne;ext j;sp[h0]);obtain⟨i,hi⟩:=q6 z l;v w:=hxS i (GB i);simp only [GG] at w;v q8:f (λj=>(z j:J)) i=(T_.mulVec (λj=>(z j:J))) i:=rfl;rw[q8] at w
 have:|(T_.mulVec (λj=>(z j:J))) i|<r:=abs_lt.mpr w
 tl
def XM (M:Matrix (O 3) (O 3) J)(z:O 3->o):J :=max |(M.mulVec (λj=>(z j:J))) 0|
 (max |(M.mulVec (λj=>(z j:J))) 1| |(M.mulVec (λj=>(z j:J))) 2|)
lemma XN (M:Matrix (O 3) (O 3) J)(z:O 3->o) :0<=XM M z:=GQ (GZ _) (GU _ _)
lemma XO (M:Matrix (O 3) (O 3) J)(z:O 3->o)(i:O 3) : |(M.mulVec (λj=>(z j:J))) i|<=XM M z:=by
 fc i
 ·te GU _ _
 ·te GQ (GU _ _) (GV _ _)
 ·te GQ (GV _ _) (GV _ _)
lemma XP (M:Matrix (O 3) (O 3) J)(z:O 3->o) :∃ i:O 3,|(M.mulVec (λj=>(z j:J))) i|=XM M z:=by
 unfold XM;rcases max_choice |(M.mulVec (λj=>(z j:J))) 1| |(M.mulVec (λj=>(z j:J))) 2| with h12 | h12
 ·rw[h12];rcases max_choice |(M.mulVec (λj=>(z j:J))) 0| |(M.mulVec (λj=>(z j:J))) 1| with h01 | h01
  ·te ⟨0,h01.symm⟩
  ·te ⟨1,h01.symm⟩
 ·rw[h12];rcases max_choice |(M.mulVec (λj=>(z j:J))) 0| |(M.mulVec (λj=>(z j:J))) 2| with h02 | h02
  ·te ⟨0,h02.symm⟩
  ·te ⟨2,h02.symm⟩
lemma XQ {M:Matrix (O 3) (O 3) J}(g:M.det≠0){z:O 3->o}(f:z≠0):0<XM M z:=by
 v w:M.mulVec (λj=>(z j:J))≠0:=by
  ti d;v k:M⁻¹*M=1:=DQ M (isUnit_iff_ne_zero.mpr g)
  v p:(λj=>(z j:J))=0:=by
   have:=congr_arg (M⁻¹.mulVec) d
   rw[Ba,k,By,Dx] at this;te this
  ta f;ext j
  have:=congr_fun p j
  simp only [Bz] at this;tm this
 obtain⟨i,b⟩:∃ i:O 3,(M.mulVec (λj=>(z j:J))) i≠0:=by bk q;push_neg at q;te w (funext q)
 te GR (abs_pos.mpr b) (XO M z i)
lemma XR {M:Matrix (O 3) (O 3) J}(x:M.det≠0)(R:J) :{z:O 3->o | XM M z<=R}.Finite:=by
 let C:J:=∑ i:O 3,∑ j:O 3,|(M⁻¹) i j|
 let B:o:=CP (C*max R 0)+1
 v w:{z:O 3->o | XM M z<=R} ⊆
   Set.pi Set.univ (λ_:O 3=>Set.Icc (-B) B):=by
  intro z m i _;v p:M⁻¹*M=1:=DQ M (isUnit_iff_ne_zero.mpr x);v q:(z i:J)=(M⁻¹.mulVec (M.mulVec (λj=>(z j:J)))) i:=(by rw[Ba,p,By]);v g:0<=max R 0:=GV _ _
  v b:|(z i:J)|<=C*max R 0:=by
   rw[q,Matrix.mulVec,dotProduct]
   calc |∑ j:O 3,M⁻¹ i j*(M.mulVec (λk => (z k:J))) j| ≤ ∑ j:O 3,|M⁻¹ i j*(M.mulVec (λk => (z k:J))) j|:=AI _ _
    _ = ∑ j:O 3,|M⁻¹ i j| * |(M.mulVec (λk => (z k:J))) j|:=by so[H0]
    _ ≤ ∑ j:O 3,|M⁻¹ i j| * max R 0:=by ta Ah;intro j _;ta GH _ (GZ _);te GQ (XO M z j) (GQ m (GU _ _))
    _ = (∑ j:O 3,|M⁻¹ i j|)*max R 0:=(BI _ _ _).symm
    _ ≤ C*max R 0:=by
          ta GI _ g
          te Finset.single_le_sum (f:=λi'=>∑ j,|M⁻¹ i' j|)
           (λ_ _=>Eo (λ_ _=>GZ _)) (A5 i)
  v y:|(z i:J)|<=(B:J):=by
   v d:C*max R 0<=(CP (C*max R 0):J):=EC _
   have:(CP (C*max R 0):J)<=(B:J):=by so[B,Int.cast_add,Fq];tl
   tl
  v hB':|z i|<=B:=by tm y
  te abs_le.mp hB'
 te (Set.Finite.pi (λ_=>Set.finite_Icc (-B) B)).subset w
lemma XS {M:Matrix (O 3) (O 3) J}(g:M.det≠0){S:Set (O 3->o)}(b:S.Nonempty) :∃ v∈S,∀ z∈S,XM M v<=XM M z:=by
 rcases b with ⟨v0,hv0⟩;let T_:Set (O 3->o):=S ∩ {z | XM M z<=XM M v0};v q:T_.Finite:=(XR g (XM M v0)).subset Set.inter_subset_right
 v p:T_.Nonempty:=⟨v0,⟨hv0,by s0⟩⟩
 obtain⟨v,k,w⟩:=q.toFinset.exists_min_image (XM M) (by
  rcases p with ⟨x,hx⟩;te ⟨x,q.mem_toFinset.mpr hx⟩)
 rw[Set.Finite.mem_toFinset] at k;tr ⟨v,k.1,λz hz=>?_⟩;bc j:XM M z<=XM M v0
 ·te w z (q.mem_toFinset.mpr ⟨hz,j⟩)
 ·push_neg at j
  te GQ k.2 (GT j)
set_option maxHeartbeats 800000 in
theorem XT (M:Matrix (O 3) (O 3) J) (hM:M.det≠0) :∃ (f t v3:O 3->o) (q k p:J), 0<q∧q<=k∧k<=p ∧ f≠0 ∧ (∀ c:J,(λj=>(t j:J))≠c•(λj=>(f j:J))) ∧ (∀ s c2:J,(λj=>(v3 j:J)) ≠ s•(λj=>(f j:J))+c2•(λj=>(t j:J))) ∧ XM M f=q ∧ XM M t=k ∧ XM M v3=p ∧ (∀ z:O 3->o,z≠0->q<=XM M z) ∧ (∀ z:O 3->o,(∀ c:J,(λj=>(z j:J))≠c•(λj=>(f j:J))) ->k<=XM M z) ∧ (∀ z:O 3->o,(∀ s c2:J,(λj=>(z j:J)) ≠ s•(λj=>(f j:J))+c2•(λj=>(t j:J))) ->p<=XM M z) ∧ q*k*p<=6*|M.det|:=by
 v k3:{z:O 3->o | z≠0}.Nonempty :=⟨![1,0,0],by ti h;simpa using congr_fun h 0⟩
 obtain⟨f,qg,qa⟩:=XS hM k3
 v qT:{z:O 3->o | ∀ c:J,(λj=>(z j:J))≠c•(λj=>(f j:J))}.Nonempty:=by
  bk qj;rw[ED] at qj
  v qp:∀ z:O 3->o,∃ c:J,(λj=>(z j:J))=c•(λj=>(f j:J)):=by
   ti z;bk h
   push_neg at h
   have:z∈({z:O 3->o | ∀ c:J,(λj=>(z j:J))≠c•(λj=>(f j:J))}:Set _):=h
   rw[qj] at this;te this
  obtain⟨c0,kd⟩:=qp ![1,0,0];obtain⟨s,kb⟩:=qp ![0,1,0];v k2:=congr_fun kd 0;v kr:=congr_fun kd 1;v kq:=congr_fun kb 0;v k5:=congr_fun kb 1;simp only [AF,B6,Bp,I1,Fq,Ed] at k2 kr kq k5
  v ky:(f 0:J)≠0:=by ti h;rw[h,Hg] at k2;norm_num at k2
  v qX:s=0:=by tn
  rw[qX,Hh] at k5;norm_num at k5
 obtain⟨t,a,q9⟩:=XS hM qT
 let S3:Set (O 3->o):={z | ∀ s c2:J,(λj=>(z j:J)) ≠
  s•(λj=>(f j:J))+c2•(λj=>(t j:J))}
 v k7:S3.Nonempty:=by
  bk qj;rw[ED] at qj
  v qp:∀ z:O 3->o,∃ s c2:J,(λj=>(z j:J)) =s•(λj=>(f j:J))+c2•(λj=>(t j:J)):=by
   ti z;bk h;push_neg at h
   have:z∈S3:=h
   rw[qj] at this;te this
  let u:=XG (λj=>(f j:J)) (λj=>(t j:J));v qM:(λj=>(f j:J))≠0:=(by ti h;ta qg;ext j;v hj:=congr_fun h j;simp only [Bz] at hj;tm hj);v k8:u≠0:=XK qM a
  v qh:∀ z:O 3->o,∑ i:O 3,u i*(z i:J)=0:=by
   ti z;obtain⟨s,c2,hc⟩:=qp z;v h1:=XH (λj=>(f j:J)) (λj=>(t j:J));v h2:=XI (λj=>(f j:J)) (λj=>(t j:J))
   calc ∑ i:O 3,u i*(z i:J) = ∑ i:O 3,u i*(s*(f i:J)+c2*(t i:J)):=by
            congr 1;ext i;rw[congr_fun hc i];s0
    _ = s*(∑ i:O 3,u i*(f i:J))+c2*(∑ i:O 3,u i*(t i:J)):=by sp[A2];rg
    _ = 0:=by rw[h1,h2];rg
  ta k8;ext i;fc i
  ·have:=qh ![1,0,0];simp[A2] at this;te this
  ·have:=qh ![0,1,0];simp[A2] at this;te this
  ·have:=qh ![0,0,1];simp[A2] at this;te this
 obtain⟨v3,qn,qo⟩:=XS hM k7;let q:=XM M f;let k:=XM M t;let p:=XM M v3;v b:0<q:=XQ hM qg;v k4:t≠0:=(by ti h0;te a 0 (by ext j;sp[h0]));v qc:∀ c:J,(λj=>(v3 j:J))≠c•(λj=>(f j:J)):=(by i2 c hc;te qn c 0 (by sp[hc]));v qw:q<=k:=qa t k4;v qu:k<=p:=q9 v3 qc;v g:0<k:=GR b qw;v n:0<p:=GR g qu;let d:O 3->J:=M.mulVec (λj=>(f j:J));let w2:O 3->J:=M.mulVec (λj=>(t j:J))
 v qx:d≠0:=by
  ti h0
  have:q=0:=by unfold q XM;simp[d] at h0;sp[h0]
  tl
 v qP:∀ c:J,w2≠c•d:=by
  i2 c hc;ta a c;v kf:M⁻¹*M=1:=DQ M (isUnit_iff_ne_zero.mpr hM)
  have:=congr_arg (M⁻¹.mulVec) hc
  simp only [d,w2,Ei,Ba,kf,By] at this;te this
 let n1:J:=Cx (∑ i:O 3,(d i)^2)
 v q5:0<∑ i:O 3,(d i)^2:=by
  obtain⟨i,hi⟩:∃ i,d i≠0:=by bk h;push_neg at h;te qx (funext h)
  calc (0:J) < (d i)^2:=Ib hi
   _ ≤ ∑ j:O 3,(d j)^2:=AU (λ_ _ => Hz _) (A5 i)
 v qQ:0<n1:=G9 q5;let q1:O 3->J:=λi=>d i/n1;let r:O 3->J:=XG d w2;v qK:r≠0:=XK qx qP;let n3:J:=Cx (∑ i:O 3,(r i)^2)
 v q6:0<∑ i:O 3,(r i)^2:=by
  obtain⟨i,hi⟩:∃ i,r i≠0:=by bk h;push_neg at h;te qK (funext h)
  calc (0:J) < (r i)^2:=Ib hi
   _ ≤ ∑ j:O 3,(r j)^2:=AU (λ_ _ => Hz _) (A5 i)
 v qN:0<n3:=G9 q6;let q3:O 3->J:=λi=>r i/n3;let q2:O 3->J:=XG q3 q1;v qf:∑ i:O 3,(q1 i)^2=1:=(by v qb:n1^2=∑ i:O 3,(d i)^2:=Et (GT q5);so[q1,I8,<- Cn,<- qb];te div_self (HD (Ia qQ)));v qi:∑ i:O 3,(q3 i)^2=1:=(by v qb:n3^2=∑ i:O 3,(r i)^2:=Et (GT q6);so[q3,I8,<- Cn,<- qb];te div_self (HD (Ia qN)))
 v x:∑ i:O 3,q3 i*q1 i=0:=by
  v h:=XH d w2
  calc ∑ i:O 3,q3 i*q1 i = (∑ i:O 3,r i*d i)/(n3*n1):=by
           so[q3,q1,div_mul_div_comm,<- Cn]
   _ = 0:=by rw[h,zero_div]
 v q8:∑ i:O 3,q2 i*q3 i=0:=XH q3 q1;v m:∑ i:O 3,q2 i*q1 i=0:=XI q3 q1;v qC:∑ i:O 3,(q2 i)^2=1:=(by rw[XJ,qi,qf,x];rg);let Q:Matrix (O 3) (O 3) J:=BJ ![q1,q2,q3]
 v qZ:Q*Q.transpose=1:=by
  ext i j;so[Db,Matrix.transpose_apply,EA,Q,C9];fc i <;> fc j <;> simp only [AF,B6,Bu,Fin.mk_one,Fin.reduceEq,↓reduceIte]
  ·simpa [sq] using qf
  ·simpa [Ha] using m
  ·simpa [Ha] using x
  ·te m
  ·simpa [sq] using qC
  ·te q8
  ·te x
  ·simpa [Ha] using q8
  ·simpa [sq] using qi
 v qA:Q.det^2=1:=by
  have:=congr_arg Matrix.det qZ
  rw[Du,DY,Go] at this;linarith [sq Q.det]
 v l:|Q.det|=1:=(by v h:=sq_eq_one_iff.mp qA;rcases h with h | h <;> sp[h])
 v kh:Q.transpose*Q=1:=by
  v kv:Q.det≠0:=by ti h;rw[h,abs_zero] at l;norm_num at l
  te mul_eq_one_comm.mp qZ
 v qq:∀ w:O 3->J,∑ i:O 3,(Q.mulVec w i)^2=∑ i:O 3,(w i)^2:=(by ti w;v ke:dotProduct (Q.mulVec w) (Q.mulVec w)=dotProduct w w:=(by rw[Matrix.dotProduct_mulVec,<- Matrix.mulVec_transpose,Ba,kh,By]);simpa [dotProduct,sq] using ke);let D:Matrix (O 3) (O 3) J:=EH ![q⁻¹,k⁻¹,p⁻¹];let T_:Matrix (O 3) (O 3) J:=D*Q*M
 v qJ:|T_.det|=|M.det|/(q*k*p):=by
  v ka:|D.det|=(q*k*p)⁻¹:=(by so[D,Ea,Dj];simp only [AF,B6,Ck,CJ,Bu,H0,abs_inv,Hx b,Hx g,Hx n];f0)
  rw[show T_.det=D.det*Q.det*M.det by sp[T_,Du],H0,H0,ka,l,He,inv_mul_eq_div]
 v qt:T_.det≠0:=by
  ti h0;rw[h0,abs_zero] at qJ
  have:0 < |M.det|/(q*k*p):=by tp
  tl
 v kl:∀ z:O 3->o,z≠0 ->∃ i:O 3,(1/Cx 3)<=|(T_.mulVec (λj=>(z j:J))) i|:=by
  i2 z hz;let w:O 3->J:=M.mulVec (λj=>(z j:J));let y:O 3->J:=Q.mulVec w;v kk:∑ i:O 3,(y i)^2=∑ i:O 3,(w i)^2:=qq w;v qU:(XM M z)^2<=∑ i:O 3,(w i)^2:=(by obtain⟨i,hi⟩:=XP M z;rw[<- hi,HA];te AU (λ_ _=>Hz _) (A5 i));v qR:∀ i:O 3,(T_.mulVec (λj=>(z j:J))) i =(![q⁻¹,k⁻¹,p⁻¹] i)*y i:=(by ti i;v h1:T_.mulVec (λj=>(z j:J))=D.mulVec y:=(by so[T_,y,w,Gc,<- Ba]);rw[h1,Fr])
  v km:1<=∑ i:O 3,((T_.mulVec (λj=>(z j:J))) i)^2:=by
   rw[A2];so[qR,AF,B6,Ck,CJ,Bu,I7,inv_pow];bc qk:∃ c:J,(λj=>(z j:J))=c•(λj=>(f j:J))
   ·rcases qk with ⟨c,hc⟩
    v qd:w=c•d:=by sp[w,d,hc,Ei]
    v ks:y 1=0:=by
     have:y 1=∑ i:O 3,q2 i*w i:=by sp[y,Q,Matrix.mulVec,dotProduct]
     rw[this,qd]
     calc ∑ i:O 3,q2 i*(c*d i) = c*n1*∑ i:O 3,q2 i*q1 i:=by
             so[q1,Al];congr 1;ext i;f0
      _ = 0:=by rw[m,Hg]
    v qS:y 2=0:=by
     have:y 2=∑ i:O 3,q3 i*w i:=by sp[y,Q,Matrix.mulVec,dotProduct]
     rw[this,qd]
     calc ∑ i:O 3,q3 i*(c*d i) = c*n1*∑ i:O 3,q3 i*q1 i:=by
             so[q1,Al];congr 1;ext i;f0
      _ = 0:=by rw[x,Hg]
    v kp:q^2<=(y 0)^2:=by
     v h1:q<=XM M z:=qa z hz
     v h2:q^2<=(XM M z)^2:=by tn
     v h3:∑ i:O 3,(y i)^2=(y 0)^2:=(by rw[A2,ks,qS];rg);tl
    v qI:0<q^2:=Ia b;v qe:1<=(q^2)⁻¹*(y 0)^2:=(by rw[inv_mul_eq_div,H9 qI];tl);nlinarith [Hz (y 1),Hz (y 2),inv_nonneg.mpr (Hz k),inv_nonneg.mpr (Hz p)]
   ·push_neg at qk
    bc ql:∃ s c2:J,(λj=>(z j:J)) =s•(λj=>(f j:J))+c2•(λj=>(t j:J))
    ·rcases ql with ⟨s,c2,hc⟩;v qd:w=s•d+c2•w2:=(by sp[w,d,w2,hc,Matrix.mulVec_add,Ei])
     v qS:y 2=0:=by
      have:y 2=∑ i:O 3,q3 i*w i:=by sp[y,Q,Matrix.mulVec,dotProduct]
      rw[this,qd];v kt:=XH d w2;v ko:=XI d w2
      calc ∑ i:O 3,q3 i*(s*d i+c2*w2 i) = (s*(∑ i:O 3,r i*d i)+c2*(∑ i:O 3,r i*w2 i))/n3:=by
              sp[q3,A2];rg
       _ = 0:=by rw[kt,ko];rg
     v kj:k^2<=(y 0)^2+(y 1)^2:=by
      v h1:k<=XM M z:=q9 z qk
      v h2:k^2<=(XM M z)^2:=by tn
      v h3:∑ i:O 3,(y i)^2=(y 0)^2+(y 1)^2:=(by rw[A2,qS];rg);tl
     v k0:(k^2)⁻¹<=(q^2)⁻¹ :=inv_anti₀ (Ia b) (Hk (GT b) (by tl) 2);v qD:0<k^2:=Ia g;v qe:1<=(k^2)⁻¹*((y 0)^2+(y 1)^2):=(by rw[inv_mul_eq_div,H9 qD];tl);v ku:(k^2)⁻¹*(y 0)^2<=(q^2)⁻¹*(y 0)^2 :=GI k0 (Hz _)
     v kC:0<=(p^2)⁻¹*(y 2)^2:=by tp
     rw[Hd] at qe;tl
    ·push_neg at ql
     v kw:p^2<=(y 0)^2+(y 1)^2+(y 2)^2:=(by v h1:p<=XM M z:=qo z ql;v h2:p^2<=(XM M z)^2:=Hk (GT n) h1 2;v kz:(y 0)^2+(y 1)^2+(y 2)^2=∑ i:O 3,(y i)^2 :=(A2 (λi=>(y i)^2)).symm;tl);v qY:(p^2)⁻¹<=(q^2)⁻¹ :=inv_anti₀ (Ia b) (Hk (GT b) (by tl) 2);v k1:(p^2)⁻¹<=(k^2)⁻¹ :=inv_anti₀ (Ia g) (Hk (GT g) (by tl) 2);v qF:0<p^2:=Ia n;v qe:1<=(p^2)⁻¹*((y 0)^2+(y 1)^2+(y 2)^2):=(by rw[inv_mul_eq_div,H9 qF];tl);v ku:(p^2)⁻¹*(y 0)^2<=(q^2)⁻¹*(y 0)^2 :=GI qY (Hz _);v kB:(p^2)⁻¹*(y 1)^2<=(k^2)⁻¹*(y 1)^2 :=GI k1 (Hz _);rw[Hd,Hd] at qe;tl
  bk k6
  push_neg at k6
  v qH:∀ i:O 3,((T_.mulVec (λj=>(z j:J))) i)^2<1/3:=by
   ti i;v hi:=k6 i
   v qb:|(T_.mulVec (λj=>(z j:J))) i|^2<(1/Cx 3)^2 :=sq_lt_sq' (by linarith [GZ ((T_.mulVec (λj=>(z j:J))) i),show (0:J)<1/Cx 3 by tp]) hi
   rw[HA,I8,I0,Et (by nn:(0:J)<=3)] at qb;te qb
  v ki:∑ i:O 3,((T_.mulVec (λj=>(z j:J))) i)^2<1:=(by rw[A2];linarith [qH 0,qH 1,qH 2]);tl
 v qv:=XL T_ qt (1/Cx 3) (by tp) kl;rw[qJ] at qv
 v qs:0<q*k*p:=by tp
 v kg:(1/Cx 3)^3=1/(3*Cx 3):=by
  v qb:Cx 3^2=3:=Et (by nn:(0:J)<=3)
  have:Cx 3^3=3*Cx 3:=by rw[HZ,qb]
  rw[I8,I0,this]
 rw[kg,I9 (by tp) qs,Hf] at qv;v kc:Cx 3<=2:=(by rw[Real.sqrt_le_left (by nn)];nn);v qz:q*k*p<=6*|M.det|:=(by nlinarith [GZ M.det]);te ⟨f,t,v3,q,k,p,b,qw,qu,qg,a,qn,rfl,rfl,rfl,qa,q9,qo,qz⟩
lemma XU (P:J->Prop) (p:J) (l:1<p) :
  ∀ (k:U) (Qmin:J),1<Qmin ->(∀ Q:O (k+1)->J,(∀ h,P (Q h)) ->(∀ h,Qmin<=Q h) ->(∀ i:O k,p*I (Q i.castSucc)<=I (Q i.succ)) ->False) ->∃ Qmax:J,∀ q:J,P q->q<=Qmax:=by
 ti k
 induction k with
 | zero =>
  intro Qmin _ z;tr ⟨Qmin,λq hq=>?_⟩;bk u
  push_neg at u
  te z (λ_=>q) (λ_=>hq) (λ_=>GT u) (λi=>E5 i)
 | succ k ih =>
  i3 Qmin x z;bc y:∃ q0:J,P q0∧Qmin<=q0
  ·rcases y with ⟨q0,hq0_P,hq0_ge⟩;v f:1<q0:=GR x hq0_ge;v t:0<I q0:=Ce f;let Qmin':J:=AK (p*I q0);v w:1<Qmin':=DJ (by tp)
   v b:Qmin<=Qmin':=by
    v c:I Qmin<=I q0 :=AS (by tl) hq0_ge
    v n:I Qmin<=p*I q0:=by tn
    calc Qmin = AK (I Qmin):=(BP (by tl)).symm
     _ ≤ AK (p*I q0):=Dl n
   ta ih Qmin' w;intro Q' m g d;let Q:O (k+2)->J:=Fin.cons q0 Q';ta z Q
   ·ti h;tr Fin.cases hq0_P m h
   ·ti h;tr Fin.cases hq0_ge (λj=>GQ b (g j)) h
   ·ti i;tr Fin.cases ?_ (λj=>?_) i
    ·so[Q,Fin.castSucc_zero,Fin.cons_zero,Fin.succ_zero_eq_one,Fin.cons_succ];v r:=g 0;v s:I Qmin'<=I (Q' 0) :=AS (by tl) r;rwa [Do] at s
    ·te d j
  ·push_neg at y
   te ⟨Qmin,λq hq=>GT (y q hq)⟩
lemma XV (B δ:J)(d:0<B)(q:0<δ)(c:J)(p:|c|<=B) :∃ k:o,k∈Ej (-(CP (B/δ)+1)) (CP (B/δ)+1) ∧ c<=(k:J)*δ∧(k:J)*δ<=c+δ:=by
 let k:o:=CP (c/δ);tr ⟨k,?_,?_,?_⟩
 ·rw[Gp];v y:(k:J)<c/δ+1:=FU (c/δ);v z:c/δ<=(k:J):=EC (c/δ);v g:c/δ<=B/δ:=H6 (abs_le.mp p).2 (GT q);v f:-(B/δ)<=c/δ:=(by rw[<- neg_div];te H6 (abs_le.mp p).1 (GT q));v b:B/δ<=(CP (B/δ):J):=EC (B/δ);l0
  ·have:-((CP (B/δ)+1:o):J)<=(k:J):=by p0;tl
   tm this
  ·have:(k:J)<=((CP (B/δ)+1:o):J):=by p0;tl
   tm this
 ·te (H8 q).mp (EC (c/δ))
 ·v w:(k:J)<c/δ+1:=FU (c/δ);v j:(k:J)*δ<(c/δ+1)*δ:=Hv w q;rw[add_mul,HS c (HD q),Hf] at j;te GT j
lemma XW {n:U}(x:O n->o)(r:x≠0) :∃ (g:U) (w:O n->o),0<g∧Z4 w ∧ (∀ i,x i=(g:o)*w i):=by
 let g:U:=Finset.univ.gcd (λi:O n=>(x i).natAbs)
 v j:0<g:=by
  bk t
  push_neg at t
  v y:g=0:=DN t;ta r;ext i;v q:g∣(x i).natAbs:=DX (A5 i);rw[y,zero_dvd_iff,FY] at q;te q
 let w:O n->o:=λi=>x i/(g:o);v f:∀ i,x i=(g:o)*w i:=(by ti i;v q:(g:o)∣x i:=Fs (DX (A5 i));te (BB q).symm)
 v z:Z4 w:=by
  i2 p l;bk d
  push_neg at d
  v b:p*g∣g:=(by ta EW;intro i _;v s:(p:o)∣w i:=d i;rcases s with ⟨k,hk⟩;v m:x i=((p*g:U):o)*k:=(by rw[f i,hk];p0;rg);v u:(x i).natAbs=(p*g)*k.natAbs:=(by rw[m,AX,Az]);te ⟨k.natAbs,u⟩);v a:p*g<=g:=Cv j b;v c:2<=p:=l.two_le;tn
 te ⟨g,w,j,z,f⟩
lemma XX {n:U}(L:Matrix (O n) (O n) o){l:J}(q9:0<l){x q:O n->o}{g:U}(hg:0<g)(k:∀ i,x i=(g:o)*q i)(hx:∀ i,x i≠0)(q4:∀ i,(L.mulVec x) i≠0)(z:(∏ i:O n,(|(L.mulVec x i:J)| * X4 2 (x i)*X4 3 (x i))) < ((Z0 x:J))^(-l)) :(∀ i,q i≠0)∧(∀ i,(L.mulVec q) i≠0) ∧ (∏ i:O n,(|(L.mulVec q i:J)| * X4 2 (q i)*X4 3 (q i))) < ((Z0 q:J))^(-l):=by
 v c:(g:o)≠0:=by to
 v hx':∀ i,q i≠0:=λi h0=>hx i (by rw[k i,h0,Hg])
 v w:∀ i,(L.mulVec x) i=(g:o)*(L.mulVec q) i:=by
  ti i;so[Matrix.mulVec,dotProduct,k,Al]
  tr A3 rfl λj _=>by rg
 v hLx':∀ i,(L.mulVec q) i≠0:=λi h0=>q4 i (by rw[w i,h0,Hg])
 v y:(1:J)<=|(g:J)| * X4 2 (g:o)*X4 3 (g:o):=by
  have:=Xc (g:o) c
  simpa [Ai] using this
 v p:(∏ i:O n,(|(L.mulVec q i:J)| *X4 2 (q i)*X4 3 (q i)))<=(∏ i:O n,(|(L.mulVec x i:J)| *X4 2 (x i)*X4 3 (x i))):=by
  v r:∀ i:O n,0<=|(L.mulVec q i:J)| * X4 2 (q i)*X4 3 (q i):=(by ti i;have:=X6 2 (q i);have:=X6 3 (q i);tp)
  v q2:∀ i:O n,
    |(L.mulVec q i:J)| * X4 2 (q i)*X4 3 (q i)<=
    |(L.mulVec x i:J)| * X4 2 (x i)*X4 3 (x i):=by
   ti i;rw[w i,k i,X9 AA,X9 At];p0;rw[H0]
   calc |(L.mulVec q i:J)| * X4 2 (q i)*X4 3 (q i) = 1*(|(L.mulVec q i:J)| * X4 2 (q i)*X4 3 (q i)):=(Hf _).symm
    _ ≤ (|(g:J)| * X4 2 (g:o)*X4 3 (g:o)) *(|(L.mulVec q i:J)| * X4 2 (q i)*X4 3 (q i)) :=GI y (r i)
    _ = |(g:J)| * |(L.mulVec q i:J)| *(X4 2 (g:o)*X4 2 (q i)) *(X4 3 (g:o)*X4 3 (q i)):=by rg
  induction (Bw:Finset (O n)) using Finset.cons_induction with
  | empty => s0
  | cons a s ha ih =>
   rw[Ev,Ev];te GJ (q2 a) ih (Dw (λi _=>r i)) (GQ (r a) (q2 a))
 v q0:Z0 q<=Z0 x:=(by so[Z0];ta Finset.sup_mono_fun;intro i _;rw[k i,AX,Az];te Nat.le_mul_of_pos_left _ hg)
 v m:(0:J)<(Z0 q:J):=by
  bc q1:n=0
  ·subst q1;v t:(∏ i:O 0,(|(L.mulVec x i:J)| *X4 2 (x i)*X4 3 (x i)))=1:=BW
   v q3:Z0 x=0:=by sp[Z0]
   rw[t,q3,Nat.cast_zero,Real.zero_rpow (by tl)] at z;tl
  ·v d:O n:=⟨0,AQ q1⟩;v h1:0<(q d).natAbs:=AD (hx' d);v h2:(q d).natAbs<=Z0 q :=Finset.le_sup (f:=λj=>(q j).natAbs) (A5 d);tm GR h1 h2
 v b:((Z0 x:J))^(-l)<=((Z0 q:J))^(-l):=by
  v u:(Z0 q:J)<=(Z0 x:J):=by tm q0
  te Real.rpow_le_rpow_of_nonpos m u (by tl)
 te ⟨hx',hLx',GS p (GR z b)⟩
lemma XY (n:U)(y:n=2∨n=3)(N:U) :∃ H:Finset (O n->o),(∀ a∈H,a≠0) ∧ ∀ x:O n->o,(∀ i,x i≠0)->Z0 x<=N ->∃ a∈H,∑ i:O n,a i*x i=0:=by
 classical
 let w:Finset (O n->o) :=AH (λ_:O n=>Ej (-(N:o)) (N:o))
 v q:∀ x:O n->o,Z0 x<=N->x∈w:=by
  i2 x k;rw[AR];ti i;rw[Gp];v z:(x i).natAbs<=N :=GQ (Finset.le_sup (f:=λj=>(x j).natAbs) (A5 i)) k
  v g:|x i|<=(N:o):=by
   have:((x i).natAbs:o)<=(N:o):=by tm z
   rwa [Ap] at this
  te abs_le.mp g
 rcases y with rfl | rfl
 ·let f:(O 2->o)->(O 2->o):=λv=>![-v 1,v 0];tr ⟨(w.image f).filter (λa=>a≠0),λa ha=>(AJ ha).2,?_⟩;i3 x k p;tr ⟨f x,AT ⟨FH ⟨x,q x p,rfl⟩,?_⟩,?_⟩
  ·ti d;v b:=congr_fun d 1;simp[f] at b;te k 0 b
  ·sp[f,Bs];rg
 ·let f:(O 3->o)->(O 3->o):=λv=>![-v 1,v 0,0];tr ⟨(w.image f).filter (λa=>a≠0),λa ha=>(AJ ha).2,?_⟩;i3 x k p;tr ⟨f x,AT ⟨FH ⟨x,q x p,rfl⟩,?_⟩,?_⟩
  ·ti d;v b:=congr_fun d 1;simp[f] at b;te k 0 b
  ·sp[f,A2];rg
lemma XZ {n:U}(L:Matrix (O n) (O n) o)(x:O n->o)(i:O n) : |((L.mulVec x) i:J)|<= ((∑ r:O n,∑ j:O n,(L r j).natAbs)+1:U)*(Z0 x:J):=by
 v d:|((L.mulVec x) i:J)|<=∑ j:O n,|(L i j:J)| * |(x j:J)|:=by
  so[Matrix.mulVec,dotProduct,D3,B4]
  calc |∑ j:O n,(L i j:J)*(x j:J)| ≤ ∑ j:O n,|(L i j:J)*(x j:J)|:=AI _ _
   _ = ∑ j:O n,|(L i j:J)| * |(x j:J)|:=by tr A3 rfl λj _=>H0 _ _
 v g:∑ j:O n,|(L i j:J)| * |(x j:J)|<=(∑ j:O n,|(L i j:J)|)*(Z0 x:J):=by
  rw[BI];ta Ah;intro j _;ta GH _ (GZ _);v p:(x j).natAbs<=Z0 x :=Finset.le_sup (f:=λk=>(x k).natAbs) (A5 j)
  have:|(x j:J)|=((x j).natAbs:J):=by rw[<- AW,<- Ap,Ai]
  rw[this];tm p
 v b:∑ j:O n,|(L i j:J)|<=((∑ r:O n,∑ j:O n,(L r j).natAbs)+1:U):=by
  v q:∑ j:O n,(L i j).natAbs<=(∑ r:O n,∑ j:O n,(L r j).natAbs)+1:=by
   v z:∑ j:O n,(L i j).natAbs<=∑ r:O n,∑ j:O n,(L r j).natAbs :=Finset.single_le_sum (f:=λr=>∑ j:O n,(L r j).natAbs)
    (λ_ _=>BK _) (A5 i)
   to
  v w:∑ j:O n,|(L i j:J)|=((∑ j:O n,(L i j).natAbs:U):J):=(by rw[Gz];tr A3 rfl λj _=>?_;rw[<- AW,<- Ap,Ai]);rw[w];tm q
 te GQ d (GQ g (GI b (Aq _)))
set_option maxHeartbeats 800000 in
theorem W0 (L:Matrix (O 2) (O 2) o) (hL:L.det≠0) (ε:J) (qH:0<ε) :∃ H:Finset (O 2->o),(∀ a∈H,a≠0) ∧ ∀ x:O 2->o,x≠0 ->(∀ i,x i≠0) ->(∀ i,(L.mulVec x) i≠0) ->(∏ i:O 2,(|(L.mulVec x i:J)| * X4 2 (x i)*X4 3 (x i))) < ((Z0 x:J))^(-ε) ->∃ a∈H,∑ i:O 2,a i*x i=0:=by
 classical
 let ε':J:=min ε 1;v qK:0<ε':=lt_min qH zero_lt_one;v qQ:ε'<=1:=GX _ _;v qT:ε'<=ε:=GW _ _;let C_L:U:=(∑ r:O 2,∑ j:O 2,(L r j).natAbs)+1;let Q_init:J:=max 2 (C_L:J);v qb:1<Q_init:=GR (by nn) (GU _ _);let l:J:=ε'/12
 v q6:0<l:=by tp
 v qS:l<=1:=by so[l];tl
 let K:o:=CP ((2:J)/l)+1;let I_:Finset o:=Ej (-K) K
 let G0:Finset ((O 2->o) × (O 2->o) × (O 2->o)) :=(AH (λ_:O 2=>I_)) ×ˢ
   ((AH (λ_:O 2=>I_)) ×ˢ (AH (λ_:O 2=>I_)))
 let d:(O 2->o)->(O 2->J):=λk i=>(k i:J)*l;let G:Finset ((O 2->o) × (O 2->o) × (O 2->o)) :=G0.filter (λg=>∑ i:O 2,(d g.1 i+d g.2.1 i+d g.2.2 i)<=-(ε'/2) ∧(∀ i,|d g.1 i|<=3)∧(∀ i,|d g.2.1 i|<=3)∧(∀ i,|d g.2.2 i|<=3))
 v ql:∀ g∈G,∃ Qmax:J,∀ w:O 2->o,Z4 w->(∀ i,w i≠0) ->(∀ i,|((L.mulVec w) i:J)|<=(Z0 w:J)^(d g.1 i)) ->(∀ i,X4 2 (w i)<=(Z0 w:J)^(d g.2.1 i)) ->(∀ i,X4 3 (w i)<=(Z0 w:J)^(d g.2.2 i)) ->(Z0 w:J)<=Qmax:=by
  i2 g hg;v q0:=(AJ hg).2
  obtain⟨m,Qmin,qY,q7,qJ,qW⟩:=Xt 2 (Or.inl rfl) L hL
   (d g.1) (d g.2.1) (d g.2.2) 3 (ε'/2) (by nn) (by tp)
   q0.2.1 q0.2.2.1 q0.2.2.2 q0.1 1 0 zero_lt_one HF
  let P:J->Prop:=λq=>∃ w:O 2->o,Z4 w∧(∀ i,w i≠0)∧(Z0 w:J)=q ∧(∀ i,|((L.mulVec w) i:J)|<=q^(d g.1 i)) ∧(∀ i,X4 2 (w i)<=q^(d g.2.1 i)) ∧(∀ i,X4 3 (w i)<=q^(d g.2.2 i))
  obtain⟨Qmax,qB⟩:=XU P qY qJ m Qmin q7 (by
   intro Q hP qf qA
   choose w q2 t hx'_eq hx'_inf hx'_2 hx'_3 using hP
   let u:O (m+1)->O 2->o:=λh=>![-w h 1,w h 0];let z:O (m+1)->O 2->o:=λ_ _=>0;ta qW Q u w z qf qA
   ·i3 h p hp;obtain⟨i,hi⟩:=q2 h p hp;fc i
    ·te ⟨1,by simpa [u] using hi⟩
    ·te ⟨0,by simpa [u,dvd_neg] using hi⟩
   ·ti h
    v qV:Z0 (u h)=Z0 (w h):=by
     so[Z0];ta le_antisymm <;> (rw[Bm];intro i _;fin_cases i)
     ·te GQ (by sp[u]) (Finset.le_sup (f:=λj=>(w h j).natAbs) (A5 1))
     ·te GQ (by sp[u]) (Finset.le_sup (f:=λj=>(w h j).natAbs) (A5 0))
     ·te GQ (by sp[u]) (Finset.le_sup (f:=λj=>(u h j).natAbs) (A5 1))
     ·te GQ (by sp[u]) (Finset.le_sup (f:=λj=>(u h j).natAbs) (A5 0))
    rw[qV,hx'_eq h,Hf,sub_zero]
   ·i3 h v hv;v h0:(w h 0:V)≠0:=AB (t h 0);tr ⟨v 0/(w h 0:V),0,λi=>?_⟩;rw[Bs] at hv;simp only [u,AF,B6,Bu,Ft] at hv;fc i
    ·sp[z];field_simp [h0]
    ·sp[z];field_simp [h0];tl
   ·te hx'_inf
   ·i2 h i;v q3:0<Q h:=lt_trans zero_lt_one (GR q7 (qf h));v k6:z h=0:=rfl;rw[k6,Dx];so[Bz,Ed,abs_zero];te GT (Ag q3 _)
   ·te hx'_2
   ·i2 h i;v q3:0<Q h:=lt_trans zero_lt_one (GR q7 (qf h));so[z,X5];te GT (Ag q3 _)
   ·te hx'_3
   ·i2 h i;v q3:0<Q h:=lt_trans zero_lt_one (GR q7 (qf h));so[z,X5]
    te GT (Ag q3 _))
  te ⟨Qmax,λw hp hnz h1 h2 h3=>qB _ ⟨w,hp,hnz,rfl,h1,h2,h3⟩⟩
 choose Qmax_g hQmax_g using ql
 let N:U:=BT (max Q_init ((G.attach.sup (λg=>BT (max 0 (Qmax_g g.1 g.2))):U):J));obtain⟨H,qC,qy⟩:=XY 2 (Or.inl rfl) N;tr ⟨H,qC,λx hx hxn hLx hineq=>?_⟩;obtain⟨g,w,qu,q2,qw⟩:=XW x hx;obtain⟨t,qd,qv⟩:=XX L qH qu qw hxn hLx hineq
 suffices hH':Z0 w<=N by
  obtain⟨a,qX,k4⟩:=qy w t hH';tr ⟨a,qX,?_⟩
  calc ∑ i:O 2,a i*x i = (g:o)*∑ i:O 2,a i*w i:=by
           rw[Al];tr A3 rfl λi _=>by rw[qw i];rg
   _ = 0:=by rw[k4,Hg]
 bc q1:(Z0 w:J)<=Q_init
 ·v qZ:(Z0 w:J)<=(N:J) :=GQ q1 (GQ (GU _ _) (Cp _));tm qZ
 push_neg at q1
 let Q:J:=(Z0 w:J);v s:1<Q:=lt_trans qb q1;v y:0<Q:=lt_trans zero_lt_one s;v b:0<I Q:=Ce s;v hineq_eps':(∏ i:O 2,(|(L.mulVec w i:J)| *X4 2 (w i)*X4 3 (w i)))<Q^(-ε') :=GR qv (A1 (GT s) (by tl));let n:O 2->J:=λi=>I |(L.mulVec w i:J)|/I Q;let c2:O 2->J:=λi=>I (X4 2 (w i))/I Q;let c3:O 2->J:=λi=>I (X4 3 (w i))/I Q
 v q9:∀ i,|(L.mulVec w i:J)|=Q^(n i):=λi=>by
  v qa:0 < |(L.mulVec w i:J)|:=abs_pos.mpr (AB (qd i));rw[B0 y];so[n,HT _ (HD b),BP qa]
 v qj:∀ i,X4 2 (w i)=Q^(c2 i):=λi=>by
  v qa:0<X4 2 (w i):=(by so[X4,HP (t i)];tp);rw[B0 y];so[c2,HT _ (HD b),BP qa]
 v qi:∀ i,X4 3 (w i)=Q^(c3 i):=λi=>by
  v qa:0<X4 3 (w i):=(by so[X4,HP (t i)];tp);rw[B0 y];so[c3,HT _ (HD b),BP qa]
 v q8:∀ i,|n i|<=2:=λi=>by
  v qO:(1:J)<=|(L.mulVec w i:J)|:=by
   have:1<=((L.mulVec w) i).natAbs:=AD (qd i)
   v qm:|(L.mulVec w i:J)|=(((L.mulVec w) i).natAbs:J):=(by rw[<- AW,<- Ap,Ai]);rw[qm];tm this
  v qG:|(L.mulVec w i:J)|<=Q^(2:U):=by
   v h1:=XZ L w i;v k8:(C_L:J)<=Q:=GQ (GV 2 (C_L:J)) (GT q1)
   have:(C_L:J)*Q<=Q*Q:=GI k8 (GT y)
   calc |(L.mulVec w i:J)| ≤ (C_L:J)*Q:=h1
    _ ≤ Q*Q:=this
    _ = Q^(2:U):=(sq Q).symm
  v qs:0<=I |(L.mulVec w i:J)|:=BL qO
  v qq:I |(L.mulVec w i:J)|<=2*I Q:=by
   have:=AS (by tl) qG
   rwa [Bt,EZ] at this
  rw[Hw (GN qs (GT b)),H8 b];te qq
 v q5:∀ (p:U) (hp:p.Prime) (i:O 2),
   |I (X4 p (w i))/I Q|<=2:=λp hp i=>by
  v qL:X4 p (w i)<=1:=X7 (GT hp.one_lt) (w i);v qe:Q⁻¹<=X4 p (w i):=(by v h1:=Xd hp (t i);v h2:|(w i:J)|<=Q:=(by v hj:(w i).natAbs<=Z0 w :=Finset.le_sup (f:=λk=>(w k).natAbs) (A5 i);v qm:|(w i:J)|=((w i).natAbs:J):=(by rw[<- AW,<- Ap,Ai]);rw[qm];change ((w i).natAbs:J)<=(Z0 w:J);tm hj);v qx:0 < |(w i:J)|:=abs_pos.mpr (AB (t i));rw[HV] at h1;te GQ (inv_anti₀ qx h2) h1);v qz:0<X4 p (w i):=GR (inv_pos.mpr y) qe;v qM:I (X4 p (w i))<=0:=Gj (GT qz) qL
  v qU:-I Q<=I (X4 p (w i)):=by
   have:=AS (inv_pos.mpr y) qe
   rwa [GC] at this
  rw[H1];l0
  ·rw[H9 b];tl
  ·rw[H8 b];tl
 v qE:∑ i:O 2,(n i+c2 i+c3 i) < -ε':=by
  v qn:(∏ i:O 2,(|(L.mulVec w i:J)| *X4 2 (w i)*X4 3 (w i))) =Q^(∑ i:O 2,(n i+c2 i+c3 i)):=by
   v h1:∀ i,|(L.mulVec w i:J)| * X4 2 (w i)*X4 3 (w i) =Q^(n i+c2 i+c3 i):=λi=>by
    rw[q9 i,qj i,qi i,<- Ao y,<- Ao y]
   simp_rw [h1]
   rw[Dg y]
  rw[qn] at hineq_eps';te (CE s).mp hineq_eps'
 v qI:∀ i,∃ k∈I_,n i<=(k:J)*l∧(k:J)*l<=n i+l :=λi=>XV 2 l (by nn) q6 (n i) (q8 i);v qN:∀ i,∃ k∈I_,c2 i<=(k:J)*l∧(k:J)*l<=c2 i+l :=λi=>XV 2 l (by nn) q6 (c2 i) (q5 2 AA i);v qP:∀ i,∃ k∈I_,c3 i<=(k:J)*l∧(k:J)*l<=c3 i+l :=λi=>XV 2 l (by nn) q6 (c3 i) (q5 3 At i)
 choose k1 hk1I hk1_ge hk1_le using qI
 choose k2 hk2I hk2_ge hk2_le using qN
 choose k3 hk3I hk3_ge hk3_le using qP
 let g0:(O 2->o) × (O 2->o) × (O 2->o):=(k1,k2,k3)
 v c:g0∈G:=by
  tr AT ⟨?_,?_,?_,?_,?_⟩
  ·te C2 ⟨Bd hk1I,C2 ⟨Bd hk2I,Bd hk3I⟩⟩
  ·v qR:∑ i:O 2,(d k1 i+d k2 i+d k3 i)<=(∑ i:O 2,(n i+c2 i+c3 i))+6*l:=by
    so[Bs,d];linarith [hk1_le 0,hk1_le 1,hk2_le 0,hk2_le 1,hk3_le 0,hk3_le 1]
   v kd:6*l=ε'/2:=by so[l];rg
   tl
  ·ti i;v h1:=q8 i;v h2:=hk1_ge i;v h3:=hk1_le i;rw[H1] at h1 ⊢;so[d];l0 <;> tl
  ·ti i;v h1:=q5 2 AA i;v h2:=hk2_ge i;v h3:=hk2_le i;rw[H1] at h1 ⊢;so[d];l0 <;> tl
  ·ti i;v h1:=q5 3 At i;v h2:=hk3_ge i;v h3:=hk3_le i;rw[H1] at h1 ⊢;so[d];l0 <;> tl
 v qr:Q<=Qmax_g g0 c:=by
  ta hQmax_g g0 c w q2 t
  ·ti i;rw[q9 i];te A1 (GT s) (hk1_ge i)
  ·ti i;rw[qj i];te A1 (GT s) (hk2_ge i)
  ·ti i;rw[qi i];te A1 (GT s) (hk3_ge i)
 v qt:(BT (max 0 (Qmax_g g0 c)):J)<=((G.attach.sup (λg=>BT (max 0 (Qmax_g g.1 g.2))):U):J):=by
  tm (Finset.le_sup (f:=λg:{x // x∈G}=>BT (max 0 (Qmax_g g.1 g.2)))
   (Cb G ⟨g0,c⟩))
 v qc:Q<=(N:J):=by
  calc Q ≤ Qmax_g g0 c:=qr
   _ ≤ max 0 (Qmax_g g0 c):=GV _ _
   _ ≤ (BT (max 0 (Qmax_g g0 c)):J):=Cp _
   _ ≤ ((G.attach.sup (λg => BT (max 0 (Qmax_g g.1 g.2))):U):J):=qt
   _ ≤ max Q_init ((G.attach.sup (λg => BT (max 0 (Qmax_g g.1 g.2))):U):J) :=GV _ _
   _ ≤ (N:J):=Cp _
 change (Z0 w:J)<=(N:J) at qc;tm qc
lemma W1 (M:Matrix (O 3) (O 3) J)(d u r:O 3->o)(p w f:J)(t:0<=p)(q5:0<=w)(qk:0<=f)(qh:d≠0)(qj:∀ c:J,(λj=>(u j:J))≠c•(λj=>(d j:J)))(qi:∀ c1 c2:J,(λj=>(r j:J)) ≠ c1•(λj=>(d j:J))+c2•(λj=>(u j:J)))(qd:XM M d<=p)(qe:XM M u<=w)(qc:XM M r<=f) : |M.det|<=6*p*w*f:=by
 let V_:Matrix (O 3) (O 3) o:=BJ (λj k=>![d,u,r] k j);let VR:Matrix (O 3) (O 3) J:=V_.map (Df:o->J)
 v l:VR.det≠0:=by
  ti h0;obtain⟨a,q7,qf⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr h0;v z:∀ j:O 3,a 0*(d j:J)+a 1*(u j:J)+a 2*(r j:J)=0:=(by ti j;v hj:=congr_fun qf j;simp only [VR,V_,Matrix.mulVec,dotProduct,A2,CH,C9,AF,B6,Ck,CJ,Bu,Bz] at hj;tl);bc s:a 2≠0
  ·ta qi (-a 0/a 2) (-a 1/a 2);ext j;so[DM,Bp,I1]
   have:=z j;field_simp [s];tl
  ·push_neg at s
   bc q1:a 1≠0
   ·ta qj (-a 0/a 1);ext j;so[Bp,I1]
    have:=z j;rw[s,Hh,Hi] at this
    field_simp [q1];tl
   ·push_neg at q1
    v q3:a 0≠0:=(by ti qp;ta q7;ext k;fc k <;> assumption);ta qh;ext j
    have:=z j;rw[s,q1,Hh,Hh,Hi,Hi] at this
    v qa:(d j:J)=0:=(mul_eq_zero.mp this).resolve_left q3;te Ci qa
 v y:V_.det≠0:=by
  ti h0;ta l
  rw[show VR.det=(V_.det:J) by te (Ct (A6 J) V_).symm,h0,Ed]
 v n:(1:J)<=|VR.det|:=by
  rw[show VR.det=(V_.det:J) by te (Ct (A6 J) V_).symm]
  have:1<=V_.det.natAbs:=AD y
  v q9:|(V_.det:J)|=(V_.det.natAbs:J):=(by rw[<- AW,<- Ap,Ai]);rw[q9];tm this
 let A:Matrix (O 3) (O 3) J:=M*VR
 v g:∀ i:O 3,
   |A i 0|<=p∧|A i 1|<=w∧|A i 2|<=f:=by
  ti i;v x:∀ k:O 3,A i k=(M.mulVec (λj=>((![d,u,r] k) j:J))) i:=(by ti k;simp only [A,Db,Matrix.mulVec,dotProduct,VR,V_,CH,C9]);tr ⟨?_,?_,?_⟩
  ·rw[x 0];so[AF];te GQ (XO M d i) qd
  ·rw[x 1];so[B6,Bu];te GQ (XO M u i) qe
  ·rw[x 2];so[Ck,CJ,Bu];te GQ (XO M r i) qc
 v q:∀ i0 i1 i2:O 3,|A i0 0*A i1 1*A i2 2|<=p*w*f:=(by i3 i0 i1 i2;rw[H0,H0];v h0:=(g i0).1;v h1:=(g i1).2.1;v h2:=(g i2).2.2;v qg:|A i0 0| * |A i1 1|<=p*w :=GJ h0 h1 (GZ _) t;te GJ qg h2 (GZ _) (GM t q5))
 v m:|A.det|<=6*p*w*f:=by
  rw[Matrix.det_fin_three];v t1:=q 0 1 2;v t2:=q 0 2 1;v t3:=q 1 0 2;v t4:=q 1 2 0;v t5:=q 2 0 1;v t6:=q 2 1 0
  v qo:∀ a b c:J,|a*b*c|=|b*a*c|:=λa b c=>by ring_nf
  v qb:|A 0 0*A 1 1*A 2 2-A 0 0*A 1 2*A 2 1 -
    A 0 1*A 1 0*A 2 2+A 0 1*A 1 2*A 2 0 +
    A 0 2*A 1 0*A 2 1-A 0 2*A 1 1*A 2 0|<=
    |A 0 0*A 1 1*A 2 2|+|A 0 0*A 1 2*A 2 1| +
    |A 0 1*A 1 0*A 2 2|+|A 0 1*A 1 2*A 2 0| +
    |A 0 2*A 1 0*A 2 1|+|A 0 2*A 1 1*A 2 0|:=by
   linarith [abs_sub (A 0 0*A 1 1*A 2 2-A 0 0*A 1 2*A 2 1 -
     A 0 1*A 1 0*A 2 2+A 0 1*A 1 2*A 2 0 +
     A 0 2*A 1 0*A 2 1) (A 0 2*A 1 1*A 2 0),
    abs_add_le (A 0 0*A 1 1*A 2 2-A 0 0*A 1 2*A 2 1 -
     A 0 1*A 1 0*A 2 2+A 0 1*A 1 2*A 2 0) (A 0 2*A 1 0*A 2 1),
    abs_add_le (A 0 0*A 1 1*A 2 2-A 0 0*A 1 2*A 2 1 -
     A 0 1*A 1 0*A 2 2) (A 0 1*A 1 2*A 2 0),
    abs_sub (A 0 0*A 1 1*A 2 2-A 0 0*A 1 2*A 2 1) (A 0 1*A 1 0*A 2 2),
    abs_sub (A 0 0*A 1 1*A 2 2) (A 0 0*A 1 2*A 2 1)]
  v e2:|A 0 0*A 1 2*A 2 1|=|A 0 0*A 2 1*A 1 2|:=by ring_nf
  v e3:|A 0 1*A 1 0*A 2 2|=|A 1 0*A 0 1*A 2 2|:=by ring_nf
  v e4:|A 0 1*A 1 2*A 2 0|=|A 2 0*A 0 1*A 1 2|:=by ring_nf
  v e5:|A 0 2*A 1 0*A 2 1|=|A 1 0*A 2 1*A 0 2|:=by ring_nf
  v e6:|A 0 2*A 1 1*A 2 0|=|A 2 0*A 1 1*A 0 2|:=by ring_nf
  tl
 v q0:|M.det|<=|A.det|:=by
  rw[show A.det=M.det*VR.det from Du M VR,H0]
  calc |M.det| = |M.det| * 1:=(He _).symm
   _ ≤ |M.det| * |VR.det|:=GH n (GZ _)
 te GQ q0 m
lemma W2 (q w:O 3->o)(k:o) :Xu q (λj=>w j-k*q j)=Xu q w:=by ext i;fc i <;> sp[Xu] <;> rg
lemma W3 (q k b:O 3->o)(m:q≠0)(l:∀ c:J,(λj=>(k j:J))≠c•(λj=>(q j:J)))(q0:∀ c1 c2:J,(λj=>(b j:J)) ≠ c1•(λj=>(q j:J))+c2•(λj=>(k j:J))) :Xu (Xu q k) (Xu q b)≠0:=by
 v g:Xu (Xu q k) (Xu q b) =(∑ i:O 3,Xu q k i*b i)•q:=(by ext i;fc i <;> sp[Xu,A2] <;> rg);rw[g];ti h0;v z:∑ i:O 3,Xu q k i*b i=0:=(by bk q3;ta m;ext j;v y:=congr_fun h0 j;simp only [Bp,I1,Bz] at y;te (mul_eq_zero.mp y).resolve_left q3)
 v p:Xu q k≠0:=by
  ti q4;v hR:XG (λj=>(q j:J)) (λj=>(k j:J))=0:=(by ext i;v a:=congr_fun q4 i;fc i <;> (simp[XG,Xu] at a ⊢;tm a))
  te XK
   (λh=>m (funext λj=>Ci (congr_fun h j))) l hR
 obtain⟨gu,u,r,f,d⟩:=XW (Xu q k) p
 v w:∀ v:O 3->o,(∑ i:O 3,Xu q k i*v i=0) ->∑ i:O 3,u i*v i=0:=by
  i2 v hv
  v hm:(gu:o)*∑ i:O 3,u i*v i=0:=by
   rw[Al]
   calc ∑ i:O 3,(gu:o)*(u i*v i) = ∑ i:O 3,Xu q k i*v i:=by
          tr A3 rfl λi _=>by rw[d i];rg
    _ = 0:=hv
  te (mul_eq_zero.mp hm).resolve_left (by to)
 v x:∑ i:O 3,(u i:V)*(b i:V)=0:=(by tm w b z)
 obtain⟨s,t,q1⟩:=Xz f
  (w q (Xv q k))
  (w k (Xw q k))
  p (λj=>(b j:V)) x
 ta q0 (s:J) (t:J);ext j;v y:=q1 j;v n:((b j:V):J)=((s*(q j:V)+t*(k j:V)):J):=congr_arg Rat.cast y;simpa [DM,Bp,I1] using n
lemma W4 (M:Matrix (O 3) (O 3) J)(f d:O 3->o)(w p:J)(b:0<w)(q8:w<=p)(q3:XM M f=w)(qc:XM M d=p) :∃ (k:o) (s:O 3->J), (∀ i,0<s i) ∧ (∏ i:O 3,s i=1) ∧ (∀ i,(w/p)^((1:J)/3)<=s i∧s i<=(p/w)^((2:J)/3)) ∧ (∀ i,s i*|(M.mulVec (λj=>(f j:J))) i|<= 3*w^((1:J)/3)*p^((2:J)/3)) ∧ (∀ i,s i*|(M.mulVec (λj=>((d j-k*f j:o):J))) i|<= 3*w^((1:J)/3)*p^((2:J)/3)):=by
 v g:0<p:=GR b q8;obtain⟨z,l⟩:=XP M f;rw[q3] at l;v y:(M.mulVec (λj=>(f j:J))) z≠0:=(by ti h0;rw[h0,abs_zero] at l;tl);let q:J:=(M.mulVec (λj=>(d j:J))) z/(M.mulVec (λj=>(f j:J))) z;let k:o:=Int.floor q;let t:J:=(p/w)^((1:J)/3);v q1:0<t:=Ag (GO g b) _;v x:1<=t:=Gd ((one_le_div b).mpr q8) (by nn);let s:O 3->J:=λi=>if i=z then t^(2:J) else t⁻¹
 v q7:∀ i,0<s i:=λi=>by
  so[s];split_ifs <;> tp
 v a:∏ i:O 3,s i=1:=by
  v q2:t^(2:J)=t*t:=by
   rw[show (2:J)=(2:U) by nn,Er,sq]
  rw[Dj];fc z <;> sp[s,q2] <;> field_simp [HD q1]
 v qa:∀ i,(w/p)^((1:J)/3)<=s i∧s i<=(p/w)^((2:J)/3):=by
  v m:t⁻¹=(w/p)^((1:J)/3):=(by so[t,<- Gt (GT (GO g b)),inv_div]);v c:t^(2:J)=(p/w)^((2:J)/3):=(by so[t,<- Cw (GT (GO g b))];nn);v qm:t⁻¹<=t^(2:J):=(by v h1:t⁻¹<=1:=inv_le_one_of_one_le₀ x;v h2:1<=t^(2:J):=Gd x (by nn);te GQ h1 h2);ti i;so[s];split_ifs
  ·te ⟨by rwa [<- m],HX c⟩
  ·te ⟨HX m.symm,by rwa [<- c]⟩
 v r:t^(2:J)*w=w^((1:J)/3)*p^((2:J)/3):=by
  v q2:t^(2:J)=p^((2:J)/3)/w^((2:J)/3):=by
   so[t,<- Cw (GT (GO g b))]
   rw[show (1:J)/3*2=2/3 by rg,Gu (GT g) (GT b)]
  rw[q2,Hr,div_eq_iff (HD (Ag b _))];v u:w^((1:J)/3)*w^((2:J)/3)=w:=(by rw[<- Ao b];nn);symm
  calc w^((1:J)/3)*p^((2:J)/3)*w^((2:J)/3) = p^((2:J)/3)*(w^((1:J)/3)*w^((2:J)/3)):=by rg
   _ = p^((2:J)/3)*w:=by rw[u]
 v n:t⁻¹*p=w^((1:J)/3)*p^((2:J)/3):=by
  v qk:t⁻¹=w^((1:J)/3)/p^((1:J)/3):=(by simp only [t,<- Gt (GT (GO g b)),inv_div,Gu (GT b) (GT g)]);rw[qk,Hr,div_eq_iff (HD (Ag g _))];v u:p^((2:J)/3)*p^((1:J)/3)=p:=(by rw[<- Ao g];nn);symm
  calc w^((1:J)/3)*p^((2:J)/3)*p^((1:J)/3) = w^((1:J)/3)*(p^((2:J)/3)*p^((1:J)/3)):=by rg
   _ = w^((1:J)/3)*p:=by rw[u]
 v qj:0<=w^((1:J)/3)*p^((2:J)/3):=by tp
 v q6:∀ i,s i*|(M.mulVec (λj=>(f j:J))) i|<=3*w^((1:J)/3)*p^((2:J)/3):=by
  ti i;v q9:|(M.mulVec (λj=>(f j:J))) i|<=w :=q3 ▸ XO M f i;so[s];split_ifs
  ·calc t^(2:J)*|(M.mulVec (λj=>(f j:J))) i|
     ≤ t^(2:J)*w:=GH q9 (by tp)
    _ = w^((1:J)/3)*p^((2:J)/3):=r
    _ ≤ 3*w^((1:J)/3)*p^((2:J)/3):=by tl
  ·calc t⁻¹*|(M.mulVec (λj=>(f j:J))) i|
     ≤ t⁻¹*p:=GH (GQ q9 q8) (by tp)
    _ = w^((1:J)/3)*p^((2:J)/3):=n
    _ ≤ 3*w^((1:J)/3)*p^((2:J)/3):=by tl
 v q5:∀ i,s i*|(M.mulVec (λj=>((d j-k*f j:o):J))) i|<=3*w^((1:J)/3)*p^((2:J)/3):=by
  ti i
  v qd:(M.mulVec (λj=>((d j-k*f j:o):J))) i =(M.mulVec (λj=>(d j:J))) i-(k:J)*(M.mulVec (λj=>(f j:J))) i:=by
   simp only [Matrix.mulVec,dotProduct,Int.cast_sub,B4,mul_sub,Bj,Al]
   congr 1;tr A3 rfl λj _=>by rg
  rw[qd];so[s];split_ifs with hi
  ·rw[hi]
   v qb:|(M.mulVec (λj=>(d j:J))) z -
     (k:J)*(M.mulVec (λj=>(f j:J))) z|<=w:=by
    v qh:(M.mulVec (λj=>(d j:J))) z -
      (k:J)*(M.mulVec (λj=>(f j:J))) z =
      (q-(k:J))*(M.mulVec (λj=>(f j:J))) z:=by
     so[q];field_simp [y]
    rw[qh,H0,l]
    v ql:|q-(k:J)|<=1:=by v h1:=GE q;v h2:=FI q;rw[H1];l0 <;> tl
    calc |q - (k:J)| * w ≤ 1*w:=GI ql (GT b)
     _ = w:=Hf _
   calc t^(2:J)*|(M.mulVec (λj => (d j:J))) z -
            (k:J)*(M.mulVec (λj=>(f j:J))) z|
    ≤ t^(2:J)*w:=GH qb (by tp)
    _ = w^((1:J)/3)*p^((2:J)/3):=r
    _ ≤ 3*w^((1:J)/3)*p^((2:J)/3):=by tl
  ·v q0:|(k:J)|<=p/w+1:=by
    v h1:=GE q;v h2:=FI q;v q4:|q|<=p/w:=(by so[q,Hy,l];te H6 (qc ▸ XO M d z) (GT b));rw[H1] at q4 ⊢;l0 <;> tl
   v qo:|(M.mulVec (λj=>(d j:J))) i|<=p :=qc ▸ XO M d i;v qi:|(M.mulVec (λj=>(f j:J))) i|<=w :=q3 ▸ XO M f i
   v qg:|(M.mulVec (λj=>(d j:J))) i -
     (k:J)*(M.mulVec (λj=>(f j:J))) i|<=3*p:=by
    calc |(M.mulVec (λj => (d j:J))) i - (k:J)*(M.mulVec (λj => (f j:J))) i| ≤ |(M.mulVec (λj => (d j:J))) i|+|(k:J)| * |(M.mulVec (λj => (f j:J))) i|:=by
             rw[<- H0];te abs_sub _ _
     _ ≤ p+(p/w+1)*w:=by
             have:=GJ q0 qi (GZ _) (by tp)
             tl
     _ = 2*p+w:=by field_simp [HD b];rg
     _ ≤ 3*p:=by tl
   calc t⁻¹*|(M.mulVec (λj => (d j:J))) i -
            (k:J)*(M.mulVec (λj=>(f j:J))) i|
    ≤ t⁻¹*(3*p):=GH qg (by tp)
    _ = 3*(t⁻¹*p):=by rg
    _ = 3*w^((1:J)/3)*p^((2:J)/3):=by rw[n];rg
 te ⟨k,s,q7,a,qa,q6,q5⟩
set_option maxHeartbeats 1200000 in
theorem W5 (L:Matrix (O 3) (O 3) o) (hL:L.det≠0) (ε:J) (vo:0<ε) :∃ H:Finset (O 3->o),(∀ a∈H,a≠0) ∧ ∀ x:O 3->o,x≠0 ->(∀ i,x i≠0) ->(∀ i,(L.mulVec x) i≠0) ->(∏ i:O 3,(|(L.mulVec x i:J)| * X4 2 (x i)*X4 3 (x i))) < ((Z0 x:J))^(-ε) ->∃ a∈H,∑ i:O 3,a i*x i=0:=by
 classical
 let ε':J:=min ε 1;v qB:0<ε':=lt_min vo zero_lt_one;v vN:ε'<=1:=GX _ _;v vQ:ε'<=ε:=GW _ _;let C_L:U:=(∑ r:O 3,∑ j:O 3,(L r j).natAbs)+1
 let D_L:J:=|(L.det:J)|
 v vU:1<=D_L:=by
  have:1<=L.det.natAbs:=AD hL
  v qP:D_L=(L.det.natAbs:J):=(by so[D_L,<- AW,<- Ap,Ai]);rw[qP];tm this
 let Lstar:Matrix (O 3) (O 3) o:=L.adjugate.transpose;v kB:Lstar.det≠0:=(by so[Lstar,DY,Matrix.det_adjugate,BM];te HC 2 hL)
 let Q_init:J:=max (max 2 (C_L:J))
  (max (AK (36*I (12*D_L)/ε'+1)) (AK (3*I 6/ε'+1)))
 v ko:1<Q_init :=GR (by nn) (GQ (GU _ _) (GU _ _));let qe:J:=ε'/216
 v qR:0<qe:=by tp
 v vy:qe<=1:=by so[qe];tl
 let KP:o:=CP ((9:J)/qe)+1;let IP:Finset o:=Ej (-KP) KP
 let GP0:Finset ((O 3->o) × (O 3->o) × (O 3->o)) :=(AH (λ_:O 3=>IP)) ×ˢ
   ((AH (λ_:O 3=>IP)) ×ˢ (AH (λ_:O 3=>IP)))
 let cP:(O 3->o)->(O 3->J):=λk i=>(k i:J)*qe;let GP:Finset ((O 3->o) × (O 3->o) × (O 3->o)) :=GP0.filter (λg=>∑ i:O 3,(cP g.1 i+cP g.2.1 i+cP g.2.2 i)<=-(ε'/24) ∧(∀ i,|cP g.1 i|<=10)∧(∀ i,|cP g.2.1 i|<=10)∧(∀ i,|cP g.2.2 i|<=10))
 v jf:∀ g∈GP,∃ Qmax:J,∀ d:O 3->o,(∀ i,d i≠0)->(∀ i,(L.mulVec d) i≠0) ->(∀ a∈XA L,∑ i:O 3,a i*d i≠0) ->(∃ u y z:O 3->o,Z4 u ∧(∑ i:O 3,u i*d i=0) ∧(∑ i:O 3,u i*y i=0) ∧(∑ i:O 3,u i*z i=0) ∧Xu y z≠0 ∧(∀ i,|((L.mulVec y) i:J)|<=(Z0 d:J)^(cP g.1 i)) ∧(∀ i,|((L.mulVec z) i:J)|<=(Z0 d:J)^(cP g.1 i)) ∧(∀ i,X4 2 (y i)<=(Z0 d:J)^(cP g.2.1 i)) ∧(∀ i,X4 2 (z i)<=(Z0 d:J)^(cP g.2.1 i)) ∧(∀ i,X4 3 (y i)<=(Z0 d:J)^(cP g.2.2 i)) ∧(∀ i,X4 3 (z i)<=(Z0 d:J)^(cP g.2.2 i))) ->(Z0 d:J)<=Qmax:=by
  i2 g hg;v qK:=(AJ hg).2
  obtain⟨Q0,vP,vG⟩:=XF L hL
   (cP g.1) (cP g.2.1) (cP g.2.2) (ε'/24) (by tp) qK.1
  obtain⟨m,Qmin,jG,kD,kW,jC⟩:=Xt 3 (Or.inr rfl) L hL
   (cP g.1) (cP g.2.1) (cP g.2.2) 10 (ε'/24) (by nn) (by tp)
   qK.2.1 qK.2.2.1 qK.2.2.2 qK.1 ((ε'/24)/12) (I 2/2)
   (by tp) (GN (BL (by nn)) (by nn))
  let P:J->Prop:=λq=>∃ d u y z:O 3->o,(∀ i,d i≠0)∧(∀ i,(L.mulVec d) i≠0) ∧(∀ a∈XA L,∑ i:O 3,a i*d i≠0) ∧(Z0 d:J)=q ∧Z4 u ∧(∑ i:O 3,u i*d i=0) ∧(∑ i:O 3,u i*y i=0) ∧(∑ i:O 3,u i*z i=0) ∧Xu y z≠0 ∧(∀ i,|((L.mulVec y) i:J)|<=q^(cP g.1 i)) ∧(∀ i,|((L.mulVec z) i:J)|<=q^(cP g.1 i)) ∧(∀ i,X4 2 (y i)<=q^(cP g.2.1 i)) ∧(∀ i,X4 2 (z i)<=q^(cP g.2.1 i)) ∧(∀ i,X4 3 (y i)<=q^(cP g.2.2 i)) ∧(∀ i,X4 3 (z i)<=q^(cP g.2.2 i));let Qmin':J:=max Qmin Q0;v kC:1<Qmin':=GR kD (GU _ _)
  obtain⟨Qmax,kz⟩:=XU P jG kW m Qmin' kC (by
   intro Q hP kF kA
   choose d u y z hxn hLx hnb hq hu hux huy huz hcr hyi hzi hy2 hz2 hy3 hz3 using hP
   ta jC Q u y z (λh=>GQ (GU _ _) (kF h)) kA hu
   ·ti h
    v vt:=vG (Q h) (d h) (u h) (y h) (z h)
     (GQ (GV _ _) (kF h)) (hxn h) (hLx h) (hu h)
     (hux h) (huy h) (huz h) (hcr h) (hyi h) (hzi h) (hy2 h) (hz2 h) (hy3 h) (hz3 h)
    rcases vt with ⟨a,ha,kO⟩ | hlog
    ·te HR kO (hnb h a ha)
    ·te hlog
   ·i3 h v hv;te Xz (hu h) (huy h) (huz h) (hcr h) v hv
   ·te hyi
   ·te hzi
   ·te hy2
   ·te hz2
   ·te hy3
   ·te hz3)
  te ⟨Qmax,λd hxn hLx hnb ⟨u,y,z,hu,hux,huy,huz,hcr,hyi,hzi,hy2,hz2,hy3,hz3⟩ =>kz _ ⟨d,u,y,z,hxn,hLx,hnb,rfl,hu,hux,huy,huz,hcr,hyi,hzi,hy2,hz2,hy3,hz3⟩⟩
 choose Qmax_P hQmax_P using jf
 let qd:J:=ε'/144
 v qM:0<qd:=by tp
 v vF:qd<=1:=by so[qd];tl
 let KD:o:=CP ((13:J)/qd)+1;let ID:Finset o:=Ej (-KD) KD
 let GD0:Finset ((O 3->o) × (O 3->o) × (O 3->o)) :=(AH (λ_:O 3=>ID)) ×ˢ
   ((AH (λ_:O 3=>ID)) ×ˢ (AH (λ_:O 3=>ID)))
 let cD:(O 3->o)->(O 3->J):=λk i=>(k i:J)*qd;let GD:Finset ((O 3->o) × (O 3->o) × (O 3->o)) :=GD0.filter (λg=>∑ i:O 3,(cD g.1 i+cD g.2.1 i+cD g.2.2 i)<=-(ε'/16) ∧(∀ i,|cD g.1 i|<=14)∧(∀ i,|cD g.2.1 i|<=14)∧(∀ i,|cD g.2.2 i|<=14))
 v j9:∀ g∈GD,∃ Qmax:J,∀ d:O 3->o,Z4 d ->(∃ w1 w2:O 3->o,(∑ i:O 3,d i*w1 i=0) ∧(∑ i:O 3,d i*w2 i=0) ∧Xu w1 w2≠0 ∧(∀ i,|((Lstar.mulVec w1) i:J)|<=(Z0 d:J)^(cD g.1 i)) ∧(∀ i,|((Lstar.mulVec w2) i:J)|<=(Z0 d:J)^(cD g.1 i)) ∧(∀ i,X4 2 (w1 i)<=(Z0 d:J)^(cD g.2.1 i)) ∧(∀ i,X4 2 (w2 i)<=(Z0 d:J)^(cD g.2.1 i)) ∧(∀ i,X4 3 (w1 i)<=(Z0 d:J)^(cD g.2.2 i)) ∧(∀ i,X4 3 (w2 i)<=(Z0 d:J)^(cD g.2.2 i))) ->(Z0 d:J)<=Qmax:=by
  i2 g hg;v qK:=(AJ hg).2
  obtain⟨m,Qmin,jG,kD,kW,jC⟩:=Xt 3 (Or.inr rfl) Lstar kB
   (cD g.1) (cD g.2.1) (cD g.2.2) 14 (ε'/16) (by nn) (by tp)
   qK.2.1 qK.2.2.1 qK.2.2.2 qK.1 1 0 zero_lt_one HF
  let P:J->Prop:=λq=>∃ d w1 w2:O 3->o,Z4 d∧(Z0 d:J)=q ∧(∑ i:O 3,d i*w1 i=0) ∧(∑ i:O 3,d i*w2 i=0) ∧Xu w1 w2≠0 ∧(∀ i,|((Lstar.mulVec w1) i:J)|<=q^(cD g.1 i)) ∧(∀ i,|((Lstar.mulVec w2) i:J)|<=q^(cD g.1 i)) ∧(∀ i,X4 2 (w1 i)<=q^(cD g.2.1 i)) ∧(∀ i,X4 2 (w2 i)<=q^(cD g.2.1 i)) ∧(∀ i,X4 3 (w1 i)<=q^(cD g.2.2 i)) ∧(∀ i,X4 3 (w2 i)<=q^(cD g.2.2 i))
  obtain⟨Qmax,kz⟩:=XU P jG kW m Qmin kD (by
   intro Q hP kF kA
   choose d w1 w2 hprim hq hw1 hw2 hcr h1i h2i kk h22 h13 kK using hP
   ta jC Q d w1 w2 kF kA hprim
   ·ti h;rw[hq h,Hf,sub_zero]
   ·i3 h v hv;te Xz (hprim h) (hw1 h) (hw2 h) (hcr h) v hv
   ·te h1i
   ·te h2i
   ·te kk
   ·te h22
   ·te h13
   ·te kK)
  te ⟨Qmax,λd hprim ⟨w1,w2,hw1,hw2,hcr,h1i,h2i,kk,h22,h13,kK⟩ =>kz _ ⟨d,w1,w2,hprim,rfl,hw1,hw2,hcr,h1i,h2i,kk,h22,h13,kK⟩⟩
 choose Qmax_D hQmax_D using j9
 let NP:U:=GP.attach.sup (λg=>BT (max 0 (Qmax_P g.1 g.2)));let ND:U:=GD.attach.sup (λg=>BT (max 0 (Qmax_D g.1 g.2)));let N:U:=BT (max Q_init (max (NP:J) (ND:J)));obtain⟨H_sm,kT,kM⟩:=XY 3 (Or.inr rfl) N;tr ⟨XA L ∪ H_sm,λa ha=>?_,λx hx hxn hLx hineq=>?_⟩
 ·rcases Finset.mem_union.mp ha with ha1 | ha2
  ·te XB L ha1
  ·te kT a ha2
 ·obtain⟨g,d,jE,kX,qO⟩:=XW x hx;obtain⟨qf,qY,jL⟩:=XX L vo jE qO hxn hLx hineq;bc j5:∃ a∈XA L,∑ i:O 3,a i*d i=0
  ·rcases j5 with ⟨a,ha,kO⟩;tr ⟨a,Fy _ ha,?_⟩
   calc ∑ i:O 3,a i*x i = (g:o)*∑ i:O 3,a i*d i:=by
            rw[Al];tr A3 rfl λi _=>by rw[qO i];rg
    _ = 0:=by rw[kO,Hg]
  push_neg at j5
  suffices hH':Z0 d<=N by
   obtain⟨a,vW,kO⟩:=kM d qf hH';tr ⟨a,Fn _ vW,?_⟩
   calc ∑ i:O 3,a i*x i = (g:o)*∑ i:O 3,a i*d i:=by
            rw[Al];tr A3 rfl λi _=>by rw[qO i];rg
    _ = 0:=by rw[kO,Hg]
  bc qk:(Z0 d:J)<=Q_init
  ·v kc:(Z0 d:J)<=(N:J) :=GQ qk (GQ (GU _ _) (Cp _));tm kc
  push_neg at qk
  let Q:J:=(Z0 d:J);v q0:1<Q:=lt_trans ko qk;v b:0<Q:=lt_trans zero_lt_one q0;v q5:0<I Q:=Ce q0;v hineq_eps':(∏ i:O 3,(|(L.mulVec d i:J)| *X4 2 (d i)*X4 3 (d i)))<Q^(-ε') :=GR jL (A1 (GT q0) (by tl));let qw:O 3->J:=λi=>I |(L.mulVec d i:J)|/I Q;let c2:O 3->J:=λi=>I (X4 2 (d i))/I Q;let c3:O 3->J:=λi=>I (X4 3 (d i))/I Q
  v kj:∀ i,|(L.mulVec d i:J)|=Q^(qw i):=λi=>by
   v kl:0 < |(L.mulVec d i:J)|:=abs_pos.mpr (AB (qY i));rw[B0 b];so[qw,HT _ (HD q5),BP kl]
  v qA:∀ i,X4 2 (d i)=Q^(c2 i):=λi=>by
   v kl:0<X4 2 (d i):=(by so[X4,HP (qf i)];tp);rw[B0 b];so[c2,HT _ (HD q5),BP kl]
  v qy:∀ i,X4 3 (d i)=Q^(c3 i):=λi=>by
   v kl:0<X4 3 (d i):=(by so[X4,HP (qf i)];tp);rw[B0 b];so[c3,HT _ (HD q5),BP kl]
  v qr:∀ i,0<=qw i∧qw i<=2:=λi=>by
   v jg:(1:J)<=|(L.mulVec d i:J)|:=by
    have:1<=((L.mulVec d) i).natAbs:=AD (qY i)
    v qP:|(L.mulVec d i:J)|=(((L.mulVec d) i).natAbs:J):=(by rw[<- AW,<- Ap,Ai]);rw[qP];tm this
   v vj:|(L.mulVec d i:J)|<=Q^(2:U):=by
    v h1:=XZ L d i;v w5:(C_L:J)<=Q :=GQ (GQ (GV 2 (C_L:J)) (GU _ _)) (GT qk)
    calc |(L.mulVec d i:J)| ≤ (C_L:J)*Q:=h1
     _ ≤ Q*Q:=GI w5 (GT b)
     _ = Q^(2:U):=(sq Q).symm
   l0
   ·te GN (BL jg) (GT q5)
   ·rw[H8 q5]
    have:=AS (by tl) vj
    rwa [Bt,EZ] at this
  v n:∀ (p:U) (hp:p.Prime) (i:O 3), -1<=I (X4 p (d i))/I Q ∧I (X4 p (d i))/I Q<=0:=λp hp i=>by
   v kZ:X4 p (d i)<=1:=X7 (GT hp.one_lt) (d i);v kv:Q⁻¹<=X4 p (d i):=(by v h1:=Xd hp (qf i);rw[HV] at h1;v h2:|(d i:J)|<=Q:=(by v hj:(d i).natAbs<=Z0 d :=Finset.le_sup (f:=λk=>(d k).natAbs) (A5 i);v qP:|(d i:J)|=((d i).natAbs:J):=(by rw[<- AW,<- Ap,Ai]);rw[qP];change ((d i).natAbs:J)<=(Z0 d:J);tm hj);v jV:0 < |(d i:J)|:=abs_pos.mpr (AB (qf i));te GQ (inv_anti₀ jV h2) h1);v v0:0<X4 p (d i):=GR (inv_pos.mpr b) kv;l0
   ·rw[H9 q5]
    have:=AS (inv_pos.mpr b) kv
    rw[GC] at this;tl
   ·te div_nonpos_of_nonpos_of_nonneg (Gj (GT v0) kZ) (GT q5)
  v vh:∑ i:O 3,(qw i+c2 i+c3 i) < -ε':=by
   v j8:(∏ i:O 3,(|(L.mulVec d i:J)| *X4 2 (d i)*X4 3 (d i))) =Q^(∑ i:O 3,(qw i+c2 i+c3 i)):=by
    v h1:∀ i,|(L.mulVec d i:J)| * X4 2 (d i)*X4 3 (d i) =Q^(qw i+c2 i+c3 i):=λi=>by
     rw[kj i,qA i,qy i,<- Ao b,<- Ao b]
    simp_rw [h1];rw[Dg b]
   rw[j8] at hineq_eps';te (CE q0).mp hineq_eps'
  let Δ:J:=-(∑ i:O 3,(qw i+c2 i+c3 i))/3
  v w0:ε'/3<Δ:=by so[Δ];tl
  v vV:Δ<=2:=(by v wa:-6<=∑ i:O 3,(qw i+c2 i+c3 i):=(by rw[A2];linarith [(qr 0).1,(qr 1).1,(qr 2).1,(n 2 AA 0).1,(n 2 AA 1).1,(n 2 AA 2).1,(n 3 At 0).1,(n 3 At 1).1,(n 3 At 2).1]);so[Δ];tl);let w:O 3->J:=λi=>qw i+Δ
  v q4:∀ i,0<=w i∧w i<=4:=λi=>by
   so[w];l0 <;> linarith [(qr i).1,(qr i).2]
  v qF:∑ i:O 3,(w i+c2 i+c3 i)=0:=(by so[w,Δ,A2];rg);let m:O 3->U:=λj =>2^((d j).natAbs.factorization 2)*3^((d j).natAbs.factorization 3)
  v qW:∀ j,0<m j:=λj=>by tp
  v vf:∀ j,(m j:J)=Q^(-(c2 j+c3 j)):=λj=>by
   v kK:X4 2 (d j)*X4 3 (d j)=(m j:J)⁻¹:=(by simp only [X4,HP (qf j),m,CG,Nat.cast_pow,EZ,_root_.zpow_neg,H5,mul_inv]);v vB:(m j:J)⁻¹=Q^(c2 j+c3 j):=(by rw[<- kK,qA j,qy j,<- Ao b]);rw[Ch (GT b),<- vB,inv_inv]
  v jF:∀ j,(m j:o)∣d j:=λj=>by
   ta Fs;v h2:2^((d j).natAbs.factorization 2)∣(d j).natAbs :=Cu _ 2;v h3:3^((d j).natAbs.factorization 3)∣(d j).natAbs :=Cu _ 3
   v vL:Nat.Coprime (2^((d j).natAbs.factorization 2))
     (3^((d j).natAbs.factorization 3)) :=
    (by decide:Nat.Coprime 2 3).pow _ _
   te vL.mul_dvd_of_dvd_of_dvd h2 h3
  let z0:O 3->o:=λj=>d j/(m j:o);v qI:∀ j,(m j:o)*z0 j=d j:=λj=>BB (jF j)
  v jQ:z0≠0:=by
   ti h0
   have:=qI 0;rw[h0,Bz,Hg] at this
   te qf 0 this.symm
  let DL:Matrix (O 3) (O 3) J:=EH (λi=>Q^(-w i));let DR:Matrix (O 3) (O 3) J:=EH (λj=>(m j:J));let M:Matrix (O 3) (O 3) J:=DL*L.map (Df:o->J)*DR
  v kg:|M.det|=D_L:=by
   v w3:(L.map (Df:o->J)).det=(L.det:J) :=(Ct (A6 J) L).symm
   rw[show M.det=DL.det*(L.map (Df:o->J)).det*DR.det by sp[M,Du],w3,Ea,Ea]
   v jJ:∏ i:O 3,Q^(-w i)=Q^(∑ i:O 3,-w i) :=(Dg b _ _).symm;v jY:∏ j:O 3,(m j:J)=Q^(∑ j:O 3,-(c2 j+c3 j)):=(by simp_rw [vf];te (Dg b _ _).symm);rw[jJ,jY,H0,H0,Hx (Ag b _),Hx (Ag b _)]
   v jp:Q^(∑ i:O 3,-w i)*Q^(∑ j:O 3,-(c2 j+c3 j))=1:=by rw[<- Ao b];v h0:(∑ i:O 3,-w i)+(∑ j:O 3,-(c2 j+c3 j))=0:=(by rw[A2,A2];rw[A2] at qF;tl);rw[h0,E1]
   calc Q^(∑ i:O 3,-w i)*|(L.det:J)| * Q^(∑ j:O 3,-(c2 j+c3 j)) = (Q^(∑ i:O 3,-w i)*Q^(∑ j:O 3,-(c2 j+c3 j)))*D_L:=by rg
    _ = D_L:=by rw[jp,Hf]
  v kJ:M.det≠0:=(by ti h0;rw[h0,abs_zero] at kg;tl)
  v qE:∀ (v:O 3->o) (i:O 3),(M.mulVec (λj=>(v j:J))) i =Q^(-w i)*((L.mulVec (λj=>(m j:o)*v j)) i:J):=by
   i2 v i;v h1:M.mulVec (λj=>(v j:J)) =DL.mulVec ((L.map (Df:o->J)).mulVec (DR.mulVec (λj=>(v j:J)))):=(by so[M,Gc,<- Ba]);so[h1,DL,Fr];congr 1;so[DR,Matrix.mulVec,dotProduct,CH,D3,B4,Ai]
   tr A3 rfl λj _=>by sp[Matrix.diagonal_apply]
  v qQ:XM M z0=Q^(-Δ):=by
   v jS:∀ i:O 3,|(M.mulVec (λj=>(z0 j:J))) i|=Q^(-Δ):=λi=>by
    rw[qE z0 i];v vJ:(λj=>(m j:o)*z0 j)=d:=funext qI;rw[vJ,H0,Hx (Ag b _),kj i,<- Ao b];congr 1;so[w];rg
   obtain⟨i,hi⟩:=XP M z0;rw[<- hi,jS i]
  obtain⟨v1,v2,v3,t,q1,q2,qb,kP,kf,kN,ku,kt,kH,j6,jH,jA,js,jz,j1⟩ :=XT M kJ;rw[kg] at j1;v qc:0<q1:=GR qb kP;v k5:0<q2:=GR qc kf;v kb:t<=Q^(-Δ):=(by rw[<- qQ];te jA z0 jQ)
  v vv:(1:J)/6<=t*q1*q2:=by
   v vA:=W1 M v1 v2 v3 t q1 q2
    (GT qb) (GT qc) (GT k5)
    kN ku kt (HX kH) (HX j6) (HX jH)
   rw[kg] at vA;tl
  let l:O 3->o:=λj=>(m j:o)*v1 j;let y2:O 3->o:=λj=>(m j:o)*v2 j;let y3:O 3->o:=λj=>(m j:o)*v3 j;v qq:∀ (v:O 3->o) (jk:J),XM M v=jk ->∀ i:O 3,|((L.mulVec (λj=>(m j:o)*v j)) i:J)|<=Q^(w i)*jk:=(by intro v jk vY i;v h1:|(M.mulVec (λj=>(v j:J))) i|<=jk :=vY ▸ XO M v i;rw[qE v i,H0,Hx (Ag b _)] at h1;v h2:=GH h1 (GT (Ag b (w i)));rw[<- Hb,<- Ao b,add_neg_cancel,E1,Hf] at h2;te h2)
  v q7:∀ (v:O 3->o) (p:U) (hp:p.Prime),(p=2∨p=3) ->∀ j:O 3,X4 p ((m j:o)*v j)<=X4 p (d j):=by
   intro v p hp kh j;rw[X9 hp];v w4:X4 p (v j)<=1:=X7 (GT hp.one_lt) (v j)
   v jb:X4 p (m j:o)=X4 p (d j):=by
    v vg:(m j:o)≠0:=by have:=qW j;to
    so[X4,HP vg,HP (qf j),Az];congr 2;v jN:(m j).factorization p=(d j).natAbs.factorization p:=(by so[m];rw[Fz (by tp) (by tp),AG,ER AA,ER At];rcases kh with rfl | rfl <;> sp[AL]);te congr_arg (FB:U->o) jN
   rw[jb]
   calc X4 p (d j)*X4 p (v j) ≤ X4 p (d j)*1 :=GH w4 (X6 p (d j))
    _ = X4 p (d j):=He _
  v kn:l≠0:=(by ti h0;ta kN;ext j;v hj:=congr_fun h0 j;simp only [l,Bz] at hj;te (mul_eq_zero.mp hj).resolve_left (by have:=qW j;to));v kq:∀ c:J,(λj=>(y2 j:J))≠c•(λj=>(l j:J)):=(by i2 c hc;ta ku c;ext j;v hj:=congr_fun hc j;simp only [l,y2,B4,Ai,Bp,I1] at hj ⊢;v v6:(m j:J)≠0:=B8 (HD (qW j));te I5 v6 (by tl))
  v jo:∀ c1 c2:J,(λj=>(y3 j:J)) ≠
    c1•(λj=>(l j:J))+c2•(λj=>(y2 j:J)):=by
   i3 c1 c2 hc;ta kt c1 c2;ext j;v hj:=congr_fun hc j;simp only [l,y2,y3,B4,Ai,DM,Bp,I1] at hj ⊢;v v6:(m j:J)≠0:=B8 (HD (qW j));te I5 v6 (by tl)
  v qL:Xu l y2≠0:=by
   ti h0;v hR:XG (λj=>(l j:J)) (λj=>(y2 j:J))=0:=(by ext i;v hi:=congr_fun h0 i;fc i <;> (simp[XG,Xu] at hi ⊢;tm hi))
   te XK
    (λh=>kn (funext λj=>Ci (congr_fun h j))) kq hR
  v vu:Q^(-Δ)<q2:=by
   bk kc;push_neg at kc
   v v9:t*q1*q2<=Q^(-3*Δ):=by
    v h1:t*q1*q2<=(Q^(-Δ))^(3:U):=by
     v ha:t<=Q^(-Δ):=kb;v hb:q1<=Q^(-Δ):=GQ kf kc;v kk:t*q1<=Q^(-Δ)*Q^(-Δ) :=GJ ha hb (GT qc) (GT (Ag b _))
     calc t*q1*q2 ≤ (Q^(-Δ)*Q^(-Δ))*Q^(-Δ) :=GJ kk kc (GT k5) (by tp)
      _ = (Q^(-Δ))^(3:U):=by rg
    rw[<- Er,<- Cw (GT b)] at h1;simpa [Ha] using h1
   v vI:(6:J)<Q^ε':=by
    v qG:AK (3*I 6/ε'+1)<Q :=GS (GQ (GV _ _) (GV _ _)) qk
    v qx:3*I 6/ε'+1<I Q:=by
     have:=EI (CI _) qG
     rwa [Do] at this
    v jn:I 6<ε'*I Q:=by
     v h1:3*I 6+ε'<ε'*I Q:=by
      have:=Hu qx qB
      rw[Hd,HT _ (HD qB),He] at this;te this
     v vq:0<I 6:=Ce (by nn);tl
    rw[B0 b,Ha]
    calc (6:J) = AK (I 6):=(BP (by nn)).symm
     _ < AK (ε'*I Q):=FT jn
   v w7:Q^(-3*Δ)<(1:J)/6:=by
    v qj:-3*Δ < -ε':=by tl
    calc Q^(-3*Δ) < Q^(-ε'):=(CE q0).mpr qj
     _ = (Q^ε')⁻¹:=Ch (GT b) ε'
     _ < 6⁻¹:=inv_strictAnti₀ (by nn) vI
     _ = 1/6:=HV 6 |>.symm
   tl
  v j4:Q^(-4:J)<=t:=by
   v jw:L.mulVec l≠0:=by
    ti h0
    v jy:(L.map (Df:o->J)).det≠0:=by
     rw[show (L.map (Df:o->J)).det=(L.det:J) from
      (Ct (A6 J) L).symm]
     te AB hL
    v jm:(L.map (Df:o->J)).mulVec (λj=>(l j:J))=0:=by ext i;v hi:=congr_fun h0 i;simp only [Matrix.mulVec,dotProduct,CH,Bz] at hi ⊢;tm hi
    have:=Matrix.eq_zero_of_mulVec_eq_zero jy jm
    te kn (funext λj=>Ci (congr_fun this j))
   obtain⟨j0,vZ⟩:∃ j0:O 3,(L.mulVec l) j0≠0:=by bk jU;push_neg at jU;te jw (funext jU)
   v jg:(1:J)<=|((L.mulVec l) j0:J)|:=by
    have:1<=((L.mulVec l) j0).natAbs:=AD vZ
    v qP:|((L.mulVec l) j0:J)|=(((L.mulVec l) j0).natAbs:J):=(by rw[<- AW,<- Ap,Ai]);rw[qP];tm this
   v kc:=qq v1 t kH j0;v vX:Q^(w j0)<=Q^(4:J) :=A1 (GT q0) (q4 j0).2;v h1:1<=Q^(4:J)*t :=GQ jg (GQ kc (GI vX (GT qb)));rw[Ch (GT b),inv_eq_one_div,H8 (Ag b _)];tl
  bc qS:q1<=Q^(ε'/12)
  ·
   obtain⟨c1,kQ,jh⟩:∃ c1 kQ:J,(λj=>(z0 j:J))=c1•(λj=>(v1 j:J))+kQ•(λj=>(v2 j:J)):=by
    bk km
    push_neg at km
    have:=jz z0 km
    rw[qQ] at this;tl
   v hcross_orth_x':∑ i:O 3,Xu l y2 i*d i=0:=by
    v hR:∑ i:O 3,(Xu l y2 i:J)*(d i:J)=0:=by
     v j2:∀ j:O 3,(d j:J)=c1*(l j:J)+kQ*(y2 j:J):=by ti j;v hj:=congr_fun jh j;simp only [DM,Bp,I1] at hj;rw[<- qI j];so[l,y2,B4,Ai];rw[hj];rg
     simp_rw [j2]
     v h1:∑ i:O 3,(Xu l y2 i:J)*(l i:J)=0:=(by tm Xv l y2)
     v h2:∑ i:O 3,(Xu l y2 i:J)*(y2 i:J)=0:=by tm Xw l y2
     calc ∑ i:O 3,(Xu l y2 i:J)*(c1*(l i:J)+kQ*(y2 i:J)) = c1*(∑ i:O 3,(Xu l y2 i:J)*(l i:J)) +kQ*(∑ i:O 3,(Xu l y2 i:J)*(y2 i:J)):=by
              so[Al,<- Av]
              tr A3 rfl λi _=>by rg
      _ = 0:=by rw[h1,h2,Hg,Hg,Hi]
    tm hR
   obtain⟨gu,u,vR,jr,qX⟩:=XW (Xu l y2) qL
   v hu_orth_x':∑ i:O 3,u i*d i=0:=by
    v qu:(gu:o)*∑ i:O 3,u i*d i=0:=by
     rw[Al]
     calc ∑ i:O 3,(gu:o)*(u i*d i) = ∑ i:O 3,Xu l y2 i*d i:=by
              tr A3 rfl λi _=>by rw[qX i];rg
      _ = 0:=hcross_orth_x'
    te (mul_eq_zero.mp qu).resolve_left (by to)
   obtain⟨k,s,ki,ju,jj,ve,va⟩ :=W4 M v1 v2 t q1 qb kP kH j6;let vz:O 3->o:=λj=>v2 j-k*v1 j;let yz:O 3->o:=λj=>(m j:o)*vz j;v kS:yz=λj=>y2 j-k*l j:=(by ext j;so[yz,vz,l,y2];rg);v kL:Xu l yz≠0:=(by rw[kS,W2];te qL)
   v kG:∑ i:O 3,u i*l i=0:=by
    v qu:(gu:o)*∑ i:O 3,u i*l i=0:=by
     rw[Al]
     calc ∑ i:O 3,(gu:o)*(u i*l i) = ∑ i:O 3,Xu l y2 i*l i:=by
              tr A3 rfl λi _=>by rw[qX i];rg
      _ = 0:=Xv l y2
    te (mul_eq_zero.mp qu).resolve_left (by to)
   v ky:∑ i:O 3,u i*yz i=0:=by
    v qu:(gu:o)*∑ i:O 3,u i*yz i=0:=by
     rw[Al]
     calc ∑ i:O 3,(gu:o)*(u i*yz i) = ∑ i:O 3,Xu l yz i*yz i:=by
              tr A3 rfl λi _=>by rw[kS,W2,qX i];rg
      _ = 0:=Xw l yz
    te (mul_eq_zero.mp qu).resolve_left (by to)
   v vr:(3:J)<=Q^(ε'/36):=by
    v qG:AK (36*I (12*D_L)/ε'+1)<Q :=GS (GQ (GU _ _) (GV _ _)) qk
    v qx:36*I (12*D_L)/ε'+1<I Q:=by
     have:=EI (CI _) qG
     rwa [Do] at this
    v w6:I 3<=I (12*D_L) :=AS (by nn) (by tl)
    v qO:I 3<=(ε'/36)*I Q:=by
     v h1:I (12*D_L)+ε'/36<(ε'/36)*I Q:=by
      have:=Hu qx (show (0:J)<ε'/36 by tp)
      field_simp [HD qB] at this ⊢;tl
     tl
    rw[B0 b,Ha]
    calc (3:J) = AK (I 3):=(BP (by nn)).symm
     _ ≤ AK ((ε'/36)*I Q):=Dl qO
   v qU:3*t^((1:J)/3)*q1^((2:J)/3)<=Q^(-(ε'/36)):=by
    v h1:t^((1:J)/3)<=Q^(-(ε'/9)):=by
     v kZ:t<=Q^(-(ε'/3)) :=GQ kb (A1 (GT q0) (by tl))
     calc t^((1:J)/3) ≤ (Q^(-(ε'/3)))^((1:J)/3) :=D5 (GT qb) kZ (by nn)
      _ = Q^(-(ε'/9)):=by rw[<- Cw (GT b)];congr 1;rg
    v h2:q1^((2:J)/3)<=Q^(ε'/18):=by
     calc q1^((2:J)/3) ≤ (Q^(ε'/12))^((2:J)/3) :=D5 (GT qc) qS (by nn)
      _ = Q^(ε'/18):=by rw[<- Cw (GT b)];congr 1;rg
    v kk:t^((1:J)/3)*q1^((2:J)/3)<=Q^(-(ε'/18)):=by
     calc t^((1:J)/3)*q1^((2:J)/3) ≤ Q^(-(ε'/9))*Q^(ε'/18):=GJ h1 h2 (by tp) (by tp)
      _ = Q^(-(ε'/18)):=by rw[<- Ao b];congr 1;rg
    calc 3*t^((1:J)/3)*q1^((2:J)/3) = 3*(t^((1:J)/3)*q1^((2:J)/3)):=by rg
     _ ≤ Q^(ε'/36)*Q^(-(ε'/18)):=GJ vr kk (by tp) (by tp)
     _ = Q^(-(ε'/36)):=by rw[<- Ao b];congr 1;rg
   let ql:O 3->J:=λi=>w i-I (s i)/I Q - ε'/36
   v vd:∑ i:O 3,(ql i+c2 i+c3 i)=-(ε'/12):=by
    v jI:∑ i:O 3,I (s i)=0:=by
     have:=Real.log_prod (s:=Bw) (f:=s) (λi _=>HD (ki i))
     rw[ju,GA] at this;te this.symm
    v kY:∑ i:O 3,I (s i)/I Q=0:=(by rw[<- Cn,jI,zero_div]);so[ql,A2];rw[A2] at qF kY;tl
   v k0:∀ i,|ql i|<=9:=λi=>by
    v kr:q1/t<=Q^(5:J):=by
     v vM:q1<=Q^(1:J) :=GQ qS (A1 (GT q0) (by tl))
     calc q1/t ≤ Q^(1:J)/Q^(-4:J) :=div_le_div₀ (by tp) vM (Ag b _) j4
      _ = Q^(5:J):=by rw[<- Real.rpow_sub b];congr 1;rg
    v v7:s i<=Q^(4:J):=by
     calc s i ≤ (q1/t)^((2:J)/3):=(jj i).2
      _ ≤ (Q^(5:J))^((2:J)/3) :=D5 (by tp) kr (by nn)
      _ = Q^((10:J)/3):=by rw[<- Cw (GT b)];nn
      _ ≤ Q^(4:J):=A1 (GT q0) (by nn)
    v jP:Q^(-4:J)<=s i:=by
     v vw:Q^(-5:J)<=t/q1:=by rw[show t/q1=(q1/t)⁻¹ from (inv_div _ _).symm,Ch (GT b)];te inv_anti₀ (GO qc qb) kr
     calc Q^(-4:J) ≤ Q^(-(5:J)/3) :=A1 (GT q0) (by nn)
      _ = (Q^(-5:J))^((1:J)/3):=by rw[<- Cw (GT b)];nn
      _ ≤ (t/q1)^((1:J)/3):=D5 (by tp) vw (by nn)
      _ ≤ s i:=(jj i).1
    v vT:I (s i)/I Q<=4:=by
     rw[H8 q5]
     have:=AS (ki i) v7
     rwa [Fc b] at this
    v vO:-4<=I (s i)/I Q:=by
     rw[H9 q5]
     have:=AS (Ag b _) jP
     rwa [Fc b] at this
    so[ql];rw[H1];l0 <;> linarith [(q4 i).1,(q4 i).2]
   v kx:∀ (v:O 3->o) (i:O 3),s i*|(M.mulVec (λj=>(v j:J))) i|<=Q^(-(ε'/36)) ->
     |((L.mulVec (λj=>(m j:o)*v j)) i:J)|<=Q^(ql i):=by
    i3 v i vl;rw[qE v i,H0,Hx (Ag b _)] at vl;v jD:s i=Q^(I (s i)/I Q):=(by rw[B0 b,HT _ (HD q5),BP (ki i)])
    v h2:=GH vl
     (GT (Ag b (w i-I (s i)/I Q)))
    v vE:Q^(w i-I (s i)/I Q) *(s i*(Q^(-w i)*|((L.mulVec (λj=>(m j:o)*v j)) i:J)|)) =
      |((L.mulVec (λj=>(m j:o)*v j)) i:J)|:=by
     v vb:Q^(w i-I (s i)/I Q) *Q^(I (s i)/I Q)*Q^(-w i)=1:=by
      rw[<- Ao b,<- Ao b]
      have:w i-I (s i)/I Q+I (s i)/I Q+-w i=0:=by rg
      rw[this,E1]
     calc Q^(w i - I (s i)/I Q) *(s i*(Q^(-w i)*|((L.mulVec (λj=>(m j:o)*v j)) i:J)|)) = Q^(w i - I (s i)/I Q) *(Q^(I (s i)/I Q)*(Q^(-w i) *
              |((L.mulVec (λj=>(m j:o)*v j)) i:J)|)):=by rw[<- jD]
      _ = (Q^(w i - I (s i)/I Q) *Q^(I (s i)/I Q)*Q^(-w i)) *
              |((L.mulVec (λj=>(m j:o)*v j)) i:J)|:=by rg
      _ = |((L.mulVec (λj => (m j:o)*v j)) i:J)|:=by rw[vb,Hf]
    rw[vE,<- Ao b] at h2;simpa only [ql,HU] using h2
   v kU:∀ i,∃ k∈IP,ql i<=(k:J)*qe∧(k:J)*qe<=ql i+qe :=λi=>XV 9 qe (by nn) qR (ql i) (k0 i)
   v ja:∀ i,∃ k∈IP,c2 i<=(k:J)*qe∧(k:J)*qe<=c2 i+qe :=λi=>XV 9 qe (by nn) qR (c2 i) (by
     rw[H1];l0 <;> linarith [(n 2 AA i).1,(n 2 AA i).2])
   v ji:∀ i,∃ k∈IP,c3 i<=(k:J)*qe∧(k:J)*qe<=c3 i+qe :=λi=>XV 9 qe (by nn) qR (c3 i) (by
     rw[H1];l0 <;> linarith [(n 3 At i).1,(n 3 At i).2])
   choose k1 hk1I hk1_ge hk1_le using kU
   choose k2 hk2I hk2_ge hk2_le using ja
   choose k3 hk3I hk3_ge hk3_le using ji
   let g0:(O 3->o) × (O 3->o) × (O 3->o):=(k1,k2,k3)
   v qv:g0∈GP:=by
    tr AT ⟨?_,?_,?_,?_,?_⟩
    ·te C2 ⟨Bd hk1I,C2 ⟨Bd hk2I,Bd hk3I⟩⟩
    ·v jl:∑ i:O 3,(cP k1 i+cP k2 i+cP k3 i)<=(∑ i:O 3,(ql i+c2 i+c3 i))+9*qe:=by
      so[A2,cP];linarith [hk1_le 0,hk1_le 1,hk1_le 2,hk2_le 0,hk2_le 1,hk2_le 2,hk3_le 0,hk3_le 1,hk3_le 2]
     v vD:9*qe=ε'/24:=by so[qe];rg
     tl
    ·ti i;v h1:=k0 i;rw[H1] at h1 ⊢;so[cP];l0 <;> linarith [hk1_ge i,hk1_le i]
    ·ti i;so[cP];rw[H1];l0 <;> linarith [(n 2 AA i).1,(n 2 AA i).2,hk2_ge i,hk2_le i]
    ·ti i;so[cP];rw[H1];l0 <;> linarith [(n 3 At i).1,(n 3 At i).2,hk3_ge i,hk3_le i]
   v jv:Q<=Qmax_P g0 qv:=by
    ta hQmax_P g0 qv d qf qY j5;tr ⟨u,l,yz,jr,hu_orth_x',kG,ky,kL,?_,?_,?_,?_,?_,?_⟩
    ·ti i;te GQ (kx v1 i (GQ (ve i) qU))
      (A1 (GT q0) (hk1_ge i))
    ·ti i;te GQ (kx vz i (GQ (va i) qU))
      (A1 (GT q0) (hk1_ge i))
    ·ti i;te GQ (q7 v1 2 AA (Or.inl rfl) i)
      (by rw[qA i];te A1 (GT q0) (hk2_ge i))
    ·ti i;te GQ (q7 vz 2 AA (Or.inl rfl) i)
      (by rw[qA i];te A1 (GT q0) (hk2_ge i))
    ·ti i;te GQ (q7 v1 3 At (Or.inr rfl) i)
      (by rw[qy i];te A1 (GT q0) (hk3_ge i))
    ·ti i;te GQ (q7 vz 3 At (Or.inr rfl) i)
      (by rw[qy i];te A1 (GT q0) (hk3_ge i))
   v jO:(BT (max 0 (Qmax_P g0 qv)):J)<=(NP:J):=by
    tm (Finset.le_sup (f:=λg:{x // x∈GP}=>BT (max 0 (Qmax_P g.1 g.2)))
     (Cb GP ⟨g0,qv⟩))
   v qz:Q<=(N:J) :=
    calc Q ≤ Qmax_P g0 qv:=jv
     _ ≤ max 0 (Qmax_P g0 qv):=GV _ _
     _ ≤ (BT (max 0 (Qmax_P g0 qv)):J):=Cp _
     _ ≤ (NP:J):=jO
     _ ≤ max (NP:J) (ND:J):=GU _ _
     _ ≤ max Q_init (max (NP:J) (ND:J)):=GV _ _
     _ ≤ (N:J):=Cp _
   change (Z0 d:J)<=(N:J) at qz;tm qz
  ·
   push_neg at qS
   v v8:XM M z0<q1:=by
    rw[qQ]
    calc Q^(-Δ) < Q^(0:J):=(CE q0).mpr (by tl)
     _ ≤ Q^(ε'/12):=A1 (GT q0) (by tp)
     _ < q1:=qS
   obtain⟨c0,jR⟩:∃ c0:J,(λj=>(z0 j:J))=c0•(λj=>(v1 j:J)):=by
    bk km;push_neg at km
    have:=js z0 km;tl
   v k6:∀ j:O 3,(d j:J)=c0*(l j:J):=(by ti j;v hj:=congr_fun jR j;simp only [Bp,I1] at hj;rw[<- qI j];so[l,B4,Ai];rw[hj];rg);let w1:O 3->o:=Xu l y2;let w2:O 3->o:=Xu l y3
   v j3:∑ i:O 3,d i*w1 i=0:=by
    v hR:∑ i:O 3,(d i:J)*(w1 i:J)=0:=by
     simp_rw [k6]
     v h1:∑ i:O 3,(w1 i:J)*(l i:J)=0:=by tm Xv l y2
     calc ∑ i:O 3,(c0*(l i:J))*(w1 i:J) = c0*∑ i:O 3,(w1 i:J)*(l i:J):=by
              rw[Al];tr A3 rfl λi _=>by rg
      _ = 0:=by rw[h1,Hg]
    tm hR
   v j7:∑ i:O 3,d i*w2 i=0:=by
    v hR:∑ i:O 3,(d i:J)*(w2 i:J)=0:=by
     simp_rw [k6]
     v h1:∑ i:O 3,(w2 i:J)*(l i:J)=0:=by tm Xv l y3
     calc ∑ i:O 3,(c0*(l i:J))*(w2 i:J) = c0*∑ i:O 3,(w2 i:J)*(l i:J):=by
              rw[Al];tr A3 rfl λi _=>by rg
      _ = 0:=by rw[h1,Hg]
    tm hR
   v vc:Xu w1 w2≠0:=W3 l y2 y3 kn kq jo;let q3:O 3->J:=λi=>(∑ r:O 3,w r)-w i - ε'/24;let k7:O 3->J:=λi=>(∑ r:O 3,c2 r)-c2 i;let k8:O 3->J:=λi=>(∑ r:O 3,c3 r)-c3 i;v vp:∑ i:O 3,(q3 i+k7 i+k8 i)=-(ε'/8):=(by so[q3,k7,k8,A2];rw[A2] at qF;tl)
   v k9:∀ i,|q3 i|<=13:=λi=>by
    so[q3,A2];rw[H1];l0 <;> linarith [(q4 0).1,(q4 0).2,(q4 1).1,(q4 1).2,(q4 2).1,(q4 2).2,(q4 i).1,(q4 i).2]
   v ks:∀ i,|k7 i|<=13:=λi=>by
    so[k7,A2];rw[H1];l0 <;> linarith [(n 2 AA 0).1,(n 2 AA 0).2,(n 2 AA 1).1,(n 2 AA 1).2,(n 2 AA 2).1,(n 2 AA 2).2,(n 2 AA i).1,(n 2 AA i).2]
   v kw:∀ i,|k8 i|<=13:=λi=>by
    so[k8,A2];rw[H1];l0 <;> linarith [(n 3 At 0).1,(n 3 At 0).2,(n 3 At 1).1,(n 3 At 1).2,(n 3 At 2).1,(n 3 At 2).2,(n 3 At i).1,(n 3 At i).2]
   v jx:12*D_L<=Q^(ε'/24):=by
    v qG:AK (36*I (12*D_L)/ε'+1)<Q :=GS (GQ (GU _ _) (GV _ _)) qk
    v qx:36*I (12*D_L)/ε'+1<I Q:=by
     have:=EI (CI _) qG
     rwa [Do] at this
    v qO:I (12*D_L)<=(ε'/24)*I Q:=by
     v h1:=Hu qx (show (0:J)<ε'/36 by tp)
     v vS:0<=I (12*D_L):=BL (by tl);v h2:(ε'/36)*I Q<=(ε'/24)*I Q :=GI (by tl) (GT q5);field_simp [HD qB] at h1;tl
    rw[B0 b,Ha (I Q) (ε'/24)]
    calc 12*D_L = AK (I (12*D_L)):=(BP (by tl)).symm
     _ ≤ AK ((ε'/24)*I Q):=Dl qO
   v qs:2*t*q2<=Q^(-(ε'/24)):=by
    v h1:t*q2<=6*D_L/q1:=(by rw[H9 qc];tl)
    v h2:2*t*q2<=12*D_L*Q^(-(ε'/12)):=by
     calc 2*t*q2 ≤ 2*(6*D_L/q1):=by tl
      _ = 12*D_L*q1⁻¹:=by rg
      _ ≤ 12*D_L*(Q^(ε'/12))⁻¹ :=GH (inv_anti₀ (Ag b _) (GT qS)) (by tl)
      _ = 12*D_L*Q^(-(ε'/12)):=by rw[Ch (GT b)]
    calc 2*t*q2 ≤ 12*D_L*Q^(-(ε'/12)):=h2
     _ ≤ Q^(ε'/24)*Q^(-(ε'/12)) :=GI jx (GT (Ag b _))
     _ = Q^(-(ε'/24)):=by rw[<- Ao b];congr 1;rg
   v k4:∀ (vk:O 3->o) (qN:J),XM M vk=qN->qN<=q2 ->∀ i:O 3,|((Lstar.mulVec (Xu l (λj=>(m j:o)*vk j))) i:J)|<=Q^(q3 i):=by
    intro vk qN jK v5 i
    rw[show Lstar.mulVec (Xu l (λj=>(m j:o)*vk j)) =Xu (L.mulVec l) (L.mulVec (λj=>(m j:o)*vk j)) from
     (Xx L l (λj=>(m j:o)*vk j)).symm]
    v jM:=qq v1 t kH;v jW:=qq vk qN jK
    v qD:∀ j k:O 3,
      |((L.mulVec l) j:J)*((L.mulVec (λr=>(m r:o)*vk r)) k:J) -
       ((L.mulVec l) k:J)*((L.mulVec (λr=>(m r:o)*vk r)) j:J)|<=
      2*t*q2*Q^(w j+w k):=by
     i2 j k;v vC:0<=qN:=jK ▸ XN M vk
     v wb:|((L.mulVec l) j:J)| * |((L.mulVec (λr=>(m r:o)*vk r)) k:J)|<=t*q2*Q^(w j+w k):=by
      calc |((L.mulVec l) j:J)| * |((L.mulVec (λr => (m r:o)*vk r)) k:J)| ≤ (Q^(w j)*t)*(Q^(w k)*qN) :=GJ (jM j) (jW k) (GZ _) (by tp)
       _ ≤ (Q^(w j)*t)*(Q^(w k)*q2) :=GH (GH v5 (by tp)) (by tp)
       _ = t*q2*(Q^(w j)*Q^(w k)):=by rg
       _ = t*q2*Q^(w j+w k):=by rw[<- Ao b]
     v wc:|((L.mulVec l) k:J)| * |((L.mulVec (λr=>(m r:o)*vk r)) j:J)|<=t*q2*Q^(w j+w k):=by
      calc |((L.mulVec l) k:J)| * |((L.mulVec (λr => (m r:o)*vk r)) j:J)| ≤ (Q^(w k)*t)*(Q^(w j)*qN) :=GJ (jM k) (jW j) (GZ _) (by tp)
       _ ≤ (Q^(w k)*t)*(Q^(w j)*q2) :=GH (GH v5 (by tp)) (by tp)
       _ = t*q2*(Q^(w j)*Q^(w k)):=by rg
       _ = t*q2*Q^(w j+w k):=by rw[<- Ao b]
     calc |((L.mulVec l) j:J)*((L.mulVec (λr => (m r:o)*vk r)) k:J) -
              ((L.mulVec l) k:J)*((L.mulVec (λr=>(m r:o)*vk r)) j:J)|
      ≤ |((L.mulVec l) j:J)*((L.mulVec (λr => (m r:o)*vk r)) k:J)| +
             |((L.mulVec l) k:J)*((L.mulVec (λr=>(m r:o)*vk r)) j:J)|:=abs_sub _ _
      _ = |((L.mulVec l) j:J)| * |((L.mulVec (λr => (m r:o)*vk r)) k:J)| +
             |((L.mulVec l) k:J)| * |((L.mulVec (λr=>(m r:o)*vk r)) j:J)|:=by rw[H0,H0]
      _ ≤ 2*t*q2*Q^(w j+w k):=by tl
    fc i
    ·change |((L.mulVec l 1*L.mulVec (λj=>(m j:o)*vk j) 2 -
       L.mulVec l 2*L.mulVec (λj=>(m j:o)*vk j) 1:o):J)|<=Q^(q3 0)
     p0
     v qj:-(ε'/24)+(w 1+w 2)=q3 0:=by so[q3,A2];rg
     calc _ ≤ 2*t*q2*Q^(w 1+w 2):=qD 1 2
      _ ≤ Q^(-(ε'/24))*Q^(w 1+w 2) :=GI qs (by tp)
      _ = Q^(q3 0):=by rw[<- Ao b,qj]
    ·change |((L.mulVec l 2*L.mulVec (λj=>(m j:o)*vk j) 0 -
       L.mulVec l 0*L.mulVec (λj=>(m j:o)*vk j) 2:o):J)|<=Q^(q3 1)
     p0
     v qj:-(ε'/24)+(w 2+w 0)=q3 1:=by so[q3,A2];rg
     calc _ ≤ 2*t*q2*Q^(w 2+w 0):=qD 2 0
      _ ≤ Q^(-(ε'/24))*Q^(w 2+w 0) :=GI qs (by tp)
      _ = Q^(q3 1):=by rw[<- Ao b,qj]
    ·change |((L.mulVec l 0*L.mulVec (λj=>(m j:o)*vk j) 1 -
       L.mulVec l 1*L.mulVec (λj=>(m j:o)*vk j) 0:o):J)|<=Q^(q3 2)
     p0
     v qj:-(ε'/24)+(w 0+w 1)=q3 2:=by so[q3,A2];rg
     calc _ ≤ 2*t*q2*Q^(w 0+w 1):=qD 0 1
      _ ≤ Q^(-(ε'/24))*Q^(w 0+w 1) :=GI qs (by tp)
      _ = Q^(q3 2):=by rw[<- Ao b,qj]
   v qC:∀ (vk:O 3->o) (p:U) (hp:p.Prime) (kh:p=2∨p=3)
     (cp:O 3->J) (ke:∀ j,X4 p (d j)=Q^(cp j)) (i:O 3),
     X4 p (Xu l (λj=>(m j:o)*vk j) i)<=Q^((∑ r:O 3,cp r)-cp i):=by
    intro vk p hp kh cp ke i;v vm:∀ j,X4 p (l j)<=Q^(cp j):=λj =>(ke j) ▸ q7 v1 p hp kh j;v vn:∀ j,X4 p ((m j:o)*vk j)<=Q^(cp j):=λj =>(ke j) ▸ q7 vk p hp kh j
    v qD:∀ j k:O 3,X4 p (l j*((m k:o)*vk k)-l k*((m j:o)*vk j))<=Q^(cp j+cp k):=by
     i2 j k;rw[HU];tr GQ (Xa hp _ _) (GY ?_ ?_)
     ·rw[X9 hp]
      calc X4 p (l j)*X4 p ((m k:o)*vk k) ≤ Q^(cp j)*Q^(cp k) :=GJ (vm j) (vn k) (X6 _ _) (by tp)
       _ = Q^(cp j+cp k):=(Ao b _ _).symm
     ·rw[X8,X9 hp]
      calc X4 p (l k)*X4 p ((m j:o)*vk j) ≤ Q^(cp k)*Q^(cp j) :=GJ (vm k) (vn j) (X6 _ _) (by tp)
       _ = Q^(cp j+cp k):=by rw[<- Ao b,Hc]
    fc i
    ·change X4 p (l 1*((m 2:o)*vk 2)-l 2*((m 1:o)*vk 1))<=Q^((∑ r:O 3,cp r)-cp 0)
     v qj:(∑ r:O 3,cp r)-cp 0=cp 1+cp 2:=by rw[A2];rg
     rw[qj];te qD 1 2
    ·change X4 p (l 2*((m 0:o)*vk 0)-l 0*((m 2:o)*vk 2))<=Q^((∑ r:O 3,cp r)-cp 1)
     v qj:(∑ r:O 3,cp r)-cp 1=cp 2+cp 0:=by rw[A2];rg
     rw[qj];te qD 2 0
    ·change X4 p (l 0*((m 1:o)*vk 1)-l 1*((m 0:o)*vk 0))<=Q^((∑ r:O 3,cp r)-cp 2)
     v qj:(∑ r:O 3,cp r)-cp 2=cp 0+cp 1:=by rw[A2];rg
     rw[qj];te qD 0 1
   v kU:∀ i,∃ k∈ID,q3 i<=(k:J)*qd∧(k:J)*qd<=q3 i+qd :=λi=>XV 13 qd (by nn) qM (q3 i) (k9 i);v ja:∀ i,∃ k∈ID,k7 i<=(k:J)*qd∧(k:J)*qd<=k7 i+qd :=λi=>XV 13 qd (by nn) qM (k7 i) (ks i);v ji:∀ i,∃ k∈ID,k8 i<=(k:J)*qd∧(k:J)*qd<=k8 i+qd :=λi=>XV 13 qd (by nn) qM (k8 i) (kw i)
   choose k1 hk1I hk1_ge hk1_le using kU
   choose k2 hk2I hk2_ge hk2_le using ja
   choose k3 hk3I hk3_ge hk3_le using ji
   let g0:(O 3->o) × (O 3->o) × (O 3->o):=(k1,k2,k3)
   v qp:g0∈GD:=by
    tr AT ⟨?_,?_,?_,?_,?_⟩
    ·te C2 ⟨Bd hk1I,C2 ⟨Bd hk2I,Bd hk3I⟩⟩
    ·v jl:∑ i:O 3,(cD k1 i+cD k2 i+cD k3 i)<=(∑ i:O 3,(q3 i+k7 i+k8 i))+9*qd:=by
      so[A2,cD];linarith [hk1_le 0,hk1_le 1,hk1_le 2,hk2_le 0,hk2_le 1,hk2_le 2,hk3_le 0,hk3_le 1,hk3_le 2]
     v vD:9*qd=ε'/16:=by so[qd];rg
     tl
    ·ti i;v h1:=k9 i;rw[H1] at h1 ⊢;so[cD];l0 <;> linarith [hk1_ge i,hk1_le i]
    ·ti i;v h1:=ks i;rw[H1] at h1 ⊢;so[cD];l0 <;> linarith [hk2_ge i,hk2_le i]
    ·ti i;v h1:=kw i;rw[H1] at h1 ⊢;so[cD];l0 <;> linarith [hk3_ge i,hk3_le i]
   v jt:Q<=Qmax_D g0 qp:=by
    ta hQmax_D g0 qp d kX;tr ⟨w1,w2,j3,j7,vc,?_,?_,?_,?_,?_,?_⟩
    ·ti i;te GQ (k4 v2 q1 j6 kf i)
      (A1 (GT q0) (hk1_ge i))
    ·ti i;te GQ (k4 v3 q2 jH HF i)
      (A1 (GT q0) (hk1_ge i))
    ·ti i;te GQ (qC v2 2 AA (Or.inl rfl) c2 qA i)
      (A1 (GT q0) (hk2_ge i))
    ·ti i;te GQ (qC v3 2 AA (Or.inl rfl) c2 qA i)
      (A1 (GT q0) (hk2_ge i))
    ·ti i;te GQ (qC v2 3 At (Or.inr rfl) c3 qy i)
      (A1 (GT q0) (hk3_ge i))
    ·ti i;te GQ (qC v3 3 At (Or.inr rfl) c3 qy i)
      (A1 (GT q0) (hk3_ge i))
   v v4:(BT (max 0 (Qmax_D g0 qp)):J)<=(ND:J):=by
    tm (Finset.le_sup (f:=λg:{x // x∈GD}=>BT (max 0 (Qmax_D g.1 g.2)))
     (Cb GD ⟨g0,qp⟩))
   v qz:Q<=(N:J) :=
    calc Q ≤ Qmax_D g0 qp:=jt
     _ ≤ max 0 (Qmax_D g0 qp):=GV _ _
     _ ≤ (BT (max 0 (Qmax_D g0 qp)):J):=Cp _
     _ ≤ (ND:J):=v4
     _ ≤ max (NP:J) (ND:J):=GV _ _
     _ ≤ max Q_init (max (NP:J) (ND:J)):=GV _ _
     _ ≤ (N:J):=Cp _
   change (Z0 d:J)<=(N:J) at qz;tm qz
lemma W6 (n:U)(b:n=2∨n=3)(L:Matrix (O n) (O n) o)(p:L.det≠0)(k:J)(j:0<k) :∃ H:Finset (O n->o),(∀ a∈H,a≠0) ∧ ∀ x:O n->o,x≠0 ->(∀ i,x i≠0) ->(∀ i,(L.mulVec x) i≠0) ->(∏ i:O n,(|(L.mulVec x i:J)| * (2:J)^(-((x i).natAbs.factorization 2:o)) * (3:J)^(-((x i).natAbs.factorization 3:o)))) < ((Z0 x:J))^(-k) ->∃ a∈H,∑ i:O n,a i*x i=0:=by
 rcases b with rfl | rfl
 ·obtain⟨H,q,w⟩:=W0 L p k j;tr ⟨H,q,λx hx hxn hLx hineq=>w x hx hxn hLx ?_⟩;convert hineq using 1;tr AO rfl λi _=>?_;sp[X4,hxn i]
 ·obtain⟨H,q,w⟩:=W5 L p k j;tr ⟨H,q,λx hx hxn hLx hineq=>w x hx hxn hLx ?_⟩;convert hineq using 1;tr AO rfl λi _=>?_;sp[X4,hxn i]
end
section
open Finset BigOperators
def W7 {n:U}(x:O n->o):U :=CQ (λi=>(x i).natAbs)
lemma W8 {n:U}(x:O n->o)(i:O n):(x i).natAbs<=W7 x :=Finset.le_sup (f:=λj=>(x j).natAbs) (A5 i)
lemma W9 {n:U}{x:O n->o}{B:U} :W7 x<=B ↔ ∀ i,(x i).natAbs<=B:=by sp[W7,Bm]
abbrev Wa:=W6
lemma Wb {k a m:U}(p:m % 2=1)(w:0<a)(j:2^k∣a*m):2^k<=a:=by v q:Nat.Coprime (2^k) m :=(Nat.prime_two.coprime_iff_not_dvd.mpr (by to)).pow_left k;v hdvd':2^k∣a:=q.dvd_of_dvd_mul_right j;te Cv w hdvd'
lemma Wc (k m:U)(w:m≠0) :k<=(2^k*m).factorization 2:=by
 v q:2^k∣2^k*m:=dvd_mul_right _ _
 v j:2^k*m≠0:=by tp
 te (E4 AA j).mp q
lemma Wd (k m:U)(w:m≠0) :k<=(3^k*m).factorization 3:=by
 v q:3^k∣3^k*m:=dvd_mul_right _ _
 v j:3^k*m≠0:=by tp
 te (E4 At j).mp q
lemma We {j:J}(y:0<j){B:J}{x r c e w:U}(m:0<x)(u:c % 2=1)(p:x+1=2^r*c)(f:((e+w:U):J)<=B) :((r+e+w:U):J)<=(1+j)*B5 2 ((x:J)+1)+B:=by
 v g:(2:J)^r<=(x:J)+1:=(by v q:2^r<=x+1:=(by rw[p];te CW _ (by to));tm q);v d:(r:J)<=B5 2 ((x:J)+1):=(by v z:B5 2 ((2:J)^r)<=B5 2 ((x:J)+1) :=Real.logb_le_logb_of_le (b:=2) (by nn) (by tp) g;rwa [Ee,Cz (by nn),He] at z)
 v k:0<=B5 2 ((x:J)+1) :=Ge (by nn) (by tm (show 1<=x+1 by to))
 push_cast at f ⊢;tn
lemma Wf {s j:J}(qi:0<s)(qa:0<j)(qg:2*j<=s)(qf:j<=1){M:J}(hM:1<=M){x r c e y q w:U}(_hx:0<x)(hc:c % 2=1)(q9:x+1=2^r*c)(hy:y % 2=1)(h3:3^r*c=2^e*y+1)(qh:w % 2=1)(q7:y+1=2^q*w)(q8:((2^(e+q)*w:U):J)^(-j)<= M*(w:J)*(3:J)^(-(r:o))) :((r+e+q:U):J)<=(1+s)*B5 2 ((x:J)+1)+(B5 2 (2*M)+1):=by
 v a:0<c:=by to
 v q5:0<w:=by to
 v l:0<y:=by to
 v qe:2^(e+q)*w=3^r*c+2^e-1:=by
  v n:2^(e+q)*w=2^e*(y+1):=(by rw[Hn,Hb,<- q7])
  v h2:2^e*(y+1)=2^e*y+2^e:=by rg
  to
 v qc:2^e<3^r*c:=by
  have:2^e<=2^e*y:=CW _ l
  to
 v u:2^(e+q)*w<2*(3^r*c):=by to
 v p:(0:J)<((2^(e+q)*w:U):J):=by tp
 v k:(0:J)<((2*(3^r*c):U):J):=by tp
 v z:((2*(3^r*c):U):J)^(-j)<=((2^(e+q)*w:U):J)^(-j):=(by rw[Ch k.le,Ch p.le];ta inv_anti₀ (Ag p j);te D5 p.le (by tm u.le) qa.le);v g:(w:J)*(3:J)^(-(r:o))<=2*(c:J)*(2:J)^(-((e+q:U):o)):=(by rw[H4,H5,H4,H5];v n:(2:J)^(e+q)*(w:J)<=2*((3:J)^r*(c:J)):=(by tm u.le);rw[<- Hp,<- Hp,I9 (by tp) (by tp)];tl)
 v d:((2*(3^r*c):U):J)^(-j)<=2*M*(c:J)*(2:J)^(-((e+q:U):o)):=by
  calc ((2*(3^r*c):U):J)^(-j) ≤ ((2^(e+q)*w:U):J)^(-j):=z
   _ ≤ M*(w:J)*(3:J)^(-(r:o)):=q8
   _ = M*((w:J)*(3:J)^(-(r:o))):=by rg
   _ ≤ M*(2*(c:J)*(2:J)^(-((e+q:U):o))) :=GH g (by tp)
   _ = 2*M*(c:J)*(2:J)^(-((e+q:U):o)):=by rg
 v m:(2:J)^(e+q)<=2*M*(c:J)*((2*(3^r*c):U):J)^j:=(by rw[Ch k.le,H4,H5] at d;v h2:(2:J)^(e+q)*(((2*(3^r*c):U):J)^j)⁻¹<=(2:J)^(e+q)*(2*M*(c:J)*((2:J)^(e+q))⁻¹) :=GH d (by tp);v h3:(2:J)^(e+q)*(2*M*(c:J)*((2:J)^(e+q))⁻¹)=2*M*(c:J):=(by f0);rw[h3] at h2;v h4:=GI h2 (Ag k j).le;rwa [Hb,HW (Ag k j).ne',He] at h4)
 v q0:(3:J)^r<=(2:J)^(2*r):=by
  rw[Ho]
  have:(3:J)<=(2:J)^2:=by nn
  te Hk (by tp) this r
 v t:((2*(3^r*c):U):J)<=2*(2:J)^(2*r)*(c:J):=by
  p0
  nlinarith [q0,(show (0:J)<=(c:J) by tp)]
 v q2:((e+q:U):J)<=B5 2 (2*M*(c:J)*((2*(3^r*c):U):J)^j):=(by v h:=Real.logb_le_logb_of_le (b:=2) (by nn) (by tp) m;rwa [Ee,Cz (by nn),He] at h);v f:B5 2 (2*M*(c:J)*((2*(3^r*c):U):J)^j)<=B5 2 (2*M)+B5 2 (c:J) +j*(1+2*(r:J)+B5 2 (c:J)):=(by rw[DE (by tp) (by tp),DE (by tp) (by tp),Real.logb_rpow_eq_mul_logb_of_pos k];v q6:B5 2 ((2*(3^r*c):U):J)<=1+2*(r:J)+B5 2 (c:J):=(by v n:=Real.logb_le_logb_of_le (b:=2) (by nn) k t;rw[DE (by tp) (by tp),DE (by nn) (by tp),Cz (by nn),Ee,Cz (by nn),He] at n;push_cast at n ⊢;tl);tn)
 v q1:B5 2 ((x:J)+1)=(r:J)+B5 2 (c:J):=by
  v hx':(x:J)+1=(2:J)^r*(c:J):=by tm q9
  rw[hx',DE (by tp) (by tp),Ee,Cz (by nn),He]
 v q4:0<=B5 2 (c:J) :=Ge (by nn) (by tm a);rw[q1];push_cast at q2 f ⊢
 have:j<=s:=by tl
 tn
lemma Wg:Collatz.S.S0336:=by
 intro η q8
 set ε:J:=min (η/2) (1/4)
 v qh:0<ε:=lt_min (by tl) (by nn)
 v qu:2*ε<=η:=by
  have:ε<=η/2:=GW _ _
  tl
 v qt:ε<=1:=by
  have:ε<=1/4:=GX _ _
  tl
 let L₃:Matrix (O 3) (O 3) o:=![![1,0,0],![0,0,1],![1,-1,-1]]
 v qE:L₃.det≠0:=by decide
 obtain⟨H₃,qg,qz⟩:=Wa 3 (Or.inr rfl) L₃ qE ε qh
 v qK:∀ a∈H₃,∃ Ca:J,∀ x r c e y r' c':U,0<x ->c % 2=1->x+1=2^r*c ->y % 2=1->3^r*c=2^e*y+1 ->c' % 2=1->y+1=2^r'*c' ->a 0*((2^(e+r')*c':U):o)+a 1*((3^r*c:U):o) +a 2*((2^e:U):o)=0 ->((r+e+r':U):J)<=(1+η)*B5 2 ((x:J)+1)+Ca:=by
  i2 a n;v qH:a≠0:=qg a n;bc l:a 2=0
  ·tr ⟨(a 1).natAbs,λx r c e y r' c' hx hc hxc hy h3 hc' hy' heq=>?_⟩;rw[l,Hh,Hi] at heq
   v qv:a 1≠0:=by
    ti m;rw[m,Hh,Hi] at heq
    v qx:((2^(e+r')*c':U):o)≠0:=by
     have:0<c':=by to
     tp
    v k3:a 0=0:=(mul_eq_zero.mp heq).resolve_right qx;ta qH;ext i;fc i <;> assumption
   v qA:(2^(e+r'):o)∣a 1*((3^r*c:U):o):=(by tr ⟨-a 0*(c':o),?_⟩;push_cast at heq ⊢;tl)
   v qG:2^(e+r')∣(a 1).natAbs*(3^r*c):=by
    have:=F5 qA
    simpa [AX,ET] using this
   v qQ:(3^r*c) % 2=1:=(by rw[Nat.mul_mod,Nat.pow_mod];norm_num [hc]);v qo:=Wb qQ (AD qv) qG;v q5:((e+r':U):J)<=((a 1).natAbs:J):=(by v m:e+r'<2^(e+r'):=Eb;tm (GQ m.le qo));te We q8 hx hc hxc q5
  ·bc qs:a 1=a 2
   ·tr ⟨(a 2).natAbs,λx r c e y r' c' hx hc hxc hy h3 hc' hy' heq=>?_⟩
    v g:((2^(e+r')*c':U):o)-((3^r*c:U):o)-((2^e:U):o)=-1:=by
     v m:2^(e+r')*c'=2^e*(y+1):=by rw[Hn,Hb,<- hy']
     v h1':2^e*(y+1)=2^e*y+2^e:=by rg
     v h2:2^(e+r')*c'+1=3^r*c+2^e:=by to
     v qJ:((2^(e+r')*c':U):o)+1=((3^r*c:U):o)+((2^e:U):o):=(by tm h2);tl
    v qR:(a 0+a 2)*((2^(e+r')*c':U):o)=-a 2:=(by rw[qs] at heq;linear_combination heq+a 2*g)
    v qd:2^(e+r')∣(a 2).natAbs:=by
     v qX:(2^(e+r'):o)∣-a 2:=by tr ⟨(a 0+a 2)*(c':o),?_⟩;push_cast at qR ⊢;tl
     have:=F5 qX
     simpa [Gn,ET] using this
    v qo:2^(e+r')<=(a 2).natAbs:=Cv (AD l) qd;v q5:((e+r':U):J)<=((a 2).natAbs:J):=(by v m:e+r'<2^(e+r'):=Eb;tm (GQ m.le qo));te We q8 hx hc hxc q5
   ·let L₂:Matrix (O 2) (O 2) o:=![![1,0],![a 0+a 2,a 1-a 2]];v qB:L₂.det≠0:=(by rw[Matrix.det_fin_two];sp[L₂];te sub_ne_zero.mpr qs);obtain⟨H₂,qf,qI⟩:=Wa 2 (Or.inl rfl) L₂ qB ε qh;let M₂:U:=H₂.sup (λu=>(u 1*a 2).natAbs);tr ⟨max (M₂:J) (B5 2 (2*((a 2).natAbs:J))+1),λx r c e y r' c' hx hc hxc hy h3 hc' hy' heq=>?_⟩
    v d:0<c:=by to
    v p:0<c':=by to
    v qC:0<y:=by to
    let X:o:=(2^(e+r')*c':U);let Y:o:=(3^r*c:U);let Z:o:=(2^e:U)
    v g:X-Y-Z=-1:=by
     v m:2^(e+r')*c'=2^e*(y+1):=by rw[Hn,Hb,<- hy']
     v h1':2^e*(y+1)=2^e*y+2^e:=by rg
     v h2:2^(e+r')*c'+1=3^r*c+2^e:=by to
     v qJ:X+1=Y+Z:=by so[X,Y,Z];tm h2
     tl
    v k:(a 0+a 2)*X+(a 1-a 2)*Y=-a 2:=(by change a 0*X+a 1*Y+a 2*Z=0 at heq;linear_combination heq+a 2*g);let v:O 2->o:=![X,Y];v q3:v≠0:=(by ti hv;have:=congr_fun hv 0;simp[v,X] at this;to)
    v j:∀ i,v i≠0:=by
     ti i;fc i
     ·sp[v,X];tp
     ·sp[v,Y];tp
    v q:∀ i,(L₂.mulVec v) i≠0:=by
     ti i;fc i
     ·sp[L₂,v,Matrix.mulVec,dotProduct,Bs,X];tp
     ·sp[L₂,v,Matrix.mulVec,dotProduct,Bs,k,l]
    v q2:Y<=X:=by
     have:1<=Z:=by so[Z];tm G2
     tl
    v qq:W7 v=2^(e+r')*c':=by
     ta le_antisymm
     ·rw[W9];ti i;fc i
      ·so[v,AF,X,Az];te HE _
      ·change Y.natAbs<=X.natAbs;so[X,Y,Az];te EJ q2
     ·simpa only [v,AF,X,Az] using W8 v 0
    bc b:(∏ i:O 2,(|(L₂.mulVec v i:J)| *(2:J)^(-((v i).natAbs.factorization 2:o)) *(3:J)^(-((v i).natAbs.factorization 3:o)))) <((W7 v:J))^(-ε)
    ·obtain⟨u,hu,z⟩:=qI v q3 j q b;rw[Bs] at z;simp only [v,AF,B6,Bu] at z
     set Δ:o:=u 0*(a 1-a 2)-u 1*(a 0+a 2)
     v q0:Δ*X=u 1*a 2:=by
      have:=congr_arg (λt=>u 1*t) k
      have:=congr_arg (λt=>(a 1-a 2)*t) z
      tl
     v qp:Δ*Y=-u 0*a 2:=by
      have:=congr_arg (λt=>u 0*t) k
      have:=congr_arg (λt=>(a 0+a 2)*t) z
      tl
     v ql:Δ≠0:=(by ti qM;rw[qM,Hh] at q0 qp;v k5:u 1=0:=(mul_eq_zero.mp q0.symm).resolve_right l;v k6:u 0=0:=neg_eq_zero.mp ((mul_eq_zero.mp qp.symm).resolve_right l);ta qf u hu;ext i;fc i <;> assumption);v qL:X.natAbs<=(u 1*a 2).natAbs:=(by v qd:X.natAbs∣(u 1*a 2).natAbs:=(by rw[<- q0,AX];te dvd_mul_left _ _);v k0:(u 1*a 2).natAbs≠0:=(by rw[<- q0,AX];te HB (Aw ql) (by so[X,Az];tp));te Cv (AQ k0) qd)
     v qi:2^(e+r')<=M₂:=by
      calc 2^(e+r') ≤ 2^(e+r')*c':=CW _ p
       _ = X.natAbs:=by so[X,Az]
       _ ≤ (u 1*a 2).natAbs:=qL
       _ ≤ M₂:=Finset.le_sup (f:=λu => (u 1*a 2).natAbs) hu
     v q5:((e+r':U):J)<=(M₂:J):=(by v m:e+r'<2^(e+r'):=Eb;tm (GQ m.le qi))
     te GQ (We q8 hx hc hxc q5)
      (by linarith [GU (M₂:J) (B5 2 (2*((a 2).natAbs:J))+1)])
    ·push Not at b
     v w:(∏ i:O 2,(|(L₂.mulVec v i:J)| *(2:J)^(-((v i).natAbs.factorization 2:o)) *(3:J)^(-((v i).natAbs.factorization 3:o))))<=((a 2).natAbs:J)*(c':J)*(3:J)^(-(r:o)):=by
      rw[G5];v qc:(L₂.mulVec v) 0=X:=(by sp[L₂,v,Matrix.mulVec,dotProduct,Bs]);v qe:(L₂.mulVec v) 1=-a 2:=(by sp[L₂,v,Matrix.mulVec,dotProduct,Bs,k]);rw[qc,qe];so[v,AF,B6,Bu];v qb:e+r'<=X.natAbs.factorization 2:=(by simpa only [X,Az] using Wc (e+r') c' p.ne');v qa:r<=Y.natAbs.factorization 3:=(by simpa only [Y,Az] using Wd r c d.ne');v k1:(2:J)^(-(X.natAbs.factorization 2:o))<=(2:J)^(-((e+r':U):o)):=(by rw[H4,H4,H5,H5];te inv_anti₀ (by tp) (Hl (by nn) qb));v qZ:(3:J)^(-(Y.natAbs.factorization 3:o))<=(3:J)^(-(r:o)):=(by rw[H4,H4,H5,H5];te inv_anti₀ (by tp) (Hl (by nn) qa));v qT:(3:J)^(-(X.natAbs.factorization 3:o))<=1:=(by rw[H4,H5];te inv_le_one_of_one_le₀ (Hm (by nn)));v qW:(2:J)^(-(Y.natAbs.factorization 2:o))<=1:=(by rw[H4,H5];te inv_le_one_of_one_le₀ (Hm (by nn)));v q4:|(X:J)|=(2:J)^(e+r')*(c':J):=(by so[X,Ai];rw[Hw (by tp)];p0;rfl);v qn:|((-a 2:o):J)|=((a 2).natAbs:J):=(by rw[Ft,abs_neg,<- AW,<- Ap,Ai]);rw[q4,qn]
      v q6:(2:J)^(e+r')*(c':J) *(2:J)^(-(X.natAbs.factorization 2:o)) *(3:J)^(-(X.natAbs.factorization 3:o))<=(c':J):=by
       calc (2:J)^(e+r')*(c':J) *(2:J)^(-(X.natAbs.factorization 2:o)) *(3:J)^(-(X.natAbs.factorization 3:o)) ≤ (2:J)^(e+r')*(c':J)*(2:J)^(-((e+r':U):o))*1:=by
              gcongr
        _ = (c':J):=by rw[H4,H5];f0
      v q7:((a 2).natAbs:J) *(2:J)^(-(Y.natAbs.factorization 2:o)) *(3:J)^(-(Y.natAbs.factorization 3:o))<=((a 2).natAbs:J)*(3:J)^(-(r:o)):=by
       calc ((a 2).natAbs:J) *(2:J)^(-(Y.natAbs.factorization 2:o)) *(3:J)^(-(Y.natAbs.factorization 3:o)) ≤ ((a 2).natAbs:J)*1*(3:J)^(-(r:o)):=by gcongr
        _ = ((a 2).natAbs:J)*(3:J)^(-(r:o)):=by rg
      calc _ ≤ (c':J)*(((a 2).natAbs:J)*(3:J)^(-(r:o))) :=GJ q6 q7 (by tp) (by tp)
       _ = ((a 2).natAbs:J)*(c':J)*(3:J)^(-(r:o)):=by rg
     rw[qq] at b;v qw:=GQ b w;v qU:(1:J)<=((a 2).natAbs:J):=(by tm (AD l));v hb:=Wf q8 qh qu qt qU hx hc hxc hy h3 hc' hy' qw
     te GQ hb
      (by linarith [GV (M₂:J) (B5 2 (2*((a 2).natAbs:J))+1)])
 choose fC hfC using qK
 let C_all:J:=H₃.attach.fold max (B5 2 2+1) (λx=>fC x.1 x.2)
 v qj:B5 2 2+1<=C_all:=by
  change B5 2 2+1<=H₃.attach.fold max (B5 2 2+1) (λx=>fC x.1 x.2)
  induction H₃.attach using Finset.induction_on with
  | empty => s0
  | @insert x s hx ih => rw[G3 hx];te le_max_of_le_right ih
 v qr:∀ a (n:a∈H₃),fC a n<=C_all:=by
  i2 a n;v q9:(⟨a,n⟩:{x // x∈H₃})∈H₃.attach:=Cb H₃ ⟨a,n⟩;change fC a n<=H₃.attach.fold max (B5 2 2+1) (λx=>fC x.1 x.2)
  generalize H₃.attach=S at q9 ⊢
  induction S using Finset.induction_on with
  | empty => simp at q9
  | @insert y s hy ih =>
   rw[G3 hy];rcases Finset.mem_insert.mp q9 with rfl | hs
   ·te GU _ _
   ·te le_max_of_le_right (ih hs)
 tr ⟨C_all,λx r c e y r' c' hx hc hxc hy h3 hc' hy'=>?_⟩
 v d:0<c:=by to
 v p:0<c':=by to
 v qC:0<y:=by to
 let X:o:=(2^(e+r')*c':U);let Y:o:=(3^r*c:U);let Z:o:=(2^e:U)
 v g:X-Y-Z=-1:=by
  v m:2^(e+r')*c'=2^e*(y+1):=by rw[Hn,Hb,<- hy']
  v h1':2^e*(y+1)=2^e*y+2^e:=by rg
  v h2:2^(e+r')*c'+1=3^r*c+2^e:=by to
  v qJ:X+1=Y+Z:=by so[X,Y,Z];tm h2
  tl
 let v:O 3->o:=![X,Y,Z];v q3:v≠0:=(by ti hv;have:=congr_fun hv 0;simp[v,X] at this;to)
 v j:∀ i,v i≠0:=by
  ti i;fc i
  ·sp[v,X];tp
  ·sp[v,Y];tp
  ·sp[v,Z]
 v q:∀ i,(L₃.mulVec v) i≠0:=by
  ti i;fc i
  ·sp[L₃,v,Matrix.mulVec,dotProduct,A2,X];tp
  ·sp[L₃,v,Matrix.mulVec,dotProduct,A2,Z]
  ·change (L₃.mulVec v) 2≠0
   have:(L₃.mulVec v) 2=X-Y-Z:=by sp[L₃,v,Matrix.mulVec,dotProduct,A2];rg
   rw[this,g];nn
 v q2:Y<=X:=by
  have:1<=Z:=by so[Z];tm G2
  tl
 v qy:Z<=X:=by
  have:1<=Y:=by so[Y];tm (BU (H3 (by decide) r) d)
  tl
 v qq:W7 v=2^(e+r')*c':=by
  ta le_antisymm
  ·rw[W9];ti i;fc i
   ·so[v,AF,X,Az];te HE _
   ·change Y.natAbs<=X.natAbs;so[X,Y,Az];te EJ q2
   ·change Z.natAbs<=X.natAbs;so[X,Z,Az];te EJ qy
  ·simpa only [v,AF,X,Az] using W8 v 0
 bc b:(∏ i:O 3,(|(L₃.mulVec v i:J)| *(2:J)^(-((v i).natAbs.factorization 2:o)) *(3:J)^(-((v i).natAbs.factorization 3:o)))) <((W7 v:J))^(-ε)
 ·obtain⟨a,n,q1⟩:=qz v q3 j q b;rw[A2] at q1;simp only [v,AF,B6,Bu,Ck,CJ] at q1;v hb:=hfC a n x r c e y r' c' hx hc hxc hy h3 hc' hy' q1;te GQ hb (by linarith [qr a n])
 ·push Not at b
  v w:(∏ i:O 3,(|(L₃.mulVec v i:J)| *(2:J)^(-((v i).natAbs.factorization 2:o)) *(3:J)^(-((v i).natAbs.factorization 3:o))))<=1*(c':J)*(3:J)^(-(r:o)):=by
   rw[Dj];v qc:(L₃.mulVec v) 0=X:=(by sp[L₃,v,Matrix.mulVec,dotProduct,A2]);v qe:(L₃.mulVec v) 1=Z:=(by sp[L₃,v,Matrix.mulVec,dotProduct,A2])
   v qP:(L₃.mulVec v) 2=-1:=by
    have:(L₃.mulVec v) 2=X-Y-Z:=by sp[L₃,v,Matrix.mulVec,dotProduct,A2];rg
    rw[this,g]
   rw[qc,qe,qP];simp only [v,AF,B6,Bu,Ck,CJ];v qb:e+r'<=X.natAbs.factorization 2:=(by simpa only [X,Az] using Wc (e+r') c' p.ne');v qa:r<=Y.natAbs.factorization 3:=(by simpa only [Y,Az] using Wd r c d.ne');v qN:e<=Z.natAbs.factorization 2:=(by simpa only [Z,Az,He] using Wc e 1 one_ne_zero);v k1:(2:J)^(-(X.natAbs.factorization 2:o))<=(2:J)^(-((e+r':U):o)):=(by rw[H4,H4,H5,H5];te inv_anti₀ (by tp) (Hl (by nn) qb));v qZ:(3:J)^(-(Y.natAbs.factorization 3:o))<=(3:J)^(-(r:o)):=(by rw[H4,H4,H5,H5];te inv_anti₀ (by tp) (Hl (by nn) qa));v k4:(2:J)^(-(Z.natAbs.factorization 2:o))<=(2:J)^(-(e:o)):=(by rw[H4,H4,H5,H5];te inv_anti₀ (by tp) (Hl (by nn) qN));v qT:(3:J)^(-(X.natAbs.factorization 3:o))<=1:=(by rw[H4,H5];te inv_le_one_of_one_le₀ (Hm (by nn)));v qW:(2:J)^(-(Y.natAbs.factorization 2:o))<=1:=(by rw[H4,H5];te inv_le_one_of_one_le₀ (Hm (by nn)));v k2:(3:J)^(-(Z.natAbs.factorization 3:o))<=1:=(by rw[H4,H5];te inv_le_one_of_one_le₀ (Hm (by nn)));v q4:|(X:J)|=(2:J)^(e+r')*(c':J):=(by so[X,Ai];rw[Hw (by tp)];p0;rfl);v qD:|(Z:J)|=(2:J)^e:=(by so[Z,Ai];rw[Hw (by tp)];p0;rfl);rw[q4,qD];so[Ft,Fq,abs_neg,abs_one,Hf]
   v qY:(2:J)^(e+r')*(c':J) *(2:J)^(-(X.natAbs.factorization 2:o)) *(3:J)^(-(X.natAbs.factorization 3:o))<=(c':J):=by
    calc _ ≤ (2:J)^(e+r')*(c':J)*(2:J)^(-((e+r':U):o))*1:=by gcongr
     _ = (c':J):=by rw[H4,H5];f0
   v q6:(2:J)^e *(2:J)^(-(Y.natAbs.factorization 2:o)) *(3:J)^(-(Y.natAbs.factorization 3:o))<=(2:J)^e*(3:J)^(-(r:o)):=by
    calc _ ≤ (2:J)^e*1*(3:J)^(-(r:o)):=by gcongr
     _ = (2:J)^e*(3:J)^(-(r:o)):=by rg
   v q7:(2:J)^(-(Z.natAbs.factorization 2:o)) *(3:J)^(-(Z.natAbs.factorization 3:o))<=(2:J)^(-(e:o)):=by
    calc _ ≤ (2:J)^(-(e:o))*1:=by gcongr
     _ = (2:J)^(-(e:o)):=by rg
   calc _ ≤ (c':J)*((2:J)^e*(3:J)^(-(r:o)))*(2:J)^(-(e:o)):=by
           gcongr
    _ = (c':J)*(3:J)^(-(r:o))*((2:J)^e*(2:J)^(-(e:o))):=by rg
    _ = (c':J)*(3:J)^(-(r:o)):=by rw[H4,H5,H4,H5,mul_inv_cancel₀ (by tp),He]
  rw[qq] at b;v qw:=GQ b w;v hb:=Wf q8 qh qu qt (HE 1) hx hc hxc hy h3 hc' hy' qw
  v qV:B5 2 (2*1)+1=B5 2 2+1:=by ring_nf
  rw[qV] at hb;te GQ hb (by linarith [qj])
end
end A
theorem Collatz.P.S0336:Collatz.S.S0336:=A.Wg
