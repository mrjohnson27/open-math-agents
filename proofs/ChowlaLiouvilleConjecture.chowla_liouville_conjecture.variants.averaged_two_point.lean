import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture
import Mathlib
noncomputable section
open _root_ renaming Real->Z,Complex->O,Nat->V,Int->Y_
open _root_ renaming mul_le_mul_of_nonneg_left->q1,mul_le_mul_of_nonneg_right->q3,norm_mul->q8,one_div_le_one_div_of_le->qd,norm_sum_le->qe,div_le_div_of_nonneg_right->qf,DirichletCharacter->qg,nsmul_eq_mul->qj,le_of_eq->ql,div_le_iff₀->qn,div_le_div_iff₀->qo,div_le_div_of_nonneg_left->qp,sq_nonneg->qq,le_max_right->qs,le_max_left->qt,mul_comm->qv,norm_nonneg->qy,abs_of_nonneg->qz,le_div_iff₀->qB,div_eq_mul_inv->qE,mul_le_mul->qK,add_le_add->qL,norm_add_le->qU,pow_le_pow_left₀->za,one_mul->zb,mul_one->zc,le_rfl->zf,if_neg->zi,mul_nonneg->zk,abs_nonneg->zl,lt_of_lt_of_le->zq,mul_assoc->zr,one_le_pow₀->zv,IntervalIntegrable->zD,one_div->zL,mul_pow->zM,if_pos->zP,div_nonneg->zQ,div_le_one->zR,starRingEnd->x1,le_trans->x5,sq_le_sq₀->xg,integrableOn_exp_mul_Ioi->xj,norm_div->xm,min_le_right->xn,measurableSet_Ioi->xp,LSeriesSummable_of_bounded_of_one_lt_re->xr,DecidablePred->xu,div_le_div₀->xD,abs_of_pos->xK,add_zero->xL,min_le_left->xM,sq_pos_of_pos->xO,pow_pos->xP,div_le_one_of_le₀->xR,congr_arg->xS,norm_sub_le->xT,map_mul->xV,mul_ne_zero->jd,pow_le_pow_right₀->jl,mul_zero->jq,abs_of_nonpos->ju,TopologicalSpace->jy,zero_lt_one->jI,zero_le_one->jJ,smul_eq_mul->jK,mul_le_one₀->jL,intervalIntegrable_const->jR,continuous_const->jW,div_pos->k5,abs_mul->k6,tsum_congr->k7,mul_div_assoc->kd,mul_le_of_le_one_left->kf,map_sum->ki,continuous_finsetSum->kr,div_pow->kv,max_eq_right->kx,sub_zero->kH,pow_succ->kI,mul_one_div_cancel->kS,reduceIte->kU,max_eq_left->kV,le_abs_self->kW,zero_add->w2,dist_eq_norm->w4,norm_tsum_le_tsum_norm->w6,mul_left_cancel₀->w9,tsum_mul_tsum_of_summable_norm->wb,mul_left_comm->wf,AddCommMonoid->wg,mul_one_div->wl,ge_mem_nhds->wm,dvd_mul_of_dvd_right->wp,div_mul_cancel₀->wt,dvd_mul_of_dvd_left->wx,add_mul->wy,norm_zero->wC,inv_anti₀->wE,norm_one->wK,norm_inv->wL,Disjoint->wN,lt_of_le_of_lt->wP,NormedAddCommGroup->wQ,exists_hasDerivAt_eq_slope->wS,pow_mul->v1,mul_pos->v2,div_le_self->v6,sub_le_iff_le_add->v8,measurableSet_Ioc->v9,measurableSet_Ico->va,measurableSet_Ici->vb,decide_eq_true_eq->vc,dvd_mul_right->vj,zero_mul->vr,add_comm->vs,measurable_const->vu,sq_abs->vy,NeZero->vz,pow_add->vA,sub_nonneg->vC,pow_nonneg->vD,Squarefree->vF,min_eq_right->vH,le_of_mul_le_mul_left->vR,le_mul_of_one_le_left->vS,le_min->vV,norm_pow->vW,norm_neg->vX,le_total->y1,Summable->y2,lt_div_iff₀->y5,inv_ne_zero->y6,div_lt_iff₀->y9,mul_div_assoc'->yb,lt_or_gt_of_ne->yc,inv_eq_one_div->yd,integral_exp_mul_Ioi->yg,neg_div->yn,abs_of_neg->yF,one_div_mul_eq_div->yH,abs_neg->yP,norm_sub_rev->yU,le_div_iff₀'->yV,abs_sub_comm->yW,norm_prod->Qa,and_assoc->Qb,norm_sub_norm_le->Qc,one_le_mul_of_one_le_of_one_le->Qg,round->Qi,min_eq_left->Qk,NormedSpace->Ql,mul_div_cancel₀->Qp,sub_div->Qz,one_pow->QA,mul_sub->QB,inv_div->QC,dif_pos->QD,abs_div->QE,true_and->QP,congrArg->QQ,neg_le_abs->QV,max_le_iff->QW,div_lt_one->QX,Measurable->QY,sub_neg_eq_add->Z4,eq_inv_of_mul_eq_one_right->Z7,strictMono_nat_of_lt_succ->Z9,pow_succ'->Zt,dvd_trans->Zu,neg_mul->ZC,div_one->ZF,abs_sub->ZG,lt_of_not_ge->ZI,le_of_not_gt->ZJ,inv_le_comm₀->ZK,le_mul_of_one_le_right->ZL,SeminormedAddCommGroup->ZM,sub_self->Xl,neg_zero->Xn,le_or_gt->Xo,div_self->Xq,abs_zero->Xs,gt_mem_nhds->Xv,div_sub_div->Xw,mul_div_cancel_left₀->Xx,absurd->XS,one_le_div->XT,add_nonneg->XU,abs_add_le->XV,div_mul_eq_mul_div->J5,LocallyFiniteOrder->J6
open Real renaming log->q0,rpow_le_rpow_of_exponent_le->qk,sqrt->qr,rpow_def_of_pos->qC,exp->qI,log_le_log->qM,pi->qR,rpow_natCast->qS,rpow_le_rpow_of_nonpos->qX,log_le_sub_one_of_pos->z3,log_nonneg->z8,add_one_le_exp->ze,rpow_le_rpow->zs,log_pow->zw,rpow_nonneg->zz,rpow_mul->zA,sqrt_nonneg->zC,sqrt_le_sqrt->zJ,exp_add->zS,norm_of_nonneg->xb,rpow_pos_of_pos->xd,sqrt_eq_rpow->xo,rpow_neg->xt,rpow_one->xz,rpow_add->xE,norm_eq_abs->xH,log_rpow->j9,log_pos->jj,exp_pos->jk,log_le_iff_le_exp->jm,rpow_lt_one_of_one_lt_of_neg->jp,sin->jD,rpow_neg_one->jM,rpow_le_one_of_one_le_of_nonpos->jT,cos->jZ,sin_pos_of_pos_of_lt_pi->k3,exp_nat_mul->kj,sqrt_le_left->ky,exp_log->kN,hasDerivAt_rpow_const->w8,rpow_one_add'->wh,sqrt_sq->v3,le_log_iff_exp_le->ve,rpow_add_one->vI,exp_zero->vO,log_inv->yp,log_exp->yq,dist_eq->yr,log_le_log_iff->yy,rpow_sub->yS,log_mul->QF,log_div->QG,exp_neg->QH,exp_mul->QI,tendsto_log_atTop->QJ,sin_sq_add_cos_sq->QK,hasDerivAt_log->Zl,hasDerivAt_exp->Zm,sqrt_mul->Xt,sq_sqrt->Jb,log_one->Jc,le_sqrt->Jd,cos_neg->Je
open Finset renaming sum_congr->q2,sum_le_sum->q4,mem_filter->q5,Icc->q6,sum_le_sum_of_subset_of_nonneg->q9,mem_Icc->qb,mul_sum->qc,range->qu,sum_filter->qG,sum_add_distrib->qH,sum_const->qJ,mem_range->qV,sum_fiberwise_of_maps_to->qW,sum_filter_add_sum_filter_not->qY,card_le_card->z4,sum_comm->z5,sum_nonneg->z7,mem_product->zN,sum_mul_sum->x8,sum_sub_distrib->xe,filter_subset->xi,sum_insert->xk,sum_nbij'->j3,sum_mul_sq_le_sq_mul_sq->j8,sum_mul->ji,mem_insert->jn,Icc_eq_empty->js,prod_mul_distrib->jz,prod_nonneg->jC,mem_union->jG,sum_Icc_succ_top->jX,sum_eq_zero->k4,sum_subset->k8,sum_singleton->ke,sum_range_succ->kp,mem_union_left->kq,sum_image->kw,prod_le_prod->kG,mem_Ico->kM,mem_union_right->kO,Ico->kP,card_image_of_injective->kX,sum_product'->w5,single_le_sum->wi,mem_image->wG,mem_sdiff->wJ,card_range->wO,mem_coe->wW,mem_singleton->vm,card_union_le->vn,sum_union->vt,sum_Ico_succ_top->vv,induction_on->vx,mem_univ->y3,univ->ye,sum_empty->yo,card_image_le->yD,Icc_eq_empty_of_lt->yI,sum_div->yQ,prod_pos->yT,sum_le_card_nsmul->Q5,mem_insert_of_mem->Q6,prod_insert->Qm,mem_biUnion->Qn,sum_union_inter->Qv,sum_neg_distrib->Qw,card_biUnion_le->Qx,measurable_sum->Qy,prod_empty->QZ,prod_congr->Z1,sum_const_zero->Z6,abs_sum_le_sum_abs->Zc,sum_range_add->Zg,sum_eq_single->Zh,disjoint_left->Zi,sum_sdiff->Zv,sum_eq_sum_Ico_succ_bot->Zy,filter_subset_filter->XD,Ico_subset_Ico_right->XE,Icc_subset_Icc_right->XF,Ico_subset_Icc_self->XJ,prod_union->XX,filter_eq'->XY,card_empty->XZ
open Nat renaming cast_nonneg->q7,Prime->qh,mul_div_cancel'->qm,card_Icc->qx,le_div_iff_mul_le->qF,div_add_mod->qN,div_mul_le_self->qQ,floor_le->qT,le_of_dvd->qZ,floor->z6,lt_floor_add_one->z9,le_ceil->zB,ceil_lt_add_one->zE,le_floor->zT,cast_sub->zU,mul_le_mul_left->zV,ceil->zX,le_induction->zY,mul_div_cancel_left->zZ,dvd_of_mem_divisors->x0,mod_lt->x7,mul_pos->xc,pow_le_pow_right->xq,factorial->xs,div_pos->xx,floor_mono->xB,div_le_div_right->xJ,div_dvd_of_dvd->xU,cast_pos->xX,cast_one->xY,prime_of_mem_primeFactors->j7,le_mul_of_pos_right->jc,div_le_self->je,cast_mul->jo,primeFactors_mono->jv,pos_of_dvd_of_pos->jw,log->jE,mul_le_mul_right->jF,pow_log_le_self->jN,mul_div_le->jQ,div_le_iff_le_mul_add_pred->jS,pos_of_ne_zero->jY,div_lt_of_lt_mul->kg,prime_dvd_prime_iff_eq->kh,succ_pos->km,mem_divisors->kn,eq_of_mul_eq_mul_left->ko,mem_primeFactorsList->kz,sub_add_cancel->kB,add_sub_cancel->kC,pos_of_mem_divisors->kF,cast_ofNat->kR,le_mul_of_pos_left->kT,pow_le_pow_left->wj,sub_le->ws,one_le_two_pow->wv,prod_primeFactors_dvd->wA,lcm->wB,le_succ->wH,floor_natCast->wI,lt_pow_succ_log_self->wT,exists_prime_and_dvd->wU,mod_eq_of_lt->wX,gcd_dvd_left->wZ,cast_pow->vk,card_Ico->vl,mul_le_mul->vJ,cast_zero->vU,squarefree_mul->yi,log_mono_right->yj,factorial_succ->yk,cast_add->yt,gcd_dvd_right->yz,cast_le->yK,Coprime->yL,perm_primeFactorsList_mul->yO,totient_mul->Q0,lcm_ne_zero->Q3,lcm_dvd_iff->Q4,mem_primeFactorsList_mul->Q7,gcd->Q8,dvd_of_mem_primeFactors->Q9,lt_of_mul_lt_mul_left->Qo,find_spec->Qr,cast_max->Z5,div_lt_iff_lt_mul->Za,zero_le->Zf,primeFactors_mul->Zn,mul_mod_mul_left->Zo,lt_mul_div_succ->Zx,div_mul_cancel->ZN,coprime_primes->ZO,succ_le_of_lt->ZT,le_of_succ_le->ZU,factorial_pos->ZV,add_sub_of_le->ZW,le_add_right->Xy,factorial_le->Xz,dvd_antisymm->XA,div_eq_of_lt->XB,div_div_self->XC,sum_totient->XG,mul_add_mod->XH,mul_add_div->XI,find->XW,one_le_pow->J8,add_le_add->J9,cast_prod->Jf,add_assoc->Jg,sub_zero->Ji,sub_self->Jj,find_min->Jk,div_self->Jl
open ArithmeticFunction renaming vonMangoldt->qa,liouville->qD,moebius->xv,liouville_apply->xw,liouville_apply_mul->xN,vonMangoldt_nonneg->k9,moebius_apply_of_squarefree->kZ,cardFactors_apply_prime->w7,map_zero->vo,vonMangoldt_sum->vN,vonMangoldt_apply_prime->ZB,zeta_apply->Xg,zeta->Xh,one_apply->Xi,mul_apply->Xj,moebius_mul_coe_zeta->Xk,liouville_apply_one->XN
open Complex renaming norm_cpow_eq_rpow_re_of_pos->qi,exp->qO,norm_natCast->zo,ofReal_mul->zu,exp_add->zG,cpow_def_of_ne_zero->zI,I->zK,norm_real->zW,log->x3,ofReal_sum->xA,norm_ofNat->xC,ofReal_natCast->xF,norm_exp_ofReal_mul_I->jg,re_le_norm->kt,norm_conj->kD,cpow_add->w3,continuous_ofReal->wq,ofReal_cpow->v7,ofReal_log->vG,exp_log->yA,ofReal_pow->yJ,cpow_neg_one->yY,hasDerivAt_exp->Qh,exp_nat_mul->QN,cpow_neg->QS,ofReal_sin->Z2,ofReal_one->Z3,mul_conj'->Zb,mul_conj->Zq,exp_zero->Zr,exp_conj->Zs,ofReal_re->Zw,log_inv->Zz,exp_sum->ZA,neg_re->ZQ,mul_re->ZR,cos->XM,ofReal_neg->J0,ofReal_exp->J1,ofReal_div->J2,ofReal_cos->J3
open intervalIntegral renaming integral_finsetSum->qA,integral_const_mul->qP,integral_eq_sub_of_hasDerivAt->zg,integral_of_le->zF,integral_ofReal->x6,norm_integral_le_of_norm_le_const->j2,integral_mono_on->ja,norm_integral_le_integral_norm->jh,integral_add->jA,integral_const->kk,integral_congr->kl,integral_add_adjacent_intervals->kY,integral_nonneg->wV,integral_zero->vg,integral_symm->XO,integral_mul_deriv_eq_deriv_mul->XP,integral_comp_neg->XQ
open EulerProduct renaming eulerProduct_completely_multiplicative->zt,summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric->x9,summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric->xf
open Filter renaming eventually_ge_atTop->zx,atTop->xG,Tendsto->jH,eventually_gt_atTop->XL
open Set renaming Icc->xa,indicator_of_notMem->jb,uIcc_of_le->jP,Ioo_subset_Icc_self->kE,Ioi->wk,mem_univ->wn,uIcc->wr,Ioc_subset_Icc_self->v0,Ioc->vh,indicator_of_mem->vK,Iic_union_Ioi->yx,InjOn->yG,indicator->Qq,Ico->QR,mem_Icc->Ze,PairwiseDisjoint->Zj,Iic_disjoint_Ioi->Zk,uIoc_of_le->J7,Ici->Jh
open Fintype renaming mem_piFinset->xl,piFinset->kc
open LSeries renaming term_of_ne_zero->xZ,term->jx
open Metric renaming closedBall->jB,ball_mem_nhds->w0,mem_closedBall->vf,mem_ball_self->QM,mem_ball->ZP,ball->Ja
open DirichletCharacter renaming LFunction_ne_zero_of_one_le_re->kK,sum_char_inv_mul_char_eq->ZZ,norm_LSeries_product_ge_one->X7,differentiableAt_LFunction->X9,card_eq_totient_of_hasEnoughRootsOfUnity->Xa,LSeries_ne_zero_of_one_lt_re->Xb,LSeriesSummable_of_one_lt_re->Xc,LFunction_eq_LSeries->Xd,LFunctionTrivChar_residue_one->Xe,LFunction->Xf
open Int renaming natCast_nonneg->ww,emod_nonneg->vp,cast_mul->yv,floor_mono->Qe,lt_floor_add_one->Zp,gcd->ZS,floor_le->Jm,cast_one->Jn,cast_neg->Jo,card_Icc->Jp
open Function renaming comp_apply->vq,onFun->yE
open Continuous renaming intervalIntegrable->vT,integrableOn_Ioc->yl
open ZMod renaming natCast_eq_natCast_iff'->yN
open IntervalIntegrable renaming const_mul->ZX
open DirichletCharacter.LSeries renaming mul_mu_eq_one->ZY
namespace ChowlaWork
section
open scoped BigOperators ComplexConjugate
open Finset Complex Real
def d1 (x:Z):O := qO (2*qR*zK*x)
lemma d9 (x:Z):‖d1 x‖=1:=by
 rw[d1,show (2*qR*I*x:O)=((2*qR*x:Z):O)*I by push_cast;ring]
 exact jg _
lemma De (x y:Z):d1 (x+y)=d1 x*d1 y:=by unfold d1;rw[<- zG];congr 1;push_cast;ring
lemma f6 (x:Z):d1 (-x)=x1 O (d1 x):=by
 unfold d1;rw[<- Zs];congr 1
 simp only[xV,conj_ofReal,conj_I,map_ofNat,J0];ring
lemma a1 (x y:Z):d1 (x-y)=d1 x*x1 O (d1 y):=by rw[sub_eq_add_neg,De,f6]
lemma n3 (k:Y_):d1 (k:Z)=1:=by
 rw[d1,show (2*qR*I*((k:Z):O))=(k:O)*(2*qR*I) by push_cast;ring]
 exact exp_int_mul_two_pi_mul_I k
def db (n:V):Z := (qD n:Z)
lemma dl (n:V):|db n|<=1:=by
 by_cases h:n=0
 . simp[db,h]
 . simp[db,xw h]
def d5 (L:V) (x:V) (α:Z):O := ∑ k∈qu L,(db (x+k):O)*d1 (α*((x+k:V):Z))
lemma l6 (n:V) (x:Z):d1 (n*x)=d1 x^n:=by unfold d1;rw[<- QN];congr 1;push_cast;ring
lemma a3 {α:Type*} [wg α] (a b k:V) (f:V->α) :
  ∑ x∈q6 (a+k) (b+k),f x=∑ x∈q6 a b,f (x+k) :=
 j3 (· - k) (·+k) (fun _ h=>by rw[qb] at h ⊢;omega)
  (fun _ h=>by rw[qb] at h ⊢;omega) (fun _ h=>by rw[qb] at h;omega)
  (fun _ _=>by omega) (fun _ h=>by rw[qb] at h;congr 1;omega)
lemma i1 {L M:V} (hM:0 < M) (h6:L<=M) (a:V->O) :
  ((1:Z)/M)*∑ r∈qu M,‖∑ k∈qu L,a k*d1 ((r:Z)/M*k)‖^2 =∑ k∈qu L,‖a k‖^2:=by
 let d:V->V->Y_:=fun j k=>(j:Y_)-k
 have v:∀ j∈qu L,∀ k∈qu L,∑ r∈qu M,d1 ((r:Z)*(d j k:Z)/M)=if j=k then (M:O) else 0:=fun j hj k hk=>by
  split_ifs with h4
  . subst h4;simp[d,d1]
  .
   simp only[kd,l6];rw[geom_sum_eq ?_,<- l6,Qp _ (Nat.cast_ne_zero.mpr hM.ne'),n3,Xl,zero_div];intro h
   rw[d1,show (2*qR*I*(((d j k:Z)/M:Z):O)) =(((d j k:Z)/M:Z):O)*(2*qR*I) by ring,Complex.exp_eq_one_iff] at h
   obtain ⟨m,hm⟩:=h
   have h1:(d j k:Z)/M=m:=by exact_mod_cast mul_right_cancel₀ (by simp[pi_ne_zero]) hm
   have w:d j k=m*M:=by exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr hM.ne')).mp h1
   have h3:(M:Y_)<=|d j k|:=by
    rw[w,k6,qz (ww M)]
    exact vS (ww M)
     (Int.one_le_abs fun h0=>by simp[h0,d] at w;omega)
   have h5:|d j k| < M:=by rw[qV] at hj hk;dsimp[d];rw[abs_lt];omega
   omega
 have l:∀ z:O,(‖z‖^2:O)=z*conj z:=fun z=>by
  rw[Zq,normSq_eq_norm_sq];norm_cast
 suffices h:(((1:Z)/M)*∑ r∈qu M,‖∑ k∈qu L,a k*d1 ((r:Z)/M*k)‖^2:O)=(∑ k∈qu L,‖a k‖^2:O) by
  exact_mod_cast h
 push_cast
 have h1:∀ r∈qu M,(‖∑ k∈qu L,a k*d1 ((r:Z)/M*k)‖^2:O) =∑ j∈qu L,∑ k∈qu L,a j*conj (a k)*d1 ((r:Z)*(d j k:Z)/M):=fun r _=>by
  rw[l,ki,x8];refine q2 rfl fun j _=>q2 rfl fun k _=>?_;rw[xV]
  have he:d1 ((r:Z)/M*j)*conj (d1 ((r:Z)/M*k)) =d1 ((r:Z)*(d j k:Z)/M):=by rw[<- a1];congr 1;dsimp[d];push_cast;ring
  linear_combination a j*conj (a k)*he
 rw[q2 rfl h1,z5]
 have w:∀ j∈qu L,∑ r∈qu M,∑ k∈qu L,a j*conj (a k)*d1 ((r:Z)*(d j k:Z)/M)=(M:O)*(‖a j‖^2:O):=fun j hj=>by
  rw[z5];trans ∑ k∈qu L,if j=k then (M:O)*(‖a j‖^2:O) else 0
  .
   refine q2 rfl fun k hk=>?_;rw[<- qc,v j hj k hk]
   split_ifs with h <;> [subst h;skip] <;> simp[l,qv]
  . simp[hj]
 rw[q2 rfl w,<- qc];field_simp[Nat.cast_ne_zero.mpr hM.ne']
def Dq (f:V->O) (L x:V) (α:Z):O := ∑ k∈qu L,f (x+k)*d1 (α*k)
lemma i2 {f:V->O} (hf:∀ n,‖f n‖<=1) (L x:V) (α:Z) :
  ‖Dq f L x α‖<=L :=
 ((qe _ _).trans (Q5 _ _ 1 fun k _=>by
  rw[q8,d9,zc];exact hf _)).trans_eq (by simp)
lemma u3 {h l:V->O} {N L:V}
  (r:∀ n,n ∉ q6 (L+1) (N+L)->h n=0) (α:Z) :
  ‖∑ x∈q6 1 (N+L),Dq h L x α*conj (Dq l L x α)‖ =‖∑ m∈qu (2*L),(((qu L ×ˢ qu L).filter (fun p=>L+p.1-p.2=m)).card:O) *(∑ n∈q6 (L+1) (N+L),h n*conj (l (n+L-m)))*d1 (α*m)‖:=by
 let C:V->O:=fun m=>∑ n∈q6 (L+1) (N+L),h n*conj (l (n+L-m));let P:=qu L ×ˢ qu L;let g:V × V->V:=fun p=>L+p.1-p.2
 have z:∑ x∈q6 1 (N+L),Dq h L x α*conj (Dq l L x α) =∑ p∈P,d1 (-α*L)*(C (g p)*d1 (α*g p)) :=
  calc _ = ∑ x∈q6 1 (N+L),∑ p∈P,
          h (x+p.1)*conj (l (x+p.2))*(d1 (-α*L)*d1 (α*g p)) :=
        q2 rfl fun x _=>by
          rw[Dq,Dq,ki,x8,sum_product];refine q2 rfl fun j hj=>q2 rfl fun k hk=>?_;rw[xV];have w:d1 (α*j)*conj (d1 (α*k))=d1 (-α*L)*d1 (α*g (j,k)):=(by rw[<- a1,<- De];congr 1;rw[qV] at hj hk;dsimp[g];rw[zU (by omega)];push_cast;ring)
          linear_combination h (x+j)*conj (l (x+k))*w
    _ = ∑ p∈P,(∑ x∈q6 1 (N+L),h (x+p.1)*conj (l (x+p.2))) *
          (d1 (-α*L)*d1 (α*g p)):=by
        rw[z5];exact q2 rfl fun _ _=>(ji ..).symm
    _ = _:=q2 rfl fun p hp=>by
        rw[zN,qV,qV] at hp
        have v:∑ x∈q6 1 (N+L),h (x+p.1)*conj (l (x+p.2))=C (g p):=by
          calc _ = ∑ x∈q6 1 (N+L),h (x+p.1)*conj (l (x+p.1+L-g p)) :=
                q2 rfl fun x _=>by rw[show x+p.1+L-g p=x+p.2 by dsimp[g];omega]
            _ = ∑ n∈q6 (1+p.1) (N+L+p.1),h n*conj (l (n+L-g p)) :=
                (a3 1 (N+L) p.1 fun n=>h n*conj (l (n+L-g p))).symm
            _ = _:=(k8 (fun n hn=>by simp only[qb] at hn ⊢;omega)
                fun n _ hn=>by simp[r n hn]).symm
        rw[v];ring
 rw[z,<- qc,q8,d9,zb];congr 1
 rw[<- qW (g:=g) (t:=qu (2*L))
  (fun p hp=>by simp only[P,g,zN,qV] at hp ⊢;omega)]
 refine q2 rfl fun m _=>?_
 calc ∑ p∈P.filter (fun p=>g p=m),C (g p)*d1 (α*g p)
     = ∑ _p∈P.filter (fun p=>g p=m),C m*d1 (α*m) :=
       q2 rfl fun p hp=>by rw[(q5.mp hp).2]
   _ = _:=by rw[qJ,qj];ring
lemma i0 {l N:V} {δ:Z}
  (hb:1<=l) (hδ:0 < δ) (hN:4*l<=N)
  (he:∀ α:Z,∑ x∈q6 1 N,‖d5 (2*l) x α‖<=δ*((2*l:V):Z)*N)
  (b:V) :
  (∑ h∈q6 1 l,|∑ n∈q6 1 N,db n*db (n+b+h)|)^2 <=(l:Z)^2*(16*δ*(N:Z)^2+64*(l:Z)*N):=by
 set L:=2*l with hL
 set M:=2*L with hM
 have h7:0 < M:=by omega
 let X:=q6 1 (N+L);let h0:V->O:=fun n=>if L < n /\ n<=N+L then (db (n-L):O) else 0;let h2:V->O:=fun n=>(db (n-L+b):O);let z:=Dq h0 L;let h3:=Dq h2 L;let h6:V->Z:=fun r=>(r:Z)/M
 let g:V->Z:=fun h=>|∑ n∈q6 1 N,db n*db (n+b+h)|
 have h4:∀ n,n ∉ q6 (L+1) (N+L)->h0 n=0:=fun n hn=>by
  simp only[h0,qb] at hn ⊢;split_ifs with h <;> [exact XS ⟨by omega,h.2⟩ hn;rfl]
 have h1:∀ n,‖h0 n‖<=1:=fun n=>by
  simp only[h0];split_ifs <;> [simpa using dl _;simp]
 let U:Z:=(L:Z)*(δ*L*N)+2*(L:Z)^3
 have ho:∀ α:Z,∑ x∈X,‖z x α‖^2<=U:=fun α=>by
  let v:=q6 (L+1) N
  have h9:v ⊆ X:=fun x hx=>by simp only[v,X,qb] at hx ⊢;omega
  rw[<- Zv h9]
  have hu:∑ x∈v,‖z x α‖^2<=(L:Z)*(δ*L*N) :=
   calc _ <= ∑ x∈v,(L:Z)*‖z x α‖:=q4 fun x _=>by
           rw[sq];exact q3 (i2 h1 L x α) (qy _)
     _ = (L:Z)*∑ x∈v,‖z x α‖:=(qc ..).symm
     _ <= (L:Z)*∑ y∈q6 1 N,‖d5 L y α‖:=by
         gcongr
         have hi:∑ x∈v,‖z x α‖=∑ y∈q6 1 (N-L),‖d5 L y α‖:=by
           rw[show v=q6 (1+L) (N-L+L) by dsimp[v];congr 1 <;> omega,
             a3]
           refine q2 rfl fun y hy=>?_;rw[qb] at hy
           have hg:d5 L y α=d1 (α*y)*z (y+L) α:=by
             dsimp only[z];rw[d5,Dq,qc];refine q2 rfl fun k hk=>?_;rw[qV] at hk;dsimp only[h0]
             rw[zP (by omega),show y+L+k-L=y+k by omega,
               show d1 (α*((y+k:V):Z))=d1 (α*y)*d1 (α*k) by
                 rw[<- De];congr 1;push_cast;ring];ring
           rw[hg,q8,d9,zb]
         rw[hi]
         exact q9
           (fun y hy=>by simp only[qb] at hy ⊢;omega) (fun _ _ _=>qy _)
     _ <= _:=q1 (he α) (q7 L)
  have hf:∑ x∈X \ v,‖z x α‖^2<=2*(L:Z)^3 := (Q5 _ _ ((L:Z)^2) fun x _ =>za (qy _) (i2 h1 L x α) 2).trans_eq <| by
    have hc:(X \ v).card=2*L:=(by rw[card_sdiff_of_subset h9];simp only[X,v,qx];omega);simp[hc];ring
  linarith
 have hl:((1:Z)/M)*∑ r∈qu M,∑ x∈X,‖h3 x (h6 r)‖^2<=4*(l:Z)*N:=by
  rw[z5,qc]
  calc ∑ x∈X,((1:Z)/M)*∑ r∈qu M,‖h3 x (h6 r)‖^2
      = ∑ x∈X,∑ k∈qu L,‖h2 (x+k)‖^2:=q2 rfl fun x _ =>
          i1 h7 (show L<=M by omega) (fun k=>h2 (x+k))
    _ <= ∑ _x∈X,∑ _k∈qu L,(1:Z) :=
        q4 fun _ _=>q4 fun _ _ =>
          pow_le_one₀ (qy _) (by simpa[h2] using dl _)
    _ = ((N+L:V):Z)*L:=by simp[X]
    _ <= (2*(N:Z))*(2*l):=by
        rw[show (L:Z)=2*l by exact_mod_cast hL]
        gcongr;exact_mod_cast (show N+L<=2*N by omega)
    _ = 4*(l:Z)*N:=by ring
 let w:V->V:=fun m=>((qu L ×ˢ qu L).filter (fun p=>L+p.1-p.2=m)).card;let C:V->O:=fun m=>∑ n∈q6 (L+1) (N+L),h0 n*conj (h2 (n+L-m));let T:V->O:=fun r=>∑ x∈X,z x (h6 r)*conj (h3 x (h6 r))
 have h5:∑ m∈qu M,(w m:Z)^2*‖C m‖^2<=U*(4*(l:Z)*N):=by
  have hq:∑ m∈qu M,(w m:Z)^2*‖C m‖^2=((1:Z)/M)*∑ r∈qu M,‖T r‖^2 :=
   calc _ = ∑ m∈qu M,‖(w m:O)*C m‖^2:=q2 rfl fun _ _=>by simp[zM]
     _ = ((1:Z)/M)*∑ r∈qu M,
           ‖∑ m∈qu M,(w m:O)*C m*d1 ((r:Z)/M*m)‖^2 :=
         (i1 h7 zf _).symm
     _ = _:=by
         congr 1;exact q2 rfl fun r _=>by rw[u3 h4]
  rw[hq]
  have ht:∀ r∈qu M,‖T r‖^2<=U*∑ x∈X,‖h3 x (h6 r)‖^2:=fun r _ =>((za (qy _) ((qe _ _).trans_eq
    (q2 rfl fun _ _=>by rw[q8,kD])) 2).trans
    (j8 _ _ _)).trans
    (q3 (ho _) (z7 fun _ _=>qq _))
  calc _ <= ((1:Z)/M)*∑ r∈qu M,(U*∑ x∈X,‖h3 x (h6 r)‖^2):=by
        gcongr with r hr;exact ht r hr
    _ = U*(((1:Z)/M)*∑ r∈qu M,∑ x∈X,‖h3 x (h6 r)‖^2):=by rw[<- qc];ring
    _ <= _:=q1 hl (by positivity)
 have h8:(l:Z)^2*∑ h∈q6 1 l,g h^2<=∑ m∈qu M,(w m:Z)^2*‖C m‖^2:=by
  rw[qc]
  calc ∑ h∈q6 1 l,(l:Z)^2*g h^2
      <= ∑ h∈q6 1 l,(w (L-h):Z)^2*‖C (L-h)‖^2:=by
        refine q4 fun h hh=>?_;rw[qb] at hh
        have hw:l<=w (L-h) :=
          calc l=((qu l).image (fun j=>(j,j+h))).card:=by
                rw[kX _ fun _ _ e=>(Prod.mk.inj e).1,wO]
            _ <= w (L-h):=z4 fun p hp=>by
                rcases wG.mp hp with ⟨j,hj,rfl⟩;simp only[q5,zN,qV] at hj ⊢;omega
        have hC:C (L-h)=((∑ n∈q6 1 N,db n*db (n+b+h):Z):O):=by
          rw[xA];dsimp[C]
          rw[show L+1=1+L by omega,a3]
          refine q2 rfl fun n hn=>?_;rw[qb] at hn
          simp[h0,h2,show L < n+L /\ n+L<=N+L by omega,
            show n+L+L-(L-h)-L+b=n+b+h by omega]
        rw[hC,zW,xH];gcongr
    _ = ∑ m∈(q6 1 l).image (L - ·),(w m:Z)^2*‖C m‖^2:=by rw[kw];intro a ha c hc e;dsimp at e;rw[wW,qb] at ha hc;omega
    _ <= _:=q9
        (fun m hm=>by
          rcases wG.mp hm with ⟨h,hh,rfl⟩;simp only[qb,qV] at hh ⊢;omega)
        (fun _ _ _=>by positivity)
 have hd:=j8 (q6 1 l) (fun _=>(1:Z)) g;simp only[zb,QA,qJ,qx,add_tsub_cancel_right,qj,zc] at hd
 have hU:U*(4*(l:Z)*N) =(l:Z)*((l:Z)^2*(16*δ*(N:Z)^2+64*(l:Z)*N)):=by
  dsimp[U];rw[show (L:Z)=2*l by exact_mod_cast hL];ring
 refine vR ?_ (by exact_mod_cast hb:(0:Z) < l)
 calc (l:Z)*(∑ h∈q6 1 l,g h)^2
     <= (l:Z)*((l:Z)*∑ h∈q6 1 l,g h^2):=by gcongr
   _ = (l:Z)^2*∑ h∈q6 1 l,g h^2:=by ring
   _ <= _:=by rw[<- hU];exact h8.trans h5
theorem t7
  (h6:∀ δ:Z,0 < δ->∃ l h0:V,1<=l /\ ∀ N ≥ h0,∀ α:Z,∑ x∈q6 1 N,‖d5 (2*l) x α‖ <=δ*((2*l:V):Z)*(N:Z))
  (v:Z) (hε:0 < v) :
  ∀ᶠ H:V in xG,∀ᶠ N:V in xG,(∑ h∈q6 1 H,
    |∑ n∈q6 1 N,
     (qD n*qD (n+h):Z)| /
      (N:Z))/(H:Z) < v:=by
 obtain ⟨l,h0,z,h9⟩:=h6 (v^2/128) (by positivity);refine Filter.eventually_atTop.mpr ⟨zX (2*(l:Z)/v)+1,fun H he =>Filter.eventually_atTop.mpr ⟨max h0 (max (4*l) (zX (512*(l:Z)/v^2)+1)),fun N hN=>?_⟩⟩;simp only[QW] at hN;obtain ⟨h5,hf,hd⟩:=hN
 have w:(0:Z) < N:=by exact_mod_cast (show 0 < N by omega)
 have h3:(0:Z) < H:=by exact_mod_cast (show 0 < H by omega)
 let f:V->Z:=fun h =>
  |∑ n∈q6 1 N,(qD n*qD (n+h):Z)| / N
 have hb:∀ h,f h<=1:=fun h=>(zR w).mpr <|
  ((Zc _ _).trans (Q5 _ _ 1 fun n _=>by
   rw[k6]
   exact jL (dl n) (zl _) (dl _))).trans_eq (by simp)
 have h2:∀ b,∑ h∈q6 1 l,f (b+h)<=(v/2)*l:=fun b=>by
  have h1:=i0 z (by positivity) hf (h9 N h5) b
  have hg:64*(l:Z)*N<=v^2/8*(N:Z)^2:=by
   have:=q3 ((qn (xO hε)).mp
    ((zB _).trans (yK.mpr (ZU hd)))) w.le
   linarith
  have h8:=le_of_sq_le_sq (h1.trans ((q1
   (show 16*(v^2/128)*(N:Z)^2+64*(l:Z)*N<=(v/2)^2*(N:Z)^2 by linarith)
   (qq _)).trans_eq (by ring))) (by positivity:(0:Z)<=(v/2)*l*N)
  calc ∑ h∈q6 1 l,f (b+h)
      = (∑ h∈q6 1 l,|∑ n∈q6 1 N,db n*db (n+b+h)|)/N:=by
        rw[yQ];exact q2 rfl fun h _=>by simp[f,db,Jg]
    _ <= _:=(qn w).mpr h8
 have h4:∀ b m,∑ h∈q6 1 m,f (b+h)=∑ k∈qu m,f (b+k+1):=fun b m=>by
  induction m with
  | zero=>simp
  | succ m ih=>rw[jX (by omega),kp,ih,Jg]
 have h7:∀ m,∑ k∈qu (m*l),f (k+1) =∑ j∈qu m,∑ h∈q6 1 l,f (j*l+h):=fun m=>by
  induction m with
  | zero=>simp
  | succ m ih=>rw[wy,zb,Zg,ih,kp,h4]
 let q:=H/l;let r:=H % l
 have ha:∑ h∈q6 1 H,f h < v*H:=by
  have hc:q*l+r=H:=by dsimp[q,r];rw[Nat.mul_comm];exact qN _ _
  have h1:∑ h∈q6 1 H,f h =(∑ j∈qu q,∑ h∈q6 1 l,f (j*l+h))+∑ k∈qu r,f (q*l+k+1):=by
   calc ∑ h∈q6 1 H,f h=∑ k∈qu H,f (k+1):=by simpa using h4 0 H
     _ = ∑ k∈qu (q*l+r),f (k+1):=by rw[hc]
     _ = _:=by rw[Zg,h7]
  rw[h1]
  have hm:∑ j∈qu q,∑ h∈q6 1 l,f (j*l+h)<=(v/2)*H := (q4 fun j _=>h2 (j*l)).trans <| by
    simp only[qJ,wO,qj]
    calc (q:Z)*((v/2)*l)=(v/2)*((q*l:V):Z):=by push_cast;ring
      _ <= (v/2)*H:=by gcongr;exact_mod_cast qQ H l
  have ht:∑ k∈qu r,f (q*l+k+1) < (v/2)*H:=by
   have:=(qn hε).mp ((zB (2*(l:Z)/v)).trans
    (yK.mpr (ZU he)))
   calc _ <= ∑ _k∈qu r,(1:Z):=q4 fun _ _=>hb _
     _ = (r:V):=by simp
     _ < (l:Z):=by exact_mod_cast x7 H z
     _ <= _:=by linarith
  linarith
 exact (y9 h3).mpr ha
end
section
open scoped BigOperators
open Finset Real
open ArithmeticFunction hiding log
lemma Dp (f:V->Z) {a b:V} (h:a<=b) :
  ∑ n∈q6 (a+1) b,(f (n-1)-f n)=f a-f b:=by
 induction b,h using zY with
 | base=>simp
 | succ m _ ih=>rw[jX (by omega),ih,kC];ring
lemma Du (N:V) :
  ∑ n∈q6 1 N,log n =∑ d∈q6 1 N,qa d*((N/d:V):Z):=by
 simp_rw [<- vN]
 trans ∑ n∈q6 1 N,∑ d∈q6 1 N,if d ∣ n then qa d else 0
 .
  refine q2 rfl fun n hn=>?_;rw[<- qG];congr 1;ext d;simp only[kn,q5,qb]
  have:=qb.1 hn
  exact ⟨fun ⟨h,_⟩=>⟨⟨jw h (by omega),(qZ (by omega) h).trans this.2⟩,h⟩,fun ⟨_,h⟩=>⟨h,by omega⟩⟩
 .
  rw[z5];refine q2 rfl fun d hd=>?_;have j:=(qb.1 hd).1;rw[sum_ite,Z6,xL,qJ,qj,qv];congr 1;norm_cast
  have l:(q6 1 N).filter (d ∣ ·)=(q6 1 (N/d)).image (d*·):=by
   ext n;simp only[q5,qb,wG];constructor
   .
    rintro ⟨⟨h1,h2⟩,k,rfl⟩
    exact ⟨k,⟨by rcases k with _ | k <;> simp_all,(qF j).2 (by linarith)⟩,rfl⟩
   .
    rintro ⟨k,⟨h1,h2⟩,rfl⟩
    exact ⟨⟨xc j h1,by linarith[(qF j).1 h2]⟩,k,rfl⟩
  rw[l,kX _ fun _ _ h=>w9 (by omega) h];simp
lemma A6 (N:V) (hN:1<=N) :
  (N:Z)*log N-N<=∑ n∈q6 1 N,log n:=by
 induction N,hN using zY with
 | base=>simp
 | succ m hm ih =>
  rw[jX (by omega)];have h:(0:Z) < m:=xX.2 hm;have j:=z3 (k5 (by positivity:(0:Z) < (m:Z)+1) h);rw[log_div (by positivity) h.ne'] at j
  have:=q1 j h.le
  rw[show (m:Z)*(((m:Z)+1)/m-1)=1 by field_simp;ring] at this
  push_cast;linarith
lemma A5 (N:V) :
  ∑ n∈q6 1 N,log n<=(N:Z)*log N :=
 (q4 (g:=fun _=>log N) fun _ hn =>qM (by exact_mod_cast (qb.1 hn).1) (by exact_mod_cast (qb.1 hn).2)).trans (by simp)
lemma DB (N:V) :
  ∑ d∈(q6 1 N).filter (¬ ·.Prime),qa d/(d:Z)<=4:=by
 let S:=(q6 2 N).filter qh ×ˢ q6 2 N;rw[<- sum_filter_ne_zero]
 refine (q9 (t:=S.image fun pk=>pk.1^pk.2) (fun d hd=>?_)
  (fun _ _ _=>zQ k9 (q7 _))).trans
  ((sum_image_le_of_nonneg fun _ _=>zQ k9 (q7 _)).trans ?_)
 .
  simp only[q5,qb,wG,zN,S] at hd ⊢;obtain ⟨⟨⟨_,h3⟩,hi⟩,h7⟩:=hd
  obtain ⟨p,k,hp,j,rfl⟩:=(isPrimePow_nat_iff d).1
   (vonMangoldt_ne_zero_iff.1 fun h=>h7 (by simp[h]))
  have h8:2<=k:=by
   by_contra h;have:k=1:=by omega
   subst this;simp_all
  exact ⟨(p,k),⟨⟨⟨hp.two_le,x5 (by simpa using xq hp.pos j) h3⟩,hp⟩,h8,(Nat.lt_two_pow_self (n:=k)).le.trans ((wj hp.two_le k).trans h3)⟩,rfl⟩
 calc ∑ pk∈S,qa (pk.1^pk.2)/((pk.1^pk.2:V):Z)
     <= ∑ p∈(q6 2 N).filter qh,log p/((p:Z)*(p-1)):=by
       rw[sum_product];refine q4 fun p hp=>?_;obtain ⟨h6,h5⟩:=q5.1 hp
       have h0:(2:Z)<=p:=by exact_mod_cast (qb.1 h6).1
       let r:Z:=1/p
       have l:∑ k∈q6 2 N,r^k<=1/((p:Z)*(p-1)):=by
         rcases Xo 2 N with h4 | h4
         · have hg:(1-r)*∑ k∈q6 2 N,r^k=r^2-r^(N+1):=by
             rw[qc,<- Dp (fun k=>r^(k+1)) (show 1<=N by omega)]
             exact q2 rfl fun k hk=>by
               rw[kB (by have:=(qb.1 hk).1;omega),kI];ring
           have he:0 < 1-r:=(by linarith[qd (by norm_num:(0:Z) < 2) h0])
           have hf:0<=r^(N+1):=by positivity
           exact vR ((by linarith:(1-r)*_<=r^2).trans
             (ql (by dsimp[r];field_simp[show (p:Z) ≠ 0 by linarith,show (p:Z)-1 ≠ 0 by linarith]))) he
         · rw[yI h4,yo];exact zQ jJ (by nlinarith only[h0])
       rw[show ∑ k∈q6 2 N,qa (p^k)/((p^k:V):Z)=log p*∑ k∈q6 2 N,r^k by
         rw[qc];refine q2 rfl fun k hk=>?_;rw[vonMangoldt_apply_pow (by have:=(qb.1 hk).1;omega),ZB h5]
         dsimp[r];push_cast;rw[zL,inv_pow,qE]]
       exact (q1 l (z8 (by linarith))).trans (ql (by ring))
   _ <= ∑ n∈q6 2 (max N 2),log n/((n:Z)*(n-1)) :=
       q9 (fun p hp=>by simp only[q5,qb] at hp ⊢;omega)
         fun n hn _=>by
           have h2:(2:Z)<=n:=by exact_mod_cast (qb.1 hn).1
           exact zQ (z8 (by linarith)) (by nlinarith only[h2])
   _ <= 4:=by
       refine (q4 (g:=fun n=>4*(1/√((n-1:V):Z)-1/√(n:Z))) fun n hn=>?_).trans ?_
       · have z:=(qb.1 hn).1;have hj:(2:Z)<=n:=by exact_mod_cast z
         rw[zU (by omega),xY]
         set a:=√((n:Z)-1);set b:=√(n:Z)
         have ha:0 < a:=sqrt_pos.2 (by linarith);have hb:0 < b:=sqrt_pos.2 (by linarith);have w:a^2=n-1:=sq_sqrt (by linarith);have v:b^2=n:=sq_sqrt (by linarith);have h9:a<=b:=zJ (by linarith);have hc:1<=b:=(le_sqrt jJ (by linarith)).2 (by linarith)
         have hh:log n<=2*a:=by
           have:=z3 hb;rw[log_sqrt (by linarith)] at this
           nlinarith only[this,w,v,hc,ha]
         have h1:1<=2*b*(b-a):=by nlinarith only[w,v,h9]
         calc log n/((n:Z)*(n-1))<=(2*a)/(b^2*a^2):=by
               rw[show (n:Z)*(n-1)=b^2*a^2 by rw[w,v]];gcongr
           _ = 2/b*(1/(a*b)):=by field_simp
           _ <= (4*(b-a))*(1/(a*b)):=by gcongr;rw[qn hb];linarith
           _ = 4*(1/a-1/b):=by field_simp
       · rw[<- qc,Dp (fun n=>1/√(n:Z)) (by omega)]
         have:(0:Z)<=1/√((max N 2:V):Z):=by positivity
         simp only[xY,sqrt_one,ZF];linarith
lemma dk (N:V) (hN:1<=N) :
  log N-5<=∑ p∈(q6 1 N).filter qh,log p/(p:Z) /\
  ∑ p∈(q6 1 N).filter qh,log p/(p:Z)<=log N+6:=by
 have h:(0:Z) < N:=xX.2 hN;let S:=∑ d∈q6 1 N,qa d/(d:Z);let F:=∑ d∈q6 1 N,qa d*((N/d:V):Z);have j:∑ n∈q6 1 N,log n=F:=Du N
 have h2:F<=N*S:=by
  rw[qc];refine q4 fun d hd=>?_;have r:((N/d:V):Z)<=(N:Z)/d := (qB (xX.2 (qb.1 hd).1)).2 (by exact_mod_cast qQ N d)
  nlinarith only[r,k9 (n:=d),
   show (N:Z)*(qa d/d)=qa d*((N:Z)/d) by ring]
 have l:log 4<=2:=(jm (by norm_num)).2 <| by
  nlinarith only[ze (1:Z),show exp 1*exp 1=exp 2 by rw[<- exp_add];norm_num]
 have v:∑ d∈q6 1 N,qa d<=6*N:=by
  rw[show ∑ d∈q6 1 N,qa d=Chebyshev.psi N by
   rw[Chebyshev.psi_eq_sum_Icc,wI,
    show q6 0 N=insert 0 (q6 1 N) by ext;simp;omega,
    xk (by simp),vo,w2]]
  nlinarith only[Chebyshev.psi_le_const_mul_self (q7 N),l,h]
 have h3:N*S-∑ d∈q6 1 N,qa d<=F:=by
  rw[qc,<- xe];refine q4 fun d hd=>?_;have h4:(N:Z) < d*(((N/d:V):Z)+1):=(by exact_mod_cast Zx N (qb.1 hd).1);have r:=(y9 (xX.2 (qb.1 hd).1)).2 (by linarith:(N:Z) < (((N/d:V):Z)+1)*d)
  nlinarith only[r,k9 (n:=d),
   show (N:Z)*(qa d/d)-qa d=qa d*((N:Z)/d-1) by ring]
 have h1:log N-1<=S:=by nlinarith only[A6 N hN,j,h2,h]
 have h0:S<=log N+6:=by nlinarith only[A5 N,j,v,h3,h]
 have w:S=(∑ p∈(q6 1 N).filter qh,log p/(p:Z)) +∑ d∈(q6 1 N).filter (¬ ·.Prime),qa d/(d:Z):=by
  dsimp only[S];rw[<- qY (q6 1 N) qh]
  congr 1;exact q2 rfl fun p hp=>by rw[ZB (q5.1 hp).2]
 have z:0<=∑ d∈(q6 1 N).filter (¬ ·.Prime),qa d/(d:Z) := z7 fun _ _=>zQ k9 (q7 _)
 have h5:=DB N
 exact ⟨by linarith,by linarith⟩
lemma Dd {P Q:V} (hP:3<=P) (h6:P<=Q) :
  log (log Q/log P)-20 <=∑ p∈(q6 P Q).filter qh,(1:Z)/(p:Z) /\
  ∑ p∈(q6 P Q).filter qh,(1:Z)/(p:Z) <=log (log Q/log P)+20:=by
 let U:V->Z:=fun n=>∑ p∈(q6 1 n).filter qh,log p/(p:Z);let w:V->Z:=fun n=>1/log ((n-1:V):Z)-1/log n
 have j:∀ n:V,3<=n->1<=log n:=fun n hn =>(le_log_iff_exp_le (xX.2 (by omega))).2
   ((exp_one_lt_d9.le.trans (by norm_num:_<=(3:Z))).trans (by exact_mod_cast hn))
 have h0:=j P hP;have z:=j Q (by omega)
 have h4:∑ p∈(q6 P Q).filter qh,(1:Z)/(p:Z) =U Q/log Q-U (P-1)/log P+∑ n∈q6 (P+1) Q,U (n-1)*w n:=by
  have v:∀ n,2<=n->(if n.Prime then (1:Z)/n else 0)=(U n-U (n-1))/log n:=by
   intro n hn;have hh:log n ≠ 0:=(jj (by exact_mod_cast (show 1 < n by omega))).ne'
   dsimp[U];rw[show q6 1 n=insert n (q6 1 (n-1)) by ext;simp;omega,filter_insert]
   split_ifs with hp
   . rw[xk (by simp;omega)];field_simp;ring
   . simp
  rw[qG];clear z
  induction Q,h6 using zY with
  | base =>
   simp only[Icc_self,ke,yI (Nat.lt_succ_self P),yo,xL];rw[v P (by omega),Qz]
  | succ m hm ih =>
   rw[jX (by omega),jX (by omega),ih,v (m+1) (by omega),kC];dsimp[w];ring
 rw[h4]
 have l:∀ n:V,3<=n ->0<=log n-log ((n-1:V):Z) /\ log n-log ((n-1:V):Z)<=1:=by
  intro n hn;have h5:(0:Z) < ((n-1:V):Z):=xX.2 (by omega);have h7:(0:Z) < n:=xX.2 (by omega)
  have hf:(3:Z)<=n:=by exact_mod_cast hn
  refine ⟨by linarith[qM h5 (show ((n-1:V):Z)<=n by exact_mod_cast ws n 1)],?_⟩
  rw[<- log_div h7.ne' h5.ne'];refine (z3 (k5 h7 h5)).trans ?_;rw[zU (by omega),xY,v8,qn (by linarith)];linarith
 have hc:=dk Q (by omega);change log Q-5<=U Q /\ U Q<=log Q+6 at hc;have hd:=dk (P-1) (by omega);change log ((P-1:V):Z)-5<=U (P-1) /\ U (P-1)<=log ((P-1:V):Z)+6 at hd;let B:=U Q/log Q-U (P-1)/log P;let T:=∑ n∈q6 (P+1) Q,U (n-1)*w n
 have r:∀ x y c:Z,1<=y->|x-y|<=c->|x/y-1|<=c:=fun x y c hy h=>by
  rw[show x/y-1=(x-y)/y by field_simp[show y ≠ 0 by linarith],QE,xK (by linarith:0 < y),qn (by linarith)]
  nlinarith only[h,hy,zl (x-y)]
 have h9:|B|<=13:=by
  have h1:=r (U Q) (log Q) 6 z (abs_le.2 ⟨by linarith,by linarith⟩)
  have h2:=r (U (P-1)) (log P) 7 h0
   (abs_le.2 ⟨by linarith[(l P hP).2],by linarith[(l P hP).1]⟩)
  have:=ZG (U Q/log Q-1) (U (P-1)/log P-1)
  rw[show (U Q/log Q-1)-(U (P-1)/log P-1)=B by dsimp[B];ring] at this;linarith
 have he:|T-log (log Q/log P)|<=7:=by
  dsimp only[T]
  rw[log_div (by linarith) (by linarith),
   show log (log Q)-log (log P) =∑ n∈q6 (P+1) Q,(log (log n)-log (log ((n-1:V):Z))) by
     simpa[Z4,neg_add_eq_sub] using (Dp (fun n=>-log (log n)) h6).symm,
   <- xe]
  refine (Zc _ _).trans ?_;refine (q4 (g:=fun n=>7*w n) fun n hn=>?_).trans ?_
  .
   have hg:=(qb.1 hn).1
   set a:=log ((n-1:V):Z);set b:=log n
   have hi:=j (n-1) (by omega);have h8:=l n (by omega);have hw:0<=1/a-1/b:=(by linarith[qd (by linarith:0 < a) (by linarith:a<=b)])
   have ha:a*(1/a-1/b)<=log b-log a:=by
    have:=z3 (k5 (by linarith:0 < a) (by linarith:0 < b))
    rw[log_div (by linarith) (by linarith)] at this
    linarith[show a*(1/a-1/b)=1-a/b by
     field_simp[show a ≠ 0 by linarith,show b ≠ 0 by linarith]]
   have hb:log b-log a<=b*(1/a-1/b):=by
    have:=z3 (k5 (by linarith:0 < b) (by linarith:0 < a))
    rw[log_div (by linarith) (by linarith)] at this
    linarith[show b*(1/a-1/b)=b/a-1 by
     field_simp[show a ≠ 0 by linarith,show b ≠ 0 by linarith]]
   have hU:=dk (n-1) (by omega);change a-5<=U (n-1) /\ U (n-1)<=a+6 at hU
   dsimp only[w];rw[abs_le];constructor <;> nlinarith only[ha,hb,hU.1,hU.2,h8.1,h8.2,hw]
  .
   rw[<- qc,Dp (fun n=>1/log n) h6]
   have:1/log P<=1:=(zR (by linarith)).2 h0
   have:0<=1/log Q:=by positivity
   linarith
 have h3:|B+T-log (log Q/log P)|<=20:=(by rw[add_sub_assoc];exact (XV B _).trans (by linarith))
 dsimp only[B,T] at h3;rw[abs_le] at h3;exact ⟨by linarith,by linarith⟩
lemma dA {P Q:V} (hP:3<=P) (h0:P<=Q) :
  exp (-20)*(log Q/log P) <=∏ p∈(q6 P Q).filter qh,(1-(1:Z)/(p:Z))⁻¹ /\
  ∏ p∈(q6 P Q).filter qh,(1-(1:Z)/(p:Z))⁻¹ <=exp 22*(log Q/log P):=by
 let S:=(q6 P Q).filter qh;have hS:=Dd hP h0;have v:0 < log P:=jj (by exact_mod_cast (show 1 < P by omega));have r:0 < log Q:=jj (by exact_mod_cast (show 1 < Q by omega))
 have j:∀ p∈S,exp ((1:Z)/p)<=(1-(1:Z)/p)⁻¹ /\ (1-(1:Z)/p)⁻¹<=exp ((1:Z)/p+1/((p:Z)*(p-1))):=by
  intro p hp
  have z:(3:Z)<=p:=by exact_mod_cast x5 hP (qb.1 (q5.1 hp).1).1
  have h1:(0:Z) < 1-1/p:=by linarith[qd (by norm_num:(0:Z) < 3) z]
  refine ⟨?_,?_⟩
  . rw[le_inv_comm₀ (jk _) h1,<- exp_neg];linarith[ze (-(1/(p:Z)))]
  .
   rw[show (1-(1:Z)/p)⁻¹=((1:Z)/p+1/((p:Z)*(p-1)))+1 by
    field_simp[show (p:Z) ≠ 0 by linarith,show (p:Z)-1 ≠ 0 by linarith];ring]
   exact ze _
 have l:∑ p∈S,1/((p:Z)*(p-1))<=2:=by
  refine (q9 (t:=q6 2 (max Q 2))
   (fun p hp=>by simp only[S,q5,qb] at hp ⊢;omega)
   (fun n hn _=>by
    have h2:(2:Z)<=n:=by exact_mod_cast (qb.1 hn).1
    exact zQ jJ (by nlinarith only[h2]))).trans ?_
  rw[show ∑ n∈q6 2 (max Q 2),1/((n:Z)*(n-1)) =∑ n∈q6 2 (max Q 2),(1/((n-1:V):Z)-1/(n:Z)) by
   refine q2 rfl fun n hn=>?_
   have w:=(qb.1 hn).1;have h3:(2:Z)<=n:=by exact_mod_cast w
   rw[zU (by omega),xY]
   field_simp[show (n:Z) ≠ 0 by linarith,show (n:Z)-1 ≠ 0 by linarith];ring,
   Dp (fun n=>1/(n:Z)) (by omega)]
  have:(0:Z)<=1/((max Q 2:V):Z):=by positivity
  simp only[xY,ZF];linarith
 have h:∀ c:Z,exp c*(log Q/log P)=exp (log (log Q/log P)+c):=fun c=>by
  rw[exp_add,exp_log (k5 r v),qv]
 refine ⟨?_,?_⟩
 .
  rw[h,show log (log Q/log P)+-20=log (log Q/log P)-20 by ring]
  exact (exp_le_exp.2 hS.1).trans
   (by rw[exp_sum];exact kG (fun _ _=>(jk _).le) fun p hp=>(j p hp).1)
 . rw[h];refine (kG (fun p hp=>(jk _).le.trans (j p hp).1) fun p hp=>(j p hp).2).trans ?_;rw[<- exp_sum,qH];exact exp_le_exp.2 (by linarith[hS.2,l])
theorem p3 (α:Z) {Q:V} (hQ:1<=Q) :
  ∃ q:V,∃ a:Y_,1<=q /\ q<=Q /\ ZS a q=1 /\
   |α-(a:Z)/(q:Z)|<=1/((q:Z)*(Q:Z)):=by
 obtain ⟨r,hr,h⟩:=Real.exists_rat_abs_sub_le_and_den_le α hQ;refine ⟨r.den,r.num,r.pos,h,r.reduced,?_⟩;rw[<- Rat.cast_def]
 exact hr.trans (qd (v2 (xX.2 r.pos) (xX.2 hQ))
  (by have:(0:Z) < r.den:=xX.2 r.pos;nlinarith only[this]))
def dP (x:Z):Z:=|x-(Qi x:Z)|
lemma dH (j:Z) :
  4*dP j<=‖qO (2*qR*zK*j)-1‖:=by
 set t:Z:=j-Qi j
 let p:=qR
 rw[show qO (2*p*zK*j)=qO (↑(2*p*t)*zK) by
  rw[show (2*p*zK*(j:O))=↑(2*p*t)*zK +(Qi j:O)*(2*p*zK) by dsimp[t,p];push_cast;ring,zG,Complex.exp_int_mul_two_pi_mul_I,zc]]
 have r:‖qO (↑(2*p*t)*zK)-1‖^2=(2*|sin (p*t)|)^2:=by
  rw[Complex.sq_norm,Complex.normSq_apply]
  simp only[Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,kH,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
   show 2*p*t=2*(p*t) by ring,cos_two_mul,sin_two_mul,zM,vy]
  linear_combination 4*(cos (p*t)^2-1)*sin_sq_add_cos_sq (p*t)
 have l:2*|t|<=|sin (p*t)|:=by
  have v:=mul_le_sin (zl (p*t))
   (by rw[k6,xK pi_pos];nlinarith only[abs_sub_round j,pi_pos])
  rw[k6,xK pi_pos,show 2/p*(p*|t|)=2*|t| by dsimp[p];field_simp[pi_ne_zero]] at v
  rcases y1 0 (p*t) with h | h
  . exact v.trans (by rw[<- xK pi_pos,<- k6,qz h];exact kW _)
  . exact v.trans (by rw[<- xK pi_pos,<- k6,ju h,sin_neg];exact QV _)
 change 4*|t|<=_;rw[<- xg (by positivity) (qy _),r];nlinarith only[l,zl t]
lemma n2 (a b:V) (j:Z) :
  ‖∑ m∈q6 a b,qO (2*qR*zK*((m:Z)*j))‖ <=
   if dP j=0 then ((q6 a b).card:Z)
   else min ((q6 a b).card:Z) (1/(2*dP j)):=by
 let z:O:=qO (2*qR*zK*j)
 have w:‖z‖=1:=by
  dsimp[z]
  rw[show (2*qR*zK*(j:O))=↑(2*qR*j)*zK by push_cast;ring]
  exact jg _
 simp_rw [show ∀ m:V,qO (2*qR*zK*((m:Z)*j))=z^m from fun m=>by
  dsimp[z];rw[<- QN];congr 1;ring]
 have h:‖∑ m∈q6 a b,z^m‖<=(q6 a b).card:=(qe _ _).trans (by simp[w]);split_ifs with h0
 . exact h
 .
  refine vV h ?_;have hd:0 < dP j:=lt_of_le_of_ne (zl _) (Ne.symm h0);rcases lt_or_ge b a with l | l
  . rw[yI l];simp;positivity
  .
   have r:(z-1)*∑ m∈q6 a b,z^m=z^(b+1)-z^a:=by
    clear h;induction b,l using zY with
    | base=>simp;ring
    | succ m _ ih=>rw[jX (by omega),mul_add,ih];ring
   have v:(4*dP j)*‖∑ m∈q6 a b,z^m‖<=2 := (q3 (dH j) (qy _)).trans <| by
     rw[<- q8,r];exact (xT _ _).trans (by simp[w];norm_num)
   rw[qB (by positivity)];linarith
def dC (X h:Z):Z :=
 if dP h=0 then X else min X (1/(2*dP h))
lemma dU {X:Z} (hX:0<=X) (h:Z):0<=dC X h:=by
 unfold dC;split_ifs
 exacts [hX,vV hX (zQ jJ (zk zero_le_two (zl _)))]
lemma b4 {X Y:Z} (h:X<=Y) (j:Z):dC X j<=dC Y j:=by unfold dC;split_ifs;exacts [h,min_le_min_right _ h]
lemma DL (q:V) (hq:1<=q) :
  ∑ k∈q6 1 q,(1:Z)/(k:Z)<=1+log q :=
 (fun _=>by simpa[harmonic_eq_sum_Icc,zL] using harmonic_le_one_add_log q) hq
theorem p1 {α X:Z} {a:Y_} {q L:V}
  (hq:1<=q) (hX:0<=X)
  (k1:ZS a q=1) (h5:|α-(a:Z)/(q:Z)|<=1/((q:Z)^2)) :
  ∑ d∈q6 1 L,dC X ((d:Z)*α) <=(((L:Z)/(q:Z))+1)*(5*X+2*(q:Z)*(1+log q)):=by
 have l:(0:Z) < q:=xX.2 hq
 have hc:∀ m:V,∑ r∈qu q,dC X (((m*q+r:V):Z)*α) <=5*X+2*(q:Z)*(1+log q):=fun m=>by
  let β:Z:=α-a/q;let γ:Z:=((m*q:V):Z)*β;let t:Y_:=Qi (q*γ);let f:V->Y_:=fun r=>r*a+t;let φ:V->V:=fun r=>(f r % (q:Y_)).toNat;let v:V->Z:=fun k=>(q:Z)/(2*(k:Z));let g:V->Z:=fun s=>if s<=2 \/ q<=s+2 then X else v (min s (q-s)-2)
  have h0:∀ r∈qu q,φ r∈qu q:=fun r _=>by
   simp only[qV,φ]
   have:=vp (f r) (by omega:(q:Y_) ≠ 0)
   have:=Int.emod_lt_of_pos (f r) (by omega:(0:Y_) < q);omega
  have h3:yG φ (qu q:Set V):=fun z hi w hh hy=>by
   simp only[wW,qV,φ] at hi hh hy;have h1:=vp (f z) (by omega:(q:Y_) ≠ 0);have h2:=vp (f w) (by omega:(q:Y_) ≠ 0)
   have hn:f z % q=f w % q:=by omega
   have hu:(q:Y_) ∣ ((z:Y_)-w)*a:=by
    have:(q:Y_) ∣ f z-f w:=by rw[Int.dvd_iff_emod_eq_zero,Int.sub_emod,hn,Xl,Int.zero_emod]
    simpa[f,sub_mul] using this
   obtain ⟨k,hk⟩:=(Int.isCoprime_iff_gcd_eq_one.2 (by rwa[Int.gcd_comm])).dvd_of_dvd_mul_right hu
   have:k=0:=by nlinarith only[hk,ww z,ww w,(show (z:Y_) < q by omega),(show (w:Y_) < q by omega)]
   rw[this,jq] at hk;omega
  have k2:|γ-t/q|<=1/(2*(q:Z)):=by
   rw[show γ-t/q=(q*γ-t)/q by field_simp[l.ne'],QE,xK l]
   exact (qf (abs_sub_round _) l.le).trans (ql (by ring))
  have hb:∀ r∈qu q,dC X (((m*q+r:V):Z)*α)<=g (φ r):=by
   intro r hr;dsimp only[g];split_ifs with hf
   . unfold dC;split_ifs;exacts [zf,xM _ _]
   .
    push Not at hf
    set s:=φ r;set ms:=min s (q-s)
    have hg:s < q:=qV.1 (h0 r hr);have hl:r < q:=qV.1 hr;have hv:f r=q*(f r/q)+s:=(by dsimp only[s,φ];rw[Int.toNat_of_nonneg (vp (f r) (by omega)),Int.mul_ediv_add_emod])
    set y:Z:=((m*q+r:V):Z)*α
    set K:Y_:=(m:Y_)*a+f r/q
    set e:Z:=(γ-t/q)+r*β
    have hK:y=K+s/q+e:=by
     have h1:(r:Z)*a+t=q*((f r/q:Y_):Z)+s:=by exact_mod_cast hv
     have hx:α=a/q+β:=by dsimp[β];ring
     dsimp only[y,K,e,γ];rw[hx];push_cast;field_simp[l.ne'];linear_combination h1
    have k0:|e|<=3/(2*(q:Z)):=by
     have kb:|(r:Z)*β|<=1/q:=by
      rw[k6,qz (q7 r)]
      exact (qK (by exact_mod_cast hl.le) h5 (zl _) l.le).trans
       (ql (by field_simp[l.ne']))
     linarith[XV (γ-t/q) ((r:Z)*β),
      show (1:Z)/(2*q)+1/q=3/(2*q) by field_simp[l.ne'];ring]
    have h4:((ms-2:V):Z)/q<=dP y:=by
     set j:Y_:=Qi y-K
     have ka:(ms:Z)/q<=|(s:Z)/q-j|:=by
      rcases Xo j 0 with hj | hj
      .
       have:(j:Z)<=0:=by exact_mod_cast hj
       have:(ms:Z)/q<=s/q := qf (by exact_mod_cast xM s (q-s)) l.le
       linarith[kW ((s:Z)/q-j)]
      .
       have:(1:Z)<=j:=by exact_mod_cast (show (1:Y_)<=j by omega)
       have:(ms:Z)/q<=1-s/q:=by
        rw[show 1-(s:Z)/q=((q-s:V):Z)/q by
         rw[zU hg.le];field_simp[l.ne']]
        exact qf (by exact_mod_cast xn s (q-s)) l.le
       linarith[QV ((s:Z)/q-j)]
     have hz:|(s:Z)/q-j|<=dP y+|e|:=by
      rw[show (s:Z)/q-j=(y-Qi y)-e by dsimp[j];push_cast;linarith[hK]]
      exact ZG _ _
     rw[zU (by omega),kR,Qz]
     linarith[show (3:Z)/(2*q)<=2/q by rw[qo (by positivity) l];linarith]
    have h7:(0:Z) < ((ms-2:V):Z):=xX.2 (by omega)
    unfold dC;rw[zi ((k5 h7 l).trans_le h4).ne']
    exact (xn _ _).trans <|
     (qd (by positivity) (by linarith:2*(((ms-2:V):Z)/q)<=2*dP y)).trans
      (ql (by dsimp[v];field_simp[l.ne',h7.ne']))
  have ht:(qu q).image φ=qu q := eq_of_subset_of_card_le (image_subset_iff.2 h0) (card_image_of_injOn h3).ge;refine (q4 hb).trans ?_
  rw[show ∑ r∈qu q,g (φ r)=∑ s∈qu q,g s by
   conv_rhs=>rw[<- ht]
   exact (kw h3).symm]
  dsimp only[g];rw[sum_ite]
  have hf:∑ _s∈(qu q).filter (fun s=>s<=2 \/ q<=s+2),X<=5*X:=by
   rw[qJ,qj];refine q3 ?_ hX
   exact_mod_cast (z4 (show _ ⊆ [0,1,2,q-2,q-1].toFinset by
    intro s hs;simp at hs ⊢;omega)).trans (List.toFinset_card_le _)
  let G:=(qu q).filter (fun s=>¬(s<=2 \/ q<=s+2));let H:=∑ k∈q6 1 q,(1:Z)/k
  have h6:∀ h:V->V,yG h G->(∀ s∈G,h s∈q6 1 q) ->∑ s∈G,v (h s)<=q/2*H:=fun h hp ho=>by
   rw[qc,show ∑ s∈G,v (h s)=∑ k∈G.image h,(q:Z)/2*(1/k) by
    rw[kw hp];exact q2 rfl fun _ _=>by dsimp[v];ring]
   exact q9 (image_subset_iff.2 ho) fun _ _ _=>by positivity
  have hw:∑ s∈G,v (min s (q-s)-2)<=2*(q:Z)*(1+log q):=by
   have ha:∑ s∈G,v (min s (q-s)-2) <=(∑ s∈G,v (s-2))+∑ s∈G,v (q-s-2):=by
    rw[<- qH];refine q4 fun s _=>?_;rcases y1 s (q-s) with h | h
    . rw[Qk h];linarith[show 0<=v (q-s-2) by positivity]
    . rw[vH h];linarith[show 0<=v (s-2) by positivity]
   have h1:=h6 (· - 2) (fun s₁ h9 s₂ h8 h=>by
     simp only[G,wW,q5,qV] at h9 h8;dsimp only at h;omega)
    (fun s hs=>by simp only[G,q5,qV,qb] at hs ⊢;omega)
   have h2:=h6 (fun s=>q-s-2) (fun s₁ h9 s₂ h8 h=>by
     simp only[G,wW,q5,qV] at h9 h8;dsimp only at h;omega)
    (fun s hs=>by simp only[G,q5,qV,qb] at hs ⊢;omega)
   have hH:H<=1+log q:=DL q hq
   have hm:0<=1+log q:=by linarith[z8 (show (1:Z)<=q by exact_mod_cast hq)]
   nlinarith only[ha,h1,h2,hH,l,hm]
  linarith
 let M:V:=L/q+1
 have he:q6 1 L ⊆ qu (M*q):=fun d hd=>by
  simp only[qb,qV,M] at hd ⊢;rw[qv];exact wP hd.2 (Zx L hq)
 calc ∑ d∈q6 1 L,dC X ((d:Z)*α)
     <= ∑ d∈qu (M*q),dC X ((d:Z)*α) :=
       q9 he fun _ _ _=>dU hX _
   _ = ∑ m∈qu M,∑ r∈qu q,dC X (((m*q+r:V):Z)*α):=by
       clear he;induction M with
       | zero=>simp
       | succ k ih=>rw[kp,<- ih,show (k+1)*q=k*q+q by ring,Zg]
   _ <= ∑ _m∈qu M,(5*X+2*(q:Z)*(1+log q)):=q4 fun m _=>hc m
   _ = (M:Z)*(5*X+2*(q:Z)*(1+log q)):=by simp only[qJ,wO,qj]
   _ <= (((L:Z)/(q:Z))+1)*(5*X+2*(q:Z)*(1+log q)):=by
       refine q3 ?_ ?_
       · dsimp[M];push_cast
         linarith[(qB l).2 (by exact_mod_cast qQ L q:((L/q:V):Z)*q<=L)]
       · have:0<=1+log q:=by linarith[z8 (show (1:Z)<=q by exact_mod_cast hq)]
         positivity
end
section
open scoped BigOperators ComplexConjugate
open Finset Real
abbrev B8 (L x n:V):=x<=n /\ n < x+L
def B9 (L M j h r l:V) := (q6 1 (min (M/j) (M/h))).filter fun m=>B8 L r (j*m) /\ B8 L l (h*m)
def C1 (N L:V) (α:Z) (h:V->O) (n:V):O := d1 (α*n)*∑ x∈q6 1 N,if B8 L x n then h x else 0
lemma I1 {N L:V} {α:Z} {h:V->O} (hθ:∀ x,‖h x‖<=1) (n:V):‖C1 N L α h n‖<=L:=by
 rw[C1,q8,d9,zb,<- qG];refine (qe _ _).trans <| (q4 fun x _=>hθ x).trans ?_;rw[qJ,qj,zc];norm_cast
 exact (z4 (t:=q6 (n+1-L) n) fun x hx=>by
  simp only[q5,qb,B8] at hx ⊢;omega).trans (by rw[qx];omega)
lemma R4 (P:Finset V) (hP:∀ p∈P,p.Prime) (M:V) :
  let K:Z:=∑ p∈P,(1:Z)/p;let l:V->Z:=fun n=>∑ p∈P,if p ∣ n then 1 else 0
  ∑ n∈q6 1 M,(l n-K)^2<=M*K+2*K*P.card:=by
 intro K l;let I:=q6 1 M
 have hK:0<=K:=z7 fun _ _=>by positivity
 have v {d:V} (hd:1<=d):((M/d:V):Z)<=M/d := (qB (by exact_mod_cast hd)).2 (by exact_mod_cast qQ M d)
 have r {d:V} (hd:1<=d):∑ n∈I,(if d ∣ n then (1:Z) else 0)=(M/d:V):=by
  rw[<- qG,qJ,qj,zc];norm_cast
  rw[show I.filter (d ∣ ·)=(q6 1 (M/d)).image (d*·) by
   ext n;simp only[I,q5,qb,wG];refine ⟨?_,?_⟩
   . rintro ⟨⟨h1,hM⟩,k,rfl⟩;exact ⟨k,⟨Nat.pos_of_mul_pos_left h1,(qF hd).2 (qv d k ▸ hM)⟩,rfl⟩
   .
    rintro ⟨k,⟨h1,hM⟩,rfl⟩
    exact ⟨⟨xc hd h1,qv k d ▸ (qF hd).1 hM⟩,k,rfl⟩,
   kX _ fun _ _ h=>w9 (by omega) h];simp
 have h1:(M:Z)*K-P.card<=∑ n∈I,l n:=by
  rw[show (P.card:Z)=∑ _∈P,(1:Z) by simp,qc,<- xe,z5]
  refine q4 fun p hp=>?_;have j:=(hP p hp).one_le;rw[r j,wl,v8,qn (by exact_mod_cast j)]
  exact_mod_cast show M<=(M/p+1)*p by
   have:=x7 M j;have:=qN M p;rw[wy,zb,qv];omega
 have h2:∑ n∈I,l n^2<=M*K+M*K^2:=by
  rw[q2 rfl fun n _=>show l n^2=∑ p∈P,∑ q∈P,if p ∣ n /\ q ∣ n then (1:Z) else 0 by
   dsimp[l];rw[sq,x8];exact q2 rfl fun _ _=>q2 rfl fun _ _=>by split_ifs <;> simp_all,
   z5,q2 rfl fun _ _=>z5]
  refine (q4 fun p hp=>q4 fun q hq=>?_).trans_eq
   (b:=∑ p∈P,∑ q∈P,((if p=q then (M:Z)/p else 0)+M/(p*q))) ?_
  .
   have j:=(hP p hp).one_le;have w:=(hP q hq).one_le;split_ifs with z
   .
    subst z;simp only[and_self,r j]
    linarith only [v j,show (0:Z)<=M/(p*p) by positivity]
   .
    have hc:=(ZO (hP p hp) (hP q hq)).2 z
    have:∀ n,(p ∣ n /\ q ∣ n) ↔ p*q ∣ n:=fun _ =>⟨fun h=>hc.mul_dvd_of_dvd_of_dvd h.1 h.2,fun h=>⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩⟩
    simp_rw [this,r (xc j w),w2]
    simpa[jo] using v (xc j w)
  .
   simp_rw [qH,sum_ite_eq];congr 1
   . rw[qc];exact q2 rfl fun p hp=>by rw[zP hp];ring
   . rw[sq,x8];simp_rw [qc];exact q2 rfl fun _ _=>q2 rfl fun _ _=>by ring
 have h0:∑ n∈I,(l n-K)^2=(∑ n∈I,l n^2)-2*K*∑ n∈I,l n+M*K^2:=by
  simp_rw [show ∀ n,(l n-K)^2=l n^2-2*K*l n+K^2 from fun _=>by ring,qH,xe,<- qc];simp[I]
 nlinarith only[hK,h1,h2,h0]
lemma G1 {L h j l:V} (v:1<=h) (z:j<=h) {S:Finset V}
  (hS:∀ r∈S,∃ m,B8 L l (h*m) /\ B8 L r (j*m)):S.card<=2*L+1:=by
 let c:=j*l/h;refine (z4 (t:=q6 (c-L) (c+L)) fun r w=>qb.2 ?_).trans (by rw[qx];omega);obtain ⟨m,⟨h1,h2⟩,h3,h4⟩:=hS r w;have h7:c*h<=j*l:=qQ _ _;have h6:j*l < (c+1)*h:=(by dsimp[c];have:=x7 (j*l) v;have:=qN (j*l) h;rw[wy,zb,qv _ h];omega);have h0:h*c < h*(r+L):=(by nlinarith only[h7,zV j h1,Nat.mul_lt_mul_of_pos_left h4 v]);have h5:h*r < h*(c+L+1):=(by nlinarith only[h6,zV h h3,zV j h2.le,jF L z])
 have:=Qo h0;have:=Qo h5;omega
lemma G0 {L M h j:V} (z:1<=h) (h4:j<=h) (α:Z) (w v:V) :
  ‖∑ m∈B9 L M h j w v,d1 (α*(((h*m:V):Z)-((j*m:V):Z)))‖ <=dC ((L:Z)/h+1) ((h-j:V)*α):=by
 set S:=B9 L M h j w v
 rcases S.eq_empty_or_nonempty with hS | r
 . simp[hS,dU (by positivity:(0:Z)<=(L:Z)/h+1)]
 .
  let a:=S.min' r;let b:=S.max' r;have ha:a∈S:=S.min'_mem r;have hb:b∈S:=S.max'_mem r;have h5:a<=b:=min'_le S b hb
  have h3:S=q6 a b:=by
   ext m;refine ⟨fun hm=>qb.2 ⟨min'_le S m hm,le_max' S m hm⟩,fun hm=>?_⟩;obtain ⟨h1,h2⟩:=qb.1 hm;simp only[S,B9,q5,qb,B8] at ha hb
   exact q5.2 ⟨qb.2 ⟨by omega,by omega⟩,⟨ha.2.1.1.trans (zV h h1),(zV h h2).trans_lt hb.2.1.2⟩,⟨ha.2.2.1.trans (zV j h1),(zV j h2).trans_lt hb.2.2.2⟩⟩
  have h0:((q6 a b).card:Z)<=(L:Z)/h+1:=by
   rw[qx,show b+1-a=b-a+1 by omega];push_cast
   have:((b-a:V):Z)<=(L:Z)/h:=by
    rw[qB (by exact_mod_cast z)];simp only[S,B9,q5,B8] at ha hb
    have:h*(b-a) < L:=by rw[Nat.mul_sub_left_distrib];omega
    exact_mod_cast (qv h (b-a) ▸ this.le)
   linarith only [this]
  rw[h3,q2 rfl fun m _=>show d1 (α*(((h*m:V):Z)-((j*m:V):Z))) =qO (2*qR*zK*((m:Z)*(((h-j:V):Z)*α))) by
    unfold d1;congr 1;rw[zU h4];push_cast;ring]
  have l:=n2 a b (((h-j:V):Z)*α);push_cast at l;exact l.trans (b4 h0 _)
lemma C0 {N L M P q:V} {a:Y_} {α:Z}
  (hL:1<=L) (hP:1<=P) (hh:P<=L) (hq:1<=q)
  (hc:ZS a q=1) (ha:|α-(a:Z)/q|<=1/(q:Z)^2)
  (Pj:Finset V) (h3:∀ p∈Pj,P<=p /\ p < 2*P)
  (θ:V->O) (hθ:∀ x,‖θ x‖<=1) :
  ‖∑ p∈Pj,∑ m∈q6 1 (M/p),(db m:O)*C1 N L α θ (p*m)‖^2 <=((M:Z)*L)^2/P +8*M*N*L*(((P:Z)/q+1)*(10*L/P+2*q*(1+log q))):=by
 let F:=C1 N L α θ;let Im:=q6 1 (M/P)
 have h7:(0:Z) < P:=by exact_mod_cast hP
 let G:V->O:=fun m=>∑ p∈Pj,if p*m<=M then F (p*m) else 0;let H:V->V->O:=fun j l=>∑ m∈q6 1 (min (M/j) (M/l)),F (j*m)*conj (F (l*m));let D:V->Z:=fun d=>dC (2*(L:Z)/P) ((d:Z)*α)
 have h6 {p m:V} (hp:p∈Pj):m<=M/p ↔ p*m<=M:=by
  have:1<=p:=by have:=(h3 p hp).1;omega
  rw[qF this,qv]
 have h4 {p m:V} (hp:p∈Pj) (h:p*m<=M):m<=M/P := (qF hP).2 (qv P m ▸ (jF m (h3 p hp).1).trans h)
 rw[show ∑ p∈Pj,∑ m∈q6 1 (M/p),(db m:O)*C1 N L α θ (p*m)=∑ m∈Im,(db m:O)*G m by
  rw[q2 rfl fun p hp=>show ∑ m∈q6 1 (M/p),(db m:O)*F (p*m) =∑ m∈Im,if p*m<=M then (db m:O)*F (p*m) else 0 by
   rw[<- qG];congr 1;ext m;simp only[Im,qb,q5]
   exact ⟨fun ⟨h1,h2⟩=>let hm:=(h6 hp).1 h2;⟨⟨h1,h4 hp hm⟩,hm⟩,fun ⟨⟨h1,_⟩,hm⟩=>⟨h1,(h6 hp).2 hm⟩⟩,z5]
  exact q2 rfl fun _ _=>by dsimp[G];rw[qc];exact q2 rfl fun _ _=>by split_ifs <;> ring]
 have hj:‖∑ m∈Im,(db m:O)*G m‖^2<=((M/P:V):Z)*∑ m∈Im,‖G m‖^2:=by
  have hf:=j8 Im (fun _=>(1:Z)) (fun m=>‖G m‖)
  rw[show ∑ _∈Im,(1:Z)^2=((M/P:V):Z) by simp[Im]] at hf
  exact ((xg (qy _) (z7 fun _ _=>by positivity)).2 <|
   (qe _ _).trans <| q4 fun m _=>by
    rw[q8,zW,norm_eq_abs]
    exact q3 (dl m) (qy _)).trans hf
 have he:∑ m∈Im,‖G m‖^2<=∑ j∈Pj,∑ l∈Pj,‖H j l‖:=by
  rw[<- norm_of_nonneg (z7 fun _ _=>qq _),<- zW,
   show ((∑ m∈Im,‖G m‖^2:Z):O)=∑ j∈Pj,∑ l∈Pj,H j l by
    rw[xA,q2 rfl fun m _=>show ((‖G m‖^2:Z):O)=∑ j∈Pj,∑ l∈Pj,
      if j*m<=M /\ l*m<=M then F (j*m)*conj (F (l*m)) else 0 by
     rw[<- Complex.normSq_eq_norm_sq,<- Zq];dsimp[G];rw[ki,x8]
     exact q2 rfl fun _ _=>q2 rfl fun _ _=>by split_ifs <;> simp_all,z5]
    exact q2 rfl fun j r=>by
     rw[z5];refine q2 rfl fun l z=>?_;rw[<- qG];congr 1;ext m;simp only[Im,q5,qb]
     exact ⟨fun ⟨⟨h1,_⟩,ha,hb⟩=>⟨h1,vV ((h6 r).2 ha) ((h6 z).2 hb)⟩,fun ⟨h1,h2⟩=>let ha:=(h6 r).1 (h2.trans (xM _ _))
       ⟨⟨h1,h4 r ha⟩,ha,(h6 z).1 (h2.trans (xn _ _))⟩⟩]
  exact (qe _ _).trans (q4 fun _ _=>qe _ _)
 have hk:Pj.card<=P := (z4 (t:=kP P (2*P)) fun p hp=>kM.2 (h3 p hp)).trans (by rw[vl];omega)
 have hd {j l} (r:j∈Pj) (hlt:l < j):‖H j l‖<=4*N*L*D (j-l):=by
  let d:=D (j-l);have h5:=h3 j r;have h0:1<=j:=by omega
  rw[show H j l=∑ v∈q6 1 N,∑ w∈q6 1 N,θ v*conj (θ w) *∑ m∈B9 L M j l v w,d1 (α*(((j*m:V):Z)-((l*m:V):Z))) by
   dsimp[H];rw[q2 rfl fun m _=>show F (j*m)*conj (F (l*m))=∑ v∈q6 1 N,∑ w∈q6 1 N,
     if B8 L v (j*m) /\ B8 L w (l*m) then
      θ v*conj (θ w)*d1 (α*(((j*m:V):Z)-((l*m:V):Z))) else 0 by
    dsimp[F,C1];rw[xV,ki,qc,qc,x8];refine q2 rfl fun v _=>q2 rfl fun w _=>?_
    by_cases h1:B8 L v (j*m) <;> by_cases h2:B8 L w (l*m)
    .
     rw[zP h1,zP h2,zP ⟨h1,h2⟩,
      show d1 (α*(((j*m:V):Z)-((l*m:V):Z))) =d1 (α*((j*m:V):Z))*conj (d1 (α*((l*m:V):Z))) by
       rw[<- a1];congr 1;ring];ring
    all_goals simp[B8,h1,h2],z5]
   exact q2 rfl fun _ _=>by rw[z5];exact q2 rfl fun _ _=>by rw[<- qG,qc];rfl]
  have hi:(L:Z)/j+1<=2*L/P:=by
   have h1:(L:Z)/j<=L/P:=by gcongr;exact_mod_cast h5.1
   have h2:(1:Z)<=L/P:=(qB h7).2 (by rw[zb];exact_mod_cast hh)
   linarith only [h1,h2,show 2*(L:Z)/P=L/P+L/P by ring]
  calc _ <= ∑ v∈q6 1 N,∑ _∈(q6 1 N).filter (B9 L M j l v · ≠ ∅),d:=by
        refine (qe _ _).trans <| q4 fun v _=>?_
        rw[<- sum_filter_of_ne (p:=(B9 L M j l v · ≠ ∅)) fun _ _ h=>by contrapose! h;simp[h]]
        refine (qe _ _).trans <| q4 fun w _=>?_;rw[q8,q8,kD]
        calc _ <= 1*1*d:=by
              gcongr;exact hθ v;exact hθ w;exact (G0 h0 hlt.le α v w).trans (b4 hi _)
          _ = _:=by ring
    _ <= ∑ _∈q6 1 N,(4*(L:Z))*d:=q4 fun v _=>by
        rw[qJ,qj];have:0<=d:=dU (by positivity) _;gcongr
        have hc:((q6 1 N).filter (B9 L M j l v · ≠ ∅)).card<=2*L+1 := G1 h0 hlt.le fun w h8 =>
            let ⟨m,hm⟩:=nonempty_iff_ne_empty.2 (q5.1 h8).2;⟨m,(q5.1 hm).2⟩
        exact_mod_cast hc.trans (by omega:2*L+1<=4*L)
    _ = _:=by simp;ring
 have hg:∑ j∈Pj,∑ l∈Pj,‖H j l‖<=M*(L:Z)^2+8*P*N*L*∑ d∈q6 1 P,D d:=by
  have h9:∑ j∈Pj,∑ l∈Pj,(if j < l then ‖H j l‖ else 0) =∑ j∈Pj,∑ l∈Pj,(if l < j then ‖H j l‖ else 0):=by
   rw[z5];refine q2 rfl fun j _=>q2 rfl fun l _=>?_
   split_ifs <;> try rfl
   rw[<- kD];dsimp[H];rw[min_comm,ki]
   congr 1;exact q2 rfl fun _ _=>by simp[qv]
  rw[show ∑ j∈Pj,∑ l∈Pj,‖H j l‖ =(∑ j∈Pj,‖H j j‖)+2*∑ j∈Pj,∑ l∈Pj.filter (· < j),‖H j l‖ by
   rw[q2 rfl fun j _=>q2 rfl fun l _=>show ‖H j l‖ =(if l=j then ‖H j l‖ else 0)+(if l < j then ‖H j l‖ else 0)+(if j < l then ‖H j l‖ else 0) by
    split_ifs <;> first | omega | ring]
   simp_rw [qH,sum_ite_eq']
   rw[q2 rfl fun _ hp=>zP hp,h9];simp_rw [<- qG];ring]
  refine qL ?_ ?_
  .
   calc ∑ j∈Pj,‖H j j‖
       <= ∑ _∈Pj,((M:Z)/P)*L^2:=q4 fun j r=>by
         dsimp[H];rw[min_self]
         refine ((qe _ _).trans <| q4 (g:=fun _=>(L:Z)^2) fun m _=>by
           rw[q8,kD,<- sq]
           exact (xg (qy _) (by positivity)).2 (I1 hθ _)).trans ?_
         rw[qJ,qx,kC,qj];gcongr;rw[qB h7];exact_mod_cast (zV _ (h3 j r).1).trans (qQ M j)
     _ <= P*(((M:Z)/P)*L^2):=by rw[qJ,qj];gcongr
     _ = _:=by field_simp[h7.ne']
  .
   calc 2*∑ j∈Pj,∑ l∈Pj.filter (· < j),‖H j l‖
       <= 2*(4*N*L*∑ j∈Pj,∑ l∈Pj.filter (· < j),D (j-l)):=by gcongr;rw[qc];refine q4 fun j r=>?_;rw[qc];exact q4 fun _ z=>hd r (q5.1 z).2
     _ <= 2*(4*N*L*∑ _∈Pj,∑ d∈q6 1 P,D d):=by
         gcongr with j r;have:=h3 j r
         rw[<- kw (f:=D) (g:=(j - ·)) fun _ hx _ hy h=>by
           simp only[wW,q5] at hx hy;dsimp only at h;omega]
         refine q9 (image_subset_iff.2 fun l z=>?_)
           fun _ _ _=>dU (by positivity) _
         obtain ⟨hm,_⟩:=q5.1 z;have:=h3 l hm;exact qb.2 ⟨by omega,by omega⟩
     _ <= 2*(4*N*L*(P*∑ d∈q6 1 P,D d)):=by
         rw[qJ,qj]
         have:0<=∑ d∈q6 1 P,D d:=z7 fun _ _=>dU (by positivity) _
         gcongr
     _ = _:=by ring
 have hl:((M/P:V):Z)<=M/P:=(qB h7).2 (by exact_mod_cast qQ M P)
 calc _ <= ((M/P:V):Z)*∑ m∈Im,‖G m‖^2:=hj
   _ <= ((M:Z)/P)*(M*L^2+8*P*N*L*(((P:Z)/q+1)*(10*L/P+2*q*(1+log q)))):=by
       gcongr;refine (he.trans hg).trans ?_;gcongr
       simpa[D,show 5*(2*(L:Z)/P)=10*L/P by ring] using
         p1 (α:=α) (X:=2*(L:Z)/P) (L:=P) hq (by positivity) hc ha
   _ = _:=by field_simp[h7.ne']
theorem i4 {W h5 r l N q:V} {a:Y_} {α:Z}
  (hW:2<=W) (hh:W<=h5) (ga:h5<=r) (w:W*r<=l)
  (gn:2*l<=N) (hg:r<=N)
  (he:W < q) (h0:q<=l/W)
  (hl:ZS a q=1) (h8:|α-(a:Z)/(q:Z)|<=(W:Z)/((q:Z)*(l:Z)))
  (ha:1<=∑ p∈(q6 h5 r).filter qh,(1:Z)/(p:Z)) :
  let Pset:=(q6 h5 r).filter qh;let K:=∑ p∈Pset,(1:Z)/(p:Z)
  ∑ x∈q6 1 N,‖d5 (2*l) x α‖ <=((2*l:V):Z)*(N:Z) *(4/qr K+40*((jE 2 r+1:V):Z)*qr ((1+q0 l)/(W:Z))):=by
 intro Ps K;let L:=2*l;let M:=N+L;let J:=jE 2 r+1;let R:Z:=(1+log l)/W
 have hH:1<=l:=by nlinarith only[hW,hh,ga,w]
 have ⟨hL,hq1⟩:1<=L /\ 1<=q:=⟨by omega,by omega⟩
 have hi:(0:Z) < W:=by exact_mod_cast (by omega:0 < W)
 have hr:(0:Z) < q:=by exact_mod_cast hq1
 have h3:0 < K:=zq (by norm_num) ha
 have hM:(M:Z)<=2*N:=by exact_mod_cast (show M<=2*N by dsimp[M,L];omega)
 have vd:|α-(a:Z)/q|<=1/(q:Z)^2:=h8.trans <| by
  rw[qo (by positivity) (by positivity)]
  have:(q:Z)*W<=l:=by exact_mod_cast (qF (by omega)).1 h0
  nlinarith only[this,hr]
 let θ:V->O:=fun x=>if d5 L x α=0 then 0 else conj (d5 L x α)/‖d5 L x α‖
 have hq:∀ x,‖θ x‖<=1:=fun x=>by
  dsimp[θ];split_ifs with h
  . simp
  . rw[xm,kD,zW,norm_of_nonneg (qy _),Xq (norm_ne_zero_iff.2 h)]
 let F:=C1 N L α θ;let ω:V->Z:=fun n=>∑ p∈Ps,if p ∣ n then 1 else 0;let z:=∑ n∈q6 1 M,(db n:O)*F n;let v:=∑ n∈q6 1 M,(ω n:O)*(db n:O)*F n;let T (s:Finset V):=∑ p∈s,∑ m∈q6 1 (M/p),(db m:O)*F (p*m);let h7 (j:V):=Ps.filter fun p=>2^j<=p /\ p < 2^(j+1)
 have k2:((∑ x∈q6 1 N,‖d5 L x α‖:Z):O)=z:=by
  rw[xA,q2 rfl fun x hx=>show ((‖d5 L x α‖:Z):O) =∑ n∈q6 1 M,if B8 L x n then (db n:O)*d1 (α*n)*θ x else 0 by
   rw[show ((‖d5 L x α‖:Z):O)=θ x*d5 L x α by
    dsimp[θ];split_ifs with h
    . simp[h]
    . rw[J5,Complex.conj_mul',sq];field_simp[Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)],
    d5,qc,<- qG];have:=qb.1 hx
   refine j3 (x+·) (· - x)
    (fun k hk=>by simp only[qV,q5,qb,B8] at hk ⊢;dsimp[M];omega)
    (fun n hn=>by simp only[q5,qb,qV,B8] at hn ⊢;omega)
    (fun _ _=>by omega) (fun n hn=>by simp only[q5,B8] at hn;omega) (fun _ _=>by ring),
   z5]
  exact q2 rfl fun _ _=>by dsimp[F,C1];rw[qc,qc];exact q2 rfl fun _ _=>by split_ifs <;> ring
 have vw:‖(K:O)*z-v‖<=4*L*N*√K:=by
  dsimp[z,v];rw[qc,<- xe];refine (?_:_<=L*∑ n∈q6 1 M,|ω n-K|).trans ?_
  .
   rw[qc];refine (qe _ _).trans <| q4 fun n _=>?_
   rw[show (K:O)*((db n:O)*F n)-(ω n:O)*(db n:O)*F n =((K-ω n:Z):O)*(db n:O)*F n by push_cast;ring,q8,q8,zW,zW,norm_eq_abs,norm_eq_abs,yW]
   calc _ <= |ω n-K| * 1*L:=by gcongr;exact dl n;exact I1 hq n
     _ = _:=by ring
  .
   have ht:=j8 (q6 1 M) (fun _=>(1:Z)) (fun n=>|ω n-K|);simp only[zb,QA,qJ,qx,kC,qj,zc,vy] at ht
   have g2:(Ps.card:Z)<=N:=by
    exact_mod_cast ((z4 (t:=q6 1 r) fun p hp=>by
     simp only[Ps,q5,qb] at hp ⊢;omega).trans (by simp)).trans hg
   have gg:∑ n∈q6 1 M,|ω n-K|<=4*N*√K:=(xg (z7 fun _ _=>zl _) (by positivity)).1 <| by
    rw[zM,zM,sq_sqrt h3.le];refine ht.trans <| (q1 (R4 Ps (fun p hp=>(q5.1 hp).2) M) (by positivity)).trans ?_
    have:(M:Z)*K+2*K*Ps.card<=4*N*K:=by nlinarith only[hM,g2,h3]
    calc (M:Z)*_<=(2*N)*(4*N*K):=by gcongr
      _ <= _:=by nlinarith only[show (0:Z)<=(N:Z)^2*K by positivity]
   calc (L:Z)*_<=L*(4*N*√K):=by gcongr
     _ = _:=by ring
 have hy:v=-T Ps:=by
  dsimp[v,T]
  rw[q2 rfl fun n _=>show (ω n:O)*(db n:O)*F n =∑ p∈Ps,if p ∣ n then (db n:O)*F n else 0 by
   dsimp[ω];rw[xA,ji,ji];exact q2 rfl fun _ _=>by split_ifs <;> simp,
   z5,<- Qw]
  refine q2 rfl fun p hp=>?_;have h6:p.Prime:=(q5.1 hp).2;rw[<- qG,<- Qw]
  refine j3 (·/p) (p*·)
   (fun n hn=>by simp only[q5,qb] at hn ⊢;exact ⟨xx (qZ (by omega) hn.2) h6.pos,xJ hn.1.2⟩)
   (fun m hm=>by simp only[qb,q5] at hm ⊢;exact ⟨⟨xc h6.pos hm.1,qv m p ▸ (qF h6.pos).1 hm.2⟩,vj p m⟩)
   (fun n hn=>qm (q5.1 hn).2) (fun m _=>zZ m h6.pos) fun n hn=>?_
  have hc:=qm (q5.1 hn).2
  rw[hc,show db n=-db (n/p) by
   conv_lhs=>rw[<- hc]
   unfold db;rw[xN,xw h6.ne_zero,w7 h6];simp]
  push_cast;ring
 have hz:T Ps=∑ j∈qu J,T (h7 j):=by
  dsimp[T];rw[<- sum_biUnion]
  . congr 1;ext p;simp only[h7,Qn,qV,q5];exact ⟨fun hp=>⟨jE 2 p,Nat.lt_succ_of_le (yj (qb.1 (q5.1 hp).1).2),hp,jN 2 (q5.1 hp).2.ne_zero,wT (by norm_num) p⟩,fun ⟨_,_,hp,_,_⟩=>hp⟩
  .
   intro i _ j _ ks;rw[yE,Zi];intro p h1 h2;simp only[h7,q5] at h1 h2
   rcases yc ks with h | h <;> have:=xq (by norm_num:0 < 2) h <;> omega
 have gk:1<=1+log l:=by linarith only [z8 (show (1:Z)<=l by exact_mod_cast hH)]
 have gj:0<=1+log q:=by linarith only [z8 (show (1:Z)<=q by exact_mod_cast hq1)]
 have gi:log q<=log l:=qM hr (by exact_mod_cast h0.trans (je l W));have ka:(q:Z)<=l/W:=(qB hi).2 (by exact_mod_cast (qF (by omega)).1 h0)
 have gc:(L:Z)=2*l:=by dsimp[L];push_cast;ring
 have vi:1/(W:Z)<=R:=by dsimp[R];gcongr
 have gh:1/(q:Z)<=R:=(qd hi (by exact_mod_cast he.le)).trans vi
 have ho:∀ j∈qu J,‖T (h7 j)‖<=40*L*N*√R:=fun j _=>by
  rcases (h7 j).eq_empty_or_nonempty with kb | ⟨gf,hf⟩
  . simp[T,kb];positivity
  .
   let P:=2^j;have hv:1<=P:=J8 j 2 (by norm_num)
   have gl:(0:Z) < P:=by exact_mod_cast hv
   have h4:=q5.1 hf;have hb:=qb.1 (q5.1 h4.1).1
   have g1:(W:Z)/2<=P:=by linarith only [show (W:Z)<=2*P by exact_mod_cast (by omega:W<=2*P)]
   have hu:P<=r:=h4.2.1.trans hb.2;have gb:(P:Z)<=l/W:=(qB hi).2 (by exact_mod_cast (by nlinarith only[hu,w]:P*W<=l))
   have gm:1/(P:Z)<=2*R:=(qd (by positivity) g1).trans
    (by rw[one_div_div,show 2/(W:Z)=2*(1/W) by ring];gcongr)
   have h9:=C0 (N:=N) (L:=L) (M:=M) (P:=P) (q:=q) hL hv
    (by dsimp[L];nlinarith only[hW,w,hu]) hq1 hl vd (h7 j)
    (fun p hp=>let h:=(q5.1 hp).2;⟨h.1,Zt 2 j ▸ h.2⟩) θ hq
   have hw:((P:Z)/q+1)*(10*L/P+2*q*(1+log q))<=32*L*R:=by
    rw[show ((P:Z)/q+1)*(10*L/P+2*q*(1+log q)) =10*L*(1/q)+10*L*(1/P)+2*(P+q)*(1+log q) by field_simp]
    have:2*((P:Z)+q)<=2*L/W:=by
     rw[gc];linarith only [gb,ka,show 2*(2*(l:Z))/W=4*(l/W) by ring]
    calc _ <= 10*L*R+10*L*(2*R)+(2*L/W)*(1+log l):=by gcongr
      _ = _:=by dsimp[R];ring
   refine (xg (qy _) (by positivity)).1 ?_;rw[zM,sq_sqrt (by dsimp[R];positivity)];rw[div_eq_mul_one_div (((M:Z)*L)^2)] at h9
   calc _ <= (2*N*L)^2*(2*R)+8*(2*N)*N*L*(32*L*R):=h9.trans (by gcongr)
     _ <= _:=by
         have:0<=((L:Z)*N)^2*R:=by dsimp[R];positivity
         nlinarith only[this]
 have k0:‖v‖<=J*(40*L*N*√R):=(by rw[hy,vX,hz];exact (qe _ _).trans ((q4 ho).trans (by simp)))
 have gd:K*∑ x∈q6 1 N,‖d5 L x α‖<=4*L*N*√K+J*(40*L*N*√R):=by
  rw[show K*∑ x∈q6 1 N,‖d5 L x α‖=‖(K:O)*z‖ by
   rw[<- k2,q8,zW,zW,norm_of_nonneg h3.le,norm_of_nonneg (z7 fun _ _=>qy _)]]
  calc _ = ‖((K:O)*z-v)+v‖:=by ring_nf
    _ <= _:=(qU _ _).trans (qL vw k0)
 have hd:=(qB h3).2 (qv _ K ▸ gd);rw[add_div] at hd;have k1:√K/K=1/√K:=(by have:=mul_self_sqrt h3.le;field_simp[h3.ne',(sqrt_pos.2 h3).ne'];linarith only [this]);have ku:=v6 (a:=(J:Z)*(40*L*N*√R)) (by positivity) ha
 have hj:4*(L:Z)*N*√K/K=4*L*N*(1/√K):=by rw[<- k1];ring
 linarith only [hd,ku,hj,
  show ((2*l:V):Z)*N*(4/√K+40*((jE 2 r+1:V):Z)*√R) =4*L*N*(1/√K)+J*(40*L*N*√R) by dsimp[L,J];ring]
end
section
open scoped BigOperators
open Finset Real
open Nat (totient)
open ArithmeticFunction (moebius)
def d6 (Pset:Finset V) (z:V):Finset V := (q6 1 z).filter fun d=>vF d /\ ∀ p∈d.primeFactors,p∈Pset
lemma d2 {Pset:Finset V} {z d:V} :
  d∈d6 Pset z ↔ 1<=d /\ d<=z /\ vF d /\ ∀ p∈d.primeFactors,p∈Pset:=by
 simp[d6,Qb]
lemma dG (Pset:Finset V) {z:V} (hz:1<=z) :
  1∈d6 Pset z :=
 d2.mpr ⟨zf,hz,squarefree_one,by simp⟩
lemma Do {Pset:Finset V} {z d l:V}
  (hl:l∈d6 Pset z) (h:d ∣ l):d∈d6 Pset z:=by
 obtain ⟨j,w,r,v⟩:=d2.mp hl;exact d2.mpr ⟨jw h j,(qZ j h).trans w,r.squarefree_of_dvd h,fun p hp=>v p (jv h (by omega) hp)⟩
lemma Da {a m:V} (hm:vF m) (h:a ∣ m) :
  yL a (m/a):=by
 rw[Nat.coprime_iff_gcd_eq_one];by_contra hne;obtain ⟨p,hp,j⟩:=wU hne
 exact hp.not_isUnit (hm p (by
  rw[<- qm h]
  exact mul_dvd_mul (j.trans (wZ _ _)) (j.trans (yz _ _))))
lemma f4 {s:Finset V} (hs:∀ p∈s,p.Prime):vF (∏ p∈s,p):=by
 induction s using vx with
 | empty=>simp
 | insert a t hat ih =>
  rw[Qm hat];have j:=hs a (mem_insert_self _ _)
  exact (yi (yL.prod_right fun p hp =>(ZO j (hs p (Q6 hp))).mpr fun h=>hat (h ▸ hp))).mpr
   ⟨j.squarefree,ih fun p hp=>hs p (Q6 hp)⟩
lemma dw {s:Finset V} (hs:∀ p∈s,p.Prime) :
  (∏ p∈s,p).primeFactors=s:=by
 ext p;rw[Nat.mem_primeFactors];refine ⟨fun ⟨hp,l,_⟩=>?_,fun h =>⟨hs p h,dvd_prod_of_mem _ h,(yT fun q hq=>(hs q hq).pos).ne'⟩⟩;obtain ⟨q,hq,j⟩:=(hp.prime.dvd_finsetProd_iff _).mp l;rwa[(kh hp (hs q hq)).mp j]
lemma D1 {n:V} (h:3<=n):1<=log n := (le_log_iff_exp_le (by exact_mod_cast (show 0 < n by omega))).mpr
  ((exp_one_lt_d9.le.trans (by norm_num:(2.7182818286:Z)<=3)).trans (by exact_mod_cast h))
def da (Pset:Finset V) (z:V):Z := ∑ d∈d6 Pset z,(1:Z)/(totient d:Z)
def Db (Pset:Finset V) (z d:V):Z := ∑ r∈(d6 Pset (z/d)).filter (yL · d),(1:Z)/(totient r:Z)
lemma f5 (Pset:Finset V) {z:V} (hz:1<=z):1<=da Pset z:=by
 simpa[da] using wi (f:=fun d:V=>(1:Z)/totient d)
  (fun _ _=>by positivity) (dG Pset hz)
lemma Dc (Pset:Finset V) {z:V} (hz:1<=z):0 < da Pset z := jI.trans_le (f5 Pset hz)
lemma c8 {d:V} (v:1<=d) (w:vF d) :
  ∑ a∈d.divisors,(1:Z)/totient a=(d:Z)/totient d:=by
 have r:(0:Z) < totient d:=by exact_mod_cast Nat.totient_pos.mpr v
 rw[eq_div_iff r.ne',ji,q2 rfl fun a ha=>show (1:Z)/totient a*totient d=totient (d/a) by
  have j:=x0 ha
  have h:(0:Z) < totient a:=by exact_mod_cast Nat.totient_pos.mpr (jw j v)
  have l:totient d=totient a*totient (d/a):=by
   conv_lhs=>rw[<- qm j]
   exact Q0 (Da w j)
  rw[l];push_cast;field_simp[h.ne']]
 exact_mod_cast (j3 (d/·) (d/·)
  (fun a ha=>kn.mpr ⟨xU (x0 ha),by omega⟩)
  (fun b hb=>kn.mpr ⟨xU (x0 hb),by omega⟩)
  (fun a ha=>XC (x0 ha) (by omega))
  (fun b hb=>XC (x0 hb) (by omega))
  (fun _ _=>rfl)).trans (XG d)
def dd (Pset:Finset V) (z d:V):Z :=
 if d∈d6 Pset z then
  ((xv d:Y_):Z)*(d:Z)/(totient d:Z)*Db Pset z d/da Pset z
 else 0
lemma b2 (Pset:Finset V) {z:V} (hz:1<=z):dd Pset z 1=1:=by
 have h:=(Dc Pset hz).ne'
 have j:Db Pset z 1=da Pset z:=by simp[Db,da]
 simp[dd,dG Pset hz,j,h]
lemma dx (Pset:Finset V) {z:V} (hz:1<=z) (d:V) :
  |dd Pset z d|<=1:=by
 unfold dd;split_ifs with hd
 .
  obtain ⟨h2,_,h7,hg⟩:=d2.mp hd;have h0:=Dc Pset hz
  have hh:|((xv d:Y_):Z)| = 1:=by simp[kZ h7]
  have h4:0<=Db Pset z d:=z7 fun _ _=>by positivity
  have hb:(0:Z) < totient d:=by exact_mod_cast Nat.totient_pos.mpr h2
  rw[QE,k6,QE,k6,hh,zb,qz (q7 d),xK hb,qz h4,xK h0,zR h0, <- c8 h2 h7,Db,da,x8]
  let S:=d.divisors ×ˢ (d6 Pset (z/d)).filter (yL · d)
  have hc:yG (fun ar:V × V=>ar.1*ar.2) (S:Set (V × V)):=by
   rintro ⟨hl,h9⟩ j ⟨hk,h8⟩ h1 hi;simp only[S,wW,zN,kn,q5] at j h1
   have ha:=XA
    ((h1.2.2.symm.coprime_dvd_left j.1.1).dvd_of_dvd_mul_right ⟨h9,by linarith⟩)
    ((j.2.2.symm.coprime_dvd_left h1.1.1).dvd_of_dvd_mul_right ⟨h8,by linarith⟩)
   exact Prod.ext ha (w9 (jw j.1.1 h2).ne' (ha ▸ hi))
  calc _ = ∑ ar∈S,(1:Z)/totient (ar.1*ar.2):=by
          rw[<- w5];refine q2 rfl fun ⟨a,r⟩ l=>?_;simp only[S,zN,kn,q5] at l;rw[Q0 (l.2.2.symm.coprime_dvd_left l.1.1)];push_cast;ring
    _ = ∑ m∈S.image (fun ar=>ar.1*ar.2),(1:Z)/totient m :=
          (kw (f:=fun m:V=>(1:Z)/totient m) hc).symm
    _ <= _:=q9 (image_subset_iff.mpr fun ⟨a,r⟩ l=>by
          simp only[S,zN,kn,q5] at l;obtain ⟨⟨h3,_⟩,v,w⟩:=l;obtain ⟨hf,he,h5,h6⟩:=d2.mp v;have hj:=jw h3 h2
          refine d2.mpr ⟨xc hj hf,
            (vJ (qZ h2 h3) he).trans (jQ z d),
            (yi (w.symm.coprime_dvd_left h3)).mpr ⟨h7.squarefree_of_dvd h3,h5⟩,
            fun p hp=>?_⟩
          rw[Zn (by omega) (by omega),jG] at hp
          exact hp.elim (fun h=>hg p (jv h3 (by omega) h)) (h6 p))
        fun _ _ _=>by positivity
 . simp
lemma c9 {Pset:Finset V} {z l:V}
  (hl:l∈d6 Pset z) :
  ∑ d∈(d6 Pset z).filter (l ∣ ·),dd Pset z d/d =((xv l:Y_):Z)/(totient l*da Pset z):=by
 have hg:=(d2.mp hl).1;let D:=d6 Pset z;let G:=da Pset z
 rw[q2 rfl fun d hd=>show dd Pset z d/d =∑ m∈D.filter (l ∣ ·),if d ∣ m then ((xv d:Y_):Z)/(totient m*G) else 0 by
  obtain ⟨h0,hw⟩:=q5.mp hd;obtain ⟨hh,_,hb,hc⟩:=d2.mp h0
  have hn:(d:Z) ≠ 0:=by positivity
  rw[show dd Pset z d/d=((xv d:Y_):Z)/(totient d*G)*Db Pset z d by
   unfold dd;rw[zP h0];dsimp[G];field_simp[hn],Db,qc,<- qG]
  refine j3 (d*·) (·/d) ?_ ?_ (fun r _=>zZ r hh)
   (fun m hm=>qm (q5.mp hm).2) fun r hr=>by
    rw[Q0 (q5.mp hr).2.symm];push_cast;ring
  .
   intro r hr;obtain ⟨h4,h6⟩:=q5.mp hr;obtain ⟨hu,ht,h8,h9⟩:=d2.mp h4
   refine q5.mpr ⟨q5.mpr ⟨d2.mpr ⟨xc hh hu,(zV d ht).trans (jQ z d),(yi h6.symm).mpr ⟨hb,h8⟩,fun p hp=>by
     rw[Zn (by omega) (by omega),jG] at hp;exact hp.elim (hc p) (h9 p)⟩,wx hw r⟩,vj d r⟩
  .
   intro m hm;obtain ⟨hi,v⟩:=q5.mp hm;obtain ⟨he,hv,j,ha⟩:=d2.mp (q5.mp hi).1;exact q5.mpr ⟨d2.mpr ⟨xx (qZ he v) hh,xJ hv,j.squarefree_of_dvd (xU v),fun p hp=>ha p (jv (xU v) (by omega) hp)⟩,(Da j v).symm⟩,z5,q2 rfl fun m hm=>show
   (∑ d∈D.filter (l ∣ ·),if d ∣ m then ((xv d:Y_):Z)/(totient m*G) else 0) =
   if m=l then ((xv l:Y_):Z)/(totient l*G) else 0 by
  obtain ⟨w,hf⟩:=q5.mp hm;obtain ⟨he,_,j,_⟩:=d2.mp w;have h5:=qm hf;have h6:=Da j hf;have ho:=xx (qZ he hf) hg
  rw[<- qG,show (D.filter (l ∣ ·)).filter (· ∣ m)=(m/l).divisors.image (l*·) by
   ext d;simp only[q5,wG,kn];refine ⟨fun ⟨⟨_,⟨k,hk⟩⟩,v⟩=>⟨k,⟨(Nat.mul_dvd_mul_iff_left hg).mp (by rwa[<- hk,h5]),ho.ne'⟩,hk.symm⟩,fun ⟨k,⟨hk,_⟩,hq⟩=>?_⟩;have v:d ∣ m:=hq ▸ h5 ▸ Nat.mul_dvd_mul_left l hk
   exact ⟨⟨Do w v,⟨k,hq.symm⟩⟩,v⟩,<- yQ]
  have h3:∑ d∈(m/l).divisors.image (l*·),(xv d:Y_) =xv l*∑ k∈(m/l).divisors,(xv k:Y_):=(by rw[kw fun a _ b _ h=>w9 (by omega) h,qc];exact q2 rfl fun k hk =>ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (h6.coprime_dvd_right (x0 hk)))
  have h7:∑ k∈(m/l).divisors,(xv k:Y_)=if m/l=1 then 1 else 0:=by
   have h2:=xS (· (m/l)) Xk
   rw[Xj,Xi,Nat.sum_divisorsAntidiagonal (f:=fun a b=>xv a*(Xh:ArithmeticFunction Y_) b)] at h2;rw[<- h2];refine q2 rfl fun k hk=>?_;have hj:=(xx (qZ ho (x0 hk)) (kF hk)).ne';simp[Xg,hj]
  rw[show ∑ d∈(m/l).divisors.image (l*·),((xv d:Y_):Z) =((xv l:Y_):Z)*(((if m/l=1 then (1:Y_) else 0):Y_):Z) by
   rw[<- h7];exact_mod_cast h3]
  split_ifs with h1 h2 h2
  . subst h2;simp
  . exact (h2 (by rw[<- h5,h1,zc])).elim
  . subst h2;exact (h1 (Jl hg)).elim
  . simp,sum_ite_eq',zP (q5.mpr ⟨hl,dvd_refl l⟩)]
lemma Dj (Pset:Finset V) {z:V} (hz:1<=z) :
  ∑ j∈d6 Pset z,∑ h∈d6 Pset z,dd Pset z j*dd Pset z h/(wB j h:Z) =
  1/da Pset z:=by
 let D:=d6 Pset z;let r:=dd Pset z;have h4:=Dc Pset hz
 calc ∑ j∈D,∑ h∈D,r j*r h/(wB j h:Z)
     = ∑ j∈D,∑ l∈D,∑ h∈D,
         if l ∣ j /\ l ∣ h then (totient l:Z)*(r j/j)*(r h/h) else 0 :=
       q2 rfl fun j v=>(q2 rfl fun h h6=>by
         have h1:=(d2.mp v).1;have h2:=(d2.mp h6).1
         have h3:(wB j h:Z)*Q8 j h=(j:Z)*h:=by exact_mod_cast Nat.lcm_mul_gcd j h
         have w:∑ l∈D,(if l ∣ j /\ l ∣ h then (totient l:Z) else 0)=Q8 j h:=by
           rw[<- qG,show D.filter (fun l=>l ∣ j /\ l ∣ h)=(Q8 j h).divisors by
             ext l;simp only[q5,kn]
             exact ⟨fun ⟨_,hd,hc⟩=>⟨Nat.dvd_gcd hd hc,(Nat.gcd_pos_of_pos_left h h1).ne'⟩,
               fun ⟨h7,_⟩=>⟨Do v (h7.trans (wZ _ _)),
                 h7.trans (wZ _ _),h7.trans (yz _ _)⟩⟩]
           exact_mod_cast XG (Q8 j h)
         rw[show (∑ l∈D,if l ∣ j /\ l ∣ h then (totient l:Z)*(r j/j)*(r h/h) else 0) =
             (r j/j)*(r h/h)*Q8 j h by
           rw[<- w,qc];exact q2 rfl fun l _=>by split_ifs <;> ring]
         have ha:(j:Z)*h ≠ 0:=by positivity
         have h0:(wB j h:Z) ≠ 0:=by exact_mod_cast Q3 (by omega) (by omega)
         field_simp[ha,h0];linear_combination -(r j*r h)*h3).trans z5
   _ = ∑ l∈D,(totient l:Z)*(∑ d∈D.filter (l ∣ ·),r d/d)^2:=by
       rw[z5];refine q2 rfl fun l _=>?_;rw[sq,x8,qc];simp_rw [qG,qc];refine q2 rfl fun j _=>?_
       by_cases v:l ∣ j <;> simp[v]
       exact q2 rfl fun h _=>by split_ifs <;> ring
   _ = ∑ l∈D,((1:Z)/totient l)/(da Pset z)^2:=q2 rfl fun l hl=>by
       rw[c9 hl];obtain ⟨hb,_,h5,_⟩:=d2.mp hl;have h9:((xv l:Y_):Z)^2=1:=(by rw[kZ h5];push_cast;rw[<- v1,qv,v1];norm_num)
       have h8:(totient l:Z) ≠ 0:=by exact_mod_cast (Nat.totient_pos.mpr hb).ne'
       rw[kv,zM,h9];field_simp[h8,h4.ne']
   _ = 1/da Pset z:=by rw[<- yQ];change da Pset z/(da Pset z)^2=1/da Pset z;field_simp[h4.ne']
theorem a9 (Pset:Finset V) {z A B:V}
  (hz:1<=z) (hA:1<=A) (hi:A<=B) :
  (((q6 A B).filter fun n=>∀ p∈Pset,¬ p ∣ n).card:Z) <=((B-A+1:V):Z)/da Pset z+(z:Z)^2:=by
 let D:=d6 Pset z;let r:=dd Pset z;let L:Z:=((B-A+1:V):Z)
 have h0:∀ d:V,1<=d->|(((q6 A B).filter (d ∣ ·)).card:Z)-L/d|<=1:=fun d hd=>by
  have w:((q6 A B).filter (d ∣ ·)).card=B/d-(A-1)/d:=by
   rw[show (q6 A B).filter (d ∣ ·)=(q6 ((A-1)/d+1) (B/d)).image (d*·) by
    ext n;simp only[q5,qb,wG];refine ⟨fun ⟨⟨h1,h2⟩,⟨k,hk⟩⟩=>⟨k,⟨(Za hd).mpr (by rw[qv];omega),(qF hd).mpr (by linarith)⟩,hk.symm⟩,fun ⟨k,⟨h1,h2⟩,hk⟩=>?_⟩;have ha:=(Za hd).mp (show (A-1)/d < k by omega);have hb:=(qF hd).mp h2
    exact ⟨⟨by rw[qv] at ha;omega,by linarith⟩,⟨k,hk.symm⟩⟩,
    kX _ fun a b h=>w9 (by omega) h,qx];omega
  have v:(0:Z) < d:=by exact_mod_cast hd
  have h9:∀ M:V,((M/d:V):Z)<=M/d:=fun M =>(qB v).mpr (by exact_mod_cast qQ M d)
  have hc:∀ M:V,(M:Z)/d-1 < ((M/d:V):Z):=fun M=>by
   have h6:(M:Z) < (((M/d:V):Z)+1)*d:=by
    exact_mod_cast (show M < (M/d+1)*d by
     have:=x7 M hd;have:=qN M d;nlinarith only[this,‹M % d < d›])
   linarith[(y9 v).mpr h6]
  have hR:((B-A+1:V):Z)+((A-1:V):Z)=B:=by exact_mod_cast (show B-A+1+(A-1)=B by omega)
  rw[w,zU (xJ (by omega)),show L=(B:Z)-((A-1:V):Z) by dsimp[L];linarith,Qz]
  exact abs_le.mpr ⟨by linarith[h9 (A-1),hc B],by linarith[h9 B,hc (A-1)]⟩
 calc (((q6 A B).filter fun n=>∀ p∈Pset,¬ p ∣ n).card:Z)
     = ∑ n∈q6 A B,if (∀ p∈Pset,¬ p ∣ n) then (1:Z) else 0:=by simp
   _ <= ∑ n∈q6 A B,(∑ d∈D.filter (· ∣ n),r d)^2:=q4 fun n _=>by
       split_ifs with h7
       · rw[show D.filter (· ∣ n)={1} by
           ext d;simp only[q5,vm];refine ⟨fun ⟨hd,hf⟩=>?_,fun h=>h ▸ ⟨dG Pset hz,one_dvd n⟩⟩;obtain ⟨hg,_,_,he⟩:=d2.mp hd
           by_contra hne;obtain ⟨p,hp,h8⟩:=wU hne
           exact h7 p (he p (Nat.mem_primeFactors.mpr ⟨hp,h8,by omega⟩)) (h8.trans hf),
           ke];simp[r,b2 Pset hz]
       · exact qq _
   _ = ∑ j∈D,∑ l∈D,r j*r l*(((q6 A B).filter (wB j l ∣ ·)).card:Z):=by
       rw[q2 rfl fun n _=>show (∑ d∈D.filter (· ∣ n),r d)^2 =
           ∑ j∈D,∑ l∈D,if wB j l ∣ n then r j*r l else 0 by
         rw[sq,x8];simp_rw [qG,Q4]
         refine q2 rfl fun j _=>by by_cases h:j ∣ n <;> simp[h],
         z5,q2 rfl fun _ _=>z5]
       exact q2 rfl fun j _=>q2 rfl fun l _=>by
         rw[sum_ite,Z6,xL,qJ,qj,qv]
   _ <= (∑ j∈D,∑ l∈D,r j*r l*(L/wB j l))+∑ _d₁∈D,∑ _d₂∈D,(1:Z):=by
       rw[<- qH];refine q4 fun j h5=>?_;rw[<- qH];refine q4 fun l h4=>?_;have hg:=(d2.mp h5).1;have hh:=(d2.mp h4).1
       have h3:=jL (by rw[k6];exact jL (dx Pset hz j) (zl _) (dx Pset hz l):|r j*r l|<=1)
         (zl _) (h0 (wB j l) (jY (Q3 (by omega) (by omega))))
       rw[<- k6] at h3;linarith[(kW _).trans h3]
   _ <= L/da Pset z+(z:Z)^2:=by
       rw[q2 rfl fun j _=>q2 rfl fun l _=>show r j*r l*(L/wB j l) =
           L*(r j*r l/wB j l) by ring]
       simp_rw [<- qc];rw[Dj Pset hz,wl]
       have w:(D.card:Z)<=z:=by exact_mod_cast (z4 (xi _ _)).trans (by simp:(q6 1 z).card<=z)
       have:∑ _d₁∈D,∑ _d₂∈D,(1:Z)<=(z:Z)^2:=by simp only[qJ,qj,zc,<- sq];gcongr
       linarith
lemma f3 (d:V) :
  (totient d:Z)=(d:Z)*∏ p∈d.primeFactors,(1-(1:Z)/p):=by
 have h:=xS ((↑):ℚ->Z) (Nat.totient_eq_mul_prod_factors d);push_cast at h;simpa[zL] using h
lemma D5 {z:V} (hz:1<=z) :
  log z<=da ((q6 1 z).filter qh) z:=by
 let h5:=(q6 1 z).filter qh
 have h2:log z<=∑ n∈kP 1 z,(1:Z)/n:=by
  induction z,hz using zY with
  | base=>simp
  | succ m hm ih =>
   have h8:(0:Z) < m:=by positivity
   rw[vv hm];have h:=z3 (k5 (by positivity:(0:Z) < (m+1:V)) h8);rw[log_div (by positivity) h8.ne'] at h
   have:((m+1:V):Z)/m-1=1/m:=by push_cast;field_simp;ring
   linarith
 refine (h2.trans (q9 XJ fun _ _ _=>by positivity)).trans ?_
 have j:∀ (A B:Finset V) (k:V),(∀ n∈A,k ∣ n)->(∀ n∈A,n/k∈B) ->∑ n∈A,(1:Z)/n<=(1/(k:Z))*∑ m∈B,(1:Z)/m:=fun A B k hd hg=>by
  rw[qc]
  have h4:yG (·/k) (A:Set V):=fun a ha b hb h=>by
   dsimp only at h;rw[<- qm (hd a ha),<- qm (hd b hb),h]
  calc _ = ∑ m∈A.image (·/k),(1/(k:Z))*(1/m):=by
        rw[kw h4];exact q2 rfl fun n hn=>by
          conv_lhs=>rw[<- qm (hd n hn)]
          push_cast;ring
    _ <= _:=q9 (image_subset_iff.mpr hg) fun _ _ _=>by positivity
 let Sm (s:Finset V):=(q6 1 z).filter (·.primeFactors ⊆ s)
 have r:∀ s:Finset V,(∀ p∈s,p.Prime) ->∑ m∈Sm s,(1:Z)/m<=∏ p∈s,(1-(1:Z)/p)⁻¹:=by
  intro s hs;induction s using vx with
  | empty =>
   rw[show Sm ∅={1} by
    ext m;simp only[Sm,q5,qb,vm,subset_empty]
    refine ⟨fun ⟨⟨hj,_⟩,h⟩=>?_,fun h=>by subst h;exact ⟨⟨zf,hz⟩,Nat.primeFactors_one⟩⟩
    by_contra hne;obtain ⟨p,hp,hc⟩:=wU hne
    exact notMem_empty p (h ▸ Nat.mem_primeFactors.mpr ⟨hp,hc,by omega⟩)];simp
  | insert q t hqt ih =>
   have hq:=hs q (mem_insert_self _ _);have h9:(2:Z)<=q:=by exact_mod_cast hq.two_le
   let F:=Sm (insert q t)
   have hh:=q9 (f:=fun m:V=>(1:Z)/m)
    (s:=F.filter (¬ q ∣ ·)) (t:=Sm t) (fun m hm=>by
     simp only[F,Sm,q5] at hm ⊢
     exact ⟨hm.1.1,fun p hp=>(jn.mp (hm.1.2 hp)).resolve_left fun h =>hm.2 (h ▸ Q9 hp)⟩) fun _ _ _=>by positivity
   have hi:=j (F.filter (q ∣ ·)) F q (fun _ hm=>(q5.mp hm).2) fun m hm=>by
    simp only[F,Sm,q5,qb] at hm ⊢;exact ⟨⟨xx (qZ hm.1.1.1 hm.2) hq.pos,(je _ _).trans hm.1.1.2⟩,(jv (xU hm.2) (by omega)).trans hm.1.2⟩
   have h3:(0:Z) < 1-1/q:=by linarith[qd (by norm_num:(0:Z) < 2) h9]
   rw[Qm hqt,inv_mul_eq_div,yV h3];change (1-1/(q:Z))*∑ m∈F,(1:Z)/m<=_
   linarith[(qY F (q ∣ ·) fun m=>(1:Z)/m),ih fun p hp=>hs p (Q6 hp)]
 let h6:V->V:=fun n=>∏ p∈n.primeFactors,p
 rw[<- qW (g:=h6) (t:=d6 h5 z) fun n hn=>by
  obtain ⟨w,h0⟩:=qb.mp hn;have l:=wA n;refine d2.mpr ⟨jw l w,(qZ w l).trans h0,f4 fun _ hp=>j7 hp,fun p hp=>?_⟩;have v:=jv l (by omega) hp;have h7:=j7 v
  exact q5.mpr ⟨qb.mpr ⟨h7.one_le,(qZ w (Q9 v)).trans h0⟩,h7⟩]
 refine q4 fun d hd=>?_;have hf:=(d2.mp hd).1
 rw[show (1:Z)/totient d=(1/(d:Z))*∏ p∈d.primeFactors,(1-(1:Z)/p)⁻¹ by
  rw[f3,zL,mul_inv,prod_inv_distrib,<- zL]]
 refine (j ((q6 1 z).filter (h6 ·=d)) (Sm d.primeFactors) d
  (fun n hn=>(q5.mp hn).2 ▸ wA n) fun n hn=>by
   obtain ⟨he,h1⟩:=q5.mp hn;obtain ⟨w,h0⟩:=qb.mp he;have l:d ∣ n:=h1 ▸ wA n;refine q5.mpr ⟨qb.mpr ⟨xx (qZ w l) hf,(je _ _).trans h0⟩,fun p hp=>?_⟩;have v:=jv (xU l) (by omega) hp
   exact Nat.mem_primeFactors.mpr ⟨j7 v,h1 ▸ dvd_prod_of_mem _ v,by omega⟩).trans
  (q1 (r d.primeFactors fun _ hp=>j7 hp) (by positivity))
lemma r6 {P Q z:V} (hP:3<=P) (ht:P<=Q) (hz:1<=z)
  (hu:30*log Q<=log z) :
  (1/2)*exp (-20)*(log Q/log P)<=da ((q6 P Q).filter qh) z:=by
 let j:=(q6 P Q).filter qh;have h0:∀ p∈j,p.Prime:=fun _ hp=>(q5.mp hp).2
 have h8:∀ p∈j,(3:Z)<=p:=fun _ hp=>by exact_mod_cast hP.trans (qb.mp (q5.mp hp).1).1
 have h5:∀ p∈j,(0:Z) < (p:Z)-1:=fun p hp=>by linarith[h8 p hp]
 have l:0 < log Q:=jj (by exact_mod_cast (show 1 < Q by omega))
 let α:Z:=1/log Q;have h3:0 < α:=by positivity
 let f:V->Z:=fun p=>1/((p:Z)-1);let g:V->Z:=fun p=>(p:Z)^α/((p:Z)-1);let F (S:Finset V):=∏ p∈S,f p;let G (S:Finset V):=∏ p∈S,g p;let r:Z:=∏ p∈j,(1+f p);let Qs:=j.powerset.filter fun S=>∏ p∈S,p<=z;let Qt:=j.powerset.filter fun S=>¬ ∏ p∈S,p<=z
 have w:0<=r:=jC fun p hp=>by have:=h5 p hp;positivity
 have h9:exp (-20)*(log Q/log P)<=r := (dA hP ht).1.trans (ql (Z1 rfl fun p hp=>by
   have ha:=h5 p hp;have hb:(p:Z) ≠ 0:=by linarith[h8 p hp]
   dsimp[f];field_simp[hb,ha.ne'];ring))
 have he:∑ S∈Qs,F S<=da j z:=by
  have hh:yG (fun S:Finset V=>∏ p∈S,p) (Qs:Set (Finset V)):=fun hw hg hv hf h=>by
   dsimp only at h;have h1:=mem_powerset.mp (q5.mp hg).1;have h2:=mem_powerset.mp (q5.mp hf).1;rw[<- dw fun p hp=>h0 p (h1 hp), <- dw fun p hp=>h0 p (h2 hp),h]
  calc _ = ∑ S∈Qs,(1:Z)/totient (∏ p∈S,p):=q2 rfl fun S hS=>by
          have hS':=mem_powerset.mp (q5.mp hS).1
          have h1:(totient (∏ p∈S,p):Z)=∏ p∈S,((p:Z)-1):=by
            rw[f3,dw fun p hp=>h0 p (hS' hp),Jf,<- jz];refine Z1 rfl fun p hp=>?_
            have hb:(p:Z) ≠ 0:=by linarith[h8 p (hS' hp)]
            field_simp[hb]
          rw[h1,zL,<- prod_inv_distrib];simp[F,f,zL]
    _ = ∑ d∈Qs.image (fun S=>∏ p∈S,p),(1:Z)/totient d :=
          (kw (f:=fun d:V=>(1:Z)/totient d) hh).symm
    _ <= da j z:=q9 (image_subset_iff.mpr fun S hS=>by
          obtain ⟨hc,hn⟩:=q5.mp hS;have hS':=mem_powerset.mp hc
          refine d2.mpr ⟨yT fun p hp=>(h0 p (hS' hp)).pos,hn,
            f4 fun p hp=>h0 p (hS' hp),fun p hp=>?_⟩
          rw[dw fun q hq=>h0 q (hS' hq)] at hp;exact hS' hp) fun _ _ _=>by positivity
 have v:(0:Z) < z:=by exact_mod_cast hz
 have hd:∑ S∈Qt,F S<=(1/2)*r:=by
  have hi:∀ p∈j,1+g p<=(1+f p)*exp (3*α*(log p/p)):=fun p hp=>by
   have hy:=h8 p hp;have ha:=h5 p hp;set t:=α*log p;have hx:t<=1:=(by dsimp[t,α];rw[yH,zR l];exact qM (by linarith) (by exact_mod_cast (qb.mp (q5.mp hp).1).2));have hj:0<=t:=zk h3.le (z8 (by linarith))
   have hm:(p:Z)^α-1<=3*t:=by
    rw[qC (by linarith:(0:Z) < p),qv (log p) α]
    have h6:=convexOn_exp.2 (wn 0) (wn 1)
     (by linarith:(0:Z)<=1-t) hj (by ring)
    simp only[jK,jq,w2,zc,exp_zero] at h6;have hr:exp 1<=3:=exp_one_lt_d9.le.trans (by norm_num);nlinarith only[h6,hr,hj]
   rw[show 1+g p=(1+f p)*(1+((p:Z)^α-1)/p) by
    dsimp[f,g];field_simp[ha.ne',(show (p:Z) ≠ 0 by linarith)];ring]
   refine q1 ?_ (by dsimp[f];positivity)
   have:((p:Z)^α-1)/p<=3*t/p:=by gcongr
   rw[show 3*α*(log p/p)=3*t/p by dsimp[t];ring]
   exact (by linarith:1+((p:Z)^α-1)/p<=3*t/p+1).trans (ze _)
  have h4:∑ p∈j,3*α*(log p/p)<=28:=by
   have hl:=D1 (show 3<=Q by omega)
   have h1:∑ p∈j,log p/p<=log Q+6 := (q9 (fun p hp=>by
      simp only[j,q5,qb] at hp ⊢;exact ⟨⟨by omega,hp.1.2⟩,hp.2⟩)
     fun p hp _=>zQ (z8 (by exact_mod_cast (qb.mp (q5.mp hp).1).1))
      (q7 p)).trans (dk Q (by omega)).2
   rw[<- qc];have h2:=q1 h1 (by positivity:0<=3*α);have k0:18/log Q<=18:=(qn l).mpr (by linarith)
   have:3*α*(log Q+6)=3+18/log Q:=by dsimp[α];field_simp[l.ne'];ring
   linarith
  have h7:(z:Z)^(-α)*exp 28<=1/2:=by
   rw[qC v,<- exp_add]
   have:30<=log z*α:=by dsimp[α];rw[wl,qB l];linarith
   exact (exp_le_exp.mpr (by linarith:log z*(-α)+28<=-2)).trans
    (by rw[exp_neg,yd];exact qd (by norm_num) (by linarith[ze (2:Z)]))
  calc _ <= ∑ S∈Qt,(z:Z)^(-α)*G S:=q4 fun S hS=>by
        obtain ⟨hc,ho⟩:=q5.mp hS;have hS':=mem_powerset.mp hc
        rw[xt v.le,inv_mul_eq_div,yV (xd v α),
          show G S=((∏ p∈S,p:V):Z)^α*F S by
            dsimp[F,G];rw[Jf,<- finsetProd_rpow _ _ fun _ _=>q7 _,<- jz]
            exact Z1 rfl fun _ _=>by dsimp[f,g];ring]
        exact q3 (zs v.le (by exact_mod_cast (not_le.mp ho).le) h3.le)
          (jC fun p hp=>by have:=h5 p (hS' hp);dsimp[f];positivity)
    _ <= (z:Z)^(-α)*∑ S∈j.powerset,G S:=by
        rw[<- qc]
        refine q1 (q9 (xi _ _) fun S hS _ =>
          jC fun p hp=>by have:=h5 p (mem_powerset.mp hS hp);dsimp[g];positivity) (zz v.le _)
    _ = (z:Z)^(-α)*∏ p∈j,(1+g p):=by dsimp[G];rw[prod_one_add]
    _ <= (z:Z)^(-α)*(r*exp 28):=q1
        ((kG (fun p hp=>by have:=h5 p hp;dsimp[g];positivity) hi).trans
          (by rw[jz,<- exp_sum];exact q1 (exp_le_exp.mpr h4) w))
        (zz v.le _)
    _ = ((z:Z)^(-α)*exp 28)*r:=by ring
    _ <= (1/2)*r:=q3 h7 w
 have hk:r=(∑ S∈Qs,F S)+∑ S∈Qt,F S:=(by dsimp[r,Qs,Qt,F];rw[prod_one_add,qY]);linarith
lemma b0 {L:V} (hL:0 < L) (h2:(2:Z)<=(L:Z)^((1:Z)/3)) :
  let z:=z6 ((L:Z)^((1:Z)/3))
  1<=z /\ log (L:Z)/3-log 2<=log z /\ (z:Z)^2<=(L:Z)^((2:Z)/3) /\ log (L:Z)<=3*(L:Z)^((1:Z)/3) /\ (L:Z)^((2:Z)/3)*(L:Z)^((1:Z)/3)=L:=by
 have h:(0:Z) < L:=by exact_mod_cast hL
 let z:=z6 ((L:Z)^((1:Z)/3));have l:(z:Z)<=(L:Z)^((1:Z)/3):=qT (by positivity)
 have j:(1/2)*(L:Z)^((1:Z)/3)<=z:=by linarith[z9 ((L:Z)^((1:Z)/3))]
 refine ⟨zT (by push_cast;linarith),?_,?_,?_,by rw[<- xE h];norm_num⟩
 . have r:=qM (by positivity) j;rw[log_mul (by norm_num) (by positivity),j9 h,log_div (by norm_num) (by norm_num),log_one,zero_sub] at r;linarith
 .
  calc (z:Z)^2<=((L:Z)^((1:Z)/3))^2:=by gcongr
    _ = (L:Z)^((2:Z)/3):=by rw[<- qS,<- zA h.le];norm_num
 .
  have:=ze (log (L:Z)/3)
  have:(L:Z)^((1:Z)/3)=exp (log (L:Z)/3):=by rw[qC h];ring_nf
  linarith
theorem b3 {P Q A B:V} (hP:3<=P) (h5:P<=Q) (hA:1<=A) (h7:A<=B)
  (h9:100*log Q<=log ((B-A+1:V):Z)) :
  (((q6 A B).filter (fun n=>∀ p∈(q6 P Q).filter qh,¬ p ∣ n)).card:Z) <=(2*exp 20+1)*((B-A+1:V):Z)*(log P/log Q):=by
 let L:=B-A+1
 have v:(0:Z) < L:=by exact_mod_cast (show 0 < L by omega)
 have h:=D1 hP;have w:=D1 (hP.trans h5);have l:(2:Z)<=(L:Z)^((1:Z)/3):=(by rw[qC v];exact (by linarith[ze (1:Z)]:(2:Z)<=exp 1).trans (exp_le_exp.mpr (by linarith)));obtain ⟨h4,hlogz',h8,h3,j⟩:=b0 (show 0 < L by omega) l
 set z:=z6 ((L:Z)^((1:Z)/3))
 have h0:30*log Q<=log z:=(by have:=(jm (by norm_num:(0:Z) < 2)).mpr (by linarith[ze (1:Z)]);linarith);have r:=a9 ((q6 P Q).filter qh) h4 hA h7
 have h6:(L:Z)/da ((q6 P Q).filter qh) z<=2*exp 20*L*(log P/log Q) := (qp v.le (by positivity) (r6 hP h5 h4 h0)).trans <| ql <| by
   rw[exp_neg];field_simp[(by linarith:(0:Z) < log P).ne',(by linarith:(0:Z) < log Q).ne',(jk 20).ne']
 have h1:(L:Z)^((2:Z)/3)<=L/log Q:=(qB (by linarith)).mpr <|
  (q1 (by linarith) (zz v.le _)).trans j.le
 have h2:(L:Z)/log Q<=L*(log P/log Q):=(by rw[<- kd];exact qf (by nlinarith only[v,h]) (by linarith));exact r.trans (by linarith)
theorem n1 {A B:V} (hA:2<=A) (he:A<=B) (hL:16<=B-A+1) :
  (((q6 A B).filter qh).card:Z) <=20*((B-A+1:V):Z)/log ((B-A+1:V):Z):=by
 let L:=B-A+1
 have hf:(16:Z)<=L:=by exact_mod_cast hL
 have h0:(0:Z) < L:=by linarith
 have h:0 < log (L:Z):=jj (by linarith)
 have w:(2:Z)<=(L:Z)^((1:Z)/3):=by
  have h2:=zs (by positivity)
   (by linarith[show (2:Z)^(3:V)=8 by norm_num]:(2:Z)^(3:V)<=L) (by norm_num:(0:Z)<=1/3)
  rw[<- qS,<- zA (by norm_num)] at h2;norm_num at h2;exact h2
 obtain ⟨h5,hlogz',hc,r,v⟩:=b0 (show 0 < L by omega) w
 set z:=z6 ((L:Z)^((1:Z)/3))
 let j:=(q6 1 z).filter qh
 have h3:(((q6 A B).filter qh).card:Z) <=(((q6 A B).filter fun n=>∀ p∈j,¬ p ∣ n).card:Z)+z:=by
  have h1:=(z4 (show (q6 A B).filter qh ⊆ ((q6 A B).filter fun n=>∀ p∈j,¬ p ∣ n) ∪ q6 1 z from
   fun q hq=>by
    simp only[q5,qb,jG] at hq ⊢;by_cases hqz:q<=z
    . exact Or.inr ⟨hq.2.one_le,hqz⟩
    .
     refine Or.inl ⟨hq.1,fun p hp hd=>?_⟩;simp only[j,q5,qb] at hp
     have:=(kh hp.2 hq.2).mp hd;omega)).trans (vn _ _)
  rw[show (q6 1 z).card=z by simp] at h1;exact_mod_cast h1
 have hb:=a9 j h5 (by omega:1<=A) he
 have l:log (L:Z)/12<=log z:=by
  have ha:=qM (by norm_num)
   (by linarith[show (2:Z)^(4:V)=16 by norm_num]:(2:Z)^(4:V)<=L)
  rw[zw] at ha;norm_num at ha;linarith
 have h4:(L:Z)/da j z<=12*L/log (L:Z) := (qp h0.le (by positivity) (l.trans (D5 h5))).trans (ql (by ring))
 have h7:(z:Z)<=(z:Z)^2:=by
  have h1:(1:Z)<=z:=by exact_mod_cast h5
  nlinarith only[h1]
 have h6:(z:Z)^2<=3*L/log (L:Z):=(qB h).mpr <|
  (qK hc r h.le (zz h0.le _)).trans (ql (by rw[<- wf,v]))
 have h8:0<=(L:Z)/log (L:Z):=by positivity
 have h9:20*(L:Z)/log (L:Z)-(12*L/log (L:Z)+2*(3*L/log (L:Z)))=2*((L:Z)/log (L:Z)):=by ring
 dsimp only[L] at h4 h6 h9 h8;linarith
end
section
open scoped BigOperators Real ComplexConjugate
open Finset Real Complex
lemma g4 {R:Type*} [AddCommGroup R] {a b:V} (h:a<=b) (f:V->R) :
  ∑ k∈kP a b,(f (k+1)-f k)=f b-f a:=by
 induction b,h using zY with
 | base=>simp
 | succ m hm ih=>rw[vv hm,ih];abel
lemma DI {a b:V} (h:a<=b) (f:V->Z) :
  ∑ k∈kP a b,(f k-f (k+1))=f a-f b:=by
 simpa[<- Qw,neg_sub] using QQ (- ·) (g4 h f)
lemma n5 {f f':Z->Z} {a b:Z} (h:a < b)
  (hd:∀ x∈xa a b,HasDerivAt f (f' x) x) :
  ∃ c∈Set.Ioo a b,f b-f a=f' c*(b-a):=by
 obtain ⟨c,hc,hs⟩:=wS f f' h
  (fun x hx=>(hd x hx).continuousAt.continuousWithinAt)
  (fun x hx=>hd x (kE hx))
 exact ⟨c,hc,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp hs).symm⟩
lemma Dz {A B:V} (h:A<=B) (f:V->Z) :
  ‖∑ n∈q6 A B,d1 (f n)‖<=((B-A+1:V):Z) :=
 (qe _ _).trans <| by
  simp only[d9,qJ,qj,zc,qx];exact_mod_cast (by omega:B+1-A<=B-A+1)
lemma ds {x y:Z} (hx:1<=x) (hy:y<=1):x^y<=x := (qk hx hy).trans (by rw[xz])
lemma c4 {x:Z} (hx:0<=x) (y:Z):(1/x)^(-y)=x^y:=by rw[zL,inv_rpow hx,xt hx,inv_inv]
lemma c6 (h:Z) :
  d1 h-1=qO (↑(π*h)*I)*(2*I*↑(jD (π*h))):=by
 unfold d1
 rw[Z2,Complex.sin,show (2:O)*π*I*h=↑(π*h)*I+↑(π*h)*I by push_cast;ring,zG]
 have j:qO (↑(π*h)*I)*qO (-(↑(π*h):O)*I)=1:=by
  rw[<- zG,show (↑(π*h):O)*I+-(↑(π*h):O)*I=0 by ring,Zr]
 linear_combination j-qO (↑(π*h)*I) *(qO (-(↑(π*h):O)*I)-qO (↑(π*h)*I))*I_mul_I
lemma DK {h:Z} (l:0 < h) (j:h < 1) :
  (d1 h-1)⁻¹=(-1/2:O)-(I/2)*↑(jZ (π*h)/jD (π*h)):=by
 have hs:(jD (π*h):O) ≠ 0:=(by exact_mod_cast (k3 (v2 pi_pos l) (by nlinarith only[pi_pos,j])).ne');refine (Z7 ?_).symm;rw[c6,Complex.exp_mul_I,<- J3,<- Z2,J2,zr];have r:(jD (π*h):O)^2+(jZ (π*h):O)^2=1:=(by exact_mod_cast QK (π*h))
 set s:O:=↑(jD (π*h));set c:O:=↑(jZ (π*h))
 rw[show 2*I*s*(-1/2-I/2*(c/s))=-I*s-I*I*c by field_simp[hs],I_mul_I]
 linear_combination r-s^2*I_mul_I
lemma o7 {x y:Z} (l:0 < x) (j:x<=y) (h:y < 1) :
  jZ (π*y)/jD (π*y)<=jZ (π*x)/jD (π*x):=by
 rw[qo (k3 (v2 pi_pos (by linarith)) (by nlinarith only[pi_pos,h]))
  (k3 (v2 pi_pos l) (by nlinarith only[pi_pos,j,h]))]
 have:=Real.sin_nonneg_of_nonneg_of_le_pi (x:=π*y-π*x)
  (by nlinarith only[pi_pos,j]) (by nlinarith only[pi_pos,l,h])
 rw[Real.sin_sub] at this;linarith
lemma l5 {A B:V} (f:V->Z) {lam:Z} (h5:0 < lam) (h9:lam<=1/2)
  (l:∀ n,A<=n->n < B->lam<=f (n+1)-f n /\ f (n+1)-f n<=1-lam)
  (hb:(∀ n,A<=n->n+1 < B->f (n+1)-f n<=f (n+2)-f (n+1)) \/ (∀ n,A<=n->n+1 < B->f (n+2)-f (n+1)<=f (n+1)-f n)) :
  ‖∑ n∈q6 A B,d1 (f n)‖<=2/lam:=by
 by_cases h7:B<=A
 .
  rcases eq_or_lt_of_le h7 with rfl | hl
  . simp only[Icc_self,ke,d9];rw[qB h5];linarith
  . rw[js (by omega)];simp;positivity
 push Not at h7
 let u n:=d1 (f n);let θ n:=f (n+1)-f n;let c n:=(d1 (θ n)-1)⁻¹;let j n:=jZ (π*θ n)/jD (π*θ n);have v n (w:A<=n) (h2:n < B):‖d1 (θ n)-1‖=2*jD (π*θ n):=(by have hr:=l n w h2;have hs:0 < jD (π*θ n):=k3 (v2 pi_pos (by linarith)) (by nlinarith only[pi_pos,hr.2,h5]);rw[c6,q8,jg,zb,q8,q8,norm_I,zc,xC,norm_real,xb hs.le])
 have r n (w:A<=n) (h2:n < B):2*lam<=jD (π*θ n):=by
  have hr:=l n w h2
  have hd:lam<=dP (θ n):=by
   unfold dP
   rcases Xo (Qi (θ n)) 0 with h | h
   .
    have:(Qi (θ n):Z)<=0:=by exact_mod_cast h
    rw[qz (by linarith)];linarith
   .
    have:(1:Z)<=Qi (θ n):=by exact_mod_cast (by omega:(1:Y_)<=Qi (θ n))
    rw[ju (by linarith)];linarith
  have h4:=dH (θ n);have hn:=v n w h2;unfold d1 at hn;linarith
 have h3 n (w:A<=n) (h2:n < B):‖c n‖<=1/(4*lam):=(by dsimp[c];rw[wL,v n w h2,zL];exact wE (by positivity) (by linarith[r n w h2]))
 have z n (w:A<=n) (h2:n < B):|j n|<=1/(2*lam):=by
  have hs:=r n w h2;dsimp[j];rw[QE,xK (show 0 < jD (π*θ n) by linarith)]
  exact (qf (Real.abs_cos_le_one _) (by linarith)).trans
   (qd (by positivity) hs)
 have he:∑ n∈kP A (B-1),u n =c (B-1)*u (B-1)-c A*u A-∑ n∈kP A (B-1),(c (n+1)-c n)*u (n+1):=by
  rw[<- g4 (by omega:A<=B-1) (fun n=>c n*u n),<- xe];refine q2 rfl fun n hn=>?_;rcases kM.mp hn with ⟨w,h2⟩
  have hj:d1 (θ n)-1 ≠ 0:=fun h0=>by
   have:=v n w (by omega);rw[h0,wC] at this;linarith[r n w (by omega)]
  have hf:u (n+1)-u n=u n*(d1 (θ n)-1):=(by dsimp[u,θ];rw[QB,zc,<- De];congr 1;ring);have hk:c n*(u (n+1)-u n)=u n:=(by dsimp[c];rw[hf,qv (u n),<- zr,inv_mul_cancel₀ hj,zb])
  linear_combination -hk
 have h8:∑ n∈kP A (B-1),‖(c (n+1)-c n)*u (n+1)‖<=1/(2*lam):=by
  have ha n (hn:n∈kP A (B-1)):‖(c (n+1)-c n)*u (n+1)‖=1/2*|j (n+1)-j n|:=by
   rcases kM.mp hn with ⟨w,h2⟩;have hh:=l n w (by omega);have hg:=l (n+1) (by omega) (by omega);rw[q8,d9,zc];dsimp[c];rw[DK (by linarith) (by linarith),DK (by linarith) (by linarith)];change ‖((-1/2:O)-I/2*↑(j (n+1)))-((-1/2:O)-I/2*↑(j n))‖=_
   rw[show ((-1/2:O)-I/2*↑(j (n+1)))-((-1/2:O)-I/2*↑(j n)) =(-I/2)*↑(j (n+1)-j n) by push_cast;ring,q8,xm,vX,norm_I,xC,norm_real,xH]
  rw[q2 rfl ha,<- qc]
  have hc:∑ n∈kP A (B-1),|j (n+1)-j n|<=|j A| + |j (B-1)|:=by
   rcases hb with hm | hm
   .
    rw[q2 rfl fun n hn=>by
     rcases kM.mp hn with ⟨w,h2⟩;have hh:=l n w (by omega);have hg:=l (n+1) (by omega) (by omega)
     rw[ju (sub_nonpos.mpr (o7 (by linarith) (hm n w (by omega)) (by linarith))),neg_sub],
     DI (by omega)]
    linarith[kW (j A),QV (j (B-1))]
   .
    rw[q2 rfl fun n hn=>by
     rcases kM.mp hn with ⟨w,h2⟩;have hh:=l n w (by omega);have hg:=l (n+1) (by omega) (by omega)
     exact qz (vC.mpr (o7 (by linarith) (hm n w (by omega)) (by linarith))),
     g4 (by omega)]
    linarith[kW (j (B-1)),QV (j A)]
  linarith[z A zf h7,z (B-1) (by omega) (by omega)]
 have h6:∑ n∈q6 A B,u n=(∑ n∈kP A (B-1),u n)+u (B-1)+u B:=by
  rw[show q6 A B=insert B (kP A B) by ext;simp only[qb,jn,kM];omega,xk (by simp),vs,<- kB (by omega:1<=B),vv (by omega:A<=B-1),kB (by omega:1<=B)]
 have w:‖∑ n∈kP A (B-1),u n‖<=‖c (B-1)‖+‖c A‖+1/(2*lam):=(by rw[he];refine ((xT _ _).trans (qL (xT _ _) (qe _ _))).trans ?_;rw[q8,q8,d9,d9,zc,zc];linarith);have h2:‖∑ n∈q6 A B,u n‖<=‖c (B-1)‖+‖c A‖+1/(2*lam)+2:=(by rw[h6];refine ((qU _ _).trans (qL (qU _ _) zf)).trans ?_;rw[d9,d9];linarith);have hi:2<=1/lam:=(qB h5).mpr (by linarith)
 have ho:1/(4*lam)+1/(4*lam)+1/(2*lam)=1/lam:=by field_simp[h5.ne'];ring
 linarith[h3 (B-1) (by omega) (by omega),h3 A zf h7,show 2/lam=1/lam+1/lam by ring]
lemma r3 {A B:V} (kb:A<=B) (f:V->Z) {lam R:Z}
  (h0:0 < lam) (hR:1<=R)
  (he:∀ n,A<=n->n+2<=B->lam<=(f (n+2)-f (n+1))-(f (n+1)-f n) /\ (f (n+2)-f (n+1))-(f (n+1)-f n)<=R*lam) :
  ‖∑ n∈q6 A B,d1 (f n)‖ <=64*R*(((B-A+1:V):Z)*qr lam+1/qr lam):=by
 let L:Z:=((B-A+1:V):Z)
 have ka:(1:Z)<=L:=by dsimp[L];exact_mod_cast (by omega:1<=B-A+1)
 let v:=qr lam;have h:0 < v:=sqrt_pos.mpr h0;have hc:=Dz kb f;by_cases hbig:1/16<=lam
 . have hm:1/4<=v:=(xg (by norm_num) h.le).mp (by dsimp[v];rw[sq_sqrt h0.le];norm_num;linarith);exact hc.trans (by nlinarith only[hR,ka,hm,zk (by linarith:0<=L) h.le,zQ jJ h.le])
 push Not at hbig
 have hu:v < 1/4:=by
  have:v^2 < (1/4:Z)^2:=by dsimp[v];rw[sq_sqrt h0.le];norm_num;linarith
  nlinarith only[this,h]
 have hd:4 < 1/v:=(y5 h).mpr (by linarith);by_cases hsmall:B<=A+1
 .
  have k2:L<=2:=by dsimp[L];exact_mod_cast (by omega:B-A+1<=2)
  exact hc.trans (by nlinarith only[hR,k2,hd,zk (by linarith:0<=L) h.le])
 push Not at hsmall
 let d n:=f (n+1)-f n
 have r n m (hn:A<=n) (hnm:n<=m) (hmB:m < B) :
   ((m-n:V):Z)*lam<=d m-d n /\ d m-d n<=((m-n:V):Z)*(R*lam):=by
  induction m,hnm using zY with
  | base=>simp
  | succ j hnj ih =>
   have hj:=ih (by omega);have hs:=he j (by omega) (by omega)
   rw[show ((j+1-n:V):Z)=((j-n:V):Z)+1 by exact_mod_cast (by omega:j+1-n=j-n+1)]
   dsimp[d] at hs ⊢;constructor <;> linarith
 let m0:=⌊d A⌋;let m1:=⌊d (B-1)⌋;have hf:∑ n∈kP A B,d1 (f n) =∑ m∈q6 m0 m1,∑ n∈(kP A B).filter (fun n=>⌊d n⌋=m),d1 (f n):=(by symm;refine qW (fun n hn=>?_) _;rcases kM.mp hn with ⟨h1,h2⟩;exact qb.mpr ⟨Qe (by linarith[(r A n zf h1 h2).1,show (0:Z)<=((n-A:V):Z)*lam by positivity]),Qe (by linarith[(r n (B-1) h1 (by omega) (by omega)).1,show (0:Z)<=((B-1-n:V):Z)*lam by positivity])⟩)
 have w (T:Finset V) (hTsub:T ⊆ kP A B) (hTw:∀ x∈T,∀ y∈T,d y-d x<=v) :
   ‖∑ n∈T,d1 (f n)‖<=2/v:=by
  by_cases hTe:T=∅
  . rw[hTe];simp;positivity
  have h7:=nonempty_iff_ne_empty.mpr hTe;let a:=T.min' h7;let b:=T.max' h7;have ha:=min'_mem T h7;have hb:=max'_mem T h7;have k1:a<=b:=min'_le T b hb;have k0:((b-a:V):Z)*lam<=v:=(by linarith[(r a b (kM.mp (hTsub ha)).1 k1 (kM.mp (hTsub hb)).2).1,hTw a ha b hb]);have hw:(T.card:Z)<=((b-a:V):Z)+1:=(by have ho:T ⊆ q6 a b:=fun n hn=>qb.mpr ⟨min'_le T n hn,le_max' T n hn⟩;exact_mod_cast (z4 ho).trans (by rw[qx];omega))
  have ks:((b-a:V):Z)<=1/v:=by
   have h1:=(qB h0).mpr k0
   have:v/lam=1/v:=by rw[div_eq_div_iff h0.ne' h.ne'];linarith[mul_self_sqrt h0.le]
   linarith
  exact ((qe _ _).trans (by simp[d9]:_<=(T.card:Z))).trans (by linarith[show 2/v=1/v+1/v by ring])
 have h6 m (_:m∈q6 m0 m1):‖∑ n∈(kP A B).filter (fun n=>⌊d n⌋=m),d1 (f n)‖<=6/v:=by
  let Sm:=(kP A B).filter (fun n=>⌊d n⌋=m);let Sm':=Sm.filter (fun n=>¬ d n < (m:Z)+v);let S1:=Sm.filter (fun n=>d n < (m:Z)+v);let S2:=Sm'.filter (fun n=>d n<=(m:Z)+1-v);let S3:=Sm'.filter (fun n=>¬ d n<=(m:Z)+1-v);change ‖∑ n∈Sm,d1 (f n)‖<=_;rw[<- qY Sm (fun n=>d n < (m:Z)+v), <- qY Sm' (fun n=>d n<=(m:Z)+1-v)]
  have g1:‖∑ n∈S1,d1 (f n)‖<=2/v := w _ (fun n hn=>(q5.mp (q5.mp hn).1).1) fun x hx y hy=>by
    have vd:(m:Z)<=d x:=(q5.mp (q5.mp hx).1).2 ▸ Jm (d x);linarith[(q5.mp hy).2]
  have vi:‖∑ n∈S3,d1 (f n)‖<=2/v := w _ (fun n hn=>(q5.mp (q5.mp (q5.mp hn).1).1).1) fun x hx y hy=>by
    have ku:d y < (m:Z)+1:=(q5.mp (q5.mp (q5.mp hy).1).1).2 ▸ Zp (d y);linarith[not_le.mp (q5.mp hx).2]
  have vw:‖∑ n∈S2,d1 (f n)‖<=2/v:=by
   by_cases h2e:S2=∅
   . rw[h2e];simp;positivity
   have h8:=nonempty_iff_ne_empty.mpr h2e;let a:=S2.min' h8;let b:=S2.max' h8
   have l n:n∈S2 ↔ A<=n /\ n < B /\ (m:Z)+v<=d n /\ d n<=(m:Z)+1-v:=by
    simp only[S2,Sm',Sm,q5,kM,not_lt];constructor
    . rintro ⟨⟨⟨⟨h1,h2⟩,_⟩,h3⟩,h4⟩;exact ⟨h1,h2,h3,h4⟩
    . rintro ⟨h1,h2,h3,h4⟩;exact ⟨⟨⟨⟨h1,h2⟩,Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩⟩,h3⟩,h4⟩
   have ha:=(l a).mp (min'_mem S2 h8);have hb:=(l b).mp (max'_mem S2 h8)
   have h5:S2=q6 a b:=by
    ext z;constructor
    . exact fun hz=>qb.mpr ⟨min'_le S2 z hz,le_max' S2 z hz⟩
    .
     intro hz;rcases qb.mp hz with ⟨hr,hp⟩;have ht:=x5 ha.1 hr;have hq:=wP hp hb.2.1
     exact (l z).mpr ⟨ht,hq,
      by linarith[(r a z ha.1 hr hq).1,show (0:Z)<=((z-a:V):Z)*lam by positivity],
      by linarith[(r z b ht hp hb.2.1).1,show (0:Z)<=((b-z:V):Z)*lam by positivity]⟩
   have hk k:(f (k+1)-(m:Z)*((k+1:V):Z))-(f k-(m:Z)*k)=d k-m:=(by dsimp[d];push_cast;ring)
   rw[h5,q2 rfl fun n _=>show d1 (f n)=d1 (f n-(m:Z)*n) by
    rw[a1,show (m:Z)*n=((m*n:Y_):Z) by push_cast;rfl,n3];simp]
   refine l5 (fun n=>f n-(m:Z)*n) h (by linarith) (fun n hi hh=>?_) (Or.inl fun n hi hh=>?_)
   .
    have hn:=(l n).mp (h5.symm ▸ qb.mpr ⟨hi,hh.le⟩)
    rw[hk n];constructor <;> linarith
   . have hn:=(l n).mp (h5.symm ▸ qb.mpr ⟨hi,by omega⟩);have hn':=(l (n+1)).mp (h5.symm ▸ qb.mpr ⟨by omega,hh.le⟩);rw[hk n,hk (n+1)];linarith[(he n hn.1 (by omega)).1]
  exact ((qU _ _).trans (qL zf (qU _ _))).trans
   (by linarith[show 2/v+(2/v+2/v)=6/v by ring])
 have h9:((q6 m0 m1).card:Z)<=L*R*lam+2:=by
  have hl:d (B-1)-d A<=L*R*lam:=by
   have h2:((B-1-A:V):Z)<=L:=by dsimp[L];exact_mod_cast (by omega:B-1-A<=B-A+1)
   nlinarith only[(r A (B-1) zf (by omega) (by omega)).2,h2,zk (by linarith:(0:Z)<=R) h0.le]
  have hg:((q6 m0 m1).card:Y_)=m1-m0+1:=by
   have:m0<=m1:=Qe (by linarith[(r A (B-1) zf (by omega) (by omega)).1,
    show (0:Z)<=((B-1-A:V):Z)*lam by positivity])
   rw[Jp];omega
  have hv:((q6 m0 m1).card:Z)=(m1:Z)-m0+1:=by exact_mod_cast hg
  linarith[Jm (d (B-1)),Zp (d A)]
 rw[show q6 A B=insert B (kP A B) by ext;simp only[qb,jn,kM];omega,xk (by simp),vs]
 calc ‖(∑ n∈kP A B,d1 (f n))+d1 (f B)‖
     <= (∑ m∈q6 m0 m1,‖∑ n∈(kP A B).filter (fun n=>⌊d n⌋=m),d1 (f n)‖)+1:=by refine (qU _ _).trans ?_;rw[hf,d9];exact qL (qe _ _) zf
   _ <= (L*R*lam+2)*(6/v)+1:=by
       have:=(q4 h6).trans (by rw[qJ,qj])
       linarith[q3 h9 (show 0<=6/v by positivity)]
   _ <= 64*R*(L*v+1/v):=by
       rw[show (L*R*lam+2)*(6/v)=6*R*(L*(lam/v))+12*(1/v) by ring,
         (div_eq_iff h.ne').mpr (mul_self_sqrt h0.le).symm]
       nlinarith only[hR,hd,zk (by linarith:0<=L) h.le]
lemma s4 {A B H:V} (hi:A<=B) (hc:1<=H) (hg:H<=B-A+1)
  (a:V->O) (ha:∀ n,A<=n->n<=B->‖a n‖<=1) :
  let L:=B-A+1
  ‖∑ n∈q6 A B,a n‖^2 <=(2*(L:Z)/(H:Z)) *((L:Z)+2*∑ r∈kP 1 H,‖∑ n∈q6 A (B-r),a (n+r)*conj (a n)‖):=by
 intro L
 have h5:(0:Z) < H:=by exact_mod_cast hc
 let I:=q6 A (B+H-1);let F m h:O:=if A+h<=m /\ m<=B+h then a (m-h) else 0;let P j l:=∑ m∈I,F m j*conj (F m l);let g r:=‖∑ n∈q6 A (B-r),a (n+r)*conj (a n)‖
 have z:(H:O)*∑ n∈q6 A B,a n=∑ m∈I,∑ h∈qu H,F m h:=by
  rw[z5,show (H:O)*∑ n∈q6 A B,a n=∑ _∈qu H,∑ n∈q6 A B,a n by simp]
  refine q2 rfl fun h hh=>?_;rw[qV] at hh;dsimp[F];rw[<- qG]
  exact j3 (·+h) (· - h) (fun n hn=>by simp only[I,qb,q5] at hn ⊢;omega)
   (fun m hm=>by simp only[I,q5,qb] at hm ⊢;omega) (fun _ _=>by omega)
   (fun m hm=>by simp only[q5] at hm;omega) (fun _ _=>by simp)
 have hd:(H:Z)^2*‖∑ n∈q6 A B,a n‖^2<=(2*(L:Z))*∑ m∈I,‖∑ h∈qu H,F m h‖^2:=(by have h1:(H:Z)*‖∑ n∈q6 A B,a n‖<=∑ m∈I,(1:Z)*‖∑ h∈qu H,F m h‖:=(by rw[<- zo H,<- q8,z];simp only[zb];exact qe _ _);have h9:=(xg (by positivity) (z7 fun _ _=>by positivity)).mpr h1;rw[zM] at h9;have h4:∑ _∈I,(1:Z)^2<=2*(L:Z):=(by simp only[I,QA,qJ,qj,zc,qx];exact_mod_cast (by dsimp[L];omega:B+H-1+1-A<=2*L));exact h9.trans ((j8 _ _ _).trans (q3 h4 (z7 fun _ _=>qq _))))
 have h6:∑ m∈I,‖∑ h∈qu H,F m h‖^2<=∑ j∈qu H,∑ l∈qu H,‖P j l‖:=by
  have h8:((∑ m∈I,‖∑ h∈qu H,F m h‖^2:Z):O)=∑ j∈qu H,∑ l∈qu H,P j l:=by
   rw[xA,q2 rfl fun m _=>by rw[<- normSq_eq_norm_sq,<- mul_conj,ki,x8],z5]
   exact q2 rfl fun _ _=>z5
  refine (kW _).trans ?_;rw[<- xH,<- norm_real,h8];exact (qe _ _).trans (q4 fun _ _=>qe _ _)
 have w j (hh₁:j < H) l (v:l < H) (hle:j<=l) :
   P j l=∑ n∈q6 A (B-(l-j)),a (n+(l-j))*conj (a n):=by
  rw[show P j l=∑ m∈I.filter (fun m=>(A+j<=m /\ m<=B+j) /\ (A+l<=m /\ m<=B+l)),a (m-j)*conj (a (m-l)) by
   rw[qG];refine q2 rfl fun m _=>?_;dsimp[F]
   by_cases c1:A+j<=m /\ m<=B+j <;> by_cases c2:A+l<=m /\ m<=B+l <;> simp[c1,c2]]
  exact j3 (· - l) (·+l) (fun m hm=>by simp only[I,q5,qb] at hm ⊢;omega)
   (fun n hn=>by simp only[I,qb,q5] at hn ⊢;omega)
   (fun m hm=>by simp only[q5] at hm;omega) (fun _ _=>by omega)
   (fun m hm=>by simp only[q5] at hm;rw[show m-j=(m-l)+(l-j) by omega])
 have hb:g 0<=L:=calc
  g 0<=∑ _∈q6 A (B-0),(1:Z):=(qe _ _).trans (q4 fun n hn=>by
   simp only[qb,Ji,xL] at hn ⊢
   rw[q8,norm_conj];nlinarith only[ha n hn.1 hn.2,qy (a n)])
  _ <= L:=by simp only[qJ,qj,zc,qx,Ji];exact_mod_cast (by dsimp[L];omega:B+1-A<=L)
 have h2 j (hh₁:j∈qu H):∑ l∈qu H,‖P j l‖<=(L:Z)+2*∑ r∈kP 1 H,g r:=by
  rw[qV] at hh₁;rw[<- sum_range_add_sum_Ico _ hh₁.le,Zy hh₁]
  have h0:‖P j j‖=g 0:=by rw[w j hh₁ j hh₁ zf,Jj]
  have hf:∑ l∈kP (j+1) H,‖P j l‖<=∑ r∈kP 1 H,g r:=by
   rw[show ∑ l∈kP (j+1) H,‖P j l‖=∑ r∈kP 1 (H-j),g r from
    j3 (· - j) (·+j) (fun l v=>by simp only[kM] at v ⊢;omega)
     (fun r hr=>by simp only[kM] at hr ⊢;omega) (fun l v=>by simp only[kM] at v;omega)
     (fun _ _=>by omega) (fun l v=>by simp only[kM] at v;rw[w j hh₁ l v.2 (by omega)])]
   exact q9 (XE (ws H j)) fun _ _ _=>qy _
  have he:∑ l∈qu j,‖P j l‖<=∑ r∈kP 1 H,g r:=by
   rw[show ∑ l∈qu j,‖P j l‖=∑ r∈kP 1 (j+1),g r from
    j3 (j - ·) (j - ·) (fun l v=>by simp only[qV,kM] at v ⊢;omega)
     (fun r hr=>by simp only[kM,qV] at hr ⊢;omega) (fun l v=>by simp only[qV] at v;omega)
     (fun r hr=>by simp only[kM] at hr;omega) fun l v=>by
      rw[qV] at v;rw[<- norm_conj,show conj (P j l)=P l j by
       dsimp[P];rw[ki];exact q2 rfl fun _ _=>by rw[xV,conj_conj,qv],
       w l (by omega) j hh₁ v.le]]
   exact q9 (XE (by omega)) fun _ _ _=>qy _
  linarith
 have h3:=hd.trans (q1 (h6.trans ((q4 h2).trans (by rw[qJ,wO,qj]))) (by positivity));have h7:‖∑ n∈q6 A B,a n‖^2 <=((2*(L:Z))*((H:Z)*((L:Z)+2*∑ r∈kP 1 H,g r)))/(H:Z)^2 := (qB (by positivity)).mpr (by rw[qv];exact h3);exact h7.trans (ql (by field_simp[h5.ne'];rfl))
lemma l8 {h:Z} (v:0 < h) (j:h<=1/2) (N:V) :
  ∑ r∈kP 1 N,(r:Z)^(-h)<=2*(N:Z)^(1-h):=by
 have l (n:V):∑ r∈q6 1 n,(r:Z)^(-h)<=2*(n:Z)^(1-h):=by
  induction n with
  | zero=>simp[zero_rpow (by linarith:1-h ≠ 0)]
  | succ m ih =>
   rw[show q6 1 (m+1)=insert (m+1) (q6 1 m) by ext;simp only[qb,jn];omega,xk (by simp)]
   obtain ⟨c,hc,hs⟩:=wS (fun t:Z=>t^(1-h)) (fun x=>(1-h)*x^(-h))
    (by push_cast;linarith:(m:Z) < ((m+1:V):Z))
    (continuous_rpow_const (by linarith:0<=1-h)).continuousOn fun x hx=>by
     convert w8 (p:=1-h) (x:=x) (Or.inl (wP (q7 m) hx.1).ne') using 1;ring_nf
   rw[show ((m+1:V):Z)-m=1 by push_cast;ring,ZF] at hs
   have w:=qX (wP (q7 m) hc.1) hc.2.le (by linarith:-h<=0);nlinarith only[ih,hs,w,j,zz (q7 (α:=Z) (m+1)) (-h)]
 exact (q9 XJ fun _ _ _=>zz (q7 _) _).trans (l N)
set_option maxHeartbeats 400000 in
lemma t5:∀ (k:V),2<=k->∀ {A B:V},A<=B->∀ {lam R:Z},0 < lam->1<=R->∀ (F:V->Z->Z),(∀ j < k,∀ x∈xa (A:Z) (B:Z),HasDerivAt (F j) (F (j+1) x) x) ->(∀ x∈xa (A:Z) (B:Z),lam<=F k x /\ F k x<=R*lam) ->‖∑ n∈q6 A B,d1 (F 0 n)‖ <=64*R*(((B-A+1:V):Z)*lam^(1/((2:Z)^k-2)) +((B-A+1:V):Z)^(1-4/(2:Z)^k)*lam^(-(1/((2:Z)^k-2)))):=by
 intro k hk
 induction k,hk using zY with
 | base =>
  intro A B hg lam R l hR F w hf
  have hm n (hn1:A<=n) (hn2:n+2<=B) :
    lam<=(F 0 ((n+2:V):Z)-F 0 ((n+1:V):Z))-(F 0 ((n+1:V):Z)-F 0 n) /\
    (F 0 ((n+2:V):Z)-F 0 ((n+1:V):Z))-(F 0 ((n+1:V):Z)-F 0 n)<=R*lam:=by
   have gf:(A:Z)<=n:=by exact_mod_cast hn1
   have hq:((n+2:V):Z)<=B:=by exact_mod_cast hn2
   obtain ⟨ξ,hξ,hp⟩:=n5 (f:=fun x=>F 0 (x+1)-F 0 x) (f':=fun x=>F 1 (x+1)-F 1 x)
    (by push_cast;linarith:(n:Z) < ((n+1:V):Z)) fun x hx =>(((w 0 (by omega) (x+1) ⟨by linarith[hx.1],by push_cast at hq hx;linarith[hx.2]⟩).comp x
      ((hasDerivAt_id x).add_const 1)).sub
      (w 0 (by omega) x ⟨by linarith[hx.1],by push_cast at hq hx;linarith[hx.2]⟩)).congr_deriv (by ring)
   have h8:xa ξ (ξ+1) ⊆ xa (A:Z) (B:Z):=fun x hx =>⟨by linarith[hξ.1,hx.1],by push_cast at hq hξ;linarith[hξ.2,hx.2]⟩
   obtain ⟨η,hη,k0⟩:=n5 (by linarith:ξ < ξ+1) fun x hx=>w 1 (by omega) x (h8 hx)
   rw[show (F 0 ((n+2:V):Z)-F 0 ((n+1:V):Z))-(F 0 ((n+1:V):Z)-F 0 n)=F 2 η by
    push_cast at hp ⊢;rw[show (n:Z)+1+1=(n:Z)+2 by ring] at hp;linarith[hp,k0]]
   exact hf η (h8 (kE hη))
  refine (r3 hg (fun n=>F 0 n) l hR hm).trans (ql ?_)
  rw[show ((B-A+1:V):Z)^(1-4/(2:Z)^2)=1 by norm_num,zb,
   show (2:Z)^2-2=2 by norm_num,xo,xt l.le,zL,zL]
 | succ k hk ih =>
  intro A B hg lam R l hR F w hf;let Ln:=B-A+1;let L:Z:=Ln;let K:Z:=(2:Z)^k
  have vi:1<=L:=by dsimp[L,Ln];exact_mod_cast (by omega:1<=B-A+1)
  have z:0 < L:=by linarith
  have vw:4<=K:=by have:(2:Z)^2<=K:=jl (by norm_num) hk;linarith
  let α:=1/(2*K-2);let β:=1/(K-2);let γ:=1/(K-1);let U:=L*lam^α;let V0:=L^(1-2/K)*lam^(-α)
  have h2:0 < 2*K-2:=by linarith
  have v:0 < K-1:=by linarith
  have h0:0 < K-2:=by linarith
  rw[show ((B-A+1:V):Z)*lam^(1/((2:Z)^(k+1)-2)) +((B-A+1:V):Z)^(1-4/(2:Z)^(k+1))*lam^(-(1/((2:Z)^(k+1)-2)))=U+V0 by
   dsimp[U,V0,α,L,Ln,K];rw[Zt];congr 3;ring]
  have ha:=Dz hg (fun n=>F 0 n)
  have hd:0<=U:=by dsimp[U];positivity
  have hc:0<=V0:=by dsimp[V0];positivity
  by_cases hlam1:1<=lam
  .
   have h1:L<=U:=by have:=one_le_rpow hlam1 (show 0<=α by dsimp[α];positivity);dsimp[U];nlinarith only[this,z]
   exact ha.trans (by nlinarith only[hR,h1,hd,hc])
  push Not at hlam1
  by_cases hlam_lo:lam<=L^(-(K-1))
  .
   have ga:L^((1:Z)/2)<=lam^(-α):=by
    have h1:=qX l hlam_lo (show -α<=0 by dsimp[α];linarith[k5 jI h2])
    rwa[<- zA z.le,show -(K-1)*-α=1/2 by dsimp[α];field_simp[v.ne',h2.ne']] at h1
   have vd:L<=V0:=calc L=L^(1:Z):=(xz L).symm
    _ <= L^(1-2/K+1/2):=qk vi
      (by linarith[(qo (by linarith) (by norm_num:(0:Z) < 2)).mpr (by linarith:2*2<=1*K)])
    _ = L^(1-2/K)*L^((1:Z)/2):=xE z _ _
    _ <= V0:=by dsimp[V0];gcongr
   exact ha.trans (by nlinarith only[hR,vd,hd,hc])
  push Not at hlam_lo
  let h:=lam^(-γ);have h5:1 < h:=(by dsimp[h];rw[xt l.le,one_lt_inv₀ (xd l _)];exact rpow_lt_one l.le hlam1 (k5 jI v))
  have h4:h < L:=by
   have h1:=rpow_lt_rpow_of_neg (xd z _) hlam_lo (show -γ < 0 by dsimp[γ];linarith[k5 jI v])
   rwa[<- zA z.le,show -(K-1)*-γ=1 by dsimp[γ];field_simp[v.ne'],xz] at h1
  let H:=z6 h;have hu:1<=H:=zT (by push_cast;exact h5.le);have he:(H:Z)<=h:=qT (by linarith)
  have g2:H<=Ln:=by exact_mod_cast (show (H:Z)<=Ln from he.trans h4.le)
  have h6:(0:Z) < H:=by exact_mod_cast hu
  have ho:h/2<=H:=by
   have:(1:Z)<=H:=by exact_mod_cast hu
   linarith[z9 h]
  let S r:=‖∑ n∈q6 A (B-r),d1 (F 0 ((n+r:V):Z))*conj (d1 (F 0 n))‖
  have hA:‖∑ n∈q6 A B,d1 (F 0 n)‖^2<=(2*L/H)*(L+2*∑ r∈kP 1 H,S r) := s4 hg hu g2 (fun n=>d1 (F 0 n)) fun _ _ _=>by rw[d9]
  have gg:4/K<=1:=(zR (by linarith)).mpr vw
  have ka r (hr:r∈kP 1 H):S r<=64*R*(L*((r:Z)*lam)^β+L^(1-4/K)*((r:Z)*lam)^(-β)):=by
   rcases kM.mp hr with ⟨k1,gb⟩
   have hb:(0:Z) < r:=by exact_mod_cast k1
   let G j x:=F j (x+r)-F j x;have kb:S r=‖∑ n∈q6 A (B-r),d1 (G 0 n)‖ := QQ norm (q2 rfl fun n _=>by rw[<- a1];dsimp[G];push_cast;rfl)
   have gd:((B-r:V):Z)+r=B:=by exact_mod_cast kB (by omega)
   have g1:=ih (by omega:A<=B-r) (v2 hb l) hR G
    (fun j hj x hx=>(((w j (by omega) (x+r) ⟨by linarith[hx.1],by linarith[hx.2]⟩).comp x
     ((hasDerivAt_id x).add_const (r:Z))).sub (w j (by omega) x ⟨hx.1,by linarith[hx.2]⟩)).congr_deriv (by ring))
    (fun x hx=>by
     have hh:xa x (x+r) ⊆ xa (A:Z) (B:Z):=fun t ht=>⟨by linarith[hx.1,ht.1],by linarith[hx.2,ht.2]⟩
     obtain ⟨ξ,hξ,hs⟩:=n5 (by linarith:x < x+r) fun t ht=>w k (by omega) t (hh ht);have hy:=hf ξ (hh (kE hξ))
     dsimp[G];rw[show x+r-x=r by ring] at hs;rw[hs];constructor <;> nlinarith only[hy,hb])
   have gc:(((B-r)-A+1:V):Z)<=L:=by dsimp[L,Ln];exact_mod_cast (by omega:(B-r)-A+1<=B-A+1)
   rw[kb];exact g1.trans (by gcongr)
  have h9:∑ r∈kP 1 H,S r <=64*R*((H:Z)*L*((H:Z)*lam)^β+2*L^(1-4/K)*(H:Z)*((H:Z)*lam)^(-β)):=by
   have h1:=q4 ka;rw[<- qc,qH] at h1;refine h1.trans (q1 (qL ?_ ?_) (by positivity))
   .
    calc ∑ r∈kP 1 H,L*((r:Z)*lam)^β
        <= ∑ _∈kP 1 H,L*((H:Z)*lam)^β:=q4 fun r hr=>by
          have:(r:Z)<=H:=by exact_mod_cast (kM.mp hr).2.le
          gcongr
      _ <= (H:Z)*L*((H:Z)*lam)^β:=by
          rw[qJ,qj,vl]
          have:((H-1:V):Z)<=H:=by exact_mod_cast ws H 1
          calc _ <= (H:Z)*(L*((H:Z)*lam)^β):=by gcongr
            _ = _:=by ring
   .
    rw[show ∑ r∈kP 1 H,L^(1-4/K)*((r:Z)*lam)^(-β) =L^(1-4/K)*lam^(-β)*∑ r∈kP 1 H,(r:Z)^(-β) by
     rw[qc];exact q2 rfl fun r _=>by rw[mul_rpow (q7 r) l.le];ring]
    calc _ <= L^(1-4/K)*lam^(-β)*(2*(H:Z)^(1-β)):=by
          gcongr;exact l8 (k5 jI h0) (qd (by norm_num) (by linarith)) H
      _ = 2*L^(1-4/K)*(H:Z)*((H:Z)*lam)^(-β):=by
          rw[mul_rpow h6.le l.le,show (1-β:Z)=1+-β by ring,xE h6,xz];ring
  have hl:1/(H:Z)<=2*lam^γ := (show 1/(H:Z)<=2/h from (qo h6 (by linarith)).mpr (by linarith)).trans
    (ql (by dsimp[h];rw[xt l.le,div_inv_eq_mul]))
  have h3:h*lam=lam^(1-γ):=(by dsimp[h];rw[<- vI l.ne'];congr 1;ring)
  have h7:(1-γ)*β=γ:=by dsimp[β,γ];field_simp[v.ne',h0.ne'];ring
  have hv:((H:Z)*lam)^β<=lam^γ := (zs (by positivity) (q3 he l.le) (by dsimp[β];positivity)).trans
    (ql (by rw[h3,<- zA l.le,h7]))
  have hw:((H:Z)*lam)^(-β)<=2*lam^(-γ):=by
   have h1:(1/2)*lam^(1-γ)<=(H:Z)*lam:=by linarith[q3 ho l.le,h3]
   calc _ <= ((1/2)*lam^(1-γ))^(-β) :=
         qX (by positivity) h1 (by dsimp[β];linarith[k5 jI h0])
     _ = (2:Z)^β*lam^(-γ):=by
         rw[mul_rpow (by norm_num) (by positivity),c4 (by norm_num),<- zA l.le,show (1-γ)*-β=-γ by linarith[h7]]
     _ <= 2*lam^(-γ):=by gcongr;exact ds (by norm_num) (by dsimp[β];rw[zR h0];linarith)
  have hz:U^2=L^2*lam^γ:=(by dsimp[U];rw[zM,<- qS (lam^α),<- zA l.le];congr 2;dsimp[α,γ];field_simp[h2.ne',v.ne'])
  have k2:V0^2=L^(2-4/K)*lam^(-γ):=by
   dsimp[V0];rw[zM,<- qS,<- zA z.le,<- qS,<- zA l.le];congr 1
   . congr 1;push_cast;ring
   . congr 1;dsimp[α,γ];field_simp[h2.ne',v.ne']
  have hn:L*L^(1-4/K)=L^(2-4/K):=by rw[<- wh z.le (by linarith)];congr 1;ring
  have hi:‖∑ n∈q6 A B,d1 (F 0 n)‖^2<=(4+256*R)*U^2+1024*R*V0^2:=calc
   _ <= (2*L/H)*(L+2*(64*R*((H:Z)*L*lam^γ+2*L^(1-4/K)*(H:Z)*(2*lam^(-γ))))) :=
     hA.trans (by gcongr;exact h9.trans (by gcongr))
   _ = 2*L^2*(1/(H:Z))+256*R*(L^2*lam^γ)+1024*R*((L*L^(1-4/K))*lam^(-γ)):=by field_simp[h6.ne'];ring
   _ <= (4+256*R)*U^2+1024*R*V0^2:=by rw[hn,<- hz,<- k2];nlinarith only[hl,hz,qq L]
  have ks:R<=R^2:=by nlinarith only[hR]
  have ku:1<=R^2:=by nlinarith only[hR]
  exact (xg (qy _) (by positivity)).mp (hi.trans <| by
   rw[show (64*R*(U+V0))^2=4096*R^2*(U^2+V0^2)+8192*R^2*(U*V0) by ring]
   nlinarith only[hR,ks,ku,qq U,qq V0,show 0<=8192*R^2*(U*V0) by positivity])
def dm (τ α:Z):V->Z->Z
 | 0=>fun x=>(τ/(2*π))*q0 (x+α)
 | j+1=>fun x=>(τ/(2*π))*(-1:Z)^j*(xs j:Z)*(x+α)^(-(j+1:Y_))
lemma c5 (τ α:Z) (j:V) {x:Z} (hx:0 < x+α) :
  HasDerivAt (dm τ α j) (dm τ α (j+1) x) x:=by
 cases j with
 | zero =>
  refine ((HasDerivAt.comp x (Zl hx.ne') ((hasDerivAt_id x).add_const α)).const_mul (τ/(2*π))).congr_deriv ?_;dsimp[dm];rw[zpow_neg_one];norm_num
 | succ m =>
  refine ((HasDerivAt.comp x (hasDerivAt_zpow (-(m+1:Y_)) (x+α) (Or.inl hx.ne'))
   ((hasDerivAt_id x).add_const α)).const_mul ((τ/(2*π))*(-1:Z)^m*(xs m:Z))).congr_deriv ?_
  dsimp[dm]
  rw[yk,show (-(m+1:Y_))-1=-(↑(m+1)+1:Y_) by omega,kI];push_cast;ring
lemma dW {x τ:Z} (hx:0 < x) :
  ((x:O)^(I*(τ:O)))=d1 ((τ/(2*π))*q0 x):=by
 rw[zI (by exact_mod_cast hx.ne'),<- vG hx.le];unfold d1;congr 1
 have h:(2:O)*π ≠ 0:=by exact_mod_cast (by positivity:(0:Z) < 2*π).ne'
 push_cast;field_simp[h]
lemma e4 {A:V} {τ:Z} (hA:2<=A)
  (v:1<=|τ|) (r:|τ|<=(A:Z)/4) :
  ‖∑ n∈q6 A (2*A),(n:O)^(I*(τ:O))‖<=200*(A:Z)/|τ|:=by
 have h4:(0:Z) < A:=by exact_mod_cast (by omega:0 < A)
 rw[q2 rfl fun n hn=>by
  rw[<- xF,dW (by exact_mod_cast (by have:=(qb.mp hn).1;omega:0 < n))]]
 have h3 j (h1:1<=j) (h2:j<=(A:Z)/4) :
   ‖∑ n∈q6 A (2*A),d1 ((j/(2*π))*q0 n)‖<=200*(A:Z)/j:=by
  let f (n:V):=(j/(2*π))*q0 n;let z:=j/(100*(A:Z))
  have l n (hn:A<=n):f (n+1)-f n=(j/(2*π))*q0 (1+1/(n:Z)):=by
   have hx:(0:Z) < n:=by exact_mod_cast (by omega:0 < n)
   dsimp[f];rw[<- QB,<- QG (by positivity) hx.ne'];congr 2;push_cast;field_simp[hx.ne']
  have w:z<=1/2:=(qn (by positivity)).mpr (by linarith)
  refine (l5 f (by dsimp[z];positivity) w (fun n h0 ha=>?_) (Or.inr fun n h0 _=>?_)).trans
   (ql (by dsimp[z];field_simp[(by linarith:j ≠ 0),h4.ne'];ring))
  .
   rw[l n h0]
   have h9:(A:Z)<=n:=by exact_mod_cast h0
   have h8:(n:Z)<=2*A:=by exact_mod_cast ha.le
   have hx:(0:Z) < n:=by linarith
   have h6:=z3 (by positivity:0 < 1+1/(n:Z))
   have h5:1/(2*(n:Z))<=q0 (1+1/(n:Z)):=by
    have h7:=z3 (by positivity:0 < (1+1/(n:Z))⁻¹);rw[yp] at h7
    have h1':1-(1+1/(n:Z))⁻¹=1/((n:Z)+1):=by field_simp[hx.ne',(by linarith:(n:Z)+1 ≠ 0)];ring
    have h2':1/(2*(n:Z))<=1/((n:Z)+1):=qd (by linarith)
     (by linarith[show (1:Z)<=A by exact_mod_cast (by omega:1<=A)])
    linarith
   constructor
   .
    calc z<=j/(4*π*n):=qp (by linarith) (by positivity) (by nlinarith only[pi_pos,pi_lt_four,h8,hx])
      _ = (j/(2*π))*(1/(2*(n:Z))):=by field_simp[pi_pos.ne',hx.ne'];ring
      _ <= _:=by gcongr
   .
    have hb:(j/(2*π))*(1/(n:Z))<=1/2:=by
     rw[show (j/(2*π))*(1/(n:Z))=j/(2*π*n) by field_simp[pi_pos.ne',hx.ne'],qn (by positivity)]
     nlinarith only[pi_gt_three,h2,h9]
    linarith[q1 (by linarith:q0 (1+1/(n:Z))<=1/n) (by positivity:0<=j/(2*π))]
  .
   rw[l n h0,l (n+1) (by omega)]
   have:(0:Z) < n:=by exact_mod_cast (by omega:0 < n)
   gcongr;linarith
 rcases Xo 0 τ with h | h
 . rw[qz h] at v r ⊢;exact h3 τ v r
 .
  rw[yF h] at v r ⊢
  rw[<- norm_conj,ki,show ∑ n∈q6 A (2*A),conj (d1 ((τ/(2*π))*q0 n)) =∑ n∈q6 A (2*A),d1 (((-τ)/(2*π))*q0 n) from
   q2 rfl fun n _=>by rw[<- f6];congr 1;ring]
  exact h3 (-τ) v r
lemma DJ (k:V) (hk:2<=k) {A B:V} {α τ:Z}
  (hA:1<=A) (z:A<=B) (v:B<=4*A) (h1:0<=α) (h0:α<=1) (hτ:τ ≠ 0) :
  let lam:=|τ| * (xs (k-1):Z)/(2*π*(5*(A:Z))^k)
  ‖∑ n∈q6 A B,(((n:Z)+α:Z):O)^(I*(τ:O))‖ <=64*(5:Z)^k*(((B-A+1:V):Z)*lam^(1/((2:Z)^k-2)) +((B-A+1:V):Z)^(1-4/(2:Z)^k)*lam^(-(1/((2:Z)^k-2)))):=by
 intro lam
 have r:(0:Z) < A:=by exact_mod_cast hA
 rw[q2 rfl fun n hn=>dW (by
  have:(1:Z)<=n:=by exact_mod_cast x5 hA (qb.mp hn).1
  linarith)]
 change ‖∑ n∈q6 A B,d1 (dm τ α 0 n)‖<=_;let s:Z:=if 0 < τ*(-1:Z)^(k-1) then 1 else -1
 have l:s*(τ*(-1:Z)^(k-1))=|τ|:=by
  dsimp[s];split_ifs with h
  . rw[zb,<- xK h,k6];simp
  . push Not at h;have:=(ju h).symm;rw[k6] at this;simp at this;linarith
 rw[show ‖∑ n∈q6 A B,d1 (dm τ α 0 n)‖=‖∑ n∈q6 A B,d1 (s*dm τ α 0 n)‖ by
  dsimp[s];split_ifs
  . simp
  . rw[<- norm_conj,ki];exact QQ norm (q2 rfl fun _ _=>by rw[<- f6];congr 1;ring)]
 refine t5 k hk z (by dsimp[lam];positivity) (zv (by norm_num))
  (fun j x=>s*dm τ α j x) (fun j _ x hx=>(c5 τ α j (by linarith[hx.1])).const_mul s)
  fun x hx=>?_
 have h2:(1:Z)<=A:=by exact_mod_cast hA
 have hB:(B:Z)<=4*A:=by exact_mod_cast v
 rw[show s*dm τ α k x=|τ| * (xs (k-1):Z)/(2*π*(x+α)^k) by
  conv_lhs=>rw[show k=(k-1)+1 by omega]
  dsimp only[dm]
  rw[show (x+α)^(-((k-1:V)+1:Y_))=((x+α)^k)⁻¹ by
   rw[show ((k-1:V)+1:Y_)=(k:Y_) by omega,zpow_neg,zpow_natCast],<- l];ring]
 have w:0 < x+α:=by linarith[hx.1]
 refine ⟨by dsimp[lam];gcongr;linarith[hx.2],?_⟩
 rw[show (5:Z)^k*lam=|τ| * (xs (k-1):Z)/(2*π*(A:Z)^k) by
  dsimp[lam];rw[zM];field_simp[r.ne',pi_pos.ne']]
 gcongr;linarith[hx.1]
lemma Dy {A B:V} {α τ:Z}
  (hA:1<=A) (v:A<=B) (l:B<=4*A) (j:0<=α) (h:α<=1) (hτ:τ ≠ 0) :
  let q:=|τ| / (50*π*(A:Z)^2)
  ‖∑ n∈q6 A B,(((n:Z)+α:Z):O)^(I*(τ:O))‖ <=1600*(((B-A+1:V):Z)*qr q+1/qr q):=by
 have r:=DJ 2 zf hA v l j h hτ;dsimp only at r ⊢
 rw[show |τ| * (xs (2-1):Z)/(2*π*(5*(A:Z))^2)=|τ| / (50*π*(A:Z)^2) by norm_num;ring,
  show (2:Z)^2-2=2 by norm_num,show 1-4/(2:Z)^2=0 by norm_num,rpow_zero,zb,
  xt (by positivity),<- xo,<- zL] at r
 norm_num at r ⊢;exact r
set_option maxHeartbeats 400000 in
lemma dV {E:Z} (hE:1<=E) {A B:V} {α τ:Z}
  (hA:2<=A) (ho:A<=B) (hf:B<=4*A) (he:0<=α) (hd:α<=1)
  (hb:(A:Z)^((1:Z)/4)<=|τ|) (hc:|τ|<=(A:Z)^E) :
  let k0:V:=zX E+2
  ‖∑ n∈q6 A B,(((n:Z)+α:Z):O)^(zK*(τ:O))‖ <=(64*(5:Z)^k0*(4*(xs k0:Z)+40*(5:Z)^k0)) *(A:Z)^(1-(1:Z)/((2^k0:V):Z)):=by
 intro k0
 have ks:(2:Z)<=A:=by exact_mod_cast hA
 have ku:(1:Z)<=A:=by linarith
 have h:(0:Z) < A:=by linarith
 have r:0 < |τ|:=zq (xd h _) hb;have h7:τ ≠ 0:=abs_pos.mp r
 have h6:3<=k0:=by
  have:1<=zX E:=by exact_mod_cast (by linarith[zB E]:(1:Z)<=zX E)
  dsimp[k0];omega
 let L:Z:=((B-A+1:V):Z);let w:Z:=1-(1:Z)/((2^k0:V):Z);let Fk:Z:=(xs k0:Z);let v:Z:=(5:Z)^k0
 have hh:L<=4*A:=by dsimp[L];exact_mod_cast (by omega:B-A+1<=4*A)
 have hn:1<=Fk:=by dsimp[Fk];exact_mod_cast ZT (ZV k0)
 by_cases hτ_small:|τ|<=(A:Z)^((3:Z)/2)
 .
  have hv:=Dy (by omega) ho hf he hd h7;dsimp only at hv
  have hu:(7:Z)/8<=w:=by
   have:(8:Z)<=((2^k0:V):Z):=by exact_mod_cast xq (by norm_num:0 < 2) h6
   dsimp[w];linarith[qd (by norm_num:(0:Z) < 8) this]
  have h1:L*qr (|τ| / (50*π*(A:Z)^2))<=4*(A:Z)^w:=by
   have ka:|τ| / (50*π*(A:Z)^2)<=(A:Z)^(-(1:Z)/2):=calc
    _ <= (A:Z)^((3:Z)/2)/(1*(A:Z)^2) :=
     xD (by positivity) hτ_small (by positivity) (by nlinarith only[pi_gt_three,qq (A:Z)])
    _ = (A:Z)^(-(1:Z)/2):=by rw[zb,<- qS,<- yS h];norm_num
   calc _ <= (4*A)*((A:Z)^(-(1:Z)/2))^((1:Z)/2):=by rw[xo];gcongr
     _ = 4*(A:Z)^((3:Z)/4):=by rw[<- zA h.le,zr,<- wh h.le (by norm_num)];norm_num
     _ <= 4*(A:Z)^w:=by gcongr;linarith
  have h2:1/qr (|τ| / (50*π*(A:Z)^2))<=40*(A:Z)^w:=by
   rw[zL,sqrt_div r.le,QC];have h3:qr (50*π*(A:Z)^2)<=40*A := (zJ (by nlinarith only[pi_lt_four,qq (A:Z)])).trans (ql (v3 (by positivity)))
   have hm:(A:Z)^((1:Z)/8)<=qr |τ|:=by
    rw[xo]
    exact (show (A:Z)^((1:Z)/8)=((A:Z)^((1:Z)/4))^((1:Z)/2) by
     rw[<- zA h.le];norm_num).le.trans (by gcongr)
   calc _ <= (40*A)/(A:Z)^((1:Z)/8):=xD (by positivity) h3 (by positivity) hm
     _ = 40*(A:Z)^((7:Z)/8):=by rw[kd];congr 1;rw[qE,<- xt h.le,<- wh h.le (by norm_num)];norm_num
     _ <= 40*(A:Z)^w:=by gcongr
  have h9:(5:Z)^2<=v:=jl (by norm_num) (by omega);have hi:(1:Z)<=v:=zv (by norm_num)
  have hC:1600*(4+40)<=64*v*(4*Fk+40*v):=by nlinarith only[h9,hn,hi]
  change _<=(64*v*(4*Fk+40*v))*(A:Z)^w
  calc _ <= 1600*(4*(A:Z)^w+40*(A:Z)^w):=hv.trans (by gcongr)
    _ = 1600*(4+40)*(A:Z)^w:=by ring
    _ <= _:=by gcongr
 .
  push Not at hτ_small
  have z:0 < q0 A:=jj (by linarith);let u:=q0 |τ| / q0 A;have hq:3/2 < u:=(by dsimp[u];rw[y5 z];have:=Real.log_lt_log (by positivity) hτ_small;rw[j9 h] at this;linarith);have hg:u<=E:=(by dsimp[u];rw[qn z];have:=qM r hc;rw[j9 h] at this;linarith);let k:=z6 u+2
  have hx:3<=k:=by have:1<=z6 u:=zT (by push_cast;linarith);dsimp[k];omega
  have h8:k<=k0:=by have:=Nat.floor_le_of_le (hg.trans (zB E));dsimp[k,k0];omega
  have hj:(A:Z)^((k-2:V):Z)<=|τ|:=by
   have ha:((k-2:V):Z)<=u:=by rw[show k-2=z6 u by dsimp[k];omega];exact qT (by linarith)
   rw[qC h];exact (Real.exp_le_exp.mpr (by dsimp[u] at ha;linarith[(qB z).mp ha])).trans (ql (kN r))
  have hk:|τ|<=(A:Z)^((k-1:V):Z):=by
   have ha:u<=((k-1:V):Z):=by rw[show k-1=z6 u+1 from rfl];push_cast;exact (z9 u).le
   rw[qC h];exact (ql (kN r).symm).trans (Real.exp_le_exp.mpr (by dsimp[u] at ha;linarith[(qn z).mp ha]))
  have hv:=DJ k (by omega) (by omega) ho hf he hd h7;dsimp only at hv;let K:Z:=(2:Z)^k;let j:=1/(K-2)
  have kb:8<=K:=by have:(2:Z)^3<=K:=jl (by norm_num) hx;linarith
  have l:0 < K-2:=by linarith
  have h0:j<=1:=(zR l).mpr (by linarith)
  have hp:(1:Z)/((2^k0:V):Z)<=j:=qd l <| by
   have:K<=((2^k0:V):Z):=by dsimp[K];exact_mod_cast xq (by norm_num) h8
   linarith
  have h9:(5:Z)^k<=v:=jl (by norm_num) h8;let h4:=|τ| * (xs (k-1):Z)/(2*π*(5*(A:Z))^k)
  have hl:h4<=Fk*(A:Z)^(-1:Z):=by
   have hy:(xs (k-1):Z)<=Fk:=by dsimp[Fk];exact_mod_cast Xz (by omega)
   have h3:(A:Z)^k<=2*π*(5*(A:Z))^k:=by
    rw[zM];have h1:(1:Z)<=2*π*(5:Z)^k:=by nlinarith only[pi_gt_three,zv (by norm_num:(1:Z)<=5) (n:=k)]
    nlinarith only[h1,xP h k]
   calc h4<=(A:Z)^((k-1:V):Z)*Fk/(A:Z)^k :=
         xD (by positivity) (by gcongr) (xP h k) h3
     _ = Fk*((A:Z)^((k-1:V):Z)/(A:Z)^(k:Z)):=by rw[qS (A:Z) k];ring
     _ = Fk*(A:Z)^(-1:Z):=by rw[<- yS h];congr 2;rw[zU (by omega)];push_cast;ring
  have h5:(1/(8*v))*(A:Z)^(-2:Z)<=h4:=by
   have ht:(1:Z)<=(xs (k-1):Z):=by exact_mod_cast ZT (ZV (k-1))
   have h3:2*π*(5*(A:Z))^k<=8*v*(A:Z)^k:=(by rw[zM,<- zr];exact q3 (by nlinarith only[pi_lt_four,h9,vD (by norm_num:(0:Z)<=5) k]) (vD h.le k))
   calc _ = ((A:Z)^((k-2:V):Z)*1)/(8*v*(A:Z)^k):=by
         rw[<- qS (A:Z) k,show ((A:Z)^((k-2:V):Z)*1)/(8*v*(A:Z)^(k:Z)) =
           (1/(8*v))*((A:Z)^((k-2:V):Z)/(A:Z)^(k:Z)) by ring,<- yS h]
         congr 2;rw[zU (by omega)];push_cast;ring
     _ <= h4:=xD (by positivity) (by gcongr) (by positivity) h3
  have k2:L*h4^j<=4*Fk*(A:Z)^w:=calc
   _ <= (4*A)*(Fk*(A:Z)^(-1:Z))^j:=by gcongr
   _ = 4*Fk^j*((A:Z)*((A:Z)^(-1:Z))^j):=by rw[mul_rpow (by positivity) (by positivity)];ring
   _ <= 4*Fk*(A:Z)^(1-j):=by
     rw[<- zA h.le,<- wh h.le (by dsimp[j];linarith[(QX l).mpr (by linarith:1 < K-2)]),
      show 1+-1*j=1-j by ring]
     have:=ds hn h0;gcongr
   _ <= 4*Fk*(A:Z)^w:=by gcongr;dsimp[w];linarith
  have k1:L^(1-4/K)*h4^(-j)<=40*v*(A:Z)^w:=by
   have hw:L^(1-4/K)<=4*(A:Z)^(1-4/K) := (zs (by positivity) hh (by linarith[(zR (by linarith:0 < K)).mpr (by linarith:4<=K)])).trans <| by
     rw[mul_rpow (by norm_num) h.le]
     have:=ds (x:=4) (y:=1-4/K) (by norm_num) (by linarith[show (0:Z)<=4/K by positivity])
     gcongr
   have hr:h4^(-j)<=(8*v)*(A:Z)^(2*j):=calc
    _ <= ((1/(8*v))*(A:Z)^(-2:Z))^(-j) :=
     qX (by positivity) h5 (by dsimp[j];linarith[k5 jI l])
    _ = (8*v)^j*(A:Z)^(2*j):=by rw[mul_rpow (by positivity) (by positivity),c4 (by positivity),<- zA h.le];congr 2;ring
    _ <= _:=by have:=ds (x:=8*v) (y:=j) (by linarith[zv (by norm_num:(1:Z)<=5) (n:=k0)]) h0;gcongr
   have hz:1-4/K+2*j<=w:=by
    have:3*j<=4/K:=by
     dsimp[j];rw[show 3*(1/(K-2))=3/(K-2) by ring,qo l (by linarith)];linarith
    dsimp[w];linarith
   calc _ <= (4*(A:Z)^(1-4/K))*((8*v)*(A:Z)^(2*j)):=by gcongr
     _ = 32*v*(A:Z)^(1-4/K+2*j):=by rw[xE h];ring
     _ <= 32*v*(A:Z)^w:=by gcongr
     _ <= 40*v*(A:Z)^w:=by linarith[show 0<=v*(A:Z)^w by positivity]
  change _<=(64*v*(4*Fk+40*v))*(A:Z)^w
  calc ‖∑ n∈q6 A B,(((n:Z)+α:Z):O)^(I*(τ:O))‖
      <= 64*(5:Z)^k*(4*Fk*(A:Z)^w+40*v*(A:Z)^w):=hv.trans (by gcongr)
    _ <= 64*v*(4*Fk*(A:Z)^w+40*v*(A:Z)^w):=by gcongr
    _ = _:=by ring
lemma dy {n:V} (hn:1<=n) (z:O):‖(n:O)^z‖=(n:Z)^z.re:=by rw[<- xF,qi (by exact_mod_cast hn)]
lemma c7 {n:V} (hn:1<=n) (τ:Z) :
  conj ((n:O)^(I*(τ:O)))=(n:O)^(I*((-τ:Z):O)):=by
 have h:(0:Z) < n:=by exact_mod_cast hn
 rw[<- xF,dW h,dW h,<- f6];congr 1;ring
lemma dc {α x:Z} (hx:0 < x+α) (c:O) :
  HasDerivAt (fun t:Z=>((t+α:Z):O)^c) (c*((x+α:Z):O)^(c-1)) x:=by
 have j:HasDerivAt (fun t:Z=>(q0 (t+α):O)) (((x+α)⁻¹:Z):O) x:=(by simpa using ((Zl hx.ne').comp x ((hasDerivAt_id x).add_const α)).ofReal_comp);have l:(fun t:Z=>((t+α:Z):O)^c) =ᶠ[nhds x] fun t:Z=>qO (c*(q0 (t+α):O)):=(by filter_upwards [eventually_gt_nhds (by linarith:-α < x)] with t ht;rw[zI (by exact_mod_cast (by linarith:0 < t+α).ne'),<- vG (by linarith),qv]);refine (((j.const_mul c).cexp).congr_of_eventuallyEq l).congr_deriv ?_
 have h:((x+α:Z):O) ≠ 0:=by exact_mod_cast hx.ne'
 rw[<- l.eq_of_nhds,cpow_sub _ _ h,cpow_one,ofReal_inv];ring
lemma dX {A B:V} {α:Z} (hA:1<=A) (v:A<=B) (hα:0<=α)
  {c:O} (r:c+1 ≠ 0) :
  ∑ n∈q6 A B,(((n:Z)+α:Z):O)^c =((((B:Z)+α:Z):O)^(c+1)-(((A:Z)+α:Z):O)^(c+1))/(c+1) +(1/2:O)*((((A:Z)+α:Z):O)^c+(((B:Z)+α:Z):O)^c) +∑ n∈kP A B,∫ x in (n:Z)..((n+1:V):Z),(((x-(n:Z)-1/2:Z):O))*(c*(((x+α:Z):O)^(c-1))):=by
 induction B,v using zY with
 | base=>simp;ring
 | succ m hm ih =>
  rw[show q6 A (m+1)=insert (m+1) (q6 A m) by ext;simp only[qb,jn];omega,xk (by simp),ih,vv hm]
  have w:(1:Z)<=m:=by exact_mod_cast x5 hA hm
  have h x (hx:x∈wr (m:Z) ((m+1:V):Z)):0 < x+α:=(by rw[jP (by push_cast;linarith)] at hx;linarith[hx.1])
  have l:=zg
   (fun x hx=>((dc (h x hx) (c+1)).div_const (c+1)).congr_deriv
    (by rw[add_sub_cancel_right];field_simp[r]))
   (ContinuousOn.intervalIntegrable fun x hx=>(dc (h x hx) c).continuousAt.continuousWithinAt)
  have z:∀ x∈wr (m:Z) ((m+1:V):Z),HasDerivAt (fun t:Z=>((t-(m:Z)-1/2:Z):O)) 1 x := fun x _=>by simpa using (((hasDerivAt_id x).sub_const (m:Z)).sub_const (1/2:Z)).ofReal_comp
  have j:=XP z
   (fun x hx=>dc (h x hx) c) jR
   (ContinuousOn.intervalIntegrable fun x hx=>((dc (h x hx) (c-1)).continuousAt.const_mul c).continuousWithinAt)
  simp only[zb,l] at j
  rw[show (((((m+1:V):Z)-(m:Z)-1/2:Z):O))=(1/2:O) by
     rw[show ((m+1:V):Z)-(m:Z)-1/2=1/2 by push_cast;ring];norm_num,
    show ((((m:Z)-(m:Z)-1/2:Z):O))=-(1/2:O) by
     rw[show (m:Z)-(m:Z)-1/2=-(1/2) by ring];norm_num] at j
  linear_combination -j
lemma Ds {n:V} {g:Z->O} {M:Z}
  (hg:∀ x∈vh (n:Z) ((n+1:V):Z),‖g x‖<=M) :
  ‖∫ x in (n:Z)..((n+1:V):Z),(((x-(n:Z)-1/2:Z):O))*g x‖<=M/2:=by
 have j:‖∫ x in (n:Z)..((n+1:V):Z),(((x-(n:Z)-1/2:Z):O))*g x‖ <=(M/2)*|((n+1:V):Z)-n| := j2 fun x hx=>by
   rw[J7 (by push_cast;linarith)] at hx;rw[q8,norm_real,xH]
   have h:|x-n-1/2|<=1/2:=abs_le.mpr ⟨by linarith[hx.1],by push_cast at hx;linarith[hx.2]⟩
   calc _ <= (1/2)*M:=qK h (hg x hx) (qy _) (by norm_num)
     _ = M/2:=by ring
 simpa[show |((n+1:V):Z)-n| = 1 by push_cast;norm_num] using j
lemma a5 {A B:V} {α σ τ:Z}
  (hA:1<=A) (h1:A<=B) (h6:0<=α) (hσ:1<=σ) (hτ:τ ≠ 0) :
  let s:O:=(σ:O)+zK*(τ:O)
  ‖∑ n∈q6 A B,(((n:Z)+α:Z):O)^(-s)‖ <=2/|τ| + (2+2*σ+2*|τ|)/((A:Z)^σ):=by
 intro s
 have hd:(1:Z)<=A:=by exact_mod_cast hA
 have j:(0:Z) < A:=by linarith
 have z:(A:Z)<=B:=by exact_mod_cast h1
 have h0:-s+1 ≠ 0:=fun h=>hτ (by simpa[s] using xS Complex.im h)
 have r:|τ|<=‖-s+1‖:=by simpa[s] using abs_im_le_norm (-s+1)
 have v:‖s‖<=σ+|τ| := (qU _ _).trans (by rw[norm_real,xb (by linarith),q8,norm_I,zb,norm_real,xH]);rw[dX hA h1 h6 h0]
 have l x (hx:(A:Z)<=x):‖((x+α:Z):O)^(-s+1)‖<=1:=by
  rw[qi (by linarith),show (-s+1).re=1-σ by simp[s];ring]
  exact jT (by linarith) (by linarith)
 have h3:‖((((B:Z)+α:Z):O)^(-s+1)-(((A:Z)+α:Z):O)^(-s+1))/(-s+1)‖<=2/|τ|:=by
  rw[xm]
  exact xD (by norm_num) ((xT _ _).trans (by linarith[l B z,l A zf]))
   (abs_pos.mpr hτ) r
 have w x (hx:(A:Z)<=x):‖((x+α:Z):O)^(-s)‖<=1/(A:Z)^σ:=by
  rw[qi (by linarith),show (-s).re=-σ by simp[s],xt (by linarith),zL]
  exact wE (xd j _) (zs j.le (by linarith) (by linarith))
 have h5:‖(1/2:O)*((((A:Z)+α:Z):O)^(-s)+(((B:Z)+α:Z):O)^(-s))‖<=1/(A:Z)^σ:=by
  rw[q8,show ‖(1/2:O)‖=1/2 by norm_num]
  linarith[q1 (qU ((((A:Z)+α:Z):O)^(-s)) ((((B:Z)+α:Z):O)^(-s)))
   (by norm_num:(0:Z)<=1/2),w A zf,w B z]
 have h2:∑ n∈kP A B,(n:Z)^(-σ-1)<=2/(A:Z)^σ:=by
  rcases eq_or_lt_of_le h1 with rfl | ha
  . simp;positivity
  rw[Zy ha,show ∑ n∈kP (A+1) B,(n:Z)^(-σ-1) =∑ k∈kP A (B-1),((k+1:V):Z)^(-σ-1) by
    have:=sum_Ico_add' (fun n:V=>(n:Z)^(-σ-1)) A (B-1) 1
    rw[kB (by omega)] at this;exact this.symm]
  have h9:∑ k∈kP A (B-1),((k+1:V):Z)^(-σ-1)<=(A:Z)^(-σ)/σ:=calc
   _ <= ∑ k∈kP A (B-1),((k:Z)^(-σ)/σ-((k+1:V):Z)^(-σ)/σ):=q4 fun k hk=>by
    have hg:(1:Z)<=k:=by exact_mod_cast x5 hA (kM.mp hk).1
    obtain ⟨c,hc,hs⟩:=n5 (f:=fun t:Z=>-(t^(-σ))/σ) (f':=fun x=>x^(-σ-1))
     (by push_cast;linarith:(k:Z) < ((k+1:V):Z)) fun x hx =>((w8 (p:=-σ) (x:=x) (Or.inl (by linarith[hx.1]))).neg.div_const σ).congr_deriv
       (by rw[ZC,neg_neg,Xx _ (by linarith)])
    have hb:=qX (by linarith[hc.1]) hc.2.le (by linarith:-σ-1<=0);push_cast at hs hb ⊢
    rw[show (k:Z)+1-k=1 by ring,zc,
     show -((k:Z)+1)^(-σ)/σ - -(k:Z)^(-σ)/σ=(k:Z)^(-σ)/σ-((k:Z)+1)^(-σ)/σ by ring] at hs
    linarith
   _ = (A:Z)^(-σ)/σ-((B-1:V):Z)^(-σ)/σ:=DI (by omega) _
   _ <= (A:Z)^(-σ)/σ:=by linarith[show (0:Z)<=((B-1:V):Z)^(-σ)/σ by positivity]
  have h8:=qk hd (by linarith:-σ-1<=-σ);have h7:=v6 (zz j.le (-σ)) hσ
  have he:(A:Z)^(-σ)=1/(A:Z)^σ:=by rw[xt j.le,zL]
  linarith[show 2/(A:Z)^σ=2*(1/(A:Z)^σ) by ring]
 have h4:‖∑ n∈kP A B,∫ x in (n:Z)..((n+1:V):Z),(((x-(n:Z)-1/2:Z):O))*(-s*(((x+α:Z):O)^(-s-1)))‖<=(σ+|τ|)/(A:Z)^σ:=calc
  _ <= ∑ n∈kP A B,((σ+|τ|)*(n:Z)^(-σ-1))/2:=(qe _ _).trans (q4 fun n hn=>Ds fun x hx=>by
    have hf:(A:Z)<=n:=by exact_mod_cast (kM.mp hn).1
    rw[q8,vX,qi (by linarith[hx.1]),show (-s-1).re=-σ-1 by simp[s]]
    exact qK v (qX (by linarith) (by linarith[hx.1]) (by linarith))
     (zz (by linarith[hx.1]) _) (by positivity))
  _ = ((σ+|τ|)/2)*∑ n∈kP A B,(n:Z)^(-σ-1):=by rw[qc];exact q2 rfl fun _ _=>by ring
  _ <= ((σ+|τ|)/2)*(2/(A:Z)^σ):=by gcongr
  _ = (σ+|τ|)/(A:Z)^σ:=by ring
 refine ((qU _ _).trans (qL (qU _ _) zf)).trans ?_
 have:=qf (by linarith[zl τ]:1+σ+|τ|<=2+2*σ+2*|τ|) (zz j.le σ)
 linarith[show 1/(A:Z)^σ+(σ+|τ|)/(A:Z)^σ=(1+σ+|τ|)/(A:Z)^σ by ring]
lemma DY {A B:V} (hA:1<=A) (r:A<=B) (hB:B<=6*A) (τ:Z) :
  ‖(∑ m∈q6 A B,((m:O)^(I*(τ:O)))) -
   (((B:O)^((1:O)+I*(τ:O))-(A:O)^((1:O)+I*(τ:O)))/((1:O)+I*(τ:O)))‖<=1+3*|τ|:=by
 let z:O:=I*(τ:O)
 have l:=dX hA r zf (c:=z) fun h=>by simpa[z] using xS Complex.re h
 simp only[xL,xF,vs z 1] at l;rw[l,add_assoc,add_sub_cancel_left]
 have j:(0:Z) < A:=by exact_mod_cast hA
 have w:‖(1/2:O)*((A:O)^z+(B:O)^z)‖<=1:=by
  rw[q8,show ‖(1/2:O)‖=1/2 by norm_num]
  have:=qU ((A:O)^z) ((B:O)^z)
  rw[dy hA,dy (by omega:1<=B)] at this;simp[z] at this;linarith
 have v:‖∑ n∈kP A B,∫ x in (n:Z)..((n+1:V):Z),(((x-(n:Z)-1/2:Z):O))*(z*((x:O)^(z-1)))‖<=3*|τ|:=calc
  _ <= ∑ _∈kP A B,(|τ| / (A:Z))/2:=(qe _ _).trans (q4 fun n hn=>Ds fun x hx=>by
    have h0:(A:Z)<=n:=by exact_mod_cast (kM.mp hn).1
    rw[q8,show ‖z‖=|τ| by simp[z],qi (by linarith[hx.1]),
     show (z-1).re=-1 by simp[z],jM,<- qE]
    exact qp (zl τ) j (by linarith[hx.1]))
  _ = ((B-A:V):Z)*((|τ| / (A:Z))/2):=by simp[vl]
  _ <= (5*(A:Z))*((|τ| / (A:Z))/2):=by
    have:((B-A:V):Z)<=5*A:=by exact_mod_cast (by omega:B-A<=5*A)
    gcongr
  _ = (5/2)*|τ|:=by field_simp[j.ne']
  _ <= 3*|τ|:=by linarith[zl τ]
 exact (qU _ _).trans (by linarith)
lemma D3 {x y:Z} (hx:0 < x) (hy:0 < y) (τ:Z) :
  ‖(x:O)^((1:O)+I*(τ:O))-(y:O)^((1:O)+I*(τ:O))‖<=‖(1:O)+I*(τ:O)‖*|x-y|:=by
 let c:O:=1+I*(τ:O)
 have l (a b:Z) (ha:0 < a) (hab:a<=b):‖(b:O)^c-(a:O)^c‖<=‖c‖*(b-a):=by
  have j:=zg
   (fun t ht=>by rw[jP hab] at ht;exact dc (α:=0) (by linarith[ht.1]) c)
   (ContinuousOn.intervalIntegrable fun t ht=>by
    rw[jP hab] at ht
    exact ((dc (α:=0) (by linarith[ht.1]) (c-1)).continuousAt.const_mul c).continuousWithinAt)
  simp only[xL] at j;rw[<- j]
  have r:‖∫ t in a..b,c*(t:O)^(c-1)‖<=‖c‖*|b-a| := j2 fun t ht=>by
    rw[J7 hab] at ht;rw[q8,qi (by linarith[ht.1])];simp[c]
  rwa[qz (vC.mpr hab)] at r
 rcases y1 y x with h | h
 . rw[qz (by linarith:0<=x-y)];exact l y x hy h
 . rw[yU,ju (by linarith:x-y<=0),neg_sub];exact l x y hx h
def n4 (Y:V) (τ:Z):O :=
 let h:V:=zX ((Y:Z)/2)
 (((Y-h+1:V):O)⁻¹)*∑ k∈q6 h Y,((((3*Y-k:V):O)^((1:O)+I*(τ:O))-(k:O)^((1:O)+I*(τ:O)))/((1:O)+I*(τ:O)))
lemma r5 {Y:V} (hY:16<=Y) (τ:Z) :
  ‖n4 Y τ‖<=200*(Y:Z)/(1+τ^2)+50:=by
 let l:=zX ((Y:Z)/2)
 have h3:(16:Z)<=Y:=by exact_mod_cast hY
 have r:l<=Y:=by exact_mod_cast (by linarith[(zE (by positivity:(0:Z)<=(Y:Z)/2)).le]:(l:Z)<=Y)
 have h9:(Y:Z)/4<=((Y-l+1:V):Z):=(by rw[yt,zU r,xY];linarith[(zE (by positivity:(0:Z)<=(Y:Z)/2)).le])
 have z:1<=l:=by exact_mod_cast ((by linarith:(1:Z)<=(Y:Z)/2).trans (zB _))
 let c:O:=1+I*(τ:O)
 have h4:c ≠ 0:=fun h=>by simpa[c] using xS Complex.re h
 have v:c+1 ≠ 0:=fun h=>by simpa[c] using xS Complex.re h
 have j a b (ha1:1<=a) (hab:a<=b) (hb3Y:b<=3*Y) (hba:b-a<=Y) :
   ‖∑ n∈q6 a b,(n:O)^c‖<=2*(b:Z)^2/‖c+1‖+4*(Y:Z)*‖c‖:=by
  have h0:=dX ha1 hab zf v;simp only[xL,xF] at h0;rw[h0]
  have hc:1<=‖c‖:=by simpa[c] using abs_re_le_norm c
  have hi:‖((b:O)^(c+1)-(a:O)^(c+1))/(c+1)‖<=2*(b:Z)^2/‖c+1‖:=by
   rw[xm];apply qf _ (qy _)
   have h6:(a:Z)<=b:=by exact_mod_cast hab
   refine (xT _ _).trans ?_;rw[dy (by omega),dy ha1];simp only[c,add_re,one_re,mul_re,I_re,I_im,Zw,ofReal_im];norm_num;nlinarith only[h6,q7 (α:=Z) a]
  have hj:‖(1/2:O)*((a:O)^c+(b:O)^c)‖<=3*(Y:Z)*‖c‖:=by
   rw[q8,show ‖(1/2:O)‖=1/2 by norm_num]
   have h1:=qU ((a:O)^c) ((b:O)^c);rw[dy ha1,dy (by omega)] at h1;simp[c] at h1
   have hf:(a:Z)<=3*Y:=by exact_mod_cast (hab.trans hb3Y)
   have hd:(b:Z)<=3*Y:=by exact_mod_cast hb3Y
   nlinarith only[h1,hf,hd,hc,h3]
  have hg:‖∑ n∈kP a b,∫ x in (n:Z)..((n+1:V):Z),(((x-(n:Z)-1/2:Z):O))*(c*((x:O)^(c-1)))‖<=(Y:Z)*‖c‖:=calc
   _ <= ∑ _∈kP a b,‖c‖/2:=(qe _ _).trans (q4 fun n hn=>Ds fun x hx=>by
     have hk:(1:Z)<=n:=by exact_mod_cast x5 ha1 (kM.mp hn).1
     rw[q8,qi (by linarith[hx.1])];simp[c])
   _ = ((b-a:V):Z)*(‖c‖/2):=by simp[vl]
   _ <= (Y:Z)*‖c‖:=by
     have:((b-a:V):Z)<=Y:=by exact_mod_cast hba
     nlinarith only[this,qy c,h3]
  exact ((qU _ _).trans (qL (qU _ _) zf)).trans (by linarith)
 have h5:∑ k∈q6 l Y,((3*Y-k:V):O)^c=∑ m∈q6 (2*Y) (3*Y-l),(m:O)^c := j3 (3*Y - ·) (3*Y - ·) (fun _ h=>by simp only[qb] at h ⊢;omega)
   (fun _ h=>by simp only[qb] at h ⊢;omega) (fun _ h=>by simp only[qb] at h;omega)
   (fun _ h=>by simp only[qb] at h;omega) fun _ _=>rfl
 have h7:1+τ^2<=‖c‖*‖c+1‖:=by
  have ha:‖c‖^2=1+τ^2:=by rw[<- normSq_eq_norm_sq,normSq_apply];simp[c];ring
  have hb:1+τ^2<=‖c+1‖^2:=by rw[<- normSq_eq_norm_sq,normSq_apply];simp[c];nlinarith only[qq τ]
  exact (xg (by positivity) (by positivity)).mp (by rw[zM,ha];nlinarith only[hb,qq τ])
 dsimp only[n4];change ‖(((Y-l+1:V):O)⁻¹)*∑ k∈q6 l Y,((((3*Y-k:V):O)^c-(k:O)^c)/c)‖<=_;rw[<- yQ,xe,h5,q8,wL,zo,xm]
 have hh:‖(∑ m∈q6 (2*Y) (3*Y-l),(m:O)^c)-∑ k∈q6 l Y,(k:O)^c‖ <=20*(Y:Z)^2/‖c+1‖+8*(Y:Z)*‖c‖:=by
  have h1:=j (2*Y) (3*Y-l) (by omega) (by omega) (by omega) (by omega);have h2:=j l Y z r (by omega) (by omega)
  have he:((3*Y-l:V):Z)<=3*Y:=by exact_mod_cast (by omega:3*Y-l<=3*Y)
  have:=qf (show 2*((3*Y-l:V):Z)^2<=18*(Y:Z)^2 by
   nlinarith only[he,q7 (α:=Z) (3*Y-l)]) (qy (c+1))
  exact (xT _ _).trans (by linarith[show 18*(Y:Z)^2/‖c+1‖+2*(Y:Z)^2/‖c+1‖=20*(Y:Z)^2/‖c+1‖ by ring])
 have w:0 < ‖c‖:=norm_pos_iff.mpr h4;have h8:((Y-l+1:V):Z)⁻¹<=4/Y:=(by rw[yd,qo (by exact_mod_cast (by omega:0 < Y-l+1)) (by linarith)];linarith)
 calc _ <= (4/(Y:Z))*((20*(Y:Z)^2/‖c+1‖+8*(Y:Z)*‖c‖)/‖c‖):=by gcongr
   _ = 80*(Y:Z)/(‖c‖*‖c+1‖)+32:=by field_simp[(by linarith:(Y:Z) ≠ 0),w.ne',(norm_pos_iff.mpr v).ne'];ring
   _ <= 80*(Y:Z)/(1+τ^2)+32:=by gcongr
   _ <= 200*(Y:Z)/(1+τ^2)+50:=by
       have:80*(Y:Z)/(1+τ^2)<=200*(Y:Z)/(1+τ^2):=by gcongr;linarith
       linarith
lemma g9 {S:Finset V} (hS:∀ n∈S,1<=n) (Tset:Finset Z)
  {D:Z} (hD:0<=D) (a:V->O)
  (r:∀ j:Z->O,∑ n∈S,‖∑ t∈Tset,(n:O)^(-(I*(t:O)))*j t‖^2<=D*∑ t∈Tset,‖j t‖^2) :
  ∑ t∈Tset,‖∑ n∈S,a n*(n:O)^(-(1:O)-I*(t:O))‖^2 <=D*∑ n∈S,‖a n‖^2/(n:Z)^2:=by
 let b n:O:=a n/n;let e n (t:Z):O:=(n:O)^(-(I*(t:O)))
 have w:∀ t∈Tset,∑ n∈S,a n*(n:O)^(-(1:O)-I*(t:O))=∑ n∈S,e n t*b n:=fun t _ =>q2 rfl fun n hn=>by
   rw[show -(1:O)-I*(t:O)=-(1:O)+-(I*(t:O)) by ring,w3 _ _ (by exact_mod_cast (Nat.pos_iff_ne_zero.mp (hS n hn))),yY];dsimp[b,e];ring
 rw[q2 rfl fun t ht=>by rw[w t ht],
  show ∑ n∈S,‖a n‖^2/(n:Z)^2=∑ n∈S,‖b n‖^2 from
   q2 rfl fun n _=>by dsimp[b];rw[xm,kv,zo]]
 let l:=∑ t∈Tset,‖∑ n∈S,e n t*b n‖^2;have h:0<=l:=z7 fun _ _=>qq _;by_cases hZ0:l=0
 . change l<=_;rw[hZ0];exact zk hD (z7 fun _ _=>qq _)
 let j t:O:=conj (∑ n∈S,e n t*b n)
 have z:(l:O)=∑ n∈S,b n*∑ t∈Tset,e n t*j t:=by
  dsimp[l]
  rw[xA,q2 rfl fun t _=>show ((‖∑ n∈S,e n t*b n‖^2:Z):O)=(∑ n∈S,e n t*b n)*j t by
   dsimp[j];rw[mul_conj,normSq_eq_norm_sq]]
  simp_rw [ji];rw[z5];exact q2 rfl fun n _=>by rw[qc];exact q2 rfl fun _ _=>by ring
 have v:l<=∑ n∈S,‖b n‖*‖∑ t∈Tset,e n t*j t‖:=by
  rw[show l=‖(l:O)‖ by rw[norm_real,xb h],z]
  exact (qe _ _).trans (q4 fun n _=>by rw[q8])
 have h0:∑ t∈Tset,‖j t‖^2=l:=q2 rfl fun t _=>by dsimp[j];rw[norm_conj]
 have h1:=((xg h (z7 fun _ _=>by positivity)).mpr v).trans
  ((j8 S _ _).trans (q1 (h0 ▸ r j) (z7 fun _ _=>qq _)))
 nlinarith only[h1,h.lt_of_ne' hZ0]
lemma D9 {S:Finset V} (hS:∀ n∈S,1<=n) (w:V->Z)
  (Tset:Finset Z) {D:Z} (l:Z->O)
  (h3:∀ h∈Tset,∑ j∈Tset,‖∑ n∈S,(w n:O)*(n:O)^(I*((j-h:Z):O))‖<=D) :
  ∑ n∈S,w n*‖∑ t∈Tset,(n:O)^(-(I*(t:O)))*l t‖^2<=D*∑ t∈Tset,‖l t‖^2:=by
 let K (τ:Z):O:=∑ n∈S,(w n:O)*(n:O)^(I*(τ:O));have r (τ:Z):‖K (-τ)‖=‖K τ‖:=(by dsimp[K];rw[<- norm_conj,ki];exact QQ norm (q2 rfl fun n hn=>by rw[xV,conj_ofReal,c7 (hS n hn),neg_neg]))
 have hR:((∑ n∈S,w n*‖∑ t∈Tset,(n:O)^(-(I*(t:O)))*l t‖^2:Z):O) =∑ h∈Tset,∑ j∈Tset,l h*conj (l j)*K (j-h):=by
  have z n (hn:n∈S):((w n*‖∑ t∈Tset,(n:O)^(-(I*(t:O)))*l t‖^2:Z):O) =∑ h∈Tset,∑ j∈Tset,l h*conj (l j)*((w n:O)*(n:O)^(I*((j-h:Z):O))):=by
   rw[zu,<- normSq_eq_norm_sq,<- mul_conj,ki,x8,qc];refine q2 rfl fun h _=>?_;rw[qc];refine q2 rfl fun j _=>?_
   rw[xV,show -(I*(j:O))=I*((-j:Z):O) by push_cast;ring,c7 (hS n hn),neg_neg]
   have hm:(n:O)^(-(I*(h:O)))*(n:O)^(I*(j:O))=(n:O)^(I*((j-h:Z):O)):=(by rw[<- w3 _ _ (by exact_mod_cast (Nat.pos_iff_ne_zero.mp (hS n hn)))];congr 1;push_cast;ring)
   linear_combination ((w n:O)*l h*conj (l j))*hm
  rw[xA,q2 rfl z,z5];refine q2 rfl fun h _=>?_;rw[z5];exact q2 rfl fun j _=>(qc ..).symm
 refine (kW _).trans ?_;rw[<- xH,<- norm_real,hR]
 have h1:‖∑ h∈Tset,∑ j∈Tset,l h*conj (l j)*K (j-h)‖ <=∑ h∈Tset,∑ j∈Tset,((1/2:Z)*(‖l h‖^2*‖K (j-h)‖)+(1/2:Z)*(‖l j‖^2*‖K (j-h)‖)) := (qe _ _).trans (q4 fun h _=>(qe _ _).trans (q4 fun j _=>by
   rw[q8,q8,norm_conj];nlinarith only[qq (‖l h‖-‖l j‖),qy (K (j-h))]))
 have h0:∑ h∈Tset,∑ j∈Tset,‖l j‖^2*‖K (j-h)‖ =∑ h∈Tset,∑ j∈Tset,‖l h‖^2*‖K (j-h)‖:=by
  rw[z5];exact q2 rfl fun h _=>q2 rfl fun j _=>by
   rw[<- r (h-j),show -(h-j)=j-h by ring]
 have h2:∑ h∈Tset,‖l h‖^2*∑ j∈Tset,‖K (j-h)‖<=D*∑ t∈Tset,‖l t‖^2 := (q4 fun h v=>q1 (h3 h v) (qq _)).trans (by rw[<- ji,qv])
 simp_rw [qH,<- qc] at h1;rw[h0] at h1;simp_rw [<- qc] at h1;linarith
lemma r4 {Tset:Finset Z}
  (v:∀ j∈Tset,∀ l∈Tset,j ≠ l->1<=|j-l|)
  {j:Z} (h0:j∈Tset) {M:V}
  (hM:∀ l∈Tset,l ≠ j->z6 |l-j|<=M)
  {g:Z->Z} (h3:∀ x,1<=x->0<=g x) (w:∀ x y,1<=x->x<=y->g y<=g x) :
  ∑ l∈Tset.filter (· ≠ j),g |l-j|<=2*∑ k∈q6 1 M,g k:=by
 have h8 l (r:l∈Tset.filter (· ≠ j)):z6 |l-j|∈q6 1 M:=by
  rcases q5.mp r with ⟨h1,h2⟩;exact qb.mpr ⟨zT (by push_cast;exact v l h1 j h0 h2),hM l h1 h2⟩
 rw[<- qW h8,qc];refine q4 fun k hk=>?_
 have h9:(1:Z)<=k:=by exact_mod_cast (qb.mp hk).1
 let S:=(Tset.filter (· ≠ j)).filter (fun l=>z6 |l-j| = k)
 have h4:S.card<=2:=by
  have z (P:Z->Prop) [xu P] (h:∀ x∈S.filter P,∀ y∈S.filter P,|x-y| = abs (|x-j| - |y-j|)) :
    (S.filter P).card<=1:=by
   rw[card_le_one];intro x hx y hy;by_contra ha;have h6:=q5.mp (q5.mp hx).1;have h5:=q5.mp (q5.mp hy).1;have h7:=v x (q5.mp h6.1).1 y (q5.mp h5.1).1 ha
   have he:=h6.2 ▸ qT (zl (x-j));have hd:=h6.2 ▸ z9 |x-j|
   have hc:=h5.2 ▸ qT (zl (y-j));have hb:=h5.2 ▸ z9 |y-j|
   rw[h x hx y hy] at h7;linarith[abs_lt.mpr (show -(1:Z) < |x-j| - |y-j| /\ _ by constructor <;> linarith)]
  have h1:=z (j<=·) fun x hx y hy=>by
   rw[qz (vC.mpr (q5.mp hx).2),qz (vC.mpr (q5.mp hy).2)];congr 1;ring
  have h2:=z (¬ j<=·) fun x hx y hy=>by
   rw[yF (sub_neg.mpr (not_le.mp (q5.mp hx).2)),yF (sub_neg.mpr (not_le.mp (q5.mp hy).2)),<- yP (x-y)];congr 1;ring
  have:=card_filter_add_card_filter_not (s:=S) (p:=(j<=·));omega
 change ∑ l∈S,g |l-j|<=_;trans ∑ _∈S,g k
 . exact q4 fun l r=>w k |l-j| h9 ((q5.mp r).2 ▸ qT (zl _))
 . rw[qJ,qj];exact q3 (by exact_mod_cast h4) (h3 k h9)
lemma b5 (Tset:Finset Z)
  (r:∀ h∈Tset,∀ j∈Tset,h ≠ j->1<=|h-j|) (h:Z) (l:h∈Tset) :
  ∑ j∈Tset,(1:Z)/(1+(j-h)^2)<=5:=by
 rw[<- qY Tset (·=h),XY,zP l,ke]
 let M:=(Tset.image (fun j=>z6 |j-h|)).sup id+1
 have h1:=r4 r l (M:=M)
  (fun j v _=>(le_sup (f:=id) (mem_image_of_mem (fun j=>z6 |j-h|) v)).trans (wH _))
  (g:=fun x=>1/(1+x^2)) (fun _ _=>by positivity)
  (fun x y hx z=>qd (by positivity) (by nlinarith only[hx,z]))
 have h2:∑ k∈q6 1 M,(1:Z)/(1+(k:Z)^2)<=2:=by
  have w:∑ k∈kP 1 (M+1),(1:Z)/(1+(k:Z)^2)<=∑ k∈kP 1 (M+1),((2:Z)/k-2/((k+1:V):Z)) := q4 fun k hk=>by
    have h0:(1:Z)<=k:=by exact_mod_cast (kM.mp hk).1
    rw[Xw _ _ (by positivity) (by positivity),qo (by positivity) (by positivity)];push_cast;nlinarith only[h0]
  rw[DI (by omega) (fun k=>(2:Z)/k),xY,ZF] at w;exact w.trans (by linarith[show (0:Z)<=2/((M+1:V):Z) by positivity])
 simp only[vy] at h1
 rw[show (1:Z)/(1+(h-h)^2)=1 by norm_num];linarith
theorem e7 {M:V} {T:Z} (hM:2<=M) (hT:1<=T)
  (Tset:Finset Z) (r:∀ t∈Tset,|t|<=T)
  (z:∀ h∈Tset,∀ j∈Tset,h ≠ j->1<=|h-j|)
  (a:V->O) :
  ∑ t∈Tset,‖∑ m∈q6 M (2*M),a m*((m:O)^(-(1:O)-zK*(t:O)))‖^2 <=(1000*(M:Z)*(1+q0 (2*T+2))+200000*(Tset.card:Z)*qr T) *∑ m∈q6 M (2*M),‖a m‖^2/((m:Z)^2):=by
 have h4:0<=q0 (2*T+2):=z8 (by linarith)
 have w:(0:Z) < M:=by exact_mod_cast (by omega:0 < M)
 let D:=1000*(M:Z)*(1+q0 (2*T+2))+200000*(Tset.card:Z)*qr T;refine g9 (fun m hm=>by have:=(qb.mp hm).1;omega) Tset (by positivity) a fun η=>?_
 have hS:∀ m∈q6 M (2*M),1<=m:=fun m hm=>by have:=(qb.mp hm).1;omega
 suffices hrow:∀ h∈Tset,∑ j∈Tset,‖∑ m∈q6 M (2*M),((1:Z):O)*(m:O)^(I*((j-h:Z):O))‖<=D by
  simpa only [zb] using D9 hS (fun _=>1) Tset η hrow
 intro h v;simp only[Z3,zb];let K (τ:Z):O:=∑ m∈q6 M (2*M),(m:O)^(I*(τ:O));change ∑ j∈Tset,‖K (j-h)‖<=_
 rw[<- qY Tset (·=h),XY,zP v,ke]
 have h9:‖K (h-h)‖<=2*(M:Z):=calc
  ‖K (h-h)‖<=∑ _∈q6 M (2*M),(1:Z):=(qe _ _).trans (q4 fun m hm=>by
   rw[dy (hS m hm)];simp)
  _ <= 2*(M:Z):=by simp[qx];exact_mod_cast (by omega:2*M+1-M<=2*M)
 have hb j (l:j∈Tset.filter (· ≠ h)):‖K (j-h)‖<=200*(M:Z)/|j-h| + 200000*qr T:=by
  rcases q5.mp l with ⟨l,hf⟩;let τ:=j-h;have h6:1<=|τ|:=z j l h v hf;by_cases hle:|τ|<=(M:Z)/4
  . linarith[e4 hM h6 hle,show (0:Z)<=200000*qr T by positivity]
  .
   push Not at hle
   have h5:|τ|<=2*T:=(ZG j h).trans (by linarith[r j l,r h v])
   have hv:=Dy (A:=M) (B:=2*M) (α:=0) (τ:=τ)
    (by omega) (by omega) (by omega) zf (by norm_num) (abs_pos.mp (by linarith))
   dsimp only at hv;simp only[xL,xF] at hv;let q:=|τ| / (50*π*(M:Z)^2)
   have h1:((2*M-M+1:V):Z)*qr q<=qr T:=by
    have h7:q<=(qr T/(5*M))^2:=by
     dsimp[q];rw[kv,sq_sqrt (by linarith),qo (by positivity) (by positivity)]
     nlinarith only[h5,pi_gt_three,qq (M:Z),show 0<=T*(M:Z)^2 by positivity]
    have hL:((2*M-M+1:V):Z)<=2*(M:Z):=by exact_mod_cast (by omega:2*M-M+1<=2*M)
    have hd:qr q<=qr T/(5*M):=(zJ h7).trans (ql (v3 (by positivity)))
    calc _ <= (2*(M:Z))*(qr T/(5*M)):=by gcongr
      _ = (2/5)*qr T:=by field_simp[w.ne']
      _ <= qr T:=by linarith[zC T]
   have h2:1/qr q<=100*qr T:=by
    have hg:(M:Z)^2<=32*T*|τ|:=by nlinarith only[hle,h5,w]
    have h8:(1/(100*qr T))^2<=q:=(by dsimp[q];rw[kv,zM,sq_sqrt (by linarith),qo (by positivity) (by positivity)];nlinarith only[pi_lt_four,hg,hT,h6]);have hd:=(ql (v3 (by positivity)).symm).trans (zJ h8);rw[qn (sqrt_pos.mpr (by dsimp[q];positivity))]
    have:=q1 hd (by positivity:0<=100*qr T)
    rw[kS (by positivity)] at this;linarith
   have h3:=hv.trans (q1 (qL h1 h2) (by norm_num))
   nlinarith only[h3,show (0:Z)<=200*(M:Z)/|τ| by positivity,zC T]
 have hc:∑ j∈Tset.filter (· ≠ h),(1:Z)/|j-h|<=2*(1+q0 (2*T+2)):=by
  let Kn:=z6 (2*T)+1
  have h1:=r4 z v (M:=Kn) (fun j l _ =>(xB ((ZG j h).trans (by linarith[r j l,r h v]))).trans (wH _))
   (g:=fun x=>1/x) (fun _ _=>by positivity) (fun _ _ hx he=>qd (by linarith) he)
  have h2:=DL Kn (by dsimp[Kn];omega)
  have h3:q0 (Kn:Z)<=q0 (2*T+2) := qM (by exact_mod_cast (by dsimp[Kn];omega:0 < Kn))
    (by dsimp[Kn];push_cast;linarith[qT (by linarith:(0:Z)<=2*T)])
  linarith
 have h0:∑ j∈Tset.filter (· ≠ h),‖K (j-h)‖ <=400*(M:Z)*(1+q0 (2*T+2))+200000*(Tset.card:Z)*qr T:=by
  have ha:((Tset.filter (· ≠ h)).card:Z)<=Tset.card:=by exact_mod_cast card_filter_le _ _
  have h1:=q4 hb
  simp_rw [qH,qE,<- qc,qJ,qj,<- zL] at h1
  nlinarith only[h1,hc,ha,w,zC T]
 nlinarith only[h9,h0,w,h4]
set_option maxHeartbeats 400000 in
theorem a4 {E:Z} (hE:1<=E) {Y Bhi z:V} {T:Z}
  (hY:16<=Y) (fb:Y<=Bhi) (fs:Bhi<=2*Y)
  (fh:2<=z) (gz:8*z^2<=Y) (hT:1<=T)
  (fo:2*T<=((Y:Z)/(2*(z:Z)^2))^E)
  (Tset:Finset Z) (hy:∀ t∈Tset,|t|<=T)
  (gf:∀ hc∈Tset,∀ h9∈Tset,hc ≠ h9->1<=|hc-h9|)
  (a:V->O) :
  let k0:V:=zX E+2;let h3:Z:=64*(5:Z)^k0*(4*(xs k0:Z)+40*(5:Z)^k0)
  ∑ t∈Tset,‖∑ p∈(q6 Y Bhi).filter qh,a p*((p:O)^(-(1:O)-zK*(t:O)))‖^2 <=(1000*(Y:Z)/q0 z +200*(Tset.card:Z)*(z:Z)^2*(Y:Z)^((1:Z)/4) +10*h3*(Tset.card:Z)*(z:Z)^2*(Y:Z)^(1-(1:Z)/((2^k0:V):Z))) *∑ p∈(q6 Y Bhi).filter qh,‖a p‖^2/((p:Z)^2):=by
 intro k0 h3;have _:=And.intro fb hT;clear fb hT;let gj:=(q6 Y Bhi).filter qh;have gn:0 < q0 z:=jj (by exact_mod_cast (by omega:1 < z))
 have g2:(0:Z) < Y:=by exact_mod_cast (by omega:0 < Y)
 have ff:(0:Z) < z:=by exact_mod_cast (by omega:0 < z)
 have hi:1<=z:=by omega
 let e0:Z:=1-(1:Z)/((2^k0:V):Z);let D:=1000*(Y:Z)/q0 z+200*(Tset.card:Z)*(z:Z)^2*(Y:Z)^((1:Z)/4) +10*h3*(Tset.card:Z)*(z:Z)^2*(Y:Z)^e0;refine g9 (fun p hp=>(q5.mp hp).2.one_le) Tset (by dsimp[D,h3];positivity) a fun η=>?_;let K1:=zX ((Y:Z)/2)
 have fr:(16:Z)<=Y:=by exact_mod_cast hY
 have fd:1<=K1:=by exact_mod_cast ((by linarith:(1:Z)<=(Y:Z)/2).trans (zB _))
 have fc:K1<=Y:=by exact_mod_cast (by linarith[(zE (by positivity:(0:Z)<=(Y:Z)/2)).le]:(K1:Z)<=Y)
 let L:=Y-K1+1
 have hw:(0:Z) < L:=by exact_mod_cast (by dsimp[L];omega:0 < L)
 let wY (n:V):Z:=(L:Z)⁻¹*∑ k∈q6 K1 Y,if k<=n /\ n<=3*Y-k then 1 else 0;let Pz:=(q6 1 z).filter qh;let w:=d6 Pz z;let he:=dd Pz z;let Ak l k:=(k+l-1)/l;let Bk l k:=(3*Y-k)/l;let e (n:V) (τ:Z):O:=(n:O)^(I*(τ:O));let Wf (τ:Z) (F:V->V->V->O):O := ∑ j∈w,∑ r∈w,((he j*he r:Z):O)*e (j.lcm r) τ*((L:O)⁻¹*∑ k∈q6 K1 Y,F j r k);let hf (τ:Z):=Wf τ fun j r k=>∑ m∈q6 (Ak (j.lcm r) k) (Bk (j.lcm r) k),e m τ
 have fe:(w.card:Z)<=z:=by exact_mod_cast (z4 (xi _ _)).trans (by simp)
 have hb j (h8:j∈w) r (h7:r∈w) :
   let l:=j.lcm r;1<=l /\ l<=z^2 /\ 8*l<=Y /\ |he j*he r|<=1:=by
  have h1:=d2.mp h8;have h2:=d2.mp h7
  have fa:j.lcm r<=z^2:=(qZ (xc h1.1 h2.1)
   (Nat.lcm_dvd (vj _ _) (dvd_mul_left _ _))).trans (by nlinarith only[h1.2.1,h2.2.1])
  refine ⟨jY (Q3 (by omega) (by omega)),fa,by nlinarith only[fa,gz],?_⟩
  rw[k6];nlinarith only[dx Pz hi j,dx Pz hi r,zl (he j),zl (he r)]
 have ga {l k} (hq:1<=l) (h8l:8*l<=Y) (hk:k∈q6 K1 Y) :
   k<=l*Ak l k /\ 2<=Ak l k /\ Ak l k<=Bk l k /\ Bk l k<=6*Ak l k:=by
  rcases qb.mp hk with ⟨gc,gs⟩
  have fq:Y<=2*k:=by exact_mod_cast (by linarith[(zB _).trans (by exact_mod_cast gc:(K1:Z)<=k)]:(Y:Z)<=2*k)
  have gi:k<=l*Ak l k:=by dsimp[Ak];have:=x7 (k+l-1) hq;have:=qN (k+l-1) l;omega
  have h6:l*Bk l k<=l*(6*Ak l k):=by
   have:=(jQ (3*Y-k) l).trans (ws _ _);have:=zV 6 gi
   have:6*(l*Ak l k)=l*(6*Ak l k):=by ring
   dsimp[Bk];omega
  exact ⟨gi,(qF hq).mpr (by omega),xJ (by omega),Nat.le_of_mul_le_mul_left h6 hq⟩
 have hg (τ B:Z) (F:V->V->V->O) (hB:0<=B)
   (hF:∀ j∈w,∀ r∈w,∀ k∈q6 K1 Y,‖F j r k‖<=B):‖Wf τ F‖<=(z:Z)^2*B:=calc
  _ <= ∑ j∈w,∑ r∈w,B:=(qe _ _).trans (q4 fun j h8=>(qe _ _).trans (q4 fun r h7=>by
    have hp:=hb j h8 r h7
    rw[q8,q8,norm_real,xH,show ‖e (j.lcm r) τ‖=1 by rw[dy hp.1];simp,zc,q8,wL,zo]
    have vi:=(qe _ _).trans (q4 (hF j h8 r h7))
    simp only[qJ,qj,qx,show Y+1-K1=L by dsimp[L];omega] at vi
    have gw:(L:Z)⁻¹*‖∑ k∈q6 K1 Y,F j r k‖<=B := (q1 vi (by positivity)).trans (ql (by field_simp[hw.ne']))
    exact (qK hp.2.2.2 gw (by positivity) jJ).trans (by rw[zb])))
  _ = (w.card:Z)^2*B:=by simp[sq,zr]
  _ <= (z:Z)^2*B:=by gcongr
 have gd:∑ p∈gj,‖∑ t∈Tset,(p:O)^(-(I*(t:O)))*η t‖^2 <=∑ n∈q6 1 (3*Y),(wY n*(∑ d∈w.filter (· ∣ n),he d)^2) *‖∑ t∈Tset,(n:O)^(-(I*(t:O)))*η t‖^2:=by
  refine (q2 rfl fun p hp=>?_).trans_le (q9
   (fun p hp=>by simp only[gj,q5,qb] at hp ⊢;omega) fun n _ _ =>
   zk (zk (zk (inv_nonneg.mpr hw.le) (z7 fun _ _=>by split_ifs <;> norm_num)) (qq _)) (qq _))
  have gm:=qb.mp (q5.mp hp).1;have fk:=(q5.mp hp).2
  have fi:wY p=1:=by
   dsimp[wY];rw[q2 rfl fun k hk=>by rcases qb.mp hk with ⟨_,_⟩;rw[zP ⟨by omega,by omega⟩],qJ,qj,zc,qx,show Y+1-K1=L by dsimp[L];omega,inv_mul_cancel₀ hw.ne']
  have go:w.filter (· ∣ p)={1}:=by
   ext d;simp only[q5,vm];refine ⟨fun ⟨hd,fn⟩=>?_,fun h=>h ▸ ⟨dG Pz hi,one_dvd p⟩⟩;rcases fk.eq_one_or_self_of_dvd d fn with rfl | rfl
   . rfl
   . nlinarith only[gm.1,(d2.mp hd).2.1,gz,fh]
  rw[fi,go,ke];dsimp[he];rw[b2 Pz hi];ring
 have gr (τ:Z):∑ n∈q6 1 (3*Y),((wY n*(∑ d∈w.filter (· ∣ n),he d)^2:Z):O)*(n:O)^(I*(τ:O))=hf τ:=by
  have fj n:(((∑ d∈w.filter (· ∣ n),he d)^2:Z):O) =∑ j∈w,∑ r∈w,if j.lcm r ∣ n then ((he j*he r:Z):O) else 0:=by
   rw[sq,x8,xA];simp_rw [qG,xA];refine q2 rfl fun j _=>?_;by_cases h:j ∣ n
   . simp only[h,↓kU,Q4,QP];exact q2 rfl fun _ _=>by split_ifs <;> simp
   . simp[h,Q4]
  calc _ = ∑ n∈q6 1 (3*Y),∑ j∈w,∑ r∈w,
          if j.lcm r ∣ n then ((he j*he r:Z):O)*(wY n:O)*e n τ else 0 :=
        q2 rfl fun n _=>by
          rw[zu,fj n,qc,ji];refine q2 rfl fun _ _=>?_;rw[qc,ji]
          exact q2 rfl fun _ _=>by split_ifs <;> [ring;simp]
    _ = hf τ:=by
        rw[z5];refine q2 rfl fun j h8=>?_;rw[z5];refine q2 rfl fun r h7=>?_;have hq:=(hb j h8 r h7).1;set l:=j.lcm r
        rw[<- qG,show ∑ n∈(q6 1 (3*Y)).filter (l ∣ ·),((he j*he r:Z):O)*(wY n:O)*e n τ =
            ∑ n∈(q6 1 (3*Y)).filter (l ∣ ·),∑ k∈q6 K1 Y,
              if k<=n /\ n<=3*Y-k then ((he j*he r:Z):O)*(L:O)⁻¹*e n τ else 0 from
          q2 rfl fun n _=>by dsimp[wY];push_cast;rw[qc,qc,ji];exact q2 rfl fun _ _=>by split_ifs <;> simp[zr]]
        rw[z5,qc,qc];refine q2 rfl fun k hk=>?_;rcases qb.mp hk with ⟨gc,gs⟩;rw[<- qG,qc,qc]
        exact j3 (·/l) (l*·)
          (fun n hn=>by
                          simp only[q5,qb,Ak,Bk] at hn ⊢;have:=qm hn.1.2
                          exact ⟨(jS hq).mpr (by omega),(qF hq).mpr (by rw[qv];omega)⟩)
          (fun m hm=>by
                          simp only[qb,q5,Ak,Bk] at hm ⊢
                          have:=(jS hq).mp hm.1;have h2:=(qF hq).mp hm.2;rw[qv] at h2
                          exact ⟨⟨⟨by omega,by omega⟩,vj l m⟩,by omega,by omega⟩)
          (fun n hn=>qm (q5.mp (q5.mp hn).1).2)
          (fun m _=>zZ m hq)
          (fun n hn=>by
            have gp:e n τ=e l τ*e (n/l) τ:=by
              dsimp[e];conv_lhs=>rw[<- qm (q5.mp (q5.mp hn).1).2]
              rw[jo];exact mul_cpow_ofReal_nonneg (q7 l) (q7 _) _
            rw[gp];ring)
 have k2 (τ:Z) (hτ:|τ|<=(5*(Y:Z))^((1:Z)/4)) :
   ‖hf τ‖<=(200*(Y:Z)/q0 z)*(1/(1+τ^2))+200*(z:Z)^2*(Y:Z)^((1:Z)/4):=by
  let c:O:=1+I*(τ:O);let fC (x:Z):O:=(x:O)^c
  have gq:c ≠ 0:=fun h=>by simpa[c] using xS Complex.re h
  let h0:O:=((1/da Pz z:Z):O)*n4 Y τ;let ht l k:O:=(fC (((3*Y-k:V):Z)/l)-fC ((k:Z)/l))/c;have gx:1<=(Y:Z)^((1:Z)/4):=one_le_rpow (by linarith) (by norm_num)
  have gu:|τ|<=2*(Y:Z)^((1:Z)/4):=by
   have h5:(5:Z)^((1:Z)/4)<=2:=(zs (by norm_num) (by norm_num:(5:Z)<=16) (by norm_num)).trans
    (ql (by rw[show (16:Z)=(2:Z)^(4:V) by norm_num,<- qS,<- zA (by norm_num)];norm_num))
   rw[mul_rpow (by norm_num) g2.le] at hτ;exact hτ.trans (by gcongr)
  have k1:h0=Wf τ fun j r k=>ht (j.lcm r) k:=by
   dsimp[h0,n4,Wf];rw[<- Dj Pz hi,xA,ji];refine q2 rfl fun j h8=>?_;rw[xA,ji];refine q2 rfl fun r h7=>?_;let l:=j.lcm r
   have ha:(0:Z) < l:=by exact_mod_cast (hb j h8 r h7).1
   have hr:(l:O) ≠ 0:=by exact_mod_cast ha.ne'
   have hh:e l τ ≠ 0:=by dsimp[e];rw[zI hr];exact Complex.exp_ne_zero _
   have hj (u:V):fC ((u:Z)/l)=(u:O)^c/((l:O)*e l τ):=by
    have gh:=mul_cpow_ofReal_nonneg (zQ (q7 u) ha.le) ha.le c
    rw[<- zu,wt _ ha.ne',xF,xF,
     show c=1+I*(τ:O) from rfl,w3 _ _ hr,cpow_one] at gh
    exact eq_div_of_mul_eq (jd hr hh) gh.symm
   rw[show ∑ k∈q6 K1 Y,ht l k=((l:O)*e l τ)⁻¹ *∑ k∈q6 K1 Y,((((3*Y-k:V):O)^c-(k:O)^c)/c) by
    rw[qc];exact q2 rfl fun k _=>by dsimp[ht];rw[hj (3*Y-k),hj k];ring]
   dsimp[he,K1,L,l,c,e] at hr hh ⊢;push_cast;field_simp[hr,hh]
  have gg:‖h0‖<=(200*(Y:Z)/q0 z)*(1/(1+τ^2))+100:=by
   have gy:0<=1/da Pz z:=zQ jJ (Dc Pz hi).le;dsimp[h0];rw[q8,norm_real,xb gy];have fv:=qd gn (D5 hi);have fu:=xR (f5 Pz hi) (Dc Pz hi).le
   calc _ <= (1/da Pz z)*(200*(Y:Z)/(1+τ^2)+50):=by gcongr;exact r5 hY τ
     _ <= (1/q0 z)*(200*(Y:Z)/(1+τ^2))+1*50:=by rw[mul_add];gcongr
     _ <= _:=by linarith[show (1/q0 z)*(200*(Y:Z)/(1+τ^2))=(200*(Y:Z)/q0 z)*(1/(1+τ^2)) by ring]
  have gk:‖hf τ-h0‖<=20*(z:Z)^2*(Y:Z)^((1:Z)/4):=by
   rw[k1];dsimp[hf,Wf];simp_rw [<- xe,<- QB,<- xe];refine (hg τ (20*(Y:Z)^((1:Z)/4)) _ (by positivity) fun j h8 r h7 k hk=>?_).trans (ql (by ring));have hp:=hb j h8 r h7;dsimp only at hp;have hu:=ga hp.1 hp.2.2.1 hk;set l:=j.lcm r
   have ha:(0:Z) < l:=by exact_mod_cast hp.1
   rcases qb.mp hk with ⟨gc,gs⟩;have fm:=DY (by omega) hu.2.2.1 hu.2.2.2 τ
   have hl u v (h1:u<=l*v+l) (h2:l*v<=u+l):|(v:Z)-(u:Z)/l|<=1:=by
    have:(u:Z)<=l*v+l:=by exact_mod_cast h1
    have:(l:Z)*v<=u+l:=by exact_mod_cast h2
    rw[show (v:Z)-(u:Z)/l=((l:Z)*v-u)/l by field_simp[ha.ne'],QE,xK ha,zR ha,abs_le];constructor <;> linarith
   have ku:=hl k (Ak l k) (by omega) ((jQ (k+l-1) l).trans (by omega))
   have ks:=hl (3*Y-k) (Bk l k)
    (by dsimp[Bk];have:=x7 (3*Y-k) hp.1;have:=qN (3*Y-k) l;omega)
    ((jQ (3*Y-k) l).trans (by omega))
   have g1:=D3 (xX.mpr (by omega:0 < Ak l k)) (k5 (xX.mpr (by omega:0 < k)) ha) τ;have vw:=D3 (xX.mpr (by omega:0 < Bk l k)) (k5 (xX.mpr (by omega:0 < 3*Y-k)) ha) τ;change ‖fC (Ak l k)-fC ((k:Z)/l)‖<=‖c‖*_ at g1;change ‖fC (Bk l k)-fC (((3*Y-k:V):Z)/l)‖<=‖c‖*_ at vw
   have hx:‖(fC (Bk l k)-fC (Ak l k))/c-ht l k‖<=2:=by
    dsimp[ht];rw[<- Qz,xm,qn (norm_pos_iff.mpr gq),
     show fC (Bk l k)-fC (Ak l k)-(fC (((3*Y-k:V):Z)/l)-fC ((k:Z)/l)) =(fC (Bk l k)-fC (((3*Y-k:V):Z)/l))-(fC (Ak l k)-fC ((k:Z)/l)) by ring]
    exact (xT _ _).trans (by nlinarith only[g1,vw,ku,ks,qy c])
   simp only[fC,xF] at hx;rw[<- sub_add_sub_cancel _ (((Bk l k:O)^c-(Ak l k:O)^c)/c)];exact ((qU _ _).trans (qL fm hx)).trans (by linarith)
  have ft:(100:Z)<=100*(z:Z)^2*(Y:Z)^((1:Z)/4):=(by nlinarith only[zv (by exact_mod_cast hi:(1:Z)<=z) (n:=2),gx])
  rw[show hf τ=h0+(hf τ-h0) by ring]
  linarith[qU h0 (hf τ-h0),show 0<=(z:Z)^2*(Y:Z)^((1:Z)/4) by positivity]
 have ka (τ:Z) (hτlo:(5*(Y:Z))^((1:Z)/4) < |τ|) (hτhi:|τ|<=2*T) :
   ‖hf τ‖<=10*h3*(z:Z)^2*(Y:Z)^e0:=by
  have kb:0<=e0:=by
   have:(1:Z)<=((2^k0:V):Z):=by exact_mod_cast J8 k0 2 (by norm_num)
   dsimp[e0];linarith[xR this (by positivity)]
  have gb (A' B':V) (hA2:2<=A') (hAlo:(Y:Z)/(2*(z:Z)^2)<=A') (hAhi:(A':Z)<=5*Y) (hAB':A'<=B') (hB4:B'<=4*A') :
    ‖∑ m∈q6 A' B',e m τ‖<=5*h3*(Y:Z)^e0:=by
   have hv:=dV hE hA2 hAB' hB4 (α:=0) zf (by norm_num)
    ((zs (q7 A') hAhi (by norm_num)).trans hτlo.le)
    ((hτhi.trans fo).trans (zs (by positivity) hAlo (by linarith)))
   simp only[xL,xF] at hv;change _<=h3*(A':Z)^e0 at hv
   have gv:(A':Z)^e0<=5*(Y:Z)^e0:=(zs (q7 A') hAhi kb).trans <| by
    rw[mul_rpow (by norm_num) g2.le]
    have:=ds (x:=5) (y:=e0) (by norm_num) (by dsimp[e0];linarith[show (0:Z)<=1/((2^k0:V):Z) by positivity])
    gcongr
   exact hv.trans ((q1 gv (by dsimp[h3];positivity)).trans (ql (by ring)))
  refine (hg τ (10*h3*(Y:Z)^e0) _ (by dsimp[h3];positivity) fun j h8 r h7 k hk=>?_).trans (ql (by ring));have hp:=hb j h8 r h7;dsimp only at hp;have hu:=ga hp.1 hp.2.2.1 hk;set l:=j.lcm r;rcases qb.mp hk with ⟨gc,gs⟩
  have ho:(Y:Z)/(2*(z:Z)^2)<=Ak l k:=by
   have h2:(Y:Z)/2<=k:=(zB _).trans (by exact_mod_cast gc)
   have fp:(k:Z)<=(l:Z)*(Ak l k:Z):=by exact_mod_cast hu.1
   have fl:(l:Z)<=(z:Z)^2:=by exact_mod_cast hp.2.1
   rw[qn (by positivity)];nlinarith only[h2,fp,fl,q7 (α:=Z) (Ak l k)]
  have fg:Bk l k<=3*Y:=(je _ _).trans (by omega)
  have hz:(Ak l k:Z)<=5*Y:=by exact_mod_cast (hu.2.2.1.trans (by omega:Bk l k<=5*Y))
  by_cases h4:Bk l k<=4*Ak l k
  . linarith[gb _ _ hu.2.1 ho hz hu.2.2.1 h4,show 0<=h3*(Y:Z)^e0 by dsimp[h3];positivity]
  .
   push Not at h4
   rw[show q6 (Ak l k) (Bk l k)=q6 (Ak l k) (4*Ak l k) ∪ q6 (4*Ak l k+1) (Bk l k) by
     ext;simp only[qb,jG];omega,
    vt (Zi.mpr fun _ h1 h2=>by simp only[qb] at h1 h2;omega)]
   have h1:=gb (Ak l k) (4*Ak l k) hu.2.1 ho hz (by omega) zf
   have h2:=gb (4*Ak l k+1) (Bk l k) (by omega) (ho.trans (by push_cast;linarith))
    (by exact_mod_cast (by omega:4*Ak l k+1<=5*Y)) (by omega) (by omega)
   exact (qU _ _).trans (by linarith)
 refine gd.trans (D9 (fun n hn=>(qb.mp hn).1) _ Tset η fun hc vd=>?_)
 simp_rw [gr]
 calc ∑ h9∈Tset,‖hf (h9-hc)‖
     <= ∑ h9∈Tset,((200*(Y:Z)/q0 z)*(1/(1+(h9-hc)^2)) +
         200*(z:Z)^2*(Y:Z)^((1:Z)/4)+10*h3*(z:Z)^2*(Y:Z)^e0) :=
       q4 fun h9 gl=>by
         by_cases hsm:|h9-hc|<=(5*(Y:Z))^((1:Z)/4)
         · linarith[k2 (h9-hc) hsm,show 0<=10*h3*(z:Z)^2*(Y:Z)^e0 by dsimp[h3];positivity]
         · push Not at hsm
           have:=ka (h9-hc) hsm ((ZG h9 hc).trans (by linarith[hy h9 gl,hy hc vd]))
           have:0<=(200*(Y:Z)/q0 z)*(1/(1+(h9-hc)^2)):=by positivity
           have:0<=200*(z:Z)^2*(Y:Z)^((1:Z)/4):=by positivity
           linarith
   _ = (200*(Y:Z)/q0 z)*(∑ h9∈Tset,(1:Z)/(1+(h9-hc)^2)) +
       200*(Tset.card:Z)*(z:Z)^2*(Y:Z)^((1:Z)/4) +
       10*h3*(Tset.card:Z)*(z:Z)^2*(Y:Z)^e0:=by
       simp_rw [qH,<- qc,qJ,qj];ring
   _ <= D:=by
       have:=q1 (b5 Tset gf hc vd)
         (show 0<=200*(Y:Z)/q0 z by positivity)
       dsimp[D];linarith[show 200*(Y:Z)/q0 z*5=1000*Y/q0 z by ring]
end
section
open scoped BigOperators
open Finset Real Complex MeasureTheory
lemma m8 {E:Type*} [wQ E] [Ql Z E] {f:Z->E} {a b:Z}
 (h:Continuous f:=by fun_prop):zD f volume a b:=h.intervalIntegrable a b
lemma c3 (a b:V) (z:O) :
  ((a*b:V):O)^z=(a:O)^z*(b:O)^z:=by
 rw[jo]
 simpa only [xF] using mul_cpow_ofReal_nonneg (q7 a) (q7 b) z
lemma Dh (k:V) (hk:1<=k) (t:Z) :
  (k:O)^(-(I*(t:O)))=qO (I*((-q0 k*t:Z):O)):=by
 have h:(0:Z) < k:=by exact_mod_cast hk
 rw[show (k:O)=((k:Z):O) by norm_cast,zI (by exact_mod_cast h.ne'), <- vG h.le];congr 1;push_cast;ring
lemma o1 {T:Z} (hT:0 < T) (h:Z) :
  ∫ t in (-2*T)..(2*T),(((1 - |t| / (2*T):Z):O)*qO (I*((h*t:Z):O))) =
   if h=0 then (2*T:O) else (((1-jZ (2*T*h))/(T*h^2):Z):O):=by
 have j:0 < 2*T:=by linarith
 let w (t:Z):=1-t/(2*T);let r (t:Z):O:=((w |t|:Z):O)*qO (I*((h*t:Z):O));let l (s t:Z):O:=((w t:Z):O)*qO (I*((s*t:Z):O));change ∫ t in (-2*T)..(2*T),r t=_
 rw[<- kY (b:=0) m8 m8,
  show ∫ t in (-2*T)..0,r t=∫ t in (0:Z)..(2*T),l (-h) t by
   have z:=XQ (a:=(0:Z)) (b:=2*T) (f:=r);rw[Xn,<- ZC] at z;rw[<- z]
   exact kl fun t ht=>by
    rw[jP j.le] at ht;dsimp[r,l];rw[yP,qz ht.1];congr 3;push_cast;ring,
  show ∫ t in (0:Z)..(2*T),r t=∫ t in (0:Z)..(2*T),l h t from
   kl fun t ht=>by rw[jP j.le] at ht;dsimp[r,l];rw[qz ht.1],
  <- jA m8 m8,
  show ∫ t in (0:Z)..(2*T),(l (-h) t+l h t) =((∫ t in (0:Z)..(2*T),2*w t*jZ (h*t):Z):O) by
   rw[<- x6]
   exact kl fun t _=>by
    dsimp[l];rw[qv I,qv I,exp_mul_I,exp_mul_I, <- J3,<- Z2,<- J3,<- Z2,ZC,Je,Real.sin_neg];push_cast;ring]
 split_ifs with hξ
 .
  subst hξ
  have v:∀ t∈wr (0:Z) (2*T),HasDerivAt (fun x:Z=>2*x-x^2/(2*T)) (2*w t*jZ (0*t)) t:=fun t _ =>(((hasDerivAt_id t).const_mul 2).sub ((hasDerivAt_pow 2 t).div_const (2*T))).congr_deriv (by
    dsimp[w];rw[vr,Real.cos_zero,zc];field_simp[j.ne'])
  rw[zg v m8,
   show 2*(2*T)-(2*T)^2/(2*T)-(2*0-0^2/(2*T))=2*T by field_simp[j.ne'];ring];push_cast;rfl
 .
  congr 1;let F (x:Z):=2*w x*(jD (h*x)/h)-jZ (h*x)/(T*h^2)
  have v:∀ t∈wr (0:Z) (2*T),HasDerivAt F (2*w t*jZ (h*t)) t:=fun t _ =>((((((hasDerivAt_id t).div_const (2*T)).const_sub 1).const_mul 2).mul
    (((Real.hasDerivAt_sin (h*t)).comp t ((hasDerivAt_id t).const_mul h)).div_const h)).sub
    (((Real.hasDerivAt_cos (h*t)).comp t ((hasDerivAt_id t).const_mul h)).div_const (T*h^2))).congr_deriv
    (by dsimp[w];field_simp[hT.ne',hξ];ring)
  rw[zg v m8];simp[F,w,Xq j.ne',qv h (2*T)];field_simp[hT.ne',hξ];ring
lemma g3 {T:Z} (hT:0 < T) (h:Z) :
  let w:Z:=if h=0 then 2*T else (1-jZ (2*T*h))/(T*h^2)
  0<=w /\ w<=2*T /\ (h ≠ 0->w<=2/(T*h^2)):=by
 intro w;dsimp[w];by_cases hξ:h=0
 . subst hξ;simp[hT.le]
 .
  rw[zi hξ]
  have j:1-jZ (2*T*h)=2*jD (T*h)^2:=by
   rw[show 2*T*h=2*(T*h) by ring,Real.cos_two_mul'];linarith[QK (T*h)]
  have l:jD (T*h)^2<=(T*h)^2:=(by rw[<- vy (jD _),<- vy (T*h)];exact (xg (zl _) (zl _)).mpr abs_sin_le_abs);refine ⟨zQ (by linarith[cos_le_one (2*T*h)]) (by positivity),?_,fun _ =>qf (by linarith[neg_one_le_cos (2*T*h)]) (by positivity)⟩;rw[j,qn (by positivity)];nlinarith only[l]
lemma s3 {m n N:V} (h0:1<=m) (z:1<=n) (h1:m<=N) (w:n<=N) :
  |(n:Z)-m| / N<=|q0 ((n:Z)/m)|:=by
 wlog hmn:m<=n generalizing m n
 .
  have h:=this z h0 w h1 (by omega)
  rwa[yW,show q0 ((m:Z)/n)=-q0 ((n:Z)/m) by rw[<- QC,yp],yP] at h
 have l:(0:Z) < m:=by exact_mod_cast h0
 have j:(0:Z) < n:=by exact_mod_cast z
 have v:=z3 (k5 l j)
 rw[show q0 ((m:Z)/n)=-q0 ((n:Z)/m) by rw[<- QC,yp]] at v
 have h2:((n:Z)-m)/n<=q0 ((n:Z)/m):=by linarith[show 1-(m:Z)/n=((n:Z)-m)/n by field_simp[j.ne']]
 have r:(m:Z)<=n:=by exact_mod_cast hmn
 rw[qz (by linarith),qz (z8 ((XT l).mpr r))];exact (qp (by linarith) j (by exact_mod_cast w)).trans h2
lemma DW (d0 N:V) :
  ∑ d∈q6 (d0+1) N,(1:Z)/(d:Z)^2<=2/((d0+1:V):Z):=by
 by_cases h:N < d0+1
 . rw[js (by omega)];simp;positivity
 push Not at h;let a:Z:=((d0+1:V):Z)
 have j:∀ k,d0+1<=k->∑ d∈q6 (d0+1) k,(1:Z)/(d:Z)^2<=2/a-1/k:=by
  intro k hk;induction k,hk using zY with
  | base =>
   simp only[Icc_self,ke]
   have v:1<=a:=by dsimp[a];exact_mod_cast (show 1<=d0+1 by omega)
   linarith[qd (by linarith:0 < a) (by nlinarith only[v]:a<=a^2),show 2/a-1/a=1/a by ring]
  | succ k hk ih =>
   rw[jX (by omega)]
   have r:(1:Z)<=k:=by exact_mod_cast (show 1<=k by omega)
   have l:(1:Z)/((k+1:V):Z)^2<=1/(k:Z)-1/((k+1:V):Z):=(by push_cast;rw[Xw _ _ (by linarith) (by linarith),qo (by positivity) (by positivity)];nlinarith only[r]);linarith
 linarith[j N h,show (0:Z)<=1/(N:Z) by positivity]
lemma l0 {N:V} {T:Z} (hN:1<=N) (hT:0 < T) (a:V->O) :
  ∫ t in (-T)..T,‖∑ n∈q6 1 N,a n*((n:O)^(-(I*(t:O))))‖^2 <=(4*T+24*(N:Z))*∑ n∈q6 1 N,‖a n‖^2:=by
 let S:=q6 1 N;let K (t:Z):=1 - |t| / (2*T);let L (m n:V):=q0 ((n:Z)/m);let e (r:Z):O:=qO (I*(r:O));let P (t:Z):O:=∑ n∈S,a n*((n:O)^(-(I*(t:O))))
 have h6:Continuous P:=kr _ fun n hn=>Continuous.mul jW <| by
  rw[show (fun t:Z=>(n:O)^(-(I*(t:O))))=fun t=>e (-q0 n*t) from funext (Dh n (qb.mp hn).1)];fun_prop
 have z:∀ t∈xa (-2*T) (2*T),0<=K t*‖P t‖^2:=fun t ht =>zk (by have:=(zR (by linarith:0 < 2*T)).mpr (abs_le.mpr ⟨by linarith[ht.1],ht.2⟩);dsimp[K];linarith) (qq _)
 have hf:∫ t in (-T)..T,‖P t‖^2<=2*∫ t in (-2*T)..(2*T),K t*‖P t‖^2 :=
  calc _ <= ∫ t in (-T)..T,2*(K t*‖P t‖^2):=ja (by linarith) m8 m8 fun t ht=>by
          have hw:|t| / (2*T)<=1/2:=(qo (by linarith) (by norm_num)).mpr (by linarith[abs_le.mpr ht]);dsimp[K];nlinarith only[hw,qq ‖P t‖]
    _ = 2*∫ t in (-T)..T,K t*‖P t‖^2:=qP _ _
    _ <= _:=q1 (by
          rw[zF (by linarith),zF (by linarith)]
          exact setIntegral_mono_set ((by fun_prop:Continuous _).continuousOn.integrableOn_Icc.mono_set v0)
            ((ae_restrict_iff' v9).mpr (Filter.Eventually.of_forall fun t ht=>z t ⟨ht.1.le,ht.2⟩))
            (Filter.Eventually.of_forall fun t ht=>⟨by linarith[ht.1],by linarith[ht.2]⟩)) (by norm_num)
 let W (ξ:Z):Z:=if ξ=0 then 2*T else (1-jZ (2*T*ξ))/(T*ξ^2)
 have v:((∫ t in (-2*T)..(2*T),K t*‖P t‖^2:Z):O) =∑ m∈S,∑ n∈S,a m*x1 O (a n)*((W (L m n):Z):O):=by
  rw[<- x6]
  have hh (t:Z):((K t*‖P t‖^2:Z):O) =∑ m∈S,∑ n∈S,a m*x1 O (a n)*(((K t:Z):O)*e (L m n*t)):=by
   rw[zu,<- normSq_eq_norm_sq,<- mul_conj];dsimp[P];rw[ki,x8,qc]
   refine q2 rfl fun m hm=>by
    rw[qc];refine q2 rfl fun n hn=>?_
    have h4:(0:Z) < m:=by exact_mod_cast (qb.mp hm).1
    have h3:(0:Z) < n:=by exact_mod_cast (qb.mp hn).1
    rw[xV,Dh m (qb.mp hm).1 t,Dh n (qb.mp hn).1 t];dsimp[e,L];rw[<- exp_conj,xV,conj_I,conj_ofReal,QG h3.ne' h4.ne']
    have ha:qO (I*((-q0 m*t:Z):O))*qO (-I*((-q0 n*t:Z):O)) =qO (I*(((q0 n-q0 m)*t:Z):O)):=by rw[<- zG];congr 1;push_cast;ring
    linear_combination (((K t:Z):O)*a m*x1 O (a n))*ha
  simp_rw [hh]
  rw[qA fun _ _=>m8 (kr _ fun _ _=>by fun_prop)];refine q2 rfl fun m _=>?_;rw[qA fun _ _=>m8]
  exact q2 rfl fun n _=>by rw[qP,o1 hT];dsimp[W];split_ifs <;> simp
 have h7 (m:V) (hm:m∈S):∑ n∈S,W (L m n)<=2*T+12*N:=by
  have hc:=qb.mp hm
  rw[<- qY S (·=m),XY,zP hm,ke,
   show L m m=0 by dsimp[L];rw[Xq (by exact_mod_cast (show m ≠ 0 by omega)),Jc],
   show W 0=2*T by simp[W]]
  let w:=z6 ((N:Z)/T);let C:Z:=4*(N:Z)^2/T;let M (d:V):=min (2*T) (2*(N:Z)^2/(T*(d:Z)^2))
  let F (d:V):=(S.filter (· ≠ m)).filter fun n:V=>Int.natAbs ((n:Y_)-m)=d
  have h8:∀ n∈S.filter (· ≠ m),Int.natAbs ((n:Y_)-m)∈S:=fun n hn=>by simp only[S,q5,qb] at hn ⊢;omega
  have h1:∑ d∈q6 1 (min N w),2*M d<=4*N :=
   calc _ <= ∑ _d∈q6 1 (min N w),(4*T):=q4 fun _ _=>(q1 (xM _ _) (by norm_num)).trans (ql (by ring))
     _ = ((min N w:V):Z)*(4*T):=by simp[qx]
     _ <= ((N:Z)/T)*(4*T):=q3 ((yK.mpr (xn N w)).trans (qT (by positivity))) (by positivity)
     _ = 4*N:=by field_simp[hT.ne']
  have h2:∑ d∈q6 (w+1) N,2*M d<=8*N :=
   calc _ <= ∑ d∈q6 (w+1) N,C*(1/(d:Z)^2):=q4 fun d _=>(q1 (xn _ _) (by norm_num)).trans (ql (by dsimp[C];ring))
     _ = C*∑ d∈q6 (w+1) N,(1:Z)/(d:Z)^2:=(qc _ _ _).symm
     _ <= C*(2/((w+1:V):Z)):=q1 (DW w N) (by positivity)
     _ <= C*(2/((N:Z)/T)):=q1
         (qp (by norm_num) (by positivity) (by push_cast;linarith[z9 ((N:Z)/T)])) (by positivity)
     _ = 8*N:=by dsimp[C];field_simp[hT.ne',(by exact_mod_cast (show N ≠ 0 by omega):(N:Z) ≠ 0)];ring
  have hj:∑ n∈S.filter (· ≠ m),W (L m n)<=12*N :=
   calc _ = ∑ d∈S,∑ n∈F d,W (L m n):=(qW h8 _).symm
     _ <= ∑ d∈S,2*M d:=q4 fun d hd=>by
         have hi:=(qb.mp hd).1
         have h9:(F d).card<=2 :=
           (z4 (t:={m+d,m-d}) fun n hn=>by simp only[F,q5,jn,vm] at hn ⊢;omega).trans card_le_two
         calc _ <= ∑ _n∈F d,M d:=q4 fun n hn=>by
               simp only[F,S,q5,qb] at hn;have he:=g3 hT (L m n)
               have h5:|(n:Z)-m| = d:=by
                 rcases y1 m n with h | h
                 · rw[qz (vC.mpr (by exact_mod_cast h)),<- zU h];exact_mod_cast (show n-m=d by omega)
                 · rw[yW,qz (vC.mpr (by exact_mod_cast h)),<- zU h];exact_mod_cast (show m-n=d by omega)
               have j:(d:Z)/N<=|L m n|:=h5 ▸ s3 hc.1 hn.1.1.1 hc.2 hn.1.1.2
               have l:L m n ≠ 0:=fun h0=>by
                 rw[h0,Xs] at j;linarith[k5 (by exact_mod_cast hi:(0:Z) < d) (by exact_mod_cast (show 0 < N by omega):(0:Z) < N)]
               refine vV he.2.1 ((he.2.2 l).trans ?_)
               have hb:((d:Z)/N)^2<=(L m n)^2:=by rw[<- vy (L m n)];exact (xg (by positivity) (zl _)).mpr j
               rw[kv,qn (by positivity:(0:Z) < (N:Z)^2)] at hb;rw[qo (by positivity) (by positivity)];nlinarith only[hb,hT]
           _ <= 2*M d:=by simp only[qJ,qj];exact q3 (by exact_mod_cast h9) (vV (by positivity) (by positivity))
     _ = (∑ d∈q6 1 (min N w),2*M d)+∑ d∈q6 (w+1) N,2*M d:=by rw[<- vt (Zi.mpr fun d h1 h2=>by simp only[qb] at h1 h2;omega)];congr 1;ext d;simp only[S,qb,jG];omega
     _ <= 12*N:=by linarith
  linarith
 have hg:∫ t in (-2*T)..(2*T),K t*‖P t‖^2<=(2*T+12*N)*∑ n∈S,‖a n‖^2:=by
  rw[show ∫ t in (-2*T)..(2*T),K t*‖P t‖^2=‖((∫ t in (-2*T)..(2*T),K t*‖P t‖^2:Z):O)‖ by
   rw[norm_real,norm_of_nonneg (wV (by linarith) z)],v]
  calc _ <= ∑ m∈S,∑ n∈S,‖a m‖*‖a n‖*W (L m n) :=
        (qe _ _).trans (q4 fun m _=>(qe _ _).trans (q4 fun n _=>by
          rw[q8,q8,norm_conj,norm_real,norm_of_nonneg (g3 hT _).1]))
    _ <= ∑ m∈S,∑ n∈S,((‖a m‖^2+‖a n‖^2)/2)*W (L m n) :=
        q4 fun m _=>q4 fun n _=>q3 (by nlinarith only[qq (‖a m‖-‖a n‖)]) (g3 hT _).1
    _ = ∑ m∈S,‖a m‖^2*∑ n∈S,W (L m n):=by
        simp_rw [show ∀ m n,((‖a m‖^2+‖a n‖^2)/2)*W (L m n) =
          (1/2)*(‖a m‖^2*W (L m n))+(1/2)*(‖a n‖^2*W (L m n)) by intros;ring,qH,<- qc]
        rw[show ∑ m∈S,∑ n∈S,‖a n‖^2*W (L m n)=∑ m∈S,∑ n∈S,‖a m‖^2*W (L m n) by
          rw[z5];refine q2 rfl fun m _=>q2 rfl fun n _=>?_
          rw[show L n m=-L m n by dsimp[L];rw[<- QC,yp],
            show W (-L m n)=W (L m n) by dsimp[W];by_cases h:L m n=0 <;> simp[h,Je]]]
        simp_rw [<- qc];ring
    _ <= ∑ m∈S,‖a m‖^2*(2*T+12*N):=q4 fun m hm=>q1 (h7 m hm) (qq _)
    _ = _:=by rw[<- ji,qv]
 linarith
theorem e1 {M₁ M₂:V} {T:Z} (r:1<=M₁) (hM:M₁<=M₂) (hT:0 < T) (a:V->O) :
  ∫ t in (-T)..T,‖∑ n∈q6 M₁ M₂,a n*((n:O)^(-(1:O)-zK*(t:O)))‖^2 <=(4*T+24*(M₂:Z))*∑ n∈q6 M₁ M₂,‖a n‖^2/((n:Z)^2):=by
 let b (n:V):O:=if M₁<=n /\ n<=M₂ then a n/(n:O) else 0
 have h:q6 M₁ M₂ ⊆ q6 1 M₂:=fun n hn=>by simp only[qb] at hn ⊢;omega
 have j (t:Z):∑ n∈q6 1 M₂,b n*((n:O)^(-(I*(t:O)))) =∑ n∈q6 M₁ M₂,a n*((n:O)^(-(1:O)-I*(t:O))):=by
  rw[<- k8 h fun n _ hn=>by dsimp[b];rw[zi (by simpa[qb] using hn),vr]]
  refine q2 rfl fun n hn=>?_;have v:=qb.mp hn
  dsimp[b];rw[zP v,show -(1:O)-I*(t:O)=-(1:O)+(-(I*(t:O))) by ring,w3 _ _ (by exact_mod_cast (show n ≠ 0 by omega)),yY];ring
 have l:∑ n∈q6 1 M₂,‖b n‖^2=∑ n∈q6 M₁ M₂,‖a n‖^2/((n:Z)^2):=by
  rw[<- k8 h fun n _ hn=>by dsimp[b];rw[zi (by simpa[qb] using hn),wC];norm_num]
  exact q2 rfl fun n hn=>by dsimp[b];rw[zP (qb.mp hn),xm,kv,zo]
 simpa only [j,l] using l0 (show 1<=M₂ by omega) hT b
lemma t4 (g g':Z->O) (j:Z)
  (hd:∀ u,HasDerivAt g (g' u) u) (h0:Continuous g') :
  ‖g j‖^2<=2*(∫ u in (j-1/2)..(j+1/2),‖g u‖^2) +∫ u in (j-1/2)..(j+1/2),‖g' u‖^2:=by
 let a:=j-1/2;let b:=j+1/2;let F (v:Z):=‖g v‖^2+‖g' v‖^2;have hc:Continuous g:=continuous_iff_continuousAt.mpr fun u=>(hd u).continuousAt;let h' (v:Z):=2*((g v).re*(g' v).re+(g v).im*(g' v).im)
 have w (v:Z):HasDerivAt (fun x=>‖g x‖^2) (h' v) v:=by
  rw[show (fun x=>‖g x‖^2)=fun x=>(g x).re^2+(g x).im^2 by ext x;rw[<- normSq_eq_norm_sq,normSq_apply];ring]
  exact (((reCLM.hasFDerivAt.comp_hasDerivAt v (hd v)).pow 2).add
   ((imCLM.hasFDerivAt.comp_hasDerivAt v (hd v)).pow 2)).congr_deriv (by simp only[reCLM_apply,imCLM_apply,h'];norm_num;ring)
 have z (v:Z):‖h' v‖<=F v:=by
  dsimp[F,h'];rw[<- normSq_eq_norm_sq,<- normSq_eq_norm_sq,normSq_apply,normSq_apply]
  exact abs_le.mpr ⟨by nlinarith only[qq ((g v).re+(g' v).re),qq ((g v).im+(g' v).im)],
   by nlinarith only[qq ((g v).re-(g' v).re),qq ((g v).im-(g' v).im)]⟩
 have r:∀ u∈xa a b,‖g j‖^2<=‖g u‖^2+∫ v in a..b,F v:=fun u hu=>by
  have:=calc ‖g j‖^2-‖g u‖^2=∫ v in u..j,h' v:=(zg (fun v _=>w v) m8).symm
   _ <= ∫ v in min u j..max u j,‖h' v‖:=(kW _).trans <| by
    rw[<- norm_eq_abs];rcases y1 u j with h | h
    . rw[Qk h,kx h];exact jh h
    . rw[vH h,kV h,XO,vX];exact jh h
   _ <= ∫ v in min u j..max u j,F v:=ja min_le_max m8 m8 fun v _=>z v
   _ <= ∫ v in a..b,F v:=by
    rw[zF min_le_max,zF (by dsimp[a,b];linarith)]
    exact setIntegral_mono_set ((by fun_prop:Continuous F).continuousOn.integrableOn_Icc.mono_set v0)
     (Filter.Eventually.of_forall fun _=>by dsimp[F];positivity)
     (Filter.Eventually.of_forall fun v hv=>⟨by linarith[hv.1,vV hu.1 (by dsimp[a];linarith:a<=j)],
      by linarith[hv.2,max_le hu.2 (by dsimp[b];linarith:j<=b)]⟩)
  linarith
 have l:=ja (by dsimp[a,b];linarith:a<=b) jR m8 r;rw[jA m8 jR,kk,kk,jA m8 m8] at l
 simp only[jK,show b-a=1 by dsimp[a,b];ring,zb] at l;linarith
lemma DH {T:Z} (hT:1<=T) (Tset:Finset Z)
  (w:∀ t∈Tset,|t|<=T) (v:∀ l∈Tset,∀ j∈Tset,l ≠ j->1<=|l-j|)
  (f:Z->Z) (r:Continuous f) (h3:∀ u,0<=f u) :
  ∑ t∈Tset,∫ u in (t-1/2)..(t+1/2),f u<=∫ u in (-(T+1))..(T+1),f u:=by
 rw[q2 (s₁:=Tset) rfl fun t _=>zF (by linarith:t-1/2<=t+1/2),zF (by linarith)]
 have h4:(Tset:Set Z).PairwiseDisjoint fun t=>vh (t-1/2) (t+1/2):=fun l h2 j h1 h8=>by
  dsimp only[yE];rw[Set.disjoint_left];intro u h7 h6;have h0:=v l h2 j h1 h8;rcases yc h8 with h9 | ha
  . rw[ju (by linarith)] at h0;linarith[h7.2,h6.1]
  . rw[qz (by linarith)] at h0;linarith[h6.2,h7.1]
 have z:(⋃ t∈Tset,vh (t-1/2) (t+1/2)) ⊆ vh (-(T+1)) (T+1):=fun u hu=>by
  simp only[Set.mem_iUnion] at hu;rcases hu with ⟨t,ht,h5⟩
  have hb:=abs_le.mp (w t ht);exact ⟨by linarith[h5.1],by linarith[h5.2]⟩
 have h:IntegrableOn f (vh (-(T+1)) (T+1)) volume := r.continuousOn.integrableOn_Icc.mono_set v0
 rw[<- integral_biUnion_finset Tset (fun _ _=>v9) h4
  fun t ht=>h.mono_set ((Set.subset_biUnion_of_mem ht).trans z)]
 exact setIntegral_mono_set h (Filter.Eventually.of_forall h3) (Filter.Eventually.of_forall z)
lemma E5 {N:V} {T:Z} (hN:1<=N) (hT:1<=T)
  (Tset:Finset Z) (v:∀ t∈Tset,|t|<=T)
  (r:∀ z∈Tset,∀ w∈Tset,z ≠ w->1<=|z-w|) (a:V->O) :
  ∑ t∈Tset,‖∑ n∈q6 1 N,a n*((n:O)^(-(I*(t:O))))‖^2 <=72*(T+1+(N:Z))*(1+(q0 N)^2)*∑ n∈q6 1 N,‖a n‖^2:=by
 let S:=q6 1 N;let l (n:V):O:=-(I*((q0 n:Z):O));let g (t:Z):O:=∑ n∈S,a n*((n:O)^(-(I*(t:O))));let g' (t:Z):O:=∑ n∈S,(l n*a n)*((n:O)^(-(I*(t:O))));let S2:=∑ n∈S,‖a n‖^2;let A:=4*(T+1)+24*(N:Z);have h5 (n:V) (hn:1<=n):(fun u:Z=>(n:O)^(-(I*(u:O))))=fun u:Z=>qO (l n*(u:O)) := funext fun u=>(Dh n hn u).trans (QQ qO (by dsimp[l];push_cast;ring))
 have h4 (t:Z):HasDerivAt g (g' t) t:=HasDerivAt.fun_sum fun n hn=>by
  have h1:=h5 n (qb.mp hn).1
  rw[show (fun u:Z=>a n*((n:O)^(-(I*(u:O)))))=fun u:Z=>a n*qO (l n*(u:O)) by ext u;rw[congr_fun h1 u]]
  refine ((((ofRealCLM.hasDerivAt (x:=t)).const_mul (l n)).cexp).const_mul (a n)).congr_deriv ?_;simp only[ofRealCLM_apply,Z3,zc];rw[<- congr_fun h1 t];ring
 have h2:Continuous g:=continuous_iff_continuousAt.mpr fun t=>(h4 t).continuousAt;have h:Continuous g':=kr _ fun n hn=>Continuous.mul jW (by rw[h5 n (qb.mp hn).1];fun_prop);have j:∑ n∈S,‖l n*a n‖^2<=(q0 N)^2*S2:=(by dsimp[S2];rw[qc];refine q4 fun n hn=>?_;have h0:=qb.mp hn;have h3:=z8 (by exact_mod_cast h0.1:(1:Z)<=n);dsimp[l];rw[q8,vX,q8,norm_I,zb,norm_real,norm_eq_abs,qz h3,zM];exact q3 ((xg h3 (z8 (by exact_mod_cast hN))).mpr (qM (by exact_mod_cast h0.1) (by exact_mod_cast h0.2))) (qq _));let Iu:=DH hT Tset v r
 calc ∑ t∈Tset,‖g t‖^2
     <= ∑ t∈Tset,(2*(∫ u in (t-1/2)..(t+1/2),‖g u‖^2)+∫ u in (t-1/2)..(t+1/2),‖g' u‖^2) :=
       q4 fun t _=>t4 g g' t h4 h
   _ = 2*(∑ t∈Tset,∫ u in (t-1/2)..(t+1/2),‖g u‖^2)+∑ t∈Tset,∫ u in (t-1/2)..(t+1/2),‖g' u‖^2:=by rw[qH,<- qc]
   _ <= 2*(∫ u in (-(T+1))..(T+1),‖g u‖^2)+∫ u in (-(T+1))..(T+1),‖g' u‖^2 :=
       qL (q1 (Iu _ (by fun_prop) fun _=>qq _) (by norm_num)) (Iu _ (by fun_prop) fun _=>qq _)
   _ <= 2*(A*S2)+A*((q0 N)^2*S2) :=
       qL (q1 (l0 hN (by linarith) a) (by norm_num))
         ((l0 hN (by linarith) fun n=>l n*a n).trans (q1 j (by positivity)))
   _ = A*(2+(q0 N)^2)*S2:=by ring
   _ <= 72*(T+1+(N:Z))*(1+(q0 N)^2)*S2 :=
       q3 (by dsimp[A];nlinarith only[hT,q7 (α:=Z) N,qq (q0 N)]) (z7 fun _ _=>qq _)
def dq (Pset:Finset V) (l h v r:V):Finset ((Fin l->V) × V × (Fin h->V) × V) := (kc (fun _:Fin l=>Pset) ×ˢ q6 1 v ×ˢ
  kc (fun _:Fin h=>Pset) ×ˢ q6 1 r).filter
   (fun x=>(∏ i,x.1 i)*x.2.1=(∏ j,x.2.2.1 j)*x.2.2.2)
lemma j6 (Pset:Finset V) (hP:∀ p∈Pset,p.Prime) :
  ∀ (s w v:V),w+v=s->w<=v->∀ (l r:Z),0<=l->0<=r ->((dq Pset w v (z6 l) (z6 r)).card:Z) <=((w+v).factorial:Z)*(Pset.card:Z)^w *(1+∑ p∈Pset,(1:Z)/p)^v*l:=by
 let W:Z:=∑ p∈Pset,(1:Z)/p;let W1:=1+W;let Pc:Z:=Pset.card
 have he:0<=W:=z7 fun _ _=>by positivity
 let C (a b:V) (x y:Z):=dq Pset a b (z6 x) (z6 y);let F (a b:V) (x:Z):=((a+b).factorial:Z)*Pc^a*W1^b*x;have h4 {m p:V} {B:Z} (hp:0 < p) (hB:0<=B) (hm:m<=z6 B):m/p<=z6 (B/p) := zT ((qB (by exact_mod_cast hp)).mpr ((by exact_mod_cast (qQ m p).trans hm:((m/p:V):Z)*p<=z6 B).trans (qT hB)));intro s;induction s using Nat.strong_induction_on with
 | h s ih =>
  intro w v hs hn l r z h2;change ((C w v l r).card:Z)<=F w v l
  cases w with
  | zero =>
   cases v with
   | zero =>
    have hi:C 0 0 l r ⊆ (q6 1 (z6 l)).image fun m=>(Fin.elim0,m,Fin.elim0,m):=(by rintro ⟨f,h0,g,h1⟩ hx;simp only[C,dq,q5,zN,wG,univ_eq_empty,QZ,zb] at hx ⊢;exact ⟨h0,hx.1.2.1,Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) hx.2))⟩);have hc:(C 0 0 l r).card<=z6 l:=(z4 hi).trans (yD.trans (by simp[qx]))
    simpa[F] using (yK.mpr hc:((C 0 0 l r).card:Z)<=z6 l).trans (qT z)
   | succ k =>
    have h8:C 0 (k+1) l r ⊆ Pset.biUnion fun q =>(C 0 k (l/q) r).image fun y=>(y.1,q*y.2.1,Fin.cons q y.2.2.1,y.2.2.2):=by
     rintro ⟨f,h0,g,h1⟩ hx;simp only[C,dq,q5,zN,xl,qb,univ_eq_empty,QZ,zb] at hx;obtain ⟨⟨hf,⟨_,h9⟩,hg,h5⟩,h3⟩:=hx;have h6:=(hP _ (hg 0)).pos;rw[Fin.prod_univ_succ,zr] at h3
     have hb:h0/g 0=(∏ j:Fin k,Fin.tail g j)*h1:=by rw[h3];exact zZ _ h6
     refine Qn.mpr ⟨g 0,hg 0,wG.mpr ⟨(f,h0/g 0,Fin.tail g,h1),?_,Prod.ext rfl (Prod.ext (qm ⟨_,h3⟩) (Prod.ext (Fin.cons_self_tail g) rfl))⟩⟩;simp only[C,dq,q5,zN,xl,qb,univ_eq_empty,QZ,zb];exact ⟨⟨hf,⟨hb ▸ xc (yT fun j _=>(hP _ (hg j.succ)).pos) h5.1,h4 h6 z h9⟩,fun j=>hg j.succ,h5⟩,hb⟩
    calc ((C 0 (k+1) l r).card:Z)
        <= ∑ q∈Pset,((C 0 k (l/q) r).card:Z):=by exact_mod_cast (z4 h8).trans (Qx.trans (q4 fun _ _=>yD))
      _ <= ∑ q∈Pset,((k.factorial:Z)*W1^k*(l/q)):=q4 fun q hq=>by
          simpa[W,W1,C] using ih k (by omega) 0 k (w2 k) (Zf k) (l/q) r (zQ z (by exact_mod_cast (hP q hq).pos.le)) h2
      _ = (k.factorial:Z)*W1^k*W*l:=by rw[mul_right_comm _ W,qc];exact q2 rfl fun _ _=>by ring
      _ <= F 0 (k+1) l:=by
          dsimp[F];rw[w2,pow_zero,zc,kI,<- zr]
          exact q3 (qK (q3 (by exact_mod_cast Xz (wH k)) (by positivity))
            (by dsimp[W1];linarith) he (by positivity)) z
  | succ a =>
   cases v with
   | zero=>omega
   | succ b =>
    have h8:C (a+1) (b+1) l r ⊆
      (ye.biUnion fun j:Fin (b+1)=>Pset.biUnion fun p =>(C a b l r).image fun y=>(Fin.cons p y.1,y.2.1,j.insertNth p y.2.2.1,y.2.2.2)) ∪
      (Pset.biUnion fun p =>(C a (b+1) l (r/p)).image fun y=>(Fin.cons p y.1,y.2.1,y.2.2.1,p*y.2.2.2)):=by
     rintro ⟨f,h0,g,h1⟩ hx;simp only[C,dq,q5,zN,xl] at hx;obtain ⟨⟨hf,hk,hg,h5⟩,h3⟩:=hx;have hp:=hP _ (hf 0);rw[Fin.prod_univ_succ,zr] at h3;rcases hp.dvd_mul.mp ⟨_,h3.symm⟩ with hd | h7
     . obtain ⟨j,_,hj⟩:=(Prime.dvd_finsetProd_iff hp.prime _).mp hd;have ha:g j=f 0:=((hP _ (hg j)).eq_one_or_self_of_dvd _ hj).resolve_left hp.ne_one |>.symm;refine kq _ (Qn.mpr ⟨j,y3 j,Qn.mpr ⟨f 0,hf 0,wG.mpr ⟨(Fin.tail f,h0,j.removeNth g,h1),?_,Prod.ext (Fin.cons_self_tail f) (Prod.ext rfl (Prod.ext (by rw[<- ha];exact Fin.insertNth_self_removeNth j g) rfl))⟩⟩⟩);simp only[C,dq,q5,zN,xl];exact ⟨⟨fun i=>hf i.succ,hk,fun i=>hg (j.succAbove i),h5⟩,ko hp.pos (by rw[Fin.prod_univ_succAbove g j,ha,zr] at h3;exact h3)⟩
     . refine kO _ (Qn.mpr ⟨f 0,hf 0,wG.mpr ⟨(Fin.tail f,h0,g,h1/f 0),?_,Prod.ext (Fin.cons_self_tail f) (Prod.ext rfl (Prod.ext rfl (qm h7)))⟩⟩);simp only[C,dq,q5,zN,xl,qb] at h5 ⊢;exact ⟨⟨fun i=>hf i.succ,qb.mp hk,hg,⟨xx (qZ h5.1 h7) hp.pos,h4 hp.pos h2 h5.2⟩⟩,ko hp.pos (by dsimp[Fin.tail];rw[h3,wf,qm h7])⟩
    let G:=((a+b+1).factorial:Z)*Pc^(a+1)*W1^(b+1)*l
    have hl:((b+1:V):Z)*((a+b).factorial:Z)*Pc^(a+1)*W1^b*l<=G := q3 (qK (q3
      (by exact_mod_cast (jF _ (by omega:b+1<=a+b+1)).trans_eq (yk _).symm)
      (by positivity)) (jl (by dsimp[W1];linarith) (by omega)) (by positivity) (by positivity)) z
    have hh:2*((a+b+1).factorial:Z)<=(a+1+(b+1)).factorial:=by
     exact_mod_cast (jF _ (by omega:2<=a+b+2)).trans_eq
      (by rw[show a+1+(b+1)=(a+b+1)+1 by omega,yk (a+b+1)])
    calc ((C (a+1) (b+1) l r).card:Z)
        <= (∑ _j:Fin (b+1),∑ _p∈Pset,((C a b l r).card:Z))+∑ p∈Pset,((C a (b+1) l (r/p)).card:Z):=by
          exact_mod_cast (z4 h8).trans ((vn _ _).trans (J9
            (Qx.trans (q4 fun _ _=>Qx.trans (q4 fun _ _=>yD)))
            (Qx.trans (q4 fun _ _=>yD))))
      _ <= (∑ _j:Fin (b+1),∑ _p∈Pset,F a b l)+∑ _p∈Pset,F a (b+1) l:=qL
            (q4 fun _ _=>q4 fun _ _=>ih _ (by omega) a b rfl (by omega) l r z h2)
            (q4 fun p hp=>ih _ (by omega) a (b+1) rfl (by omega) l (r/p) z (zQ h2 (by exact_mod_cast (hP p hp).pos.le)))
      _ = ((b+1:V):Z)*((a+b).factorial:Z)*Pc^(a+1)*W1^b*l+G:=by dsimp[F,G,Pc];simp[kI,add_assoc];ring
      _ <= 2*G:=by linarith
      _ = (2*((a+b+1).factorial:Z))*(Pc^(a+1)*W1^(b+1)*l):=by dsimp[G];ring
      _ <= ((a+1+(b+1)).factorial:Z)*(Pc^(a+1)*W1^(b+1)*l):=q3 hh (by positivity)
      _ = F (a+1) (b+1) l:=by dsimp[F];ring
lemma D8 {Pset:Finset V} (hP:∀ p∈Pset,p.Prime)
  {j z M₁ M₂ ℓ:V} (h9:2<=j) (v:∀ p∈Pset,j<=p /\ p<=z) (h5:z<=2*j)
  (h6:1<=M₁)
  (a b:V->O) (ha:∀ p∈Pset,‖a p‖<=1) (hb:∀ m∈q6 M₁ M₂,‖b m‖<=1) :
  let N:V:=z^ℓ*M₂;let c:V->O:=fun n =>∑ f∈kc (fun _:Fin ℓ=>Pset),∑ m∈q6 M₁ M₂,if (∏ i,f i)*m=n then (∏ i,a (f i))*b m/(n:O) else 0
  ∑ n∈q6 1 N,‖c n‖^2 <=((2*ℓ).factorial:Z)*(6:Z)^ℓ*M₂/((M₁:Z)^2*(j:Z)^ℓ):=by
 intro N c;let Pf:=kc (fun _:Fin ℓ=>Pset);let Q:=dq Pset ℓ ℓ M₂ M₂;let Qf (n:V):=Q.filter fun x=>(∏ i,x.1 i)*x.2.1=n;let M:Z:=(M₁:Z)*(j:Z)^ℓ;let D:Z:=(M₁:Z)^2*(j:Z)^(2*ℓ);let W:Z:=∑ p∈Pset,(1:Z)/p
 have l:(0:Z) < j:=by exact_mod_cast (show 0 < j by omega)
 have h3:(0:Z) < M₁:=by exact_mod_cast h6
 have w:(Pset.card:Z)<=2*j:=(by exact_mod_cast ((z4 fun p hp=>qb.mpr ⟨(hP p hp).pos,(v p hp).2⟩).trans (by simp[qx]):Pset.card<=z).trans h5)
 have hW:W<=2 :=
  calc W<=∑ _p∈Pset,(1:Z)/j:=q4 fun p hp=>qd l (by exact_mod_cast (v p hp).1)
    _ = (Pset.card:Z)/j:=by simp[qE]
    _ <= (2*j)/j:=qf w l.le
    _ = 2:=by field_simp[l.ne']
 have h2:=j6 Pset hP (2*ℓ) ℓ ℓ (by omega) zf M₂ M₂ (q7 _) (q7 _)
 rw[wI,show ℓ+ℓ=2*ℓ by omega,zr ((2*ℓ).factorial:Z)] at h2
 have h8:(Pset.card:Z)^ℓ*(1+W)^ℓ<=(6:Z)^ℓ*(j:Z)^ℓ := (qK (za (q7 _) w ℓ)
   (za (by positivity) (by linarith:1+W<=3) ℓ)
   (by positivity) (by positivity)).trans (ql (by rw[zM,qv ((2:Z)^ℓ),zr,<- zM];norm_num;ring))
 calc ∑ n∈q6 1 N,‖c n‖^2
     <= ∑ n∈q6 1 N,((Qf n).card:Z)/D:=q4 fun n _=>by
       let Fn:=(Pf ×ˢ q6 M₁ M₂).filter fun x=>(∏ i,x.1 i)*x.2=n
       have h4:‖c n‖<=(Fn.card:Z)/M:=by
         dsimp[c];rw[<- w5,<- qG];refine (qe _ _).trans ?_
         calc _ <= ∑ _x∈Fn,(1:Z)/M:=q4 fun x hx=>by
               simp only[Fn,Pf,q5,zN,xl,qb] at hx;rw[xm,q8,zo,Qa];have h1:j^ℓ*M₁<=n:=hx.2 ▸ vJ ((by simp:j^ℓ=∏ _i:Fin ℓ,j).le.trans (prod_le_prod' fun i _=>(v _ (hx.1.1 i)).1)) hx.1.2.1
               exact xD jJ (jL (prod_le_one (s:=ye) (fun _ _=>qy _) fun i _=>ha _ (hx.1.1 i)) (qy _) (hb _ (qb.mpr hx.1.2)))
                 (by dsimp[M];positivity) (by dsimp[M];exact_mod_cast (by linarith:M₁*j^ℓ<=n))
           _ = _:=by simp[qE]
       have h7:=(xg (qy _) (by dsimp[M];positivity)).mpr h4;dsimp[M] at h7;rw[kv,zM,<- v1,qv ℓ 2] at h7;refine h7.trans (qf ?_ (by positivity))
       have h0:Fn.card*Fn.card<=(Qf n).card:=by
         rw[<- card_product]
         refine card_le_card_of_injOn (fun p=>(p.1.1,p.1.2,p.2.1,p.2.2)) (fun ⟨x,y⟩ r=>?_)
           (fun ⟨⟨_,_⟩,⟨_,_⟩⟩ _ ⟨⟨_,_⟩,⟨_,_⟩⟩ _ h=>by simp only[Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl,rfl,rfl⟩;rfl)
         simp only[wW,zN,Fn,Pf,q5,xl,qb,Qf,Q,dq] at r ⊢
         exact ⟨⟨⟨r.1.1.1,⟨by omega,r.1.1.2.2⟩,r.2.1.1,⟨by omega,r.2.1.2.2⟩⟩,r.1.2.trans r.2.2.symm⟩,r.1.2⟩
       exact_mod_cast (by rw[sq];exact h0)
   _ = (∑ n∈q6 1 N,((Qf n).card:Z))/D:=(yQ _ _ _).symm
   _ <= (Q.card:Z)/D:=qf (by
       exact_mod_cast (show ∑ n∈q6 1 N,(Qf n).card<=Q.card by rw[sum_card_fiberwise_eq_card_filter];exact z4 (xi _ _))) (by dsimp[D];positivity)
   _ <= (((2*ℓ).factorial:Z)*(6:Z)^ℓ*(j:Z)^ℓ*M₂)/D:=qf
       ((h2.trans (q3 (q1 h8 (q7 _)) (q7 _))).trans (ql (by ring))) (by dsimp[D];positivity)
   _ = _:=by dsimp[D];rw[show 2*ℓ=ℓ+ℓ by omega,vA];field_simp[(xP l ℓ).ne',h3.ne']
lemma dZ {Pset:Finset V} (hP:∀ p∈Pset,p.Prime)
  {j M₁ M₂ ℓ:V} (v:∀ p∈Pset,p<=j) (w:1<=M₁) (a b:V->O) (t:Z) :
  (∑ p∈Pset,a p*((p:O)^(-(1:O)-I*(t:O))))^ℓ *(∑ m∈q6 M₁ M₂,b m*((m:O)^(-(1:O)-I*(t:O)))) =∑ n∈q6 1 (j^ℓ*M₂),(∑ f∈kc (fun _:Fin ℓ=>Pset),∑ m∈q6 M₁ M₂,if (∏ i,f i)*m=n then (∏ i,a (f i))*b m/(n:O) else 0) *((n:O)^(-(I*(t:O)))):=by
 let z:O:=-(1:O)-I*(t:O)
 have h:∀ (k:V) (f:Fin k->V),∏ i:Fin k,(f i:O)^z=((∏ i:Fin k,f i:V):O)^z:=by
  intro k;induction k with
  | zero=>intro _;simp
  | succ r ihr=>intro f;rw[Fin.prod_univ_succ,Fin.prod_univ_succ,ihr (fun i=>f i.succ),c3]
 change (∑ p∈Pset,a p*(p:O)^z)^ℓ*(∑ m∈q6 M₁ M₂,b m*(m:O)^z)=_
 rw[sum_pow',x8,<- w5, <- qW (g:=fun x:(Fin ℓ->V) × V=>(∏ i,x.1 i)*x.2) (t:=q6 1 (j^ℓ*M₂)) fun x hx=>by
   simp only[zN,xl,qb] at hx ⊢
   exact ⟨xc (yT fun i _=>(hP _ (hx.1 i)).pos) (by omega),vJ ((prod_le_prod' fun i _=>v _ (hx.1 i)).trans (by simp)) hx.2.2⟩]
 refine q2 rfl fun n _=>?_;rw[<- w5,<- qG,ji];refine q2 rfl fun x hx=>?_;simp only[q5,zN,xl,qb] at hx
 have l:(n:O) ≠ 0:=by exact_mod_cast (hx.2 ▸ xc (yT fun i _=>(hP _ (hx.1.1 i)).pos) (by omega)).ne'
 rw[jz,h ℓ x.1,mul_mul_mul_comm,<- c3,hx.2,
  show z=-(1:O)+(-(I*(t:O))) by dsimp[z];ring,w3 _ _ l,yY];ring
theorem m9 {Pset:Finset V} (hP:∀ p∈Pset,p.Prime)
  {h j M₁ M₂ ℓ:V} {T:Z}
  (h3:2<=h) (h5:h<=j) (z:∀ p∈Pset,h<=p /\ p<=j) (w:j<=2*h)
  (r:1<=M₁) (h6:M₁<=M₂) (h4:M₂<=4*M₁) (hT:1<=T)
  (a b:V->O) (ha:∀ p∈Pset,‖a p‖<=1) (hb:∀ m∈q6 M₁ M₂,‖b m‖<=1) :
  ∫ t in (-T)..T,‖(∑ p∈Pset,a p*((p:O)^(-(1:O)-zK*(t:O))))^ℓ *(∑ m∈q6 M₁ M₂,b m*((m:O)^(-(1:O)-zK*(t:O))))‖^2 <=400*(xs (2*ℓ):Z)*(12:Z)^ℓ*(T/((M₁:Z)*(h:Z)^ℓ)+1):=by
 simp_rw [dZ hP (fun p hp=>(z p hp).2) r a b]
 refine (l0 (xc (xP (by omega:0 < j) ℓ) (by omega)) (by linarith) _).trans
  ((q1 (D8 (ℓ:=ℓ) hP h3 z w r a b ha hb) (by positivity)).trans ?_)
 let A:Z:=(M₁:Z)*(h:Z)^ℓ;let B:Z:=(M₁:Z)^2*(h:Z)^ℓ;let F:Z:=(2*ℓ).factorial
 have v:(0:Z) < h:=by exact_mod_cast (show 0 < h by omega)
 have l:(0:Z) < M₁:=by exact_mod_cast r
 have h0:(M₂:Z)<=4*M₁:=by exact_mod_cast h4
 have h7:(j:Z)^ℓ<=(2:Z)^ℓ*(h:Z)^ℓ:=by rw[<- zM];exact za (q7 _) (by exact_mod_cast w) ℓ
 have h1:4*T*((M₂:Z)/B)<=16*(T/A):=by
  rw[show 4*T*((M₂:Z)/B)=4*((M₂:Z)/M₁)*(T/A) by dsimp[A,B];field_simp[l.ne',(xP v ℓ).ne']]
  nlinarith only[(qn l).mpr h0,show 0<=T/A by dsimp[A];positivity]
 have h2:24*((j^ℓ*M₂:V):Z)*((M₂:Z)/B)<=384*(2:Z)^ℓ :=
  calc _ = 24*((j:Z)^ℓ*((M₂:Z)*M₂))/B:=by push_cast;ring
    _ <= 24*(((2:Z)^ℓ*(h:Z)^ℓ)*(16*(M₁:Z)^2))/B :=
        qf (q1 (qK h7 (by nlinarith only[h0,q7 (α:=Z) M₂]) (by positivity) (by positivity)) (by norm_num)) (by dsimp[B];positivity)
    _ = 384*(2:Z)^ℓ:=by dsimp[B];field_simp[l.ne',(xP v ℓ).ne'];ring
 calc (4*T+24*((j^ℓ*M₂:V):Z))*(F*(6:Z)^ℓ*M₂/B)
     = F*(6:Z)^ℓ*(4*T*((M₂:Z)/B)+24*((j^ℓ*M₂:V):Z)*((M₂:Z)/B)):=by ring
   _ <= F*(6:Z)^ℓ*(400*(2:Z)^ℓ*(T/A+1)):=q1
       (by nlinarith only[h1,h2,show (1:Z)<=(2:Z)^ℓ from zv (by norm_num),show 0<=T/A by dsimp[A];positivity]) (by dsimp[F];positivity)
   _ = 400*F*(12:Z)^ℓ*(T/A+1):=by rw[show (12:Z)^ℓ=(6:Z)^ℓ*(2:Z)^ℓ by rw[<- zM];norm_num];ring
theorem D4 {Pset:Finset V} (hP:∀ p∈Pset,p.Prime)
  {j h ℓ:V} {T V0:Z}
  (h3:2<=j) (h5:j<=h) (r:∀ p∈Pset,j<=p /\ p<=h) (h2:h<=2*j)
  (hℓ:1<=ℓ) (hT:1<=T) (hV:0 < V0)
  (Tset:Finset Z) (w:∀ t∈Tset,|t|<=T)
  (v:∀ h0∈Tset,∀ z∈Tset,h0 ≠ z->1<=|h0-z|)
  (a:V->O) (ha:∀ p∈Pset,‖a p‖<=1)
  (h4:∀ t∈Tset,V0<=‖∑ p∈Pset,a p*((p:O)^(-(1:O)-zK*(t:O)))‖) :
  (Tset.card:Z) <=72*V0^(-(2*(ℓ:Z)))*(T+1+(h:Z)^ℓ)*(1+((ℓ:Z)*q0 h)^2) *((xs (2*ℓ):Z)*(6:Z)^ℓ/(j:Z)^ℓ):=by
 have _:=hℓ;let N:=h^ℓ*1;let c (n:V):O:=∑ f∈kc (fun _:Fin ℓ=>Pset),∑ m∈q6 1 1,if (∏ i,f i)*m=n then (∏ i,a (f i))*(1:O)/(n:O) else 0
 have h7 (t:Z):(∑ p∈Pset,a p*((p:O)^(-(1:O)-I*(t:O))))^ℓ=∑ n∈q6 1 N,c n*((n:O)^(-(I*(t:O)))):=by
  have h1:=dZ (M₂:=1) (ℓ:=ℓ) hP (fun p hp=>(r p hp).2) zf a (fun _=>1) t
  rwa[show ∑ m∈q6 (1:V) 1,(1:O)*((m:O)^(-(1:O)-I*(t:O)))=1 by simp,zc] at h1
 have h8:(Tset.card:Z)*V0^(2*ℓ)<=∑ t∈Tset,‖∑ n∈q6 1 N,c n*((n:O)^(-(I*(t:O))))‖^2 :=
  calc _ = ∑ _t∈Tset,(V0^ℓ)^2:=by simp[<- v1,qv ℓ 2]
    _ <= ∑ t∈Tset,‖(∑ p∈Pset,a p*((p:O)^(-(1:O)-I*(t:O))))^ℓ‖^2:=q4 fun t ht=>by
        rw[vW];exact (xg (by positivity) (by positivity)).mpr (za hV.le (h4 t ht) ℓ)
    _ = _:=q2 rfl fun t _=>by rw[h7 t]
 have l:=E5 (show 1<=N by dsimp[N];rw[zc];exact xP (by omega:0 < h) ℓ) hT Tset w v c
 rw[show (N:Z)=(h:Z)^ℓ by dsimp[N];push_cast;ring,zw] at l
 have h9:∑ n∈q6 1 N,‖c n‖^2<=((2*ℓ).factorial:Z)*(6:Z)^ℓ/(j:Z)^ℓ := (D8 (M₁:=1) (M₂:=1) (ℓ:=ℓ) hP h3 r h2 zf a (fun _=>1) ha (fun _ _=>by simp)).trans (ql (by simp))
 rw[xt hV.le,show (2*(ℓ:Z))=((2*ℓ:V):Z) by push_cast;ring,qS]
 have h6:=h8.trans (l.trans (q1 h9 (by positivity)))
 calc (Tset.card:Z)=(V0^(2*ℓ))⁻¹*((Tset.card:Z)*V0^(2*ℓ)):=by field_simp[(xP hV (2*ℓ)).ne']
   _ <= (V0^(2*ℓ))⁻¹*(72*(T+1+(h:Z)^ℓ)*(1+((ℓ:Z)*q0 h)^2) *
         (((2*ℓ).factorial:Z)*(6:Z)^ℓ/(j:Z)^ℓ)):=q1 h6 (by positivity)
   _ = _:=by ring
def d7 (P Q n:V):V := (n.primeFactorsList.filter (fun p=>decide (P<=p /\ p<=Q))).length
lemma o0 {P Q p m:V} (hp:p.Prime) (j:P<=p) (h:p<=Q) (hm:1<=m) :
  d7 P Q (p*m)=d7 P Q m+1:=by
 unfold d7
 rw[((yO hp.ne_zero (by omega:m ≠ 0)).filter _).length_eq,List.filter_append,List.length_append,Nat.primeFactorsList_prime hp];simp[j,h,vs]
lemma DX {P Q n:V} (hn:1<=n) :
  ∑ p∈(q6 P Q).filter (fun p=>p.Prime /\ p ∣ n),(1:Z)/((d7 P Q (n/p)+1:V):Z) =(((q6 P Q).filter (fun p=>p.Prime /\ p ∣ n)).card:Z)/(d7 P Q n:Z):=by
 have h:∀ p∈(q6 P Q).filter (fun p=>p.Prime /\ p ∣ n),d7 P Q (n/p)+1=d7 P Q n:=fun p hp=>by
  simp only[q5,qb] at hp;rw[<- o0 hp.2.1 hp.1.1 hp.1.2 (xx (qZ hn hp.2.2) hp.2.1.pos),qm hp.2.2]
 rw[q2 rfl fun p hp=>by rw[h p hp]];simp[qE]
def de (P Q H v:V):Finset V := (q6 P Q).filter (fun p=>p.Prime /\ z6 ((H:Z)*q0 (p:Z))=v)
def dp (X H v:V):V := zX ((X:Z)/qI ((v:Z)/(H:Z)))
def dt (X H v:V):V := z6 ((2*(X:Z))/qI ((v:Z)/(H:Z)))
def d4 (f:V->O) (P Q H v:V) (t:Z):O := ∑ p∈de P Q H v,f p*((p:O)^(-(1:O)-zK*(t:O)))
def d8 (f:V->O) (inS:V->Prop) [xu inS] (P Q X H v:V) (t:Z):O := ∑ m∈(q6 (dp X H v) (dt X H v)).filter inS,(f m/((d7 P Q m+1:V):O))*((m:O)^(-(1:O)-zK*(t:O)))
lemma dM {P Q H v p:V} (hP:2<=P) (hH:1<=H) (hp:p∈de P Q H v) :
  qI ((v:Z)/(H:Z))<=(p:Z) /\ (p:Z) < qI ((v:Z)/(H:Z))*qI (1/(H:Z)):=by
 simp only[de,q5,qb] at hp
 have j:(0:Z) < p:=by exact_mod_cast (show 0 < p by omega)
 have h:(0:Z) < H:=by exact_mod_cast hH
 have r:(v:Z)<=H*q0 p:=hp.2.2 ▸ qT (zk h.le (z8 (by exact_mod_cast (show 1<=p by omega))));have l:(H:Z)*q0 p < (v:Z)+1:=hp.2.2 ▸ z9 _;refine ⟨(exp_le_exp.mpr ((qn h).mpr (by linarith))).trans (ql (kN j)),?_⟩;rw[<- zS,<- kN j,<- add_div];exact exp_lt_exp.mpr ((y5 h).mpr (by linarith))
set_option maxHeartbeats 600000 in
theorem l7 {P Q X H:V} {T:Z}
  (hP:2<=P) (gl:P<=Q) (gk:Q<=X) (hH:1<=H) (hT:1<=T)
  (f:V->O) (h6:∀ n,‖f n‖<=1)
  (kb:∀ p m,p.Prime->P<=p->p<=Q->1<=m->f (p*m)=f p*f m)
  (inS_big inS_small:V->Prop) [xu inS_big] [xu inS_small]
  (hf:∀ p m,p.Prime->P<=p->p<=Q->1<=m->(inS_big (p*m) ↔ inS_small m)) :
  let vMin:=z6 ((H:Z)*q0 (P:Z));let hg:=z6 ((H:Z)*q0 (Q:Z));let j:=(q6 X (2*X)).filter (fun n=>inS_big n /\ d7 P Q n=0)
  ∫ t in (-T)..T,‖(∑ n∈(q6 X (2*X)).filter inS_big,f n*((n:O)^(-(1:O)-zK*(t:O)))) -
    ∑ v∈q6 vMin hg,d4 f P Q H v t*d8 f inS_small P Q X H v t‖^2 <=
   40000*(T/(X:Z)+1)*(1/(H:Z)+1/(P:Z)+1/(X:Z)+(j.card:Z)/(X:Z)):=by
 intro vMin hg j
 have gh:1<=X:=by omega
 have l:(0:Z) < X:=by exact_mod_cast gh
 have h7:(0:Z) < H:=by exact_mod_cast hH
 have ht:(0:Z) < P:=by exact_mod_cast (show 0 < P by omega)
 let sH:Z:=1/H;let eH:=qI sH;have gb:0<=sH:=by dsimp[sH];positivity
 have gm:sH<=1:=xR (by exact_mod_cast hH) h7.le;have hq:eH<=1+2*sH:=(by have hc:=convexOn_exp.2 (wn (0:Z)) (wn (1:Z)) (by linarith:0<=1-sH) gb (by ring);simp only[jK,jq,zc,w2,vO] at hc;nlinarith only[hc,exp_one_lt_d9,gb])
 have ga:eH<=3:=by linarith
 let Iv:=q6 vMin hg;let Ix:=q6 X (6*X);let Bk:=de P Q H;let r (v:V):=(q6 (dp X H v) (dt X H v)).filter inS_small;let w (m:V):O:=f m/((d7 P Q m+1:V):O);let wR (m:V):Z:=(1:Z)/((d7 P Q m+1:V):Z);let cF (n:V):O:=if X<=n /\ n<=2*X /\ inS_big n then f n else 0;let hi (n:V):O:=∑ v∈Iv,∑ p∈Bk v,∑ m∈r v,if p*m=n then f p*w m else 0;let e (n:V):O:=cF n-hi n
 have hd {v p m:V} (hp:p∈Bk v) (hm:m<=dt X H v):(p:Z)*m<=2*X*eH :=
  calc (p:Z)*m<=(qI ((v:Z)/H)*eH)*((2*X)/qI ((v:Z)/H)) :=
        qK (dM hP hH hp).2.le ((yK.mpr hm).trans (qT (by positivity))) (q7 _) (by positivity)
    _ = _:=by field_simp[(jk _).ne']
 have he (n v p:V) (hp:p.Prime) :
   (∑ m∈r v,if p*m=n then f p*w m else 0)=if p ∣ n /\ n/p∈r v then f p*w (n/p) else 0:=by
  split_ifs with h
  .
   rw[Zh (n/p) (fun m _ ha=>zi fun h8=>ha (by rw[<- h8,zZ m hp.pos]))
    (fun hn=>(hn h.2).elim),zP (qm h.1)]
  . exact k4 fun m hm=>zi fun h8=>h ⟨⟨m,h8.symm⟩,by rwa[<- h8,zZ m hp.pos]⟩
 have hr {α:Type} [wg α] (g:V->α):∑ v∈Iv,∑ p∈Bk v,g p=∑ p∈(q6 P Q).filter qh,g p:=by
  symm;rw[<- qW (s:=(q6 P Q).filter qh) (g:=fun p=>z6 ((H:Z)*q0 p)) (t:=Iv) fun p hp=>by
   simp only[Iv,q5,qb] at hp ⊢
   exact ⟨xB (q1 (qM ht (by exact_mod_cast hp.1.1)) h7.le),xB (q1 (qM (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hp.1.2)) h7.le)⟩]
  exact q2 rfl fun _ _=>q2 (by ext p;simp[Bk,de,Qb]) fun _ _=>rfl
 have hw (n:V) (hb:1<=n) :
   (q6 P Q).filter (fun p=>p.Prime /\ p ∣ n)=(n.primeFactorsList.filter (fun p=>decide (P<=p /\ p<=Q))).toFinset:=by
  ext p;simp only[q5,qb,List.mem_toFinset,List.mem_filter,vc,kz (by omega:n ≠ 0)];tauto
 have g2 (t:Z) :
   (∑ n∈(q6 X (2*X)).filter inS_big,f n*((n:O)^(-(1:O)-I*(t:O)))) -
    (∑ v∈q6 vMin hg,d4 f P Q H v t*d8 f inS_small P Q X H v t) =
   ∑ n∈Ix,e n*((n:O)^(-(1:O)-I*(t:O))):=by
  let u (n:V):O:=(n:O)^(-(1:O)-I*(t:O));change (∑ n∈(q6 X (2*X)).filter inS_big,f n*u n)-(∑ v∈Iv,_)=∑ n∈Ix,e n*u n
  rw[show ∑ n∈(q6 X (2*X)).filter inS_big,f n*u n=∑ n∈Ix,cF n*u n by
    have hy:(q6 X (2*X)).filter inS_big ⊆ Ix:=fun n hn=>by simp only[Ix,q5,qb] at hn ⊢;omega
    rw[<- k8 hy fun n _ hn=>by
     dsimp[cF];rw[zi (by simpa[q5,qb,Qb] using hn),vr]]
    exact q2 rfl fun n hn=>by simp only[q5,qb] at hn;dsimp[cF];rw[zP ⟨hn.1.1,hn.1.2,hn.2⟩],
   show ∑ v∈Iv,d4 f P Q H v t*d8 f inS_small P Q X H v t=∑ n∈Ix,hi n*u n by
    rw[q2 rfl fun v _=>show d4 f P Q H v t*d8 f inS_small P Q X H v t =∑ n∈Ix,(∑ p∈Bk v,∑ m∈r v,if p*m=n then f p*w m else 0)*u n by
     dsimp[d4,d8];rw[x8,<- w5, <- qW (s:=Bk v ×ˢ r v) (g:=fun x:V × V=>x.1*x.2) (t:=Ix) fun x hx=>by
       simp only[Ix,r,zN,q5,qb] at hx ⊢;have hh:=qK (dM hP hH hx.1).1 ((zB _).trans (by exact_mod_cast hx.2.1.1:(dp X H v:Z)<=x.2)) (by positivity) (by positivity);rw[Qp _ (jk _).ne'] at hh
       exact ⟨by exact_mod_cast hh,by exact_mod_cast (show (x.1:Z)*x.2<=6*X from (hd hx.1 hx.2.1.2).trans (by nlinarith only[ga,l]))⟩]
     refine q2 rfl fun n _=>?_;rw[<- w5,<- qG,ji]
     exact q2 rfl fun x hx=>by simp only[q5] at hx;dsimp[u,w];rw[<- hx.2,c3];ring,
     z5]
    exact q2 rfl fun _ _=>by dsimp[hi];rw[ji],
   <- xe]
  exact q2 rfl fun _ _=>by dsimp[e];ring
 have ks:∀ n∈Ix,‖e n‖<=2:=fun n hn=>by
  have hb:1<=n:=by have:=(qb.mp hn).1;omega
  dsimp[e];refine (xT _ _).trans (by linarith[
   (show ‖cF n‖<=1 by dsimp[cF];split_ifs;exact h6 n;simp),
   (calc ‖hi n‖<=∑ v∈Iv,∑ p∈Bk v,if p ∣ n then wR (n/p) else 0 := (qe _ _).trans (q4 fun v _=>(qe _ _).trans (q4 fun p hp=>by
       rw[he n v p (q5.mp hp).2.1];split_ifs with h1 h2
       . dsimp[w,wR];rw[q8,xm,zo,<- kd];exact qf (jL (h6 p) (qy _) (h6 _)) (by positivity)
       . exact (h2 h1.1).elim
       . rw[wC];dsimp[wR];positivity
       . simp))
    _ = ∑ p∈(q6 P Q).filter qh,if p ∣ n then wR (n/p) else 0:=hr _
    _ = ∑ p∈(q6 P Q).filter (fun p=>p.Prime /\ p ∣ n),wR (n/p):=by rw[<- qG];exact q2 (by ext p;simp[Qb]) fun _ _=>rfl
    _ <= 1:=by
      rw[DX hb,hw n hb];by_cases h0:d7 P Q n=0
      . rw[h0,vU,div_zero];norm_num
      . exact (zR (by exact_mod_cast jY h0)).mpr (by exact_mod_cast List.toFinset_card_le _))])
 let z:=zX ((X:Z)*eH);let vd:=z6 (2*(X:Z)*eH);let E_edge':=q6 X z ∪ q6 (2*X+1) vd;let h5:=Ix.filter fun n=>∃ p∈q6 P Q,p.Prime /\ p^2 ∣ n
 have hk:∀ n∈Ix,e n ≠ 0->n∈j ∪ E_edge' ∪ h5:=fun n hn ha=>by
  have k1:=qb.mp hn;have hb:1<=n:=by omega
  have hl (h1:¬ (X<=n /\ n<=2*X /\ inS_big n)) (h2:∀ v∈Iv,∀ p∈Bk v,∀ m∈r v,p*m ≠ n):False := ha (by dsimp[e,cF,hi];rw[zi h1,k4 fun v hv=>k4 fun p hp=>k4 fun m hm=>zi (h2 v hv p hp m hm),kH]);by_cases hgt2X:2*X < n
  .
   by_cases hleHi:n<=vd
   . exact kq _ (kO _ (kO _ (qb.mpr ⟨by omega,hleHi⟩)))
   .
    exact (hl (by omega) fun _ _ p hp m hm h8=>hleHi (zT ((show (n:Z)=(p:Z)*m by exact_mod_cast h8.symm) ▸
     hd hp (qb.mp (q5.mp hm).1).2))).elim
  .
   push Not at hgt2X
   by_cases hh:n<=z
   . exact kq _ (kO _ (kq _ (qb.mpr ⟨k1.1,hh⟩)))
   push Not at hh
   by_cases hsq:∃ p∈q6 P Q,p.Prime /\ p^2 ∣ n
   . exact kO _ (q5.mpr ⟨hn,hsq⟩)
   push Not at hsq
   by_cases hS:inS_big n
   .
    by_cases hom0:d7 P Q n=0
    . exact kq _ (kq _ (q5.mpr ⟨qb.mpr ⟨k1.1,hgt2X⟩,hS,hom0⟩))
    exfalso;apply ha;dsimp[e,cF];rw[zP ⟨k1.1,hgt2X,hS⟩,sub_eq_zero];symm
    calc hi n=∑ v∈Iv,∑ p∈Bk v,if p ∣ n then f n*((wR (n/p):Z):O) else 0 :=
          q2 rfl fun v _=>q2 rfl fun p hp=>by
            have k0:=q5.mp hp;have ku:=k0.2.1;have h3:=qb.mp k0.1;rw[he n v p ku];by_cases hpn:p ∣ n
            · have gg:=xx (qZ hb hpn) ku.pos;have hz:=qm hpn
              have gf:=dM hP hH hp;have vw:(p:Z)*((n/p:V):Z)=n:=by exact_mod_cast hz
              have h4:n/p∈r v:=q5.mpr ⟨qb.mpr ⟨Nat.ceil_le.mpr (by
                rw[qn (jk _)]
                nlinarith only[((zB _).trans (by exact_mod_cast hh.le:(z:Z)<=n)).trans
                  (vw ▸ q3 gf.2.le (q7 _)),jk sH]),
                zT ((qB (jk _)).mpr ((q1 gf.1 (q7 _)).trans
                  (by rw[qv,vw];exact_mod_cast hgt2X)))⟩,
                (hf p (n/p) ku h3.1 h3.2 gg).mp (hz.symm ▸ hS)⟩
              rw[zP ⟨hpn,h4⟩,zP hpn];dsimp[w,wR];rw[<- kd,<- kb p (n/p) ku h3.1 h3.2 gg,hz];push_cast;ring
            · rw[zi (fun h=>hpn h.1),zi hpn]
      _ = ∑ p∈(q6 P Q).filter (fun p=>p.Prime /\ p ∣ n),f n*((wR (n/p):Z):O):=by rw[hr,<- qG];exact q2 (by ext p;simp[Qb]) fun _ _=>rfl
      _ = f n:=by
          rw[<- qc,<- xA,DX hb,hw n hb];let Lp:=n.primeFactorsList.filter fun p=>decide (P<=p /\ p<=Q)
          have ka:Lp.Nodup:=List.nodup_iff_count_le_one.mpr fun p=>by
            by_contra hgt;push Not at hgt
            have h4:=List.count_pos_iff.mp (by omega:0 < Lp.count p);simp only[Lp,List.mem_filter,vc,kz (by omega:n ≠ 0)] at h4
            exact hsq p (qb.mpr h4.2) h4.1.1 ((h4.1.1.pow_dvd_iff_le_factorization (by omega)).mpr (by
              rw[<- Nat.primeFactorsList_count_eq];have:Lp.count p<=n.primeFactorsList.count p:=List.Sublist.count_le p List.filter_sublist;omega))
          rw[List.toFinset_card_of_nodup ka];change f n*(((d7 P Q n:Z)/d7 P Q n:Z):O)=f n;rw[Xq (by exact_mod_cast hom0)];simp
   .
    exact (hl (fun h=>hS h.2.2) fun _ _ p hp m hm h8=>by
     have k0:=q5.mp hp;have h3:=qb.mp k0.1
     exact hS (h8 ▸ (hf p m k0.2.1 h3.1 h3.2 (jY fun h0=>by simp[h0] at h8;omega)).mpr (q5.mp hm).2)).elim
 have h9 (a b:V) (B:Z) (hB:(b:Z)<=B) (hBa:(a:Z)<=B+1):((q6 a b).card:Z)<=B+1-a:=by
  by_cases h:b < a
  . rw[js (by omega)];simp;linarith
  . push Not at h;rw[qx,zU (by omega)];push_cast;linarith
 have vi:(E_edge'.card:Z)<=6*X*sH+4:=by
  have gj:0<=(X:Z)*sH:=by positivity
  have h1:=h9 X z (X+2*X*sH+1) ((zE (by positivity)).le.trans (by nlinarith only[hq,l])) (by linarith);have h2:=h9 (2*X+1) vd (2*X+4*X*sH) ((qT (by positivity)).trans (by nlinarith only[hq,l])) (by push_cast;linarith)
  have hu:(E_edge'.card:Z)<=(q6 X z).card+(q6 (2*X+1) vd).card:=by exact_mod_cast vn _ _
  push_cast at h2;linarith
 have gc:(h5.card:Z)<=12*X/P:=by
  let D (p:V):=(q6 1 (6*X)).filter fun n=>p^2 ∣ n
  have gd:h5 ⊆ (q6 P Q).biUnion D:=fun n hn=>by
   simp only[h5,Ix,q5,qb] at hn;rcases hn.2 with ⟨p,hp,_,gi⟩
   exact Qn.mpr ⟨p,qb.mpr hp,q5.mpr ⟨qb.mpr ⟨by omega,hn.1.2⟩,gi⟩⟩
  calc (h5.card:Z)<=∑ p∈q6 P Q,((D p).card:Z):=by exact_mod_cast (z4 gd).trans Qx
    _ <= ∑ p∈q6 P Q,(6*X)/(p:Z)^2:=q4 fun p hp=>by
        have g1:0 < p:=by have:=(qb.mp hp).1;omega
        have hy:D p ⊆ (q6 1 (6*X/p^2)).image fun k=>p^2*k:=fun n hn=>by
          simp only[D,q5,qb,wG] at hn ⊢;exact ⟨n/p^2,⟨xx (qZ hn.1.1 hn.2) (xP g1 2),xJ hn.1.2⟩,qm hn.2⟩
        exact (yK.mpr (show (D p).card<=6*X/p^2 from (z4 hy).trans (yD.trans (by simp[qx])))).trans
          ((qB (by positivity)).mpr (by exact_mod_cast qQ (6*X) (p^2)))
    _ = 6*X*∑ p∈q6 P Q,(1:Z)/(p:Z)^2:=by rw[qc];exact q2 rfl fun _ _=>by ring
    _ <= 6*X*(2/P):=by have ho:=DW (P-1) Q;rw[show P-1+1=P by omega] at ho;exact q1 ho (by positivity)
    _ = 12*X/P:=by ring
 simp_rw [g2]
 let hj:=Ix.filter fun n=>e n ≠ 0;let R:Z:=sH+1/P+1/X+(j.card:Z)/X;let R':Z:=6*sH+12*(1/P)+4*(1/X)+(j.card:Z)/X
 have k2:∑ n∈Ix,‖e n‖^2/(n:Z)^2<=(4/X)*R':=by
  have hu:(hj.card:Z)<=j.card+E_edge'.card+h5.card:=by
   exact_mod_cast (z4 fun n hn=>by simp only[hj,q5] at hn;exact hk n hn.1 hn.2).trans
    ((vn _ _).trans (J9 (vn _ _) zf))
  rw[show ∑ n∈Ix,‖e n‖^2/(n:Z)^2=∑ n∈hj,‖e n‖^2/(n:Z)^2 by
   symm;exact k8 (xi _ _) fun n hn ha=>by simp only[hj,q5,hn,QP,not_not] at ha;simp[ha]]
  calc _ <= ∑ _n∈hj,(4/(X:Z)^2):=q4 fun n hn=>by
        have k1:=(qb.mp (q5.mp hn).1).1
        exact xD (by norm_num) (by nlinarith only[ks n (q5.mp hn).1,qy (e n)]) (by positivity)
          (by nlinarith only[show (X:Z)<=n by exact_mod_cast k1,l])
    _ = (hj.card:Z)*(4/(X:Z)^2):=by simp
    _ <= (j.card+(6*X*sH+4)+12*X/P)*(4/(X:Z)^2):=q3 (by linarith) (by positivity)
    _ = _:=by dsimp[R',sH];field_simp[l.ne',h7.ne',ht.ne'];ring
 refine (e1 gh (by omega:X<=6*X) (by linarith:0 < T) e).trans ((q1 k2 (by positivity)).trans ?_)
 calc _ = ((4*T+24*((6*X:V):Z))*(4/X))*R':=by ring
   _ <= (600*(T/X+1))*(12*R):=qK
       (by push_cast;rw[show (4*T+24*(6*(X:Z)))*(4/X)=16*(T/X)+576 by field_simp[l.ne'];ring];linarith[show 0<=T/(X:Z) by positivity])
       (by dsimp[R,R'];linarith[gb,show 0<=1/(P:Z) by positivity,show 0<=1/(X:Z) by positivity,show 0<=(j.card:Z)/X by positivity])
       (by dsimp[R'];positivity) (by positivity)
   _ <= 40000*(T/X+1)*R:=by nlinarith only[show 0<=(T/(X:Z)+1)*R by dsimp[R];positivity]
end
section
open scoped BigOperators
open Finset Real Complex Filter Topology
lemma dn {f:V->O} (hf:∀ n,‖f n‖<=1) {s:O} (hs:1 < s.re) :
  ‖LSeries f s‖<=1+1/(s.re-1):=by
 let d:=s.re-1;have l:0 < d:=sub_pos.mpr hs
 refine (w6 (xr (fun n _=>hf n) hs).norm).trans
  (tsum_le_of_sum_range_le (fun _=>qy _) fun N=>?_)
 have h:∀ m:V,1<=m->∑ n∈qu (m+1),‖jx f s n‖<=1+(1-(m:Z)^(-d))/d:=by
  intro m hm;induction m,hm using zY with
  | base=>simp[kp,xZ,hf 1]
  | succ k hk ih =>
   have z:(1:Z)<=k:=by exact_mod_cast hk
   have ht:‖jx f s (k+1)‖<=((k+1:V):Z)^(-s.re):=by
    rw[xZ (by omega),xm,show ((k+1:V):O)=(((k+1:V):Z):O) by norm_cast,qi (by positivity),xt (by positivity),<- zL]
    exact qf (hf _) (by positivity)
   have w:∀ x∈xa (k:Z) ((k+1:V):Z),HasDerivAt (fun t:Z=>t^(-d)) (-d*x^(-s.re)) x:=fun x hx=>by
    simpa[show -d-1=-s.re by dsimp[d];ring] using w8 (p:=-d) (x:=x) (Or.inl (by linarith[hx.1]))
   obtain ⟨c,hc,j⟩:=wS (fun t:Z=>t^(-d)) _ (by push_cast;linarith)
    (fun x hx=>(w x hx).continuousAt.continuousWithinAt) (fun x hx=>w x (kE hx))
   rw[show ((k+1:V):Z)-k=1 by push_cast;ring,ZF] at j
   have v:=qX (lt_trans (by linarith) hc.1) hc.2.le (by linarith:-s.re<=0);have r:((k+1:V):Z)^(-s.re)<=((k:Z)^(-d)-((k+1:V):Z)^(-d))/d:=(by rw[qB l];nlinarith only[j,v,l])
   rw[kp,show (1-((k+1:V):Z)^(-d))/d =(1-(k:Z)^(-d))/d+((k:Z)^(-d)-((k+1:V):Z)^(-d))/d by ring]
   linarith
 rcases N with _ | _ | m
 . simp;positivity
 . simp;positivity
 .
  linarith[h (m+1) (by omega),show 0<=((m+1:V):Z)^(-d)/d by positivity,
   show (1-((m+1:V):Z)^(-d))/d=1/d-((m+1:V):Z)^(-d)/d by ring]
lemma e6 {q:V} (j:qg O q) {s:O} (hs:1 < s.re) :
  (‖LSeries (fun n:V=>(j n:O)) s‖)⁻¹<=1+1/(s.re-1):=by
 have l:‖LSeries (fun n:V=>(j n:O)) s‖ *‖LSeries ((fun n:V=>(j n:O))*fun n:V=>(xv n:O)) s‖=1:=(by rw[<- q8,ZY j hs,wK]);rw[<- Z7 l];refine dn (fun n=>?_) hs;change ‖j n*(xv n:O)‖<=1;rw[q8,norm_intCast]
 exact jL (j.norm_le_one n) (zl _) (by by_cases h:vF n <;> simp[xv,h])
lemma n9 {A B:V} (hA:1<=A) (z:A<=B) {α σ:Z} (hα:0<=α) (hσ:0<=σ)
  (u:V->O) {M:Z} (hU:∀ U∈q6 A B,‖∑ n∈q6 A U,u n‖<=M) :
  ‖∑ n∈q6 A B,((((n:Z)+α)^(-σ):Z):O)*u n‖<=M*((A:Z)+α)^(-σ):=by
 let w (n:V):Z:=((n:Z)+α)^(-σ);let S (k:V):O:=∑ n∈q6 A k,u n;let P (k:V):O:=∑ n∈q6 A k,(w n:O)*u n
 have r:∀ k,A<=k->k<=B->‖P k-(w k:O)*S k‖<=(w A-w k)*M:=by
  intro k hk;induction k,hk using zY with
  | base=>intro _;simp[P,S]
  | succ k hk ih =>
   intro h0
   have v:q6 A (k+1)=insert (k+1) (q6 A k):=by ext x;simp only[qb,jn];omega
   have h:w (k+1)<=w k:=qX
    (by linarith[(by exact_mod_cast x5 hA hk:(1:Z)<=k)]) (by push_cast;linarith) (by linarith)
   let t:O:=((w k-w (k+1):Z):O)*S k
   rw[show P (k+1)-(w (k+1):O)*S (k+1)=(P k-(w k:O)*S k)+t by
    dsimp[P,S,t];rw[v,xk (by simp),xk (by simp)];push_cast;ring]
   have h2:‖t‖<=(w k-w (k+1))*M:=(by dsimp[t];rw[q8,norm_real,norm_of_nonneg (vC.mpr h)];exact q1 (hU k (qb.mpr ⟨hk,by omega⟩)) (vC.mpr h));linarith[qU (P k-(w k:O)*S k) t,ih (by omega)]
 have j:0<=w B:=zz (by positivity) _;have h1:‖(w B:O)*S B‖<=w B*M:=(by rw[q8,norm_real,norm_of_nonneg j];exact q1 (hU B (qb.mpr ⟨z,zf⟩)) j);have l:=qU (P B-(w B:O)*S B) ((w B:O)*S B);rw[sub_add_cancel] at l;change ‖P B‖<=M*w A;linarith[r B z zf]
lemma DQ {q L R:V} (hq:1<=q) (h4:q<=L) (h5:L<=R)
  (ψ:qg O q) {σ τ C:Z} (z:1<=σ) (hC:0<=C)
  (h3:∀ r < q,(L+q-r)/q<=(R-r)/q ->‖∑ m∈q6 ((L+q-r)/q) ((R-r)/q),((((m:Z)+(r:Z)/q:Z):O)^(-((σ:O)+I*τ)))‖<=C) :
  ‖∑ n∈q6 (L+1) R,ψ n*((n:O)^(-((σ:O)+I*τ)))‖<=C:=by
 let s:O:=(σ:O)+I*τ;let lo (r:V):=(L+q-r)/q;let hi (r:V):=(R-r)/q;let t (r m:V):O:=(((m:Z)+(r:Z)/q:Z):O)^(-s)
 have j:(0:Z) < q:=by exact_mod_cast hq
 rw[<- qW (g:=fun n=>n % q) (t:=qu q) fun n _=>qV.mpr (x7 n hq)]
 have v:‖(q:O)^(-s)‖<=1/(q:Z):=by
  rw[show (q:O)=((q:Z):O) by norm_cast,qi j,
   show (-s).re=-σ by simp[s],xt j.le,yd]
  exact qd j ((xz _).symm.le.trans (qk (by exact_mod_cast hq) z))
 calc _ <= ∑ _r∈qu q,(1/(q:Z))*C:=(qe _ _).trans (q4 fun r hr=>by
       have w:=qV.mp hr
       rw[show ∑ n∈(q6 (L+1) R).filter (fun n=>n % q=r),ψ n*((n:O)^(-s)) =
           ψ r*((q:O)^(-s))*∑ m∈q6 (lo r) (hi r),t r m by
         rw[qc];refine j3 (fun n=>n/q) (fun m=>q*m+r) ?_ ?_ ?_ ?_ ?_
         · intro n hn;simp only[q5,qb,lo,hi] at hn ⊢
           have hd:=qN n q;exact ⟨(jS hq).mpr (by omega),(qF hq).mpr (by rw[qv];omega)⟩
         · intro m hm;simp only[qb,q5,lo,hi] at hm ⊢
           have h1:=(jS hq).mp hm.1;have h2:=(qF hq).mp hm.2;rw[qv m q] at h2
           exact ⟨⟨by omega,by omega⟩,by rw[XH,wX w]⟩
         · intro n hn;simp only[q5] at hn;rw[<- hn.2,qN]
         · intro m _;rw[XI hq,XB w,xL]
         · intro n hn;simp only[q5] at hn
           have l:q*(n/q)+r=n:=by rw[<- hn.2,qN]
           have h0:(n:Z)=(q:Z)*(((n/q:V):Z)+(r:Z)/q):=(by nth_rw 1 [<- l];push_cast;field_simp[j.ne']);rw[xS ψ (by rw[<- l];push_cast;simp:(n:ZMod q)=r),zr];congr 1;dsimp[t]
           rw[show (n:O)=((n:Z):O) by norm_cast,h0,zu,mul_cpow_ofReal_nonneg j.le (by positivity)];simp]
       rw[q8,q8]
       have hS:‖∑ m∈q6 (lo r) (hi r),t r m‖<=C:=by
         by_cases h:lo r<=hi r
         · exact h3 r w h
         · rw[js (by omega)];simpa using hC
       exact (q3 (kf (qy _) (ψ.norm_le_one r)) (qy _)).trans
         (qK v hS (qy _) (by positivity)))
   _ = C:=by simp;field_simp[j.ne']
set_option maxHeartbeats 600000 in
lemma g0 {q:V} (hq:1<=q) (ψ:qg O q) {K:V} (hK:4<=K) :
  ∃ hi:Z,16<=hi /\ ∀ X ≥ hi,∀ σ:Z,1 < σ->σ<=2->∀ τ:Z,1<=|τ|->|τ|<=4*X ->‖LSeries (fun n:V=>(ψ n:O)) ((σ:O)+I*τ)‖<=(2/(K:Z))*q0 X:=by
 let E:Z:=3*K;let k0:=zX E+2;let p2:Z:=((2^k0:V):Z);let C:Z:=64*(5:Z)^k0*(4*(k0.factorial:Z)+40*(5:Z)^k0);let h7:Z:=1/(2*K*p2)
 have h6:(0:Z) < K:=by exact_mod_cast (show 0 < K by omega)
 have gp:(4:Z)<=K:=by exact_mod_cast hK
 have hE:1<=E:=by dsimp[E];linarith
 have g1:0 < h7:=by dsimp[h7,p2];positivity
 have hy:0<=C:=by dsimp[C];positivity
 obtain ⟨hi,k1⟩:=eventually_atTop.mp <| (zx (100:Z)).and <|
  ((tendsto_rpow_atTop (by positivity:(0:Z) < 1/(2*K))).eventually_ge_atTop (100*q+16)).and <|
  ((tendsto_order.mp (isLittleO_log_rpow_atTop g1).tendsto_div_nhds_zero).2 _ (by positivity:(0:Z) < 1/(1000*C+1))).and <|
  tendsto_log_atTop.eventually_ge_atTop (K*(100*(q:Z)+100))
 refine ⟨max 16 hi,qt _ _,fun X hX σ h0 vi τ vd hl=>?_⟩;obtain ⟨k2,hf,hu,he⟩:=k1 X (le_of_max_le_right hX)
 have w:0 < X:=by linarith
 have hb:(0:Z) < q:=by exact_mod_cast hq
 have ht:(1:Z)<=q:=by exact_mod_cast hq
 let L:=q0 X;let X1:=X^(1/(2*(K:Z)));let s:O:=(σ:O)+I*τ;let g (n:V):O:=ψ n*((n:O)^(-s));let Q:Z:=4*(q:Z)*|τ| ^ 2+4*q;let v:=z6 (X^(1/(K:Z)));let l:=max v (zX Q);have ga:v<=l:=qt _ _;have hh:X1^2=X^(1/(K:Z)):=(by dsimp[X1];rw[<- qS,<- zA w.le];congr 1;push_cast;field_simp[h6.ne']);have gi:100*q+16<=v:=zT (by push_cast;nlinarith only[hf,hh,ht])
 have g2:4*X<=X^(3/2:Z):=by
  have h4:4<=√X:=(xg (by norm_num) (zC _)).mp (by rw[sq_sqrt w.le];linarith)
  rw[show X^(3/2:Z)=X*√X by rw[xo,<- wh w.le (by norm_num)];congr 1;norm_num]
  nlinarith only[h4,w]
 refine le_of_tendsto ((Xc ψ (by simp[h0])).LSeriesHasSum.tendsto_sum_nat.comp
  (tendsto_add_atTop_nat 1)).norm (eventually_atTop.mpr ⟨l+2*q,fun B hB=>?_⟩)
 dsimp only[vq]
 rw[show ∑ n∈qu (B+1),jx (fun n:V=>(ψ n:O)) s n=∑ n∈q6 1 B,g n by
  rw[<- k8 (s₁:=q6 1 B) (fun n hn=>by simp only[qb,qV] at hn ⊢;omega) fun n hn gl=>by
   have:n=0:=by simp only[qb,qV] at hn gl;omega
   simp[this]]
  exact q2 rfl fun n hn=>by
   dsimp[g];rw[xZ (by have:=(qb.mp hn).1;omega),qE,QS]]
 have gd (a b c:V) (hab:a<=b+1) (hbc:b<=c):∑ n∈q6 a c,g n=∑ n∈q6 a b,g n+∑ n∈q6 (b+1) c,g n:=(by rw[<- vt (Zi.mpr fun _ h1 h2=>by simp only[qb] at h1 h2;omega)];congr 1;ext;simp only[qb,jG];omega);rw[gd 1 v B (by omega) (by omega),gd (v+1) l B (by omega) (by omega)]
 have go:‖∑ n∈q6 1 v,g n‖<=(1/(K:Z))*L+1 :=
  calc _ <= ∑ n∈q6 1 v,(1:Z)/n:=(qe _ _).trans (q4 fun n hn=>by
        have ka:=(qb.mp hn).1
        dsimp[g];rw[q8,show (n:O)=((n:Z):O) by norm_cast,
          qi (by exact_mod_cast ka),show (-s).re=-σ by simp[s],xt (q7 n),<- zL]
        exact (kf (by positivity) (ψ.norm_le_one n)).trans
          (qd (by exact_mod_cast ka) ((xz _).symm.le.trans
            (qk (by exact_mod_cast ka) h0.le))))
    _ <= 1+q0 v:=DL v (by omega)
    _ <= _:=by have vw:=qM (by exact_mod_cast (show 0 < v by omega)) (qT (by positivity));rw[j9 w] at vw;linarith
 have gm:‖∑ n∈q6 (l+1) B,g n‖<=10 := DQ hq (by omega) (by omega) ψ h0.le (by norm_num) fun r hr gq=>by
   let A:=(l+q-r)/q;have gg:1<=A:=xx (by omega) hq
   have gb:|τ| ^ 2<=(A:Z):=by
    have hx:Q<=l:=(zB Q).trans (yK.mpr (qs v _))
    have h1:l<=q*A+q:=by dsimp[A];have:=x7 (l+q-r) hq;have:=qN (l+q-r) q;omega
    dsimp[Q] at hx;nlinarith only[hx,(by exact_mod_cast h1:(l:Z)<=q*A+q),hb]
   refine (a5 gg gq (by positivity) h0.le (abs_pos.mp (by linarith))).trans ?_;have h1:2/|τ|<=2:=(qn (by linarith)).mpr (by linarith);have gc:=gb.trans ((xz _).symm.le.trans (qk (by exact_mod_cast gg) h0.le))
   have h2:(2+2*σ+2*|τ|)/(A:Z)^σ<=8:=by rw[qn (by positivity)];nlinarith only[vi,vd,gc]
   linarith
 have gn:‖∑ n∈q6 (v+1) l,g n‖<=10:=by
  by_cases hE2:l<=v
  . rw[js (by omega)];simp
  push Not at hE2
  have hg:l=zX Q:=(by dsimp only[l] at hE2 ⊢;exact kx (le_of_lt (ZI fun h=>by rw[kV h] at hE2;omega)))
  have ku:4<=|τ|:=by
   by_contra hlt;push Not at hlt
   have gk:|τ| ^ 2<=16:=by nlinarith only[hlt,zl τ]
   have h1:Q<=68*q:=by dsimp[Q];nlinarith only[gk,hb]
   have hc:=(zE (by dsimp[Q];positivity:0<=Q)).le
   have:l<=68*q+1:=by rw[hg];exact_mod_cast (by push_cast;linarith:(zX Q:Z)<=((68*q+1:V):Z))
   omega
  have gh:16<=|τ| ^ 2:=by nlinarith only[ku]
  refine DQ hq (by omega) ga ψ h0.le (by norm_num) fun r hr hM=>?_;let ha:=(v+q-r)/q;let z:=(l-r)/q;let φ (m:V):Z:=(m:Z)+(r:Z)/q
  have h8:X1<=ha:=by
   have h1:v<=q*ha+q:=by dsimp only[ha];have:=x7 (v+q-r) hq;have:=qN (v+q-r) q;omega
   nlinarith only[hf,hh,z9 (X^(1/(K:Z))),(by exact_mod_cast h1:(v:Z)<=q*ha+q),ht]
  have gj:2<=ha:=by exact_mod_cast ((by dsimp[X1];linarith:(2:Z)<=X1).trans h8)
  have h9:(z:Z)<=5*|τ| ^ 2:=by
   have h1:(q:Z)*z<=l:=by exact_mod_cast (jQ (l-r) q).trans (ws l r)
   have h2:(l:Z)<=Q+1:=by rw[hg];exact (zE (by dsimp[Q];positivity)).le
   dsimp[Q] at h2;nlinarith only[h1,h2,ht,gh]
  have hz (A' B':V) (hMA:ha<=A') (hAB':A'<=B') (hB2:B'<=2*A') (hBM:B'<=z) :
    ‖∑ m∈q6 A' B',((φ m:O)^(-s))‖<=C*X^(-h7):=by
   have hp:X1<=A':=h8.trans (by exact_mod_cast hMA)
   have hτ_lo':(A':Z)^(1/4:Z)<=|-τ|:=by
    rw[yP]
    have h5:(A':Z)<=|τ| ^ (4:V):=by
     rw[show |τ| ^ (4:V)=(|τ| ^ 2)^2 by ring]
     nlinarith only[(yK.mpr (hAB'.trans hBM)).trans h9,gh,qq |τ|]
    calc _ <= (|τ| ^ (4:V))^(1/4:Z):=zs (q7 _) h5 (by norm_num)
      _ = |τ|:=by rw[<- qS,<- zA (zl _)];norm_num
   have hτ_hi':|-τ|<=(A':Z)^E:=by
    rw[yP];have ks:=zs (by dsimp[X1];positivity) hp (by linarith:0<=E);dsimp[X1] at ks
    rw[<- zA w.le,show 1/(2*(K:Z))*E=3/2 by dsimp[E];field_simp[h6.ne']] at ks
    exact hl.trans (g2.trans ks)
   rw[show ∑ m∈q6 A' B',((φ m:O)^(-s)) =∑ m∈q6 A' B',(((φ m^(-σ):Z):O)*((φ m:O)^(I*((-τ:Z):O)))) from q2 rfl fun m hm=>by
    have gu:(1:Z)<=m:=by exact_mod_cast (show 1<=m by have:=(qb.mp hm).1;omega)
    have ho:0 < φ m:=by dsimp[φ];positivity
    rw[v7 ho.le,<- w3 _ _ (by exact_mod_cast ho.ne')];congr 1;dsimp[s];push_cast;ring]
   refine (n9 (by omega) hAB' (by positivity) (by linarith) _ fun U hU =>dV hE (by omega) (qb.mp hU).1 ((qb.mp hU).2.trans (by omega))
     (by positivity) ((zR hb).mpr (by exact_mod_cast hr.le)) hτ_lo' hτ_hi').trans ?_
   have hw:((A':Z)+(r:Z)/q)^(-σ)<=(A':Z)^(-1:Z) := (qX (by exact_mod_cast (show 0 < A' by omega))
     (by linarith[show (0:Z)<=(r:Z)/q by positivity]) (by linarith)).trans
     (qk (by exact_mod_cast (show 1<=A' by omega)) (by linarith))
   have hv:(A':Z)^(-(1:Z)/p2)<=X^(-h7):=by
    have h1:=qX (by dsimp[X1];positivity) hp
     (by rw[yn];exact neg_nonpos.mpr (by dsimp[p2];positivity):-(1:Z)/p2<=0)
    dsimp[X1] at h1;rw[<- zA w.le] at h1;exact h1.trans (ql (by congr 1;dsimp[h7,p2];ring))
   refine (q1 hw (by positivity)).trans ?_
   rw[zr,<- xE (by exact_mod_cast (show 0 < A' by omega)),show 1-1/p2+-1=-(1:Z)/p2 by ring]
   exact q1 hv hy
  have hk:((jE 2 z+1:V):Z)<=10*L:=by
   have hd:=qM (by positivity)
    ((by exact_mod_cast jN 2 (by omega:z ≠ 0):(2:Z)^jE 2 z<=z).trans
     (by nlinarith only[h9,hl,k2,qq X,zl τ]:(z:Z)<=X^(3:V)))
   rw[zw,zw] at hd;push_cast at hd ⊢;nlinarith only[hd,log_two_gt_d9,he,gp,ht,q7 (α:=Z) (jE 2 z)]
  rw[<- qW (g:=fun m=>jE 2 m) (t:=q6 0 (jE 2 z))
   fun m hm=>qb.mpr ⟨Zf _,yj (qb.mp hm).2⟩]
  calc _ <= ∑ _j∈q6 0 (jE 2 z),(C*X^(-h7)):=(qe _ _).trans (q4 fun j _=>by
        let A':=max ha (2^j);let B':=min z (2^(j+1)-1)
        rw[show (q6 ha z).filter (fun m=>jE 2 m=j)=q6 A' B' by
          ext m;simp only[q5,qb,A',B',QW,le_min_iff];refine ⟨fun ⟨⟨h1,h2⟩,hj⟩=>?_,fun ⟨⟨h1,h2⟩,h3,h4⟩=>⟨⟨h1,h3⟩,?_⟩⟩
          · have kb:=jN 2 (by omega:m ≠ 0)
            have gf:=wT (by norm_num:1 < 2) m
            rw[hj] at kb gf;exact ⟨⟨h1,kb⟩,h2,by omega⟩
          · have gv:1<=2^j:=wv
            have gs:1<=2^(j+1):=wv;have kb:=(Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h2;have gf:jE 2 m < j+1:=(Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (by omega)
            omega]
        by_cases hle':B' < A'
        · rw[js (by omega)];simp;positivity
        · push Not at hle'
          exact hz A' B' (qt _ _) hle'
            (by have h1:B'<=2^(j+1)-1:=xn _ _;have h2:2^j<=A':=qs _ _;rw[Zt] at h1;omega)
            (xM _ _))
    _ = ((jE 2 z+1:V):Z)*(C*X^(-h7)):=by simp[qx]
    _ <= (10*L)*(C*X^(-h7)):=q3 hk (by positivity)
    _ = 10*C*(L*X^(-h7)):=by ring
    _ <= 10*C*(1/(1000*C+1)):=q1
        (by rw[xt w.le,<- qE];exact hu.le) (by positivity)
    _ <= 10:=by rw[wl,qn (by positivity)];nlinarith only[hy]
 have gr:=(qU _ _).trans (qL go ((qU _ _).trans (qL gn gm)))
 have gw:21<=(1/(K:Z))*L:=by rw[yH,qB h6];nlinarith only[he,h6,ht]
 linarith[show (1/(K:Z))*L+(1/(K:Z))*L=(2/(K:Z))*L by ring]
lemma DS {q:V} [vz q] (χ:qg O q) :
  ∃ c:Z,0 < c /\ ∀ σ:Z,1 < σ->σ<=2->∀ τ:Z,|τ|<=1 ->c<=‖LSeries (fun n:V=>(χ n:O)) ((σ:O)+I*τ)‖:=by
 let Lf:=Xf (N:=q);let j:Set O:=equivRealProdCLM.toHomeomorph ⁻¹' (xa (1:Z) 2 ×ˢ xa (-1:Z) 1);have h3:IsCompact j:=equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc);have hb (σ τ:Z) (h1:1<=σ) (h2:σ<=2) (hτ:|τ|<=1):((σ:O)+I*τ)∈j:=(by simp only[j,Set.mem_preimage,Set.mem_prod,Ze,ContinuousLinearEquiv.coe_toHomeomorph,equivRealProdCLM_apply];simp[h1,h2,(abs_le.mp hτ).1,(abs_le.mp hτ).2]);by_cases hχ:χ=1
 .
  subst hχ;let L0:O:=∏ p∈q.primeFactors,(1-(p:O)⁻¹);have v:0 < ‖L0‖:=norm_pos_iff.mpr <| prod_ne_zero_iff.mpr fun p hp h0 =>(j7 hp).ne_one (by exact_mod_cast inv_eq_one.mp (sub_eq_zero.mp h0).symm);have hc:=Metric.tendsto_nhds.mp (Xe (N:=q)) (‖L0‖/2) (half_pos v);rw[eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at hc;rcases hc with ⟨r0,h6,hf⟩;let r:=min (r0/2) (1/2);have z:0 < r:=lt_min (half_pos h6) (by norm_num)
  have h5:(j \ Ja 1 r).Nonempty:=⟨2,by simp[j],by
   simp[ZP,w4,show ‖(2:O)-1‖=1 by norm_num];linarith[xn (r0/2) (1/2)]⟩
  obtain ⟨h7,l,h9⟩:=(h3.diff Metric.isOpen_ball).exists_isMinOn h5
   (ContinuousOn.norm fun s hs=>(X9 (1:qg O q) s
    (Or.inl fun h1=>by subst h1;exact hs.2 (QM z))).continuousAt.continuousWithinAt)
  have h4:=kK (1:qg O q)
   (Or.inr fun h1=>by subst h1;exact l.2 (QM z)) l.1.1.1
  refine ⟨min (‖L0‖/(2*r)) ‖Lf 1 h7‖,lt_min (by positivity) (norm_pos_iff.mpr h4),fun σ w h8 τ hτ=>?_⟩;let s:O:=(σ:O)+I*τ;rw[<- Xd 1 (by simp[w])];by_cases hball:s∈Ja 1 r
  .
   refine (xM _ _).trans ?_
   have ha:s ≠ 1:=fun h=>by have:=xS Complex.re h;simp[s] at this;linarith
   have he:‖s-1‖ < r:=by simpa[ZP,w4] using hball
   have h1:=hf (by rw[w4];exact zq he ((xM _ _).trans (by linarith))) ha;rw[w4] at h1;have h2:‖L0‖/2<=‖s-1‖*‖Lf 1 s‖:=(by rw[<- q8];have:=Qc L0 ((s-1)*Lf 1 s);rw[yU] at this;linarith);have hd:0 < ‖s-1‖:=norm_pos_iff.mpr (sub_ne_zero.mpr ha)
   exact (qp v.le (by positivity:0 < 2*‖s-1‖) (by linarith:2*‖s-1‖<=2*r)).trans
    ((qn (by positivity)).mpr (by linarith))
  . exact (xn _ _).trans (h9 ⟨hb σ τ w.le h8 hτ,hball⟩)
 .
  obtain ⟨h7,l,h9⟩:=h3.exists_isMinOn ⟨2,by simp[j]⟩
   (ContinuousOn.norm fun s _=>(χ.differentiableAt_LFunction s (Or.inr hχ)).continuousAt.continuousWithinAt)
  refine ⟨‖Lf χ h7‖,norm_pos_iff.mpr (kK χ (Or.inl hχ) l.1.1),fun σ w h8 τ hτ=>?_⟩;rw[<- χ.LFunction_eq_LSeries (by simp[w])];exact h9 (hb σ τ w.le h8 hτ)
theorem b6 {q:V} [vz q] (χ:qg O q) {K:V} (hK:4<=K) :
  ∃ h5:Z,16<=h5 /\ ∀ X ≥ h5,∀ M:Z,X^((1:Z)/2)<=M->M<=2*X ->∀ σ:Z,1+1/q0 M<=σ->σ<=2->∀ τ:Z,|τ|<=2*X ->(K:Z)^((1:Z)/4)/(10*q0 M)<=‖LSeries (fun n:V=>(χ n:O)) ((σ:O)+zK*(τ:O))‖:=by
 let K4:Z:=(K:Z)^((1:Z)/4);obtain ⟨X1,_,hb⟩:=g0 (jY (NeZero.ne q)) (χ^2) hK;obtain ⟨c,l,h2⟩:=DS χ;obtain ⟨X2,hc⟩:=eventually_atTop.mp (tendsto_log_atTop.eventually_ge_atTop (max 4 (2*K4/c)));refine ⟨max X1 (max 16 X2),x5 (qt _ _) (qs _ _),fun X hX M h8 _ σ ha v τ h9=>?_⟩;let j:=q0 M
 have h7:0 < X:=by linarith[x5 (x5 (qt _ _) (qs _ _)) hX]
 have w:=hc X (x5 (x5 (qs _ _) (qs _ _)) hX)
 have r:q0 X/2<=j:=by have h1:=qM (by positivity) h8;rw[j9 h7] at h1;linarith
 have h3:2<=j:=by linarith[x5 (qt _ _) w]
 have z:1 < σ:=by linarith[show 0 < 1/j by positivity]
 by_cases hτ1:|τ|<=1
 .
  refine (?_:K4/(10*j)<=c).trans (h2 σ z v τ hτ1);rw[qn (by positivity)]
  nlinarith only[(qn l).mp (x5 (qs _ _) w),r,h3,l,show 0<=K4 by dsimp[K4];positivity]
 .
  push Not at hτ1
  let h0:=‖LSeries (fun n:V=>(χ n:O)) ((σ:O)+I*τ)‖
  have h:(0:Z) < K:=by exact_mod_cast (show 0 < K by omega)
  have h4:=X7 χ (x:=σ-1) (by linarith) τ
  rw[show (1:O)+((σ-1:Z):O)=(σ:O) by push_cast;ring,
   show (σ:O)+2*I*(τ:O)=(σ:O)+I*((2*τ:Z):O) by push_cast;ring,
   q8,q8,vW,vW] at h4
  have he:‖LSeries (fun n:V=>((1:qg O q) n:O)) (σ:O)‖<=2*j:=by
   have h1:=dn (f:=fun n:V=>((1:qg O q) n:O))
    (s:=(σ:O)) (fun n=>(1:qg O q).norm_le_one n) (by simp[z])
   simp only[Zw] at h1;have hf:1/(σ-1)<=j:=(qn (by linarith)).mpr (by linarith[(qn (by linarith:0 < j)).mp (by linarith:1/j<=σ-1)]);linarith
  have hg:|2*τ| = 2*|τ|:=by rw[k6,qz (by norm_num)]
  have hd:‖LSeries (fun n:V=>((χ^2) n:O)) ((σ:O)+I*((2*τ:Z):O))‖<=(4/(K:Z))*j := (hb X (x5 (qt _ _) hX) σ z v (2*τ) (by linarith) (by linarith)).trans
    ((q1 (by linarith:q0 X<=2*j) (by positivity)).trans (ql (by ring)))
  have h6:(1:Z)<=(32*j^4/K)*h0^4 := h4.trans ((qK (q3 (za (qy _) he 3) (by positivity))
    hd (qy _) (by positivity)).trans (ql (by ring)))
  refine (pow_le_pow_iff_left₀ (by positivity) (qy _) (by norm_num:4 ≠ 0)).mp ?_
  rw[kv,show K4^(4:V)=K by dsimp[K4];rw[<- qS,<- zA h.le];norm_num,qn (by positivity)]
  have h1:=q1 h6 h.le
  rw[zc,show (K:Z)*(32*j^4/K*h0^4)=32*j^4*h0^4 by field_simp[h.ne']] at h1
  change (K:Z)<=h0^4*(10*j)^4
  nlinarith only[h1,show 0<=j^4*h0^4 by positivity]
end
section
open scoped BigOperators FourierTransform
open Finset Real Complex Nat Filter Topology MeasureTheory
open intervalIntegral (integral_mono_on integral_eq_sub_of_hasDerivAt)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_sum liouville liouville_apply liouville_apply_one liouville_apply_mul)
abbrev d3 (σ t:Z):O:=(σ:O)+I*(t:O)
abbrev D7 (σ t:Z):O:=d3 σ t*d3 (σ+1) t*d3 (σ+2) t
abbrev DF (M:Z) (n:V):O:=(((1-(n:Z)/M)^2:Z):O)
abbrev Dk (y:V):=(y+1).primesBelow
abbrev Dn (y:V):=(y+1).smoothNumbers
lemma r9 (σ t:Z):(d3 σ t).re=σ:=by simp
lemma Dg {a b c:Z} (h:a<=b) (hc:0<=c):c*a<=c*b:=q1 h hc
lemma j4 {a b c:Z} (h:a<=b) (hc:0<=c):a*c<=b*c:=q3 h hc
lemma u8 {a b c:Z} (h:a<=b) (hc:0<=c):a/c<=b/c:=qf h hc
lemma p8 {a b:Z} (ha:0<=a) (hb:b<=1):b*a<=a:=kf ha hb
lemma b9 {x:Z} (h:0<=x):‖x‖=x:=xb h
lemma DV (x:Z):0 < rexp x:=jk x
lemma N2 {f:Z->O} {a b:Z} (h:a<=b):‖∫ x in a..b,f x‖<=∫ x in a..b,‖f x‖:=jh h
lemma DA {n:V} (h:n ≠ 0):0 < n:=jY h
lemma dv {α:Type*} {s:Finset α} {p:α->Prop} [xu p] {a:α} (h:a∈s.filter p):a∈s /\ p a:=q5.mp h
lemma B6 {α:Type*} {s:Finset α} {p:α->Prop} [xu p] {a:α} (h:a∈s /\ p a):a∈s.filter p:=q5.mpr h
lemma dN {a b x:V} (h:x∈q6 a b):a<=x /\ x<=b:=qb.mp h
lemma m7 {a b x:V} (h:a<=x /\ x<=b):x∈q6 a b:=qb.mpr h
lemma Dw {y n:V} (h:n∈Dn y):n ≠ 0 /\ ∀ p∈n.primeFactorsList,p < y+1:=mem_smoothNumbers.mp h
lemma p7 {n p:V} (h:p∈n.primesBelow):p < n /\ p.Prime:=mem_primesBelow.mp h
lemma DP {n:V}:0<=qa n:=k9
lemma Dx {α:Type*} {p:α->Prop} {l:Filter α} (h:∀ x,p x):∀ᶠ x in l,p x:=Eventually.of_forall h
lemma dR {α:Type*} [ZM α] (a:α):0<=‖a‖:=qy a
lemma D0 {j α:Type*} [wg α] {s:Finset j} {f g:j->α} (h:∀ x∈s,f x=g x):∑ x∈s,f x=∑ x∈s,g x:=q2 rfl h
lemma r8 {j α:Type*} [CommMonoid α] {s:Finset j} {f g:j->α} (h:∀ x∈s,f x=g x):∏ x∈s,f x=∏ x∈s,g x:=Z1 rfl h
lemma o8 {α j:Type*} [jy α] [jy j] [wg j] [ContinuousAdd j] {l:Type*} (s:Finset l) {f:l->α->j} (h:∀ i∈s,Continuous (f i)):Continuous fun a=>∑ i∈s,f i a:=kr s h
lemma n8 {α j:Type*} [jy α] [jy j] [Mul j] [ContinuousMul j] {c:j} {f:α->j} (h:Continuous f):Continuous fun x=>c*f x:=jW.mul h
lemma t3 (σ t:Z):σ<=‖d3 σ t‖:=by simpa using kt (d3 σ t)
lemma f9 {σ:Z} (hσ:0 < σ) (t:Z):d3 σ t ≠ 0:=fun h=>by
 have:=t3 σ t;rw[h,wC] at this;linarith
lemma u2 {σ:Z} (hσ:0 < σ) (t:Z):D7 σ t ≠ 0 := jd (jd (f9 hσ t) (f9 (by linarith) t)) (f9 (by linarith) t)
lemma j5 (σ t:Z):‖d3 σ t‖^2=σ^2+t^2:=by rw[<- normSq_eq_norm_sq,normSq_apply];simp[sq]
lemma I0 {c:Z} (hc:0 < c) (t:Z):c*(c^2+t^2)<=‖D7 c t‖:=by
 rw[q8,q8];have j:‖d3 c t‖<=‖d3 (c+1) t‖:=(xg (dR _) (dR _)).mp (by rw[j5,j5];nlinarith only[hc])
 have h:c^2+t^2<=‖d3 c t‖*‖d3 (c+1) t‖:=by rw[<- j5,sq];gcongr
 rw[qv c];exact qK h (by linarith[t3 (c+2) t]) hc.le (by positivity)
lemma B5 {n:V} (hn:n ≠ 0) (σ t:Z):‖(n:O)^(-(d3 σ t))‖=(n:Z)^(-σ):=by
 rw[show (n:O)=((n:Z):O) by norm_cast,qi (by exact_mod_cast DA hn)];simp
lemma DT {f:V->O} (hf:∀ n,‖f n‖<=1) {n:V} (hn:n ≠ 0) (σ t:Z):‖f n*(n:O)^(-(d3 σ t))‖<=(n:Z)^(-σ):=by rw[q8,B5 hn];exact p8 (by positivity) (hf n)
lemma x4 (a b:V) (z:O):((a*b:V):O)^z=(a:O)^z*(b:O)^z:=by
 rw[jo,show (a:O)=((a:Z):O) by norm_cast,show (b:O)=((b:Z):O) by norm_cast,mul_cpow_ofReal_nonneg (q7 a) (q7 b)]
lemma E1 {y:V} (hy:3<=y):1<=q0 (y:Z):=(le_log_iff_exp_le (by exact_mod_cast (show 0 < y by omega))).mpr
 ((exp_one_lt_d9.le.trans (by norm_num:_<=(3:Z))).trans (by exact_mod_cast hy))
lemma E4:(16:Z)<=rexp 4:=by
 have j:(2.7:Z)<=rexp 1:=by linarith[exp_one_gt_d9]
 have h:(4:Z)<=rexp 1^2:=by nlinarith only[j]
 rw[show rexp 4=(rexp 1^2)^2 by rw[<- kj,<- kj];norm_num];nlinarith only[h]
lemma R3:rexp (1/2)<=2:=by
 have h:rexp (1/2)^2=rexp 1:=by rw[<- kj];norm_num
 nlinarith only[h,exp_one_lt_d9,DV (1/2)]
lemma L6 {a b:Z} (ha:0<=a) (j:a<=b):a<=a^(1/2:Z)*b^(1/2:Z):=by
 have h:=Dg (zs ha j (by norm_num:(0:Z)<=1/2)) (zz ha (1/2:Z))
 rwa[<- rpow_add' ha (by norm_num),show (1:Z)/2+1/2=1 by norm_num,xz] at h
lemma u1 {p:V} (hp:p.Prime) {σ:Z} (hσ:0 < σ):0 < 1-(p:Z)^(-σ):=sub_pos.mpr (jp (by exact_mod_cast hp.one_lt) (by linarith))
lemma i9 (s:Finset V) (hs:∀ p∈s,p.Prime) {σ:Z} (hσ:0 < σ):0 < ∏ p∈s,(1-(p:Z)^(-σ))⁻¹:=yT fun p hp=>inv_pos.mpr (u1 (hs p hp) hσ)
lemma L7 (n:V):|(qD n:Z)|<=1:=by
 by_cases hn:n=0;· simp[hn]
 rw[xw hn];simp
def o5 (α:Z):V →* Z where
 toFun n:=if n=0 then 0 else (n:Z)^α
 map_one':=by simp
 map_mul' a b:=by
  by_cases ha:a=0;· simp[ha]
  by_cases hb:b=0;· simp[hb]
  simp[jd ha hb,ha,hb,mul_rpow (q7 a) (q7 b)]
def m6 (f:V →* O) (z:O):V →* O where
 toFun n:=if n=0 then 0 else f n*(n:O)^(-z)
 map_one':=by simp
 map_mul' a b:=by
  by_cases ha:a=0;· simp[ha]
  by_cases hb:b=0;· simp[hb]
  simp only[jd ha hb,ha,hb,↓kU,xV,x4];ring
def b8 {q:V} (j:qg O q) (P Q:V) (u τ:Z):V →* O where
 toFun n:=if n=0 then 0 else (qD n:O)*j n*((u^d7 P Q n:Z):O)*((n:O)^(-(I*(τ:O))))
 map_one':=by simp[d7,XN]
 map_mul' a b:=by
  by_cases ha:a=0;· simp[ha]
  by_cases hb:b=0;· simp[hb]
  have l:d7 P Q (a*b)=d7 P Q a+d7 P Q b:=(by unfold d7;rw[((yO ha hb).filter _).length_eq,List.filter_append,List.length_append])
  have h:j ↑(a*b)=j ↑a*j ↑b:=by rw[jo,xV]
  simp only[jd ha hb,ha,hb,↓kU,xN,yv,h,l,vA,zu,x4];ring
lemma t9 {q:V} (l:qg O q) (P Q:V) {u:Z} (h:0<=u) (j:u<=1) (τ:Z) (n:V):‖b8 l P Q u τ n‖<=1:=by
 dsimp[b8];split_ifs with hn;· simp
 rw[q8,q8,q8,norm_intCast,norm_real,b9 (vD h _),show (n:O)=((n:Z):O) by norm_cast,qi (by exact_mod_cast DA hn)]
 simp only[ZQ,ZR,I_re,I_im,Zw,ofReal_im,vr,jq,kH,Xn,rpow_zero,zc];exact jL (jL (L7 n) (dR _) (l.norm_le_one n)) (vD h _) (pow_le_one₀ h j)
lemma H6 (z:O):‖cexp z-cexp (-z)‖<=rexp ‖z‖:=by
 have r (w:O):HasSum (fun n:V=>w^n/(n.factorial:O)) (cexp w):=Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp w;have l (w:Z):HasSum (fun n:V=>w^n/(n.factorial:Z)) (rexp w):=Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp w
 have j (n:V):‖z^n/(n.factorial:O)-(-z)^n/(n.factorial:O)‖=‖z‖^n/(n.factorial:Z)-(-‖z‖)^n/(n.factorial:Z):=by
  rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
  . rw[Even.neg_pow ⟨k,rfl⟩,Even.neg_pow ⟨k,rfl⟩];simp
  . rw[Odd.neg_pow ⟨k,rfl⟩,Odd.neg_pow ⟨k,rfl⟩];simp only[yn,Z4,<- two_mul,q8,xm,vW,xC,zo]
 have h:=(l ‖z‖).sub (l (-‖z‖));rw[<- ((r z).sub (r (-z))).tsum_eq];refine (w6 (h.summable.congr fun n=>(j n).symm)).trans ?_
 simp_rw [j];rw[h.tsum_eq];linarith[DV (-‖z‖)]
lemma F7 (N:V):∑ n∈q6 1 N,qa n<=8*(N:Z):=by
 have j:∑ n∈q6 1 N,qa n=Chebyshev.psi (N:Z):=by
  rw[Chebyshev.psi_eq_sum_Icc,wI,show q6 0 N=insert 0 (q6 1 N) by ext x;simp only[qb,jn];omega,xk (by simp),vo,w2]
 have h:q0 4<=2:=by rw[show (4:Z)=2^2 by norm_num,zw];push_cast;linarith[log_two_lt_d9]
 rw[j];nlinarith only[Chebyshev.psi_le_const_mul_self (x:=(N:Z)) (q7 N),h,q7 (α:=Z) N]
lemma P8 {f g:Z->Z} (j:Integrable (fun t=>f t^2)) (l:Integrable (fun t=>g t^2))
  (h:Integrable (fun t=>f t*g t)) :
  ∫ t,f t*g t<=√(∫ t,f t^2)*√(∫ t,g t^2):=by
 have w (r:Z):0<=(∫ t,f t^2)*(r*r)+(-2*∫ t,f t*g t)*r+∫ t,g t^2:=by
  have h0:0<=∫ t,(r*f t-g t)^2:=integral_nonneg fun _=>qq _;have v:Integrable (fun t=>r^2*f t^2-2*r*(f t*g t)):=(j.const_mul (r^2)).sub (h.const_mul (2*r))
  rw[show (fun t=>(r*f t-g t)^2)=fun t=>(r^2*f t^2-2*r*(f t*g t))+g t^2 from funext fun _=>by ring,integral_add v l,integral_sub (j.const_mul _) (h.const_mul _),integral_const_mul,integral_const_mul] at h0;linarith
 have z:=discrim_le_zero w;rw[discrim] at z;rw[<- Xt (integral_nonneg fun _=>qq _)];exact le_sqrt_of_sq_le (by linarith[show (-2*∫ t,f t*g t)^2=4*(∫ t,f t*g t)^2 by ring])
lemma A3 {c:Z} (hc:0 < c) (t:Z):∫ x in wk (0:Z),cexp (-(d3 c t)*(x:O))=(d3 c t)⁻¹:=by
 set z:O:=d3 c t;have j:z ≠ 0:=f9 hc t
 have h:jH (fun u:Z=>-(z⁻¹)*cexp (-z*(u:O))) xG (nhds 0):=by
  rw[tendsto_zero_iff_norm_tendsto_zero,show (fun u:Z=>‖-(z⁻¹)*cexp (-z*(u:O))‖)=fun u=>‖z‖⁻¹*rexp (-c*u) from
   funext fun u=>by rw[q8,vX,wL,norm_exp];congr 2;simp[z]]
  simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith:-c < 0))).const_mul ‖z‖⁻¹
 simpa using integral_Ioi_of_hasDerivAt_of_tendsto ((by fun_prop:Continuous _).continuousWithinAt)
  (fun x _=>(((Qh _).comp x (by simpa using ofRealCLM.hasDerivAt.const_mul (-z))).const_mul _).congr_deriv (by field_simp[j]))
  ((xj (by linarith:-c < 0) 0).mono' (by fun_prop:Continuous _).aestronglyMeasurable (Dx fun x=>by rw[norm_exp];simp[z])) h
lemma Dt {f F:Z->O} (z:Continuous f) (r:Integrable f) (h0:Integrable F)
   (l:∀ t:Z,∫ x:Z,qO (-I*(t:O)*(x:O))*f x=F t) (x:Z) :
   ((1/(2*qR):Z):O)*∫ t:Z,qO (I*(t:O)*(x:O))*F t=f x:=by
 have h:𝓕 f=fun w:Z=>F (2*qR*w):=(by ext w;rw[fourier_real_eq_integral_exp_smul,<- l (2*qR*w)];exact integral_congr_ae (Dx fun v=>by dsimp;congr 2;push_cast;ring));have j:=congr_fun (z.fourierInv_fourier_eq r (by rw[h];exact h0.comp_mul_left' (by positivity))) x
 rw[fourierInv_eq_fourier_neg,fourier_real_eq_integral_exp_smul,h,show (fun w:Z=>cexp (↑(-2*qR*w*(-x))*I) • F (2*qR*w))=fun w:Z=>(fun t:Z=>cexp (I*(t:O)*(x:O))*F t) (2*qR*w) from
    funext fun w=>by rw[jK];congr 2;push_cast;ring,
  Measure.integral_comp_mul_left (fun t=>cexp (I*(t:O)*(x:O))*F t) (2*qR),
  xK (by positivity:0 < (2*qR)⁻¹),real_smul,<- zL] at j
 exact j
lemma B7 {σ:Z} (hσ:0 < σ):Integrable (fun t:Z=>1/(σ^2+t^2)):=((integrable_inv_one_add_sq.comp_mul_left' (y6 hσ.ne')).const_mul (σ^2)⁻¹).congr
 (Dx fun t=>by field_simp[hσ.ne'])
lemma H8 {σ:Z} (hσ:0 < σ) (ξ:Z):∫ t:Z,cexp (I*(t:O)*(ξ:O))/((σ:O)^2+(t:O)^2)=((qR/σ*rexp (-σ*|ξ|):Z):O):=by
 let f:Z->O:=fun x=>((rexp (-σ*|x|)/(2*σ):Z):O);let F:Z->O:=fun t=>((σ:O)^2+(t:O)^2)⁻¹
 have z:Integrable f:=by
  have j:=xj (by linarith:-σ < 0) 0;have r:=(integrableOn_congr_set_ae Iio_ae_eq_Iic).mp (by simpa[Set.neg_Ioi,mul_neg] using j.comp_neg)
  refine (integrableOn_univ.mp <| by
   rw[<- yx (a:=(0:Z)),integrableOn_union]
   exact ⟨r.congr_fun (fun x hx=>by simp[ju (Set.mem_Iic.mp hx)]) measurableSet_Iic,j.congr_fun (fun x hx=>by simp[xK (Set.mem_Ioi.mp hx)]) xp⟩).div_const (2*σ) |>.ofReal
 have h0:Integrable F:=(B7 hσ).mono' ((by fun_prop:Continuous fun t:Z=>(σ:O)^2+(t:O)^2).measurable.inv.aestronglyMeasurable) (Dx fun t=>by
  rw[wL,show ((σ:O)^2+(t:O)^2)=((σ^2+t^2:Z):O) by push_cast;ring,norm_real,b9 (by positivity),zL])
 have v (t:Z):∫ x:Z,cexp (-I*(t:O)*(x:O))*f x=F t:=by
  have hg:=z.norm.mono' (by fun_prop:Continuous fun x:Z=>cexp (-I*(t:O)*(x:O))*f x).aestronglyMeasurable (Dx fun x=>by rw[q8,norm_exp];simp);rw[<- setIntegral_univ,<- yx (a:=(0:Z)),setIntegral_union (Zk zf) xp hg.integrableOn hg.integrableOn]
  have h (s:Z):∫ x in wk (0:Z),cexp (-I*(s:O)*(x:O))*f x=((2*σ:O))⁻¹*(d3 σ s)⁻¹:=by
   rw[setIntegral_congr_fun xp (g:=fun x:Z=>((2*σ:O))⁻¹*cexp (-(d3 σ s)*(x:O))) (fun x hx=>by
    dsimp[f,d3];rw[xK hx,J2,J1,qE];push_cast;rw[<- zr,<- zG,qv];congr 2;ring),
    integral_const_mul,A3 hσ s]
  have w:∫ x in Set.Iic (0:Z),cexp (-I*(t:O)*(x:O))*f x=((2*σ:O))⁻¹*(d3 σ (-t))⁻¹:=(by have h1:=integral_comp_neg_Ioi (c:=(0:Z)) (f:=fun x:Z=>cexp (-I*(t:O)*(x:O))*f x);rw[Xn] at h1;rw[<- h1,setIntegral_congr_fun xp (g:=fun x:Z=>cexp (-I*((-t:Z):O)*(x:O))*f x) (fun x _=>by dsimp[f];rw[yP];congr 2;push_cast;ring),h (-t)]);rw[w,h t];have h1:=f9 hσ t;have h2:=f9 hσ (-t)
  have h4:(σ:O)^2+(t:O)^2=d3 σ t*d3 σ (-t):=by dsimp[d3];push_cast;linear_combination (t:O)^2*I_sq
  dsimp[F];rw[h4];field_simp[h1,h2,show (σ:O) ≠ 0 by exact_mod_cast hσ.ne'];push_cast;ring
 have l:=xS (((2*qR:Z):O)*·) (Dt (by fun_prop) z h0 v ξ)
 rw[<- zr,<- zu,kS (by positivity),Z3,zb] at l;rw[<- l.symm.trans (integral_congr_ae (Dx fun t=>by dsimp[F];rw[qE])).symm];dsimp[f];rw[<- zu];congr 1;field_simp[hσ.ne']
lemma DG {μ:Measure Z} (g:Z->Z) :
  ((∫ x,g x ∂μ:Z):O)=∫ x,((g x:Z):O) ∂μ :=
 (integral_ofReal (𝕜:=O)).symm
lemma F9 {k:V} (hk:0 < k) (c:Z):Continuous (fun x:Z=>(k:Z)^(c*x)):=by
 rw[show (fun x:Z=>(k:Z)^(c*x))=fun x=>rexp (q0 (k:Z)*(c*x)) from
  funext fun x=>qC (by exact_mod_cast hk) _];fun_prop
lemma L9 {z:O} (hz:z ≠ 0) (σ s:Z):Continuous (fun t:Z=>z^((σ:O)+(s:O)*(I*(t:O)))):=by
 rw[show (fun t:Z=>z^((σ:O)+(s:O)*(I*(t:O))))=fun t:Z=>cexp (x3 z*((σ:O)+(s:O)*(I*(t:O)))) from
  funext fun t=>zI hz _];fun_prop
lemma o9 {z:O} (hz:z ≠ 0) (σ:Z):Continuous (fun t:Z=>z^(-(d3 σ t))):=by
 rw[show (fun t:Z=>z^(-(d3 σ t)))=fun t:Z=>cexp (x3 z*(-(d3 σ t))) from
  funext fun t=>zI hz _];fun_prop
lemma L8 {σ:Z} (hσ:0 < σ) (M:V) (c:V->O):∫ t:Z,‖(∑ n∈q6 1 M,c n*((n:O)^(-(d3 σ t))))/(d3 σ t)‖^2=2*qR*∫ x in wk (0:Z),rexp (-2*σ*x)*‖∑ n∈(q6 1 M).filter (fun n:V=>(n:Z)<=rexp x),c n‖^2:=by
 let S:=((qR/σ:Z):O)*∑ m∈q6 1 M,∑ n∈q6 1 M,c m*x1 O (c n)*(((((max m n:V):Z)^(-2*σ):Z):O))
 have hL:((∫ t:Z,‖(∑ n∈q6 1 M,c n*((n:O)^(-(d3 σ t))))/(d3 σ t)‖^2:Z):O)=S:=by
  rw[DG]
  have h7 (k:V) (t:Z) (hk:0 < k):(k:O)^(-(d3 σ t))=(((k:Z)^(-σ):Z):O)*cexp (-(I*(t:O)*((q0 k:Z):O))):=by
   have h2:(0:Z) < k:=by exact_mod_cast hk
   rw[show (k:O)=((k:Z):O) by norm_cast,zI (by exact_mod_cast h2.ne'),<- vG h2.le,qC h2,J1,<- zG];congr 1;push_cast;ring
  have h1 (t:Z):((‖(∑ n∈q6 1 M,c n*((n:O)^(-(d3 σ t))))/(d3 σ t)‖^2:Z):O)=∑ m∈q6 1 M,∑ n∈q6 1 M,(c m*x1 O (c n)*(((m:Z)^(-σ)*(n:Z)^(-σ):Z):O))*(cexp (I*(t:O)*((q0 ((n:Z)/(m:Z)):Z):O))/((σ:O)^2+(t:O)^2)):=by
   rw[xm,kv,j5,J2,<- normSq_eq_norm_sq,<- mul_conj,ki,x8,yQ];refine D0 fun m hm=>?_;rw[yQ];refine D0 fun n hn=>?_
   have l:(0:Z) < m:=by exact_mod_cast (dN hm).1
   have j:(0:Z) < n:=by exact_mod_cast (dN hn).1
   rw[xV,h7 m t (dN hm).1,h7 n t (dN hn).1,xV,conj_ofReal,<- exp_conj,log_div j.ne' l.ne'];simp only[map_neg,xV,conj_I,conj_ofReal,zu,ofReal_add,yJ]
   have h4:cexp (-(I*(t:O)*((q0 m:Z):O)))*cexp (-(-I*(t:O)*((q0 n:Z):O)))=cexp (I*(t:O)*((q0 n-q0 m:Z):O)):=by rw[<- zG];congr 1;push_cast;ring
   linear_combination (c m*x1 O (c n)*(↑((m:Z)^(-σ))*↑((n:Z)^(-σ)))/((σ:O)^2+(t:O)^2))*h4
  simp_rw [h1]
  have r (m n:V):Integrable (fun t:Z=>(c m*x1 O (c n)*(((m:Z)^(-σ)*(n:Z)^(-σ):Z):O))*(cexp (I*(t:O)*((q0 ((n:Z)/(m:Z)):Z):O))/((σ:O)^2+(t:O)^2))) := ((B7 hσ).const_mul ‖c m*x1 O (c n)*(((m:Z)^(-σ)*(n:Z)^(-σ):Z):O)‖).mono'
    (n8 ((by fun_prop:Continuous fun t:Z=>cexp (I*(t:O)*((q0 ((n:Z)/(m:Z)):Z):O))).div (by fun_prop:Continuous fun t:Z=>(σ:O)^2+(t:O)^2) fun t h=>by
     have:=xS Complex.re h;simp[sq] at this;nlinarith only[hσ,this,qq t])).aestronglyMeasurable
    (Dx fun t=>by
     rw[q8,xm,norm_exp,show ((σ:O)^2+(t:O)^2)=((σ^2+t^2:Z):O) by push_cast;ring,norm_real,b9 (by positivity)];simp[qE])
  rw[integral_finsetSum _ fun m _=>integrable_finsetSum _ fun n _=>r m n];dsimp[S];rw[qc];refine D0 fun m hm=>?_;rw[integral_finsetSum _ fun n _=>r m n,qc];refine D0 fun n hn=>?_;rw[integral_const_mul,H8 hσ]
  have l:(0:Z) < m:=by exact_mod_cast (dN hm).1
  have j:(0:Z) < n:=by exact_mod_cast (dN hn).1
  have h3:(m:Z)^(-σ)*(n:Z)^(-σ)*rexp (-σ*|q0 ((n:Z)/(m:Z))|)=((max m n:V):Z)^(-2*σ):=by
   rw[log_div j.ne' l.ne',qC l,qC j,<- zS,<- zS];rcases y1 m n with h | h
   . rw[kx h,qC j,qz (vC.mpr (qM l (by exact_mod_cast h)))];congr 1;ring
   . rw[kV h,qC l,ju (sub_nonpos.mpr (qM j (by exact_mod_cast h)))];congr 1;ring
  have z:(((m:Z)^(-σ)*(n:Z)^(-σ):Z):O)*((qR/σ*rexp (-σ*|q0 ((n:Z)/(m:Z))|):Z):O)=((qR/σ:Z):O)*(((((max m n:V):Z)^(-2*σ):Z):O)):=by rw[<- zu,<- zu];congr 1;linear_combination (qR/σ)*h3
  linear_combination (c m*x1 O (c n))*z
 have hR:((2*qR*∫ x in wk (0:Z),rexp (-2*σ*x)*‖∑ n∈(q6 1 M).filter (fun n:V=>(n:Z)<=rexp x),c n‖^2:Z):O)=S:=by
  rw[zu,DG]
  have h1 (x:Z):((rexp (-2*σ*x)*‖∑ n∈(q6 1 M).filter (fun n:V=>(n:Z)<=rexp x),c n‖^2:Z):O)=∑ m∈q6 1 M,∑ n∈q6 1 M,c m*x1 O (c n)*(Jh (q0 ((max m n:V):Z))).indicator (fun u:Z=>((rexp (-2*σ*u):Z):O)) x:=by
   rw[zu,<- normSq_eq_norm_sq,<- mul_conj,ki,x8,qc,qG];refine D0 fun m hm=>?_;split_ifs with h6
   .
    rw[qc,qG];refine D0 fun n _=>?_
    have w:(0:Z) < (max m n:V):=by exact_mod_cast zq (dN hm).1 (qt m n)
    split_ifs with h5
    . rw[vK (Set.mem_Ici.mpr ((jm w).mpr (by rw[Z5];exact max_le h6 h5)))];ring
    . rw[jb fun hx=>h5 ((QW.mp (by rw[<- Z5];exact (jm w).mp hx)).2),jq]
   .
    symm;refine k4 fun n _=>?_
    have w:(0:Z) < (max m n:V):=by exact_mod_cast zq (dN hm).1 (qt m n)
    rw[jb fun hx=>h6 ((QW.mp (by rw[<- Z5];exact (jm w).mp hx)).1),jq]
  simp_rw [h1]
  have hi (m n:V):IntegrableOn (fun x:Z=>c m*x1 O (c n)*(Jh (q0 ((max m n:V):Z))).indicator (fun u:Z=>((rexp (-2*σ*u):Z):O)) x) (wk 0) := (((xj (by linarith:-2*σ < 0) 0).ofReal.indicator vb).const_mul _);rw[integral_finsetSum _ fun m _=>integrable_finsetSum _ fun n _=>hi m n];dsimp[S];rw[qc,qc];refine D0 fun m hm=>?_;rw[integral_finsetSum _ fun n _=>hi m n,qc,qc];refine D0 fun n _=>?_;rw[integral_const_mul,setIntegral_indicator vb];have v:1<=max m n:=x5 (dN hm).1 (qt m n);set a:=q0 ((max m n:V):Z);have ha:0<=a:=z8 (by exact_mod_cast v)
  have h8:(wk (0:Z) ∩ Jh a:Set Z) =ᵐ[volume] wk a:=by
   rcases ha.eq_or_lt with h0 | hp
   . rw[<- h0,Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self];rfl
   . rw[Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hp)];exact Ioi_ae_eq_Ici.symm
  rw[setIntegral_congr_set h8,<- DG,yg (by linarith) a,show rexp (-2*σ*a)=((max m n:V):Z)^(-2*σ) by rw[qC (by exact_mod_cast v)];congr 1;ring]
  push_cast;field_simp[show (σ:O) ≠ 0 by exact_mod_cast hσ.ne']
 exact ofReal_injective (hL.trans hR.symm)
lemma C9 (σ:Z) (M:V) (c:V->O):QY (fun x:Z=>rexp (-2*σ*x)*‖∑ n∈(q6 1 M).filter (fun n:V=>(n:Z)<=rexp x),c n‖^2):=by have h:QY (fun x:Z=>∑ n∈(q6 1 M).filter (fun n:V=>(n:Z)<=rexp x),c n):=(by rw[show (fun x:Z=>∑ n∈(q6 1 M).filter (fun n:V=>(n:Z)<=rexp x),c n)=fun x=>∑ n∈q6 1 M,if (n:Z)<=rexp x then c n else 0 from funext fun x=>qG _ _];exact Qy _ fun _ _=>Measurable.ite (measurableSet_le vu measurable_exp) vu vu);exact (Real.measurable_exp.comp (measurable_id.const_mul _)).mul (h.norm.pow_const 2)
lemma C8 {σ A:Z} {M:V} {c:V->O}
  (hc:∀ u:Z,1<=u->‖∑ n∈(q6 1 M).filter (fun n:V=>(n:Z)<=u),c n‖<=A*u) {x:Z} (hx:0<=x) :
  rexp (-2*σ*x)*‖∑ n∈(q6 1 M).filter (fun n:V=>(n:Z)<=rexp x),c n‖^2<=A^2*rexp (2*(1-σ)*x) :=
 (Dg (za (dR _) (hc (rexp x) (one_le_exp hx)) 2) (DV _).le).trans (ql <| by
  rw[zM,<- kj];push_cast;rw[wf,<- zS];congr 2;ring)
lemma N6 {σ A:Z} (hσ:1 < σ) (M:V) (c:V->O)
  (hc:∀ u:Z,1<=u->‖∑ n∈(q6 1 M).filter (fun n:V=>(n:Z)<=u),c n‖<=A*u) :
  ∫ t:Z,‖(∑ n∈q6 1 M,c n*((n:O)^(-(d3 σ t))))/(d3 σ t)‖^2<=4*A^2/(σ-1):=by
 rw[L8 (by linarith) M c];have h:=(xj (by linarith:2*(1-σ) < 0) 0).const_mul (A^2)
 have j:=h.mono' (C9 σ M c).aestronglyMeasurable
  ((ae_restrict_iff' xp).mpr (Dx fun x hx=>by rw[b9 (by positivity)];exact C8 hc hx.le))
 have l:=(setIntegral_mono_on j h xp fun x hx=>C8 hc hx.le).trans (ql (by
  rw[integral_const_mul,yg (by linarith) 0,jq,vO]))
 refine (Dg l (by positivity:0<=2*qR)).trans ?_
 rw[show 2*qR*(A^2*(-1/(2*(1-σ))))=qR*(A^2/(σ-1)) by field_simp[show σ-1 ≠ 0 by linarith,show 1-σ ≠ 0 by linarith];ring,kd]
 exact j4 (by linarith[pi_lt_d2]) (by positivity)
lemma N7 {M j A:Z} (hM:16<=M) (hβ:0<=j)
  (h0:1/q0 M+j<=1/2)
  (c:V->O) (hc:∀ u:Z,1<=u->‖∑ n∈(q6 1 ⌊M⌋₊).filter (fun n:V=>(n:Z)<=u),c n‖<=A*u) :
  let σ:Z:=1+1/q0 M-j
  ∫ t:Z,‖(∑ n∈q6 1 ⌊M⌋₊,c n*((n:O)^(-(d3 σ t))))/(d3 σ t)‖^2<=100*A^2*(M^(2*j))/(1/q0 M+j):=by
 intro σ;set L:=q0 M;set D:=1/L+j;set r:=1/L+2*j;set K:=A^2*M^(2*j)/D
 have h:0 < M:=by linarith
 have hL:0 < L:=jj (by linarith)
 have hD:0 < D:=by dsimp[D];positivity
 have hr:0 < r:=by dsimp[r];positivity
 have z:1/2<=σ:=by dsimp[σ];linarith[show 0 < 1/L by positivity]
 rw[L8 (by linarith) ⌊M⌋₊ c];let g:Z->Z:=fun x=>rexp (-2*σ*x)*‖∑ n∈(q6 1 ⌊M⌋₊).filter (fun n:V=>(n:Z)<=rexp x),c n‖^2
 have h7:∀ x∈vh 0 L,g x<=A^2*rexp (r*x):=fun x hx =>(C8 hc hx.1.le).trans (Dg (exp_le_exp.mpr (by
   have:2*(1-σ)<=r:=by dsimp[σ,r];linarith[show 0 < 1/L by positivity]
   nlinarith only[this,hx.1])) (qq A))
 have h6:∀ x∈wk L,g x<=A^2*M^2*rexp (-2*σ*x):=fun x hx=>by
  have h4:(q6 1 ⌊M⌋₊).filter (fun n:V=>(n:Z)<=rexp x)=(q6 1 ⌊M⌋₊).filter (fun n:V=>(n:Z)<=M):=(by ext n;simp only[q5];exact ⟨fun ⟨h1,_⟩=>⟨h1,(yK.mpr (dN h1).2).trans (floor_le h.le)⟩,fun ⟨h1,h2⟩=>⟨h1,h2.trans ((exp_log h).symm.le.trans (exp_le_exp.mpr hx.le))⟩⟩)
  have h8:‖∑ n∈(q6 1 ⌊M⌋₊).filter (fun n:V=>(n:Z)<=rexp x),c n‖^2<=(A*M)^2:=by rw[h4];exact za (dR _) (hc M (by linarith)) 2
  exact (Dg h8 (DV _).le).trans (ql (by ring))
 have w:IntegrableOn g (vh 0 L):=(yl (f:=fun x=>A^2*rexp (r*x)) (by fun_prop)).mono' (C9 σ ⌊M⌋₊ c).aestronglyMeasurable
  ((ae_restrict_iff' v9).mpr (Dx fun x hx=>by rw[b9 (by positivity)];exact h7 x hx))
 have v:=((xj (by linarith:-2*σ < 0) L).const_mul (A^2*M^2)).mono' (C9 σ ⌊M⌋₊ c).aestronglyMeasurable
  ((ae_restrict_iff' xp).mpr (Dx fun x hx=>by rw[b9 (by positivity)];exact h6 x hx))
 rw[(Set.Ioc_union_Ioi_eq_Ioi hL.le).symm,setIntegral_union Set.Ioc_disjoint_Ioi_same xp w v]
 have hb:∫ x in vh 0 L,g x<=3*K:=by
  have l:=setIntegral_mono_on w (yl (μ:=volume) (f:=fun x=>A^2*rexp (r*x)) (by fun_prop)) v9 h7
  rw[integral_const_mul,<- zF hL.le (f:=fun x=>rexp (r*x)),integral_eq_sub_of_hasDerivAt (f:=fun t=>rexp (r*t)/r)
    (fun x _=>(((Zm _).comp x ((hasDerivAt_id x).const_mul r)).div_const r).congr_deriv (by dsimp;field_simp[hr.ne']))
    (vT (by fun_prop:Continuous fun x=>rexp (r*x)) _ _),<- Qz] at l
  have hE:(rexp (r*L)-rexp (r*0))/r<=3*M^(2*j)/D:=by
   rw[show rexp (r*L)=rexp 1*M^(2*j) by
    rw[qC h,<- zS];congr 1;dsimp[r,L];field_simp[(jj (by linarith:1 < M)).ne']]
   have h3:rexp 1*M^(2*j)-rexp (r*0)<=3*M^(2*j):=(by nlinarith only[exp_one_lt_d9,DV (r*0),xd h (2*j)]);exact (u8 h3 hr.le).trans (qp (by positivity) hD (by dsimp[D,r];linarith))
  exact l.trans ((Dg hE (qq A)).trans (ql (by dsimp[K];ring)))
 have ha:∫ x in wk L,g x<=K:=by
  have l:=setIntegral_mono_on v ((xj (by linarith) _).const_mul _) xp h6;rw[integral_const_mul,yg (by linarith)] at l
  have h9:M^2*rexp (-2*σ*L)=M^(2*j)*rexp (-2):=by
   rw[qC h,show M^2=rexp (2*L) by dsimp[L];rw[two_mul,zS,exp_log h,sq],<- zS,<- zS]
   congr 1;dsimp[σ,L];field_simp[(jj (by linarith:1 < M)).ne'];ring
  rw[show A^2*M^2*(-rexp (-2*σ*L)/(-2*σ))=A^2*M^(2*j)*(rexp (-2)/(2*σ)) by
   rw[show -rexp (-2*σ*L)/(-2*σ)=rexp (-2*σ*L)/(2*σ) by ring];linear_combination (A^2/(2*σ))*h9] at l
  have h5:rexp (-2)/(2*σ)<=1/D:=(qo (by linarith) hD).mpr
   (by nlinarith only[Real.exp_le_one_iff.mpr (by norm_num:(-2:Z)<=0),h0,z,DV (-2),hD])
  exact l.trans ((Dg h5 (by positivity)).trans (ql (by dsimp[K];ring)))
 have hK:0<=K:=by dsimp[K];positivity
 rw[show 100*A^2*M^(2*j)/D=100*K by dsimp[K];ring]
 nlinarith only[hb,ha,hK,pi_lt_d2,pi_pos]
lemma I4 {c M:Z} (hc:0 < c) (hM:0 < M) {n:V} (hn:1<=n):((1/(2*qR):Z):O)*∫ t:Z,((M:O)^(d3 c t))*((n:O)^(-(d3 c t)))/(D7 c t)=if (n:Z)<=M then (((1/2:Z)*(1-(n:Z)/M)^2:Z):O) else 0:=by
 let g:Z->O:=fun x=>if 0<=x then (((1/2:Z)*rexp (-c*x)*(1-rexp (-x))^2:Z):O) else 0;let G:Z->O:=fun t=>(D7 c t)⁻¹
 have v:Continuous g:=Continuous.if_le (by fun_prop) jW jW continuous_id fun x hx=>by simp[hx.symm]
 have z:Integrable g:=by
  rw[<- integrableOn_univ,<- Set.Iio_union_Ici (a:=(0:Z)),integrableOn_union]
  refine ⟨(integrableOn_zero (μ:=volume)).congr_fun (fun x hx=>by simp[g,not_le.mpr (Set.mem_Iio.mp hx)]) measurableSet_Iio,((integrableOn_Ici_iff_integrableOn_Ioi).mpr (xj (by linarith:-c < 0) 0)).mono'
    (v.continuousOn.aestronglyMeasurable vb)
    ((ae_restrict_iff' vb).mpr (Dx fun x hx=>by
     dsimp[g];rw[zP (Set.mem_Ici.mp hx),norm_real,b9 (by positivity)]
     nlinarith only[show (1-rexp (-x))^2<=1 by nlinarith only[Real.exp_le_one_iff.mpr (by linarith[Set.mem_Ici.mp hx]:-x<=0),DV (-x)],DV (-c*x)]))⟩
 have h0:Integrable G:=((B7 hc).const_mul (1/c)).mono' ((by fun_prop:Continuous fun t:Z=>D7 c t).measurable.inv.aestronglyMeasurable)
  (Dx fun t=>by dsimp[G];rw[wL,one_div_mul_one_div,yd];exact qd (by positivity) (I0 hc t))
 have w (t:Z):∫ x:Z,cexp (-I*(t:O)*(x:O))*g x=G t:=by
  have hg:Integrable (fun x:Z=>cexp (-I*(t:O)*(x:O))*g x):=z.norm.mono' ((by fun_prop:Continuous fun x:Z=>cexp (-I*(t:O)*(x:O))).mul v).aestronglyMeasurable (Dx fun x=>by rw[q8,norm_exp];simp)
  rw[<- setIntegral_univ,<- yx (a:=(0:Z)),setIntegral_union (Zk zf) xp hg.integrableOn hg.integrableOn,
   show ∫ x in Set.Iic (0:Z),cexp (-I*(t:O)*(x:O))*g x=0 by
    rw[<- setIntegral_congr_set Iio_ae_eq_Iic];exact setIntegral_eq_zero_of_forall_eq_zero fun x hx=>by dsimp[g];rw[zi (not_le.mpr hx),jq],w2]
  have hi (a:Z) (ha:0 < a):=(xj (by linarith:-a < 0) 0).mono'
   (by fun_prop:Continuous fun x:Z=>cexp (-(d3 a t)*(x:O))).aestronglyMeasurable (Dx fun x=>by rw[norm_exp];simp)
  have j:Set.EqOn (fun x:Z=>cexp (-I*(t:O)*(x:O))*g x)
    (fun x:Z=>(1/2:O)*(cexp (-(d3 c t)*(x:O))-2*cexp (-(d3 (c+1) t)*(x:O))+cexp (-(d3 (c+2) t)*(x:O)))) (wk 0):=fun x hx=>by
   dsimp[g,d3];rw[zP hx.le]
   have he (a:O):cexp (-I*(t:O)*(x:O))*cexp (-a*(x:O))=cexp (-(a+I*(t:O))*(x:O)):=by rw[<- zG];congr 1;ring
   have ha:rexp (-c*x)*rexp (-x)=rexp (-(c+1)*x):=by rw[<- zS];congr 1;ring
   have hb:rexp (-c*x)*rexp (-x)^2=rexp (-(c+2)*x):=by rw[sq,<- zS,<- zS];congr 1;ring
   rw[zr (1/2:Z),show rexp (-c*x)*(1-rexp (-x))^2=rexp (-c*x)-2*rexp (-(c+1)*x)+rexp (-(c+2)*x) by linear_combination -2*ha+hb];push_cast
   linear_combination (1/2:O)*he (c:O)-he ((c:O)+1)+(1/2:O)*he ((c:O)+2)
  have h4:IntegrableOn (fun x:Z=>cexp (-(d3 c t)*(x:O))-2*cexp (-(d3 (c+1) t)*(x:O))) (wk 0):=(hi c hc).sub ((hi (c+1) (by linarith)).const_mul 2);rw[setIntegral_congr_fun xp j,integral_const_mul,integral_add h4 (hi (c+2) (by linarith)),integral_sub (hi c hc) ((hi (c+1) (by linarith)).const_mul 2),integral_const_mul,A3 hc t,A3 (by linarith:0 < c+1) t,A3 (by linarith:0 < c+2) t];have h1:=f9 hc t;have h2:=f9 (by linarith:0 < c+1) t;have h3:=f9 (by linarith:0 < c+2) t;dsimp[G,D7];field_simp[h1,h2,h3];push_cast;ring
 have h:(0:Z) < n:=by exact_mod_cast hn
 have l:=Dt v z h0 w (q0 (M/(n:Z)))
 simp_rw [show ∀ t:Z,cexp (I*(t:O)*((q0 (M/(n:Z)):Z):O))*G t=(((M/(n:Z))^(-c):Z):O)*(((M:O)^(d3 c t))*((n:O)^(-(d3 c t)))/(D7 c t)) by
  intro t;dsimp[G]
  rw[zI (by exact_mod_cast hM.ne'),show (n:O)=((n:Z):O) by norm_cast,zI (by exact_mod_cast h.ne'), <- vG hM.le,<- vG h.le,qC (by positivity),J1,qE (cexp _*_),<- zr,<- zG,<- zG,log_div hM.ne' h.ne'];congr 2;push_cast;ring] at l
 rw[integral_const_mul] at l
 have r:=xS ((((M/(n:Z))^c:Z):O)*·) l
 rw[wf,<- zr (((M/(n:Z))^c:Z):O),show (((M/(n:Z))^c:Z):O)*(((M/(n:Z))^(-c):Z):O)=1 by rw[<- zu,<- xE (by positivity)];simp,zb] at r
 rw[r];dsimp[g];by_cases hle:(n:Z)<=M
 .
  rw[zP hle,zP (z8 ((XT h).mpr hle)),<- zu];congr 1
  have h1:(M/(n:Z))^c*rexp (-c*q0 (M/(n:Z)))=1:=by rw[qC (by positivity),<- zS,show q0 (M/(n:Z))*c+-c*q0 (M/(n:Z))=0 by ring,vO]
  rw[QH,exp_log (by positivity),QC];linear_combination (1/2*(1-(n:Z)/M)^2)*h1
 . rw[zi hle,zi (not_le.mpr (log_neg (by positivity) ((QX h).mpr (ZI hle)))),jq]
abbrev dS (y:V):={n:V // n ≠ 0 /\ ∀ p∈n.primeFactors,y < p}
def f8 (y n:V):V:=∏ p∈n.primeFactors.filter (·<=y),p^n.factorization p
def du (y n:V):V:=∏ p∈n.primeFactors.filter (y < ·),p^n.factorization p
lemma A4 (n:V) (P:V->Prop) [xu P]:(∏ p∈n.primeFactors.filter P,p^n.factorization p) ≠ 0 /\ ∀ p∈(∏ p∈n.primeFactors.filter P,p^n.factorization p).primeFactors,P p:=by
 have j:(∏ p∈n.primeFactors.filter P,p^n.factorization p) ≠ 0:=prod_ne_zero_iff.mpr fun p hp=>pow_ne_zero _ (prime_of_mem_primeFactors (dv hp).1).ne_zero;refine ⟨j,fun p hp=>?_⟩;have h:=prime_of_mem_primeFactors hp;obtain ⟨q,hq,l⟩:=(h.prime.dvd_finsetProd_iff (fun q=>q^n.factorization q)).mp (dvd_of_mem_primeFactors hp)
 have:=(prime_dvd_prime_iff_eq h (prime_of_mem_primeFactors (dv hq).1)).mp (h.dvd_of_dvd_pow l)
 subst this;exact (dv hq).2
lemma i8 {y n:V} (hn:n ≠ 0):f8 y n*du y n=n:=by
 unfold f8 du
 rw[<- XX (Zi.mpr fun p h1 h2=>by simp only[q5] at h1 h2;omega),show n.primeFactors.filter (·<=y) ∪ n.primeFactors.filter (y < ·)=n.primeFactors by
  ext p;simp only[jG,q5]
  exact ⟨fun h=>h.elim (·.1) (·.1),fun h=>by by_cases hp:p<=y <;> [exact Or.inl ⟨h,hp⟩;exact Or.inr ⟨h,by omega⟩]⟩]
 exact prod_factorization_pow_eq_self hn
lemma u0 (y n:V):f8 y n∈Dn y:=by
 obtain ⟨j,h⟩:=A4 n (·<=y)
 exact mem_smoothNumbers.mpr ⟨j,fun p hp=>by have:=h p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp);omega⟩
lemma a2 (y n:V):du y n ≠ 0 /\ ∀ p∈(du y n).primeFactors,y < p:=A4 n (y < ·)
lemma y7 {y a b a' b':V}
  (ha:a∈Dn y) (hb:b ≠ 0 /\ ∀ p∈b.primeFactors,y < p)
  (h0:a'∈Dn y) (z:b' ≠ 0 /\ ∀ p∈b'.primeFactors,y < p)
  (w:a*b=a'*b'):a=a' /\ b=b':=by
 have h {u v:V} (hu:u∈Dn y) (hv:v ≠ 0 /\ ∀ p∈v.primeFactors,y < p):yL u v:=coprime_of_dvd fun p hp r l=>by
  have:=(Dw hu).2 p ((mem_primeFactorsList (Dw hu).1).mpr ⟨hp,r⟩);have:=hv.2 p (mem_primeFactors.mpr ⟨hp,l,hv.1⟩);omega
 have j:a=a':=XA ((h ha z).dvd_of_dvd_mul_right ⟨b,by linarith⟩) ((h h0 hb).dvd_of_dvd_mul_right ⟨b',by linarith⟩);exact ⟨j,ko (DA (Dw ha).1) (by rwa[<- j] at w)⟩
lemma F6 {y:V} {σ:Z} (hσ:0 < σ):y2 (fun n:Dn y=>(n.1:Z)^(-σ)):=(xf (f:=o5 (-σ)) (fun {p} hp=>by
 dsimp[o5];rw[zi hp.ne_zero,qz (by positivity)]
 exact jp (by exact_mod_cast hp.one_lt) (by linarith)) (y+1)).1.congr fun n=>by
  dsimp[o5];rw[zi (Dw n.2).1,qz (by positivity)]
lemma H5 {y:V} {σ:Z} (hσ:0 < σ) {S:Finset V}
  (hS:∀ n∈S,n∈Dn y) :
  ∑ n∈S,(n:Z)^(-σ)<=∏ p∈Dk y,(1-(p:Z)^(-σ))⁻¹:=by
 have l:=xf (f:=o5 (-σ)) (fun {p} hp=>by
  dsimp[o5];rw[zi hp.ne_zero,qz (by positivity)]
  exact jp (by exact_mod_cast hp.one_lt) (by linarith)) (y+1)
 rw[show ∏ p∈Dk y,(1-(p:Z)^(-σ))⁻¹=∑' m:Dn y,o5 (-σ) m.1 by
  rw[l.2.tsum_eq];exact r8 fun p hp=>by dsimp[o5];rw[zi (p7 hp).2.ne_zero]]
 let j:Finset (Dn y):=S.subtype (·∈Dn y)
 rw[show ∑ n∈S,(n:Z)^(-σ)=∑ m∈j,o5 (-σ) m.1 from (j3 (·.1)
  (fun n=>if h:n∈Dn y then ⟨n,h⟩ else ⟨1,by rw[mem_smoothNumbers];simp⟩)
  (fun _ hm=>mem_subtype.mp hm) (fun n hn=>by simp[hS n hn,hn]) (fun m _=>by simp[m.2])
  (fun n hn=>by simp[hS n hn]) (fun m _=>by dsimp[o5];rw[zi (Dw m.2).1])).symm]
 exact l.2.summable.sum_le_tsum j fun m _=>by dsimp[o5];split_ifs <;> positivity
lemma A0 {y:V} {σ:Z} (hσ:1 < σ):y2 (fun c:dS y=>(c.1:Z)^(-σ)):=(((xr (f:=fun _=>(1:O)) (s:=(σ:O)) (m:=1)
 (fun _ _=>by simp) (by simp;exact hσ)).norm.congr (g:=fun n:V=>if n=0 then (0:Z) else (n:Z)^(-σ)) fun n=>by
  by_cases hn:n=0;· simp[hn]
  rw[zi hn,xZ hn,xm,wK,show (n:O)=((n:Z):O) by norm_cast,qi (by exact_mod_cast DA hn),Zw,xt (q7 n),zL]).subtype _).congr
 fun c=>by simp[c.2.1]
def N5 {U V0:Finset V} (w:wN U V0):factoredNumbers U × factoredNumbers V0 ≃ factoredNumbers (U ∪ V0) where
 toFun ab:=⟨ab.1.1*ab.2.1,mem_factoredNumbers.mpr <| by
  have j:=mem_factoredNumbers.mp ab.1.2;have r:=mem_factoredNumbers.mp ab.2.2
  exact ⟨jd j.1 r.1,fun p hp=>((Q7 j.1 r.1).mp hp).elim
   (fun ha=>kq V0 (j.2 p ha)) (fun hb=>kO U (r.2 p hb))⟩⟩
 invFun n:=(⟨∏ p∈n.1.primeFactors.filter (·∈U),p^n.1.factorization p,
   let ⟨hne,hall⟩:=A4 n.1 (·∈U);mem_factoredNumbers.mpr ⟨hne,fun p hp=>hall p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)⟩⟩,
  ⟨∏ p∈n.1.primeFactors.filter (·∈V0),p^n.1.factorization p,
   let ⟨hne,hall⟩:=A4 n.1 (·∈V0);mem_factoredNumbers.mpr ⟨hne,fun p hp=>hall p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)⟩⟩)
 left_inv:=fun ⟨⟨a,ha⟩,⟨b,hb⟩⟩=>by
  have l {A B:Finset V} {x y:V} (hAB:wN A B) (hx:x∈factoredNumbers A) (hy:y∈factoredNumbers B) :
    ∏ p∈(x*y).primeFactors.filter (·∈A),p^(x*y).factorization p=x:=by
   have j:=mem_factoredNumbers.mp hx;have r:=mem_factoredNumbers.mp hy
   rw[show (x*y).primeFactors.filter (·∈A)=x.primeFactors by
    ext p;simp only[q5,Nat.mem_primeFactors_iff_mem_primeFactorsList,Q7 j.1 r.1]
    exact ⟨fun ⟨h,z⟩=>h.resolve_right fun v=>Zi.mp hAB z (r.2 p v),fun h=>⟨Or.inl h,j.2 p h⟩⟩]
   exact (r8 fun p hp=>by
    rw[Nat.factorization_mul j.1 r.1,Finsupp.add_apply,factorization_eq_zero_of_not_dvd fun v =>Zi.mp hAB (j.2 p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp))
      (r.2 p ((mem_primeFactorsList r.1).mpr ⟨prime_of_mem_primeFactors hp,v⟩)),xL]).trans (prod_factorization_pow_eq_self j.1)
  ext <;> dsimp;· exact l w ha hb
  . rw[qv a b];exact l w.symm hb ha
 right_inv:=fun ⟨n,hn⟩=>by
  ext;dsimp;have j:=mem_factoredNumbers.mp hn
  rw[<- XX (Zi.mpr fun p j r=>Zi.mp w (dv j).2 (dv r).2),
   show n.primeFactors.filter (·∈U) ∪ n.primeFactors.filter (·∈V0)=n.primeFactors by
    ext p;simp only[jG,q5]
    exact ⟨fun h=>h.elim (·.1) (·.1),fun hp=>(jG.mp (j.2 p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp))).imp (⟨hp,·⟩) (⟨hp,·⟩)⟩]
  exact prod_factorization_pow_eq_self j.1
lemma M6 {g:V →* O} (hg:∀ {p:V},p.Prime->‖g p‖ < 1):∀ (J:V) (S:Finset V) (A:Fin J->Finset V),(∀ j,A j ⊆ S)->(∀ i j,i ≠ j->wN (A i) (A j))->∑' m:factoredNumbers S,(if ∀ j:Fin J,∃ p∈A j,p.Prime /\ p ∣ m.1 then g m.1 else 0)=(∏ p∈(S \ ye.biUnion A) with p.Prime,(1-g p)⁻¹)*∏ j:Fin J,((∏ p∈A j with p.Prime,(1-g p)⁻¹)-1):=by
 intro J;induction J with
 | zero =>
  intro S A _ _;simp only[IsEmpty.forall_iff,↓kU,univ_eq_empty,biUnion_empty,sdiff_empty,QZ,zc];exact (x9 hg S).2.tsum_eq
 | succ k ih =>
  intro S A hh r;let z:=A (Fin.last k);let U:=S \ z;let A':Fin k->Finset V:=fun j=>A j.castSucc;have hU:=(x9 hg U).1;have hV:=x9 hg z;let e:=(N5 (sdiff_disjoint:wN U z)).trans (Equiv.setCongr (xS factoredNumbers (sdiff_union_of_subset (hh (Fin.last k)))));rw[<- e.tsum_eq]
  have h6:∀ ab:factoredNumbers U × factoredNumbers z,(∀ j:Fin (k+1),∃ p∈A j,p.Prime /\ p ∣ ab.1.1*ab.2.1) ↔ ((∀ j:Fin k,∃ p∈A' j,p.Prime /\ p ∣ ab.1.1) /\ ab.2.1 ≠ 1):=by
   rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩;have hf:=mem_factoredNumbers.mp ha;have h4:=mem_factoredNumbers.mp hb;refine ⟨fun h=>⟨fun j=>?_,?_⟩,fun ⟨h1,he⟩ j=>Fin.lastCases ?_ ?_ j⟩
   .
    obtain ⟨p,v,l,h0⟩:=h j.castSucc
    exact (l.dvd_mul.mp h0).elim (⟨p,v,l,·⟩) fun w=>XS (h4.2 p ((mem_primeFactorsList h4.1).mpr ⟨l,w⟩)) (Zi.mp (r j.castSucc (Fin.last k) (Fin.castSucc_lt_last j).ne) v)
   . obtain ⟨p,h8,l,h0⟩:=h (Fin.last k);exact (l.dvd_mul.mp h0).elim (fun h7=>XS h8 (Zi.mp sdiff_disjoint (hf.2 p ((mem_primeFactorsList hf.1).mpr ⟨l,h7⟩)))) (fun w hb1'=>l.not_dvd_one (hb1' ▸ w))
   . obtain ⟨p,l,w⟩:=exists_prime_and_dvd he;exact ⟨p,h4.2 p ((mem_primeFactorsList h4.1).mpr ⟨l,w⟩),l,wp w a⟩
   . intro i;obtain ⟨p,v,l,h7⟩:=h1 i;exact ⟨p,v,l,wx h7 b⟩
  simp_rw [show ∀ ab:factoredNumbers U × factoredNumbers z,(if ∀ j:Fin (k+1),∃ p∈A j,p.Prime /\ p ∣ (e ab).1 then g (e ab).1 else 0)=(if ∀ j:Fin k,∃ p∈A' j,p.Prime /\ p ∣ ab.1.1 then g ab.1.1 else 0)*(if ab.2.1 ≠ 1 then g ab.2.1 else 0) by
   intro ab;change (if ∀ j:Fin (k+1),∃ p∈A j,p.Prime /\ p ∣ ab.1.1*ab.2.1 then g (ab.1.1*ab.2.1) else 0)=_
   simp only[h6 ab,xV];by_cases h1:∀ j:Fin k,∃ p∈A' j,p.Prime /\ p ∣ ab.1.1 <;> by_cases h2:ab.2.1 ≠ 1 <;> simp[h1,h2]]
  have hd:y2 (fun a:factoredNumbers U=>‖if ∀ j:Fin k,∃ p∈A' j,p.Prime /\ p ∣ a.1 then g a.1 else 0‖):=hU.of_nonneg_of_le (fun _=>dR _) fun a=>by split_ifs <;> simp
  have hc:y2 (fun b:factoredNumbers z=>‖if b.1 ≠ 1 then g b.1 else 0‖):=hV.1.of_nonneg_of_le (fun _=>dR _) fun b=>by split_ifs <;> simp
  rw[<- wb hd hc,ih U A' (fun j p hp=>wJ.mpr ⟨hh _ hp,Zi.mp (r j.castSucc (Fin.last k) (Fin.castSucc_lt_last j).ne) hp⟩) (fun i j hj=>r _ _ ((Fin.castSucc_injective k).ne hj))]
  have h3:∑' b:factoredNumbers z,(if b.1 ≠ 1 then g b.1 else 0)=(∏ p∈z with p.Prime,(1-g p)⁻¹)-1:=by
   have hi:(1:V)∈factoredNumbers z:=by rw[mem_factoredNumbers];simp
   have h5:=hV.2.summable.tsum_eq_add_tsum_ite (⟨1,hi⟩:factoredNumbers z)
   rw[hV.2.tsum_eq,map_one,show (∑' b:factoredNumbers z,if b=⟨1,hi⟩ then 0 else g b.1)=∑' b:factoredNumbers z,if b.1 ≠ 1 then g b.1 else 0 from k7 fun b=>by by_cases hb:b.1=1 <;> simp[hb,Subtype.ext_iff]] at h5
   linear_combination -h5
  rw[h3,Fin.prod_univ_castSucc,show U \ ye.biUnion A'=S \ ye.biUnion A by
   ext p;simp only[U,A',z,wJ,Qn,y3,QP,not_exists]
   exact ⟨fun ⟨⟨h9,h8⟩,hpA'⟩=>⟨h9,Fin.lastCases h8 hpA'⟩,fun ⟨h9,v⟩=>⟨⟨h9,v (Fin.last k)⟩,fun j=>v j.castSucc⟩⟩];ring
lemma N0 {z:O} (hz:‖z‖ < 1):‖x3 (1-z)⁻¹‖<=-q0 (1-‖z‖):=by
 have r:0 < (1-z).re:=by have:=(kt z).trans_lt hz;simp;linarith
 rw[Zz _ fun h=>by linarith[(Complex.arg_eq_pi_iff.mp h).1]]
 have j:=Real.hasSum_pow_div_log_of_abs_lt_one (by rwa[qz (dR z)]);rw[<- (Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq,<- j.tsum_eq]
 have l (n:V):‖z^(n+1)/((n:O)+1)‖=‖z‖^(n+1)/((n:Z)+1):=by
  rw[xm,vW,show (n:O)+1=(((n:Z)+1:Z):O) by push_cast;rfl,norm_real,b9 (by positivity)]
 exact (w6 (j.summable.congr fun n=>(l n).symm)).trans (ql (k7 l))
lemma I5 {l j:O} (h2:‖l‖<=3/4) (h1:‖j‖<=3/4):‖x3 (1-l)⁻¹-x3 (1-j)⁻¹‖<=16*‖l-j‖:=by
 have v:∀ z∈jB (0:O) (3/4),1/4<=(1-z).re:=fun z hz=>by
  rw[vf,w4,kH] at hz;have:=(kt z).trans hz;simp;linarith
 have r (z:O) (hz:z∈jB (0:O) (3/4)):x3 (1-z)⁻¹=-x3 (1-z) := Zz _ fun h=>by linarith[(Complex.arg_eq_pi_iff.mp h).1,v z hz]
 have hd:∀ z∈jB (0:O) (3/4),HasDerivWithinAt (fun w:O=>-x3 (1-w)) (1-z)⁻¹ (jB 0 (3/4)) z:=fun z hz =>((((Complex.hasDerivAt_log (Or.inl (by linarith[v z hz]))).comp z (HasDerivAt.const_sub (1:O) (hasDerivAt_id' z))).neg).congr_deriv (by ring)).hasDerivWithinAt
 have h0:∀ z∈jB (0:O) (3/4),‖(1-z)⁻¹‖<=16:=fun z hz=>by
  rw[wL];exact (wE (by norm_num) ((v z hz).trans (kt _))).trans (by norm_num)
 have m1:l∈jB (0:O) (3/4):=by rwa[vf,w4,kH]
 have m2:j∈jB (0:O) (3/4):=by rwa[vf,w4,kH]
 rw[r l m1,r j m2,yU]
 simpa[yU] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd h0 (convex_closedBall 0 (3/4)) m1 m2
lemma N1 {y J:V} (hy:3<=y) (Ps Qs:Fin J->V)
  (g2:∀ j,3<=Ps j /\ Ps j<=Qs j /\ Qs j<=y)
  (hk:∀ i j,i ≠ j->wN (q6 (Ps i) (Qs i)) (q6 (Ps j) (Qs j)))
  (f:V →* O) (hf:∀ n,‖f n‖<=1)
  {B σ σ' t:Z} (hB:2<=B) (hb:3/4<=σ) (ga:σ<=σ')
  (hΔ:σ'-σ<=3*B/q0 (y:Z)) (gh:1-σ<=2*B/q0 (y:Z)) :
  let inS:V->Prop:=fun n=>∀ j:Fin J,∃ p∈q6 (Ps j) (Qs j),p.Prime /\ p ∣ n
  ‖∑' r:Dn y,if inS r.1 then f r.1*((r.1:O)^(-(d3 σ t))) else 0‖<=rexp (1000*B*rexp (2*B))*‖∏ p∈Dk y,(1-f p*((p:O)^(-(d3 σ' t))))⁻¹‖^(1/2:Z)*(∏ p∈Dk y,(1-(p:Z)^(-σ'))⁻¹)^(1/2:Z):=by
 intro inS
 set w:=Dk y;set Ly:=q0 (y:Z);set CB:=1000*B*rexp (2*B)
 have hm:(0:Z) < y:=by exact_mod_cast (show 0 < y by omega)
 have gi:=E1 hy
 have h4:0 < σ:=by linarith
 have hg:0 < σ':=by linarith
 let E:Z->Finset V->Z:=fun u s=>∏ p∈s,(1-(p:Z)^(-u))⁻¹;let G:Z->Z->(V->O)->Finset V->O:=fun u τ h s=>∏ p∈s,(1-h p*((p:O)^(-(d3 u τ))))⁻¹
 have hn:‖∑' r:Dn y,if inS r.1 then f r.1*((r.1:O)^(-(d3 σ t))) else 0‖<=‖G σ t f w‖^(1/2:Z)*(E σ w)^(1/2:Z):=by
  let z:O:=d3 σ t;let g:=m6 f z
  have ka {p:V} (hp:p.Prime):‖g p‖<=(p:Z)^(-σ):=by dsimp[g,m6,z];rw[zi hp.ne_zero];exact DT hf hp.ne_zero σ t
  have h9 {p:V} (hp:p.Prime):‖g p‖ < 1:=(ka hp).trans_lt (jp (by exact_mod_cast hp.one_lt) (by linarith))
  rw[show (∑' r:Dn y,if inS r.1 then f r.1*((r.1:O)^(-z)) else 0)=∑' m:factoredNumbers (qu (y+1)),if ∀ j:Fin J,∃ p∈q6 (Ps j) (Qs j),p.Prime /\ p ∣ m.1 then g m.1 else 0 by
   rw[<- (Equiv.setCongr (smoothNumbers_eq_factoredNumbers _)).tsum_eq]
   exact k7 fun m=>by dsimp[inS,g,m6];simp[(Dw m.2).1];rfl,
   M6 h9 J (qu (y+1)) (fun j=>q6 (Ps j) (Qs j)) (fun j p hp=>qV.mpr (by have:=(g2 j).2.2;have:=(dN hp).2;omega)) hk,q8]
  let l:=(qu (y+1) \ ye.biUnion (fun j=>q6 (Ps j) (Qs j))).filter qh
  have hd:=L6 (b:=E σ l) (dR (∏ p∈l,(1-g p)⁻¹)) (by
   rw[Qa];exact kG (fun _ _=>dR _) fun p hp=>by
    have v:=(dv hp).2;rw[wL]
    exact wE (u1 v h4) (by linarith[Qc (1:O) (g p),wK (α:=O),ka v]))
  have ht (j:Fin J):‖(∏ p∈q6 (Ps j) (Qs j) with p.Prime,(1-g p)⁻¹)-1‖<=‖∏ p∈q6 (Ps j) (Qs j) with p.Prime,(1-g p)⁻¹‖^(1/2:Z)*(E σ ((q6 (Ps j) (Qs j)).filter qh))^(1/2:Z):=by
   let Pj:=(q6 (Ps j) (Qs j)).filter qh;let W:O:=∑ p∈Pj,x3 (1-g p)⁻¹
   have hx:cexp W=∏ p∈Pj,(1-g p)⁻¹:=by
    rw[ZA];exact r8 fun p hp=>yA (y6 fun h0=>by
     have:=xS norm (sub_eq_zero.mp h0);simp at this;linarith[h9 (dv hp).2])
   have hq:=(qe Pj fun p=>x3 (1-g p)⁻¹).trans (q4 fun p hp =>(N0 (h9 (dv hp).2)).trans (neg_le_neg (qM (u1 (dv hp).2 h4) (by linarith[ka (dv hp).2]))))
   rw[<- hx,show cexp W-1=cexp (W/2)*(cexp (W/2)-cexp (-(W/2))) by
    rw[QB,<- zG,<- zG,add_halves,add_neg_cancel,Zr],q8,
    show ‖cexp (W/2)‖=‖cexp W‖^(1/2:Z) by rw[norm_exp,norm_exp,<- QI];congr 1;simp[qE],
    show E σ Pj=rexp (∑ p∈Pj,-q0 (1-(p:Z)^(-σ))) by
     rw[Real.exp_sum];exact r8 fun p hp=>by rw[QH,exp_log (u1 (dv hp).2 h4)],<- QI]
   gcongr;refine (H6 (W/2)).trans (exp_le_exp.mpr ?_);rw[xm,xC,qE];linarith[hq]
  have h5:=qK hd (kG (s:=(ye:Finset (Fin J))) (fun _ _=>dR _) fun j _=>ht j)
   (jC (s:=(ye:Finset (Fin J))) fun _ _=>dR _)
   (zk (zz (dR _) _) (zz (i9 _ (fun p hp=>(dv hp).2) h4).le _))
  rw[jz] at h5;have h8:l ∪ ye.biUnion (fun j=>(q6 (Ps j) (Qs j)).filter qh)=w:=(by ext p;simp only[l,w,mem_primesBelow,jG,q5,wJ,qV,Qn,y3,QP];exact ⟨fun h=>h.elim (fun ⟨⟨ha,_⟩,v⟩=>⟨ha,v⟩) (fun ⟨j,gd,v⟩=>⟨by have:=(g2 j).2.2;have:=(dN gd).2;omega,v⟩),fun ⟨ha,v⟩=>if h:∃ j,p∈q6 (Ps j) (Qs j) then let ⟨j,hj⟩:=h;Or.inr ⟨j,hj,v⟩ else Or.inl ⟨⟨ha,h⟩,v⟩⟩)
  have vd:wN l (ye.biUnion fun j=>(q6 (Ps j) (Qs j)).filter qh):=Zi.mpr fun p h1 h2=>by
   simp only[l,q5,wJ,Qn,y3,QP] at h1 h2;rcases h2 with ⟨j,hj,_⟩;exact h1.1.2 ⟨j,hj⟩
  have ku:Zj (↑(ye:Finset (Fin J))) (fun j=>(q6 (Ps j) (Qs j)).filter qh):=fun i _ j _ gf=>Disjoint.mono (xi _ _) (xi _ _) (hk i j gf);have hl (u:V->Z) (hu:∀ p∈w,0<=u p):(∏ p∈l,u p)^(1/2:Z)*∏ j:Fin J,(∏ p∈q6 (Ps j) (Qs j) with p.Prime,u p)^(1/2:Z)=(∏ p∈w,u p)^(1/2:Z):=(by have hS:l ⊆ w:=h8 ▸ subset_union_left;have hJ (j:Fin J):(q6 (Ps j) (Qs j)).filter qh ⊆ w:=(subset_biUnion_of_mem _ (y3 j)).trans (h8 ▸ subset_union_right);rw[finsetProd_rpow _ _ (fun j _=>jC fun p hp=>hu p (hJ j hp)),<- mul_rpow (jC fun p hp=>hu p (hS hp)) (jC fun j _=>jC fun p hp=>hu p (hJ j hp)),<- prod_biUnion ku,<- XX vd,h8]);have h6:=hl (fun p=>‖(1-g p)⁻¹‖) (fun _ _=>dR _)
  simp_rw [<- Qa] at h6
  rw[show ∏ p∈w,(1-g p)⁻¹=G σ t f w from r8 fun p hp=>by dsimp[g,m6,z];rw[zi (p7 hp).2.ne_zero]] at h6
  have hr:=hl (fun p=>(1-(p:Z)^(-σ))⁻¹) fun p hp=>inv_nonneg.mpr (u1 (p7 hp).2 h4).le;rw[Qa (ye:Finset (Fin J))];refine h5.trans (ql ?_);rw[<- h6,<- hr];ring
 have hc (τ:Z) (h:V->O) (hh:∀ p,‖h p‖<=1):‖G σ τ h w‖<=rexp CB*‖G σ' τ h w‖:=by
  let g1:Z->V->O:=fun u p=>h p*((p:O)^(-(d3 u τ)))
  have k0:(2:Z)^(-(3/4:Z))<=3/4:=(qk (by norm_num) (by norm_num:-(3/4:Z)<=-(1/2:Z))).trans <| by
   rw[xt (by norm_num),ZK (by positivity) (by norm_num),<- xo];exact (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have k1 {p:V} (hp:p.Prime) {u:Z} (hu:3/4<=u):‖g1 u p‖<=3/4:=(DT hh hp.ne_zero _ _).trans
   ((qk (by exact_mod_cast hp.one_lt.le) (by linarith)).trans ((qX (by norm_num) (by exact_mod_cast hp.two_le) (by norm_num)).trans k0))
  have he:∑ p∈w,‖x3 (1-g1 σ p)⁻¹-x3 (1-g1 σ' p)⁻¹‖<=CB:=by
   have hv:∀ p∈w,‖x3 (1-g1 σ p)⁻¹-x3 (1-g1 σ' p)⁻¹‖<=48*(B/Ly)*rexp (2*B)*(q0 (p:Z)/(p:Z)):=fun p hp=>by
    have v:=(p7 hp).2;have gc:p<=y:=by have:=(p7 hp).1;omega
    have h3:(0:Z) < p:=by exact_mod_cast v.pos
    have ha:(1:Z)<=p:=by exact_mod_cast v.one_lt.le
    have hz:‖g1 σ p-g1 σ' p‖<=(σ'-σ)*q0 (p:Z)*(p:Z)^(-σ):=by
     dsimp[g1];rw[<- QB,q8];refine (p8 (dR _) (hh p)).trans ?_
     rw[show (p:O)^(-(d3 σ τ))-(p:O)^(-(d3 σ' τ))=((p:O)^(-(d3 σ τ)))*(1-(((p:Z)^(-(σ'-σ)):Z):O)) by
       rw[QB,zc,v7 h3.le,show ((p:Z):O)=(p:O) by norm_cast,<- w3 _ _ (by exact_mod_cast h3.ne')];congr 2;dsimp[d3];push_cast;ring,
      q8,B5 v.ne_zero,<- Z3,<- ofReal_sub,norm_real,b9 (vC.mpr (jT ha (by linarith)))]
     have gg:1-(p:Z)^(-(σ'-σ))<=(σ'-σ)*q0 (p:Z):=by
      rw[qC h3,show q0 (p:Z)*-(σ'-σ)=-((σ'-σ)*q0 (p:Z)) by ring]
      linarith[ze (-((σ'-σ)*q0 (p:Z)))]
     exact (Dg gg (by positivity)).trans (ql (by ring))
    have ks:(p:Z)^(-σ)<=rexp (2*B)/(p:Z):=by
     rw[show -σ=(1-σ)-1 by ring,yS h3,xz]
     exact u8 ((qk ha gh).trans ((zs h3.le (by exact_mod_cast gc:(p:Z)<=y) (by positivity)).trans
      (ql (by rw[qC hm];dsimp[Ly];congr 1;field_simp[(by linarith:q0 (y:Z) ≠ 0)])))) h3.le
    exact ((I5 (k1 v hb) (k1 v (u:=σ') (by linarith))).trans
     (Dg (hz.trans (qK (j4 hΔ (z8 ha)) ks (by positivity) (by positivity))) (by norm_num))).trans (ql (by ring))
   have ho:w=(q6 1 y).filter qh:=by
    ext p;simp only[w,mem_primesBelow,q5,qb];exact ⟨fun ⟨h1,h2⟩=>⟨⟨h2.pos,by omega⟩,h2⟩,fun ⟨⟨_,h1⟩,h2⟩=>⟨by omega,h2⟩⟩
   have kb:∑ p∈w,‖x3 (1-g1 σ p)⁻¹-x3 (1-g1 σ' p)⁻¹‖<=48*(B/Ly)*rexp (2*B)*(Ly+6) := (q4 hv).trans (by rw[<- qc,ho];exact Dg (dk y (by omega)).2 (by positivity));have h7:(Ly+6)/Ly<=7:=(qn (by linarith)).mpr (by linarith);exact kb.trans ((ql (by ring:48*(B/Ly)*rexp (2*B)*(Ly+6)=48*B*rexp (2*B)*((Ly+6)/Ly))).trans ((Dg h7 (by positivity)).trans (by dsimp[CB];nlinarith only[hB,DV (2*B)])))
  rw[show G σ τ h w=cexp (∑ p∈w,(x3 (1-g1 σ p)⁻¹-x3 (1-g1 σ' p)⁻¹))*G σ' τ h w by
   dsimp[G,g1];rw[ZA,<- jz];refine r8 fun p hp=>?_
   have k2 (u:Z) (hu:3/4<=u):1-g1 u p ≠ 0:=fun h0=>by
    have:=xS norm (sub_eq_zero.mp h0);rw[wK] at this;linarith[k1 (p7 hp).2 hu]
   rw[Complex.exp_sub,yA (y6 (k2 σ hb)),yA (y6 (k2 σ' (by linarith))),wt _ (y6 (k2 σ' (by linarith)))],q8,norm_exp]
  exact j4 (exp_le_exp.mpr ((kt _).trans ((qe _ _).trans he))) (dR _)
 have gb:E σ w<=rexp CB*E σ' w:=by
  have hi {u:Z} (hu:0 < u):‖G u 0 (fun _=>1) w‖=E u w:=by
   rw[show G u 0 (fun _=>1) w=((E u w:Z):O) by
    dsimp[G,E];rw[ofReal_prod];exact r8 fun p _=>by
     rw[zb,show -(d3 u 0)=((-u:Z):O) by simp[d3],show (p:O)=((p:Z):O) by norm_cast,<- v7 (q7 p)];push_cast;rfl,
    norm_real,b9 (i9 w (fun p hp=>(p7 hp).2) hu).le]
  simpa[hi h4,hi hg] using hc 0 (fun _=>1) (fun _=>by simp)
 have vw:=zs (dR _) (hc t f hf) (by norm_num:(0:Z)<=1/2);have vi:=zs (i9 w (fun p hp=>(p7 hp).2) h4).le gb (by norm_num:(0:Z)<=1/2);rw[mul_rpow (DV _).le (dR _)] at vw;rw[mul_rpow (DV _).le (i9 w (fun p hp=>(p7 hp).2) hg).le] at vi
 refine hn.trans ((qK vw vi (zz (i9 _ (fun p hp=>(p7 hp).2) h4).le _)
  (zk (zz (DV _).le _) (zz (dR _) _))).trans (ql ?_))
 have hw:(rexp CB)^(1/2:Z)*(rexp CB)^(1/2:Z)=rexp CB:=by rw[<- xE (DV _)];norm_num
 linear_combination (‖G σ' t f w‖^(1/2:Z)*(E σ' w)^(1/2:Z))*hw
def o6 (f:V →* O) (s:O):V →*₀ O where
 toFun n:=if n=0 then 0 else f n/(n:O)^s
 map_zero':=by simp
 map_one':=by simp
 map_mul' a b:=by
  by_cases ha:a=0;· simp[ha]
  by_cases hb:b=0;· simp[hb]
  simp only[jd ha hb,ha,hb,↓kU,xV,x4];ring
lemma N3 {q:V} (z:qg O q) {s:O} (hs:1 < s.re):LSeries (fun n=>(qD n:O)*z n) s*LSeries (fun n=>z n) s=LSeries (fun n=>(z^2) n) (2*s):=by
 let h:V →* O:={ toFun:=fun n=>(qD n:O)*z n,map_one':=by simp[XN],map_mul':=fun a b=>by simp[xN];ring }
 let l:V →* O:={ toFun:=fun n=>z n,map_one':=by simp,map_mul':=fun a b=>by simp }
 let j:V →* O:={ toFun:=fun n=>(z^2) n,map_one':=by simp,map_mul':=fun a b=>by simp }
 have v (f:V →* O) (w:O) (hf:∀ n,‖f n‖<=1) (hw:1 < w.re) := (xr (fun n _=>hf n) hw).norm.congr (g:=fun n=>‖o6 f w n‖) fun n=>by by_cases hn:n=0 <;> simp[o6,jx,hn]
 have hL (f:V →* O) (w:O):LSeries (fun n=>f n) w=∑' n,o6 f w n:=k7 fun n=>by by_cases hn:n=0 <;> simp[o6,jx,hn]
 have h2:=zt (v h s (fun n=>by dsimp[h];rw[q8,norm_intCast];exact jL (L7 n) (dR _) (z.norm_le_one n)) hs);have h1:=zt (v l s (fun n=>z.norm_le_one n) hs);have h0:=zt (v j (2*s) (fun n=>(z^2).norm_le_one n) (by simp;linarith));change LSeries (fun n=>h n) s*LSeries (fun n=>l n) s=LSeries (fun n=>j n) (2*s);rw[hL h s,hL l s,hL j (2*s)];refine tendsto_nhds_unique ((h2.mul h1).congr fun N=>?_) h0;rw[<- jz];refine r8 fun p hp=>?_;have r:=(p7 hp).2;dsimp[o6,h,l,j]
 rw[zi r.ne_zero,zi r.ne_zero,zi r.ne_zero,xw r.ne_zero,w7 r,pow_one,
  show (p:O)^(2*s)=((p:O)^s)^2 by rw[two_mul,w3 _ _ (by exact_mod_cast r.ne_zero),sq],
  show (z^2) ↑p=z ↑p^2 by rw[sq,MulChar.mul_apply,sq]]
 simp only[Jo,Jn,ZC,zb,yn,Z4,<- mul_inv];congr 1;ring
lemma P7 {q:V} (v:qg O q) {P Q:V} (hP:3<=P) (hd:P<=Q)
  {u:Z} (hb:0<=u) (ha:u<=1) {s:O} (hs:1 < s.re) :
  ‖LSeries (fun n=>(qD n:O)*v n*((u^d7 P Q n:Z):O)) s‖<=2*rexp 44*(q0 (Q:Z)/q0 (P:Z))^2/‖LSeries (fun n=>v n) s‖:=by
 let g:Z->V →*₀ O:=fun w=>o6 (b8 v P Q w 0) s
 have l (w:Z) (hw0:0<=w) (hw1:w<=1):=(xr (f:=fun n=>b8 v P Q w 0 n) (fun n _=>t9 v P Q hw0 hw1 0 n) hs).norm.congr
  (g:=fun n=>‖g w n‖) fun n=>by by_cases hn:n=0 <;> simp[g,o6,jx,hn]
 have h1 (w:Z):LSeries (fun n=>(qD n:O)*v n*((w^d7 P Q n:Z):O)) s=∑' n,g w n := k7 fun n=>by by_cases hn:n=0 <;> simp[g,o6,jx,b8,hn]
 let R:O:=∏ p∈(q6 P Q).filter qh,(1-g 1 p)*(1-g u p)⁻¹
 have h7 (w:Z) (hw0:0<=w) (hw1:w<=1) (p:V) (j:p.Prime):‖g w p‖<=1/(p:Z):=by
  dsimp[g,o6];rw[zi j.ne_zero,xm,show (p:O)=((p:Z):O) by norm_cast,qi (by exact_mod_cast j.pos),zL]
  exact (u8 (t9 v P Q hw0 hw1 0 p) (by positivity)).trans
   ((qd (by exact_mod_cast j.pos) ((xz _).symm.le.trans (qk (by exact_mod_cast j.one_lt.le) hs.le))).trans (ql (zL _)))
 have z:∑' n,g u n=R*∑' n,g 1 n:=tendsto_nhds_unique
  (zt (l u hb ha))
  (((zt (l 1 jJ zf)).const_mul R).congr'
   (eventually_atTop.mpr ⟨Q+1,fun N hN=>by
    have h4:(q6 P Q).filter qh ⊆ N.primesBelow:=fun p hp=>by simp only[q5,qb,mem_primesBelow] at hp ⊢;exact ⟨by omega,hp.2⟩
    have hc:∀ p∈(q6 P Q).filter qh,1-g 1 p ≠ 0:=fun p hp h0=>by
     have j:=(dv hp).2;have:=xS norm (sub_eq_zero.mp h0);rw[wK] at this
     have hf:(2:Z)<=p:=by exact_mod_cast j.two_le
     linarith[h7 1 jJ zf p j,(QX (by linarith:(0:Z) < p)).mpr (by linarith:(1:Z) < p)]
    have h2:∏ p∈N.primesBelow \ (q6 P Q).filter qh,(1-g u p)⁻¹=∏ p∈N.primesBelow \ (q6 P Q).filter qh,(1-g 1 p)⁻¹:=r8 fun p hp=>by
     simp only[wJ,mem_primesBelow,q5,qb,not_and] at hp
     have h8:d7 P Q p=0:=by unfold d7;rw[primeFactorsList_prime hp.1.2];simp[show ¬ (P<=p /\ p<=Q) from fun h=>hp.2 h hp.1.2]
     dsimp[g,o6,b8];simp[h8]
    dsimp only;symm;rw[<- prod_sdiff h4,<- prod_sdiff h4,h2,wf,<- jz]
    congr 1;exact r8 fun p hp=>by field_simp[hc p hp]⟩))
 rw[h1 u,z,show ∑' n,g 1 n=LSeries (fun n=>(qD n:O)*v n) s by rw[<- h1 1];congr 1;ext n;simp,q8]
 have h3:‖LSeries (fun n=>(qD n:O)*v n) s‖<=2/‖LSeries (fun n=>v n) s‖:=(by rw[qB (norm_pos_iff.mpr (Xb v hs)),<- q8,N3 v hs];have h:=dn (f:=fun n=>(v^2) n) (fun n=>(v^2).norm_le_one n) (s:=2*s) (by simp;linarith);simp only[ZR,re_ofNat,im_ofNat,vr,kH] at h;linarith[show 1/(2*s.re-1)<=1 from (zR (by linarith)).mpr (by linarith)])
 have h6:‖R‖<=rexp 44*(q0 (Q:Z)/q0 (P:Z))^2:=by
  dsimp[R];rw[Qa]
  have h5:∏ p∈(q6 P Q).filter qh,‖(1-g 1 p)*(1-g u p)⁻¹‖<=(∏ p∈(q6 P Q).filter qh,(1-(1:Z)/(p:Z))⁻¹)^2:=by
   rw[<- prod_pow];exact kG (fun _ _=>dR _) fun p hp=>by
    have j:=(dv hp).2;have he:(3:Z)<=p:=by exact_mod_cast x5 hP (dN (dv hp).1).1
    have r:0 < 1-1/(p:Z):=by rw[sub_pos,QX (by linarith)];linarith
    rw[q8,wL,<- qE,inv_pow,<- zL]
    have h9:‖1-g 1 p‖/‖1-g u p‖<=(1+1/(p:Z))/(1-1/(p:Z)) := xD (by positivity) ((xT _ _).trans (by rw[wK];linarith[h7 1 jJ zf p j])) r
      (by linarith[Qc (1:O) (g u p),wK (α:=O),h7 u hb ha p j])
    refine h9.trans ?_;rw[qo r (xP r 2)];nlinarith only[qq (1/(p:Z)),r]
  exact h5.trans ((za (jC fun p hp=>inv_nonneg.mpr (vC.mpr (xR (by exact_mod_cast (dv hp).2.one_lt.le) (by positivity)))) (dA hP hd).2 2).trans
   (ql (by rw[zM,<- kj];norm_num)))
 exact (qK h6 h3 (dR _) (by positivity)).trans (ql (by ring))
lemma H7 {y:V} {f:V →* O} (hf:∀ n,‖f n‖<=1) {s:O} (hs:1 < s.re):(∏ p∈Dk y,(1-f p*((p:O)^(-s)))⁻¹)*(∑' c:dS y,f c.1*((c.1:O)^(-s)))=LSeries (fun n=>f n) s:=by
 let g:=m6 f s
 have j:=(xr (fun n _=>hf n) hs).norm.congr (g:=fun n:V=>‖g n‖) fun n=>by
  by_cases hn:n=0 <;> simp[g,m6,jx,hn,qE,QS]
 rw[show ∏ p∈Dk y,(1-f p*((p:O)^(-s)))⁻¹=∑' a:Dn y,g a.1 by
   rw[(xf (f:=g) (fun {p} hp=>by
    dsimp[g,m6];rw[zi hp.ne_zero,q8,show (p:O)=((p:Z):O) by norm_cast,qi (by exact_mod_cast hp.pos),ZQ]
    exact (p8 (by positivity) (hf p)).trans_lt (jp (by exact_mod_cast hp.one_lt) (by linarith))) (y+1)).2.tsum_eq]
   exact r8 fun p hp=>by dsimp[g,m6];rw[zi (p7 hp).2.ne_zero],
  show (∑' c:dS y,f c.1*((c.1:O)^(-s)))=∑' c:dS y,g c.1 from k7 fun c=>by dsimp[g,m6];rw[zi c.2.1],
  wb (j.subtype _) (j.subtype _)]
 let e:Dn y × dS y ≃ {n:V // n ≠ 0} :=
  {
   toFun:=fun ab=>⟨ab.1.1*ab.2.1,jd (Dw ab.1.2).1 ab.2.2.1⟩
   invFun:=fun n=>(⟨f8 y n.1,u0 y n.1⟩,⟨du y n.1,a2 y n.1⟩)
   left_inv:=fun ⟨⟨a,ha⟩,⟨b,hb⟩⟩=>by
    have h:=y7 (u0 y (a*b)) (a2 y (a*b)) ha hb (i8 (jd (Dw ha).1 hb.1))
    ext <;> [exact h.1;exact h.2]
   right_inv:=fun ⟨n,hn⟩=>Subtype.ext (i8 hn) }
 rw[show (∑' p:Dn y × dS y,g p.1.1*g p.2.1)=∑' n:{n:V // n ≠ 0},g n.1 by
   rw[<- e.tsum_eq];exact k7 fun ab=>(xV g ab.1.1 ab.2.1).symm,
  LSeries,show (∑' n:V,jx (fun n=>f n) s n)=∑' n:V,g n from
   k7 fun n=>by by_cases hn:n=0 <;> simp[g,m6,jx,hn,qE,QS]]
 exact tsum_subtype_eq_of_support_subset (s:={n:V | n ≠ 0}) fun n hn h0=>hn (by simp[g,m6,h0])
lemma P6 {y:V} {f:V →* O} (hf:∀ n,‖f n‖<=1) {σ t:Z} (hσ:1 < σ):‖∑' c:dS y,f c.1*((c.1:O)^(-(d3 σ t)))‖<=(1+1/(σ-1))/∏ p∈Dk y,(1-(p:Z)^(-σ))⁻¹:=by
 have j:=A0 (y:=y) hσ;have v:=j.of_nonneg_of_le (fun _=>dR _) fun c=>DT hf c.2.1 σ t;have r:=i9 (Dk y) (fun p hp=>(p7 hp).2) (by linarith:0 < σ);refine ((w6 v).trans (Summable.tsum_le_tsum (fun c=>DT hf c.2.1 σ t) v j)).trans ((yV r).mpr ?_);have h:=H7 (y:=y) (f:=1) (fun _=>by simp) (s:=(σ:O)) (by simp;exact hσ);simp only[MonoidHom.one_apply,zb] at h
 have l:=xS norm (show (((∏ p∈Dk y,(1-(p:Z)^(-σ))⁻¹)*(∑' c:dS y,(c.1:Z)^(-σ)):Z):O)=LSeries (fun _:V=>(1:O)) (σ:O) by
  rw[<- h];push_cast;congr 1
  . exact r8 fun p _=>by rw[show (p:O)=((p:Z):O) by norm_cast,<- J0,<- v7 (q7 p)]
  . exact k7 fun c=>by rw[show (c.1:O)=((c.1:Z):O) by norm_cast,<- J0,<- v7 (q7 c.1)])
 rw[norm_real,b9 (zk r.le (tsum_nonneg fun _=>by positivity))] at l;rw[l];simpa using dn (f:=fun _=>(1:O)) (s:=(σ:O)) (fun _=>by simp) (by simp;exact hσ)
def p9 (y:V) (S:Finset V) (f:V->O) (M α l:Z):O:=∑ n∈S,f n*DF M n*∑ h∈(du y n).divisors.filter (· < du y n),∑ j∈(du y n/h).divisors,((2*qa h*qa j*((du y n:Z)^(-α))*(((du y n/h:V):Z)^(-2*l)):Z):O)
lemma E2 {x c:Z} (hx:1 < x) (hc:0 < c) (j:Z):∫ u in (0:Z)..j,x^(-c*u)=(1-x^(-c*j))/(c*q0 x):=by
 have h:0 < x:=by linarith
 rw[show (fun u:Z=>x^(-c*u))=fun u=>rexp (-(c*q0 x)*u) from funext fun u=>by rw[qC h];congr 1;ring,integral_eq_sub_of_hasDerivAt (f:=fun t=>-rexp (-(c*q0 x)*t)/(c*q0 x))
   (fun u _=>(((Zm _).comp u ((hasDerivAt_id u).const_mul (-(c*q0 x)))).neg.div_const (c*q0 x)).congr_deriv (by dsimp;field_simp[hc.ne',(jj hx).ne']))
   (vT (by fun_prop) _ _),
  qC h,jq,vO,show -(c*q0 x)*j=q0 x*(-c*j) by ring];ring
lemma N4 (y:V) (S:Finset V) (f:V->O) (M α:Z):Continuous (fun h:Z=>p9 y S f M α h):=o8 _ fun n _=>n8 <| o8 _ fun _ hd₁=>o8 _ fun _ _=>wq.comp <| n8 <| F9 (xx (qZ (DA (a2 y n).1)
 (x0 (dv hd₁).1)) (kF (dv hd₁).1)) (-2)
lemma H9 (y:V) (S:Finset V) (f:V->O) (M α r:Z):∫ v in (0:Z)..r,p9 y S f M α v=∑ n∈S,f n*DF M n*∑ h∈(du y n).divisors.filter (· < du y n),∑ l∈(du y n/h).divisors,((2*qa h*qa l*(∫ v in (0:Z)..r,((du y n/h:V):Z)^(-2*v)):Z):O)*(((du y n:Z)^(-α):Z):O):=by
 have w (n h l) (j:h∈(du y n).divisors.filter (· < du y n)):Continuous (fun v:Z=>((2*qa h*qa l*((du y n:Z)^(-α))*(((du y n/h:V):Z)^(-2*v)):Z):O)) := wq.comp <| n8 <| F9 (xx (qZ (DA (a2 y n).1) (x0 (dv j).1)) (kF (dv j).1)) (-2)
 dsimp[p9];rw[qA fun n _=>((o8 _ fun h j=>o8 _ fun l _=>w n h l j).intervalIntegrable 0 r).const_mul _];refine D0 fun n _=>?_;rw[qP,qA fun h j=>(o8 _ fun l _=>w n h l j).intervalIntegrable 0 r];congr 1;refine D0 fun h j=>?_;rw[qA fun l _=>(w n h l j).intervalIntegrable 0 r];refine D0 fun l _=>?_;simp_rw [zu];rw[qP,x6];push_cast;ring
lemma P9 {y J:V} (Ps Qs:Fin J->V) (fg:∀ j,Qs j<=y)
  (f:V →* O) (hf:∀ n,‖f n‖<=1)
  {M h0 α β:Z} (hM:16<=M) (fe:1 < h0) (hβ:0<=β) (fi:1/2<=h0-α-β) :
  let inS:V->Prop:=fun n=>∀ j:Fin J,∃ p∈q6 (Ps j) (Qs j),p.Prime /\ p ∣ n;let Sfn:O->O:=fun z=>∑' h9:Dn y,if inS h9.1 then f h9.1*((h9.1:O)^(-z)) else 0;let ga:O->O:=fun z=>∑' c:dS y,f c.1*((c.1:O)^(-z));let ha:O->O:=fun z=>∑ d∈(q6 1 ⌊M⌋₊).filter (fun d=>∀ p∈d.primeFactors,y < p),f d*((qa d:Z):O)*((d:O)^(-z))
  ((1/(2*qR):Z):O)*∫ t:Z,4*Sfn (d3 (h0-α-β) t)*ga (d3 (h0+β) t)*ha (d3 (h0-β) t)*ha (d3 (h0+β) t)*((M:O)^(d3 (h0-α-β) t))/(D7 (h0-α-β) t)=p9 y ((q6 1 ⌊M⌋₊).filter inS) f M α β:=by
 intro inS Sfn ga ha
 have hr:0 < M:=by linarith
 set w:Z:=h0-α-β
 have he:0 < w:=by linarith
 let h7:=(q6 1 ⌊M⌋₊).filter (fun d=>∀ p∈d.primeFactors,y < p);let K:Z->O:=fun t=>4*((M:O)^(d3 w t))/(D7 w t)
 have gz:Continuous (fun t:Z=>(M:O)^(d3 w t)):=by simpa using L9 (by exact_mod_cast hr.ne') w 1
 have fa:Continuous K:=(n8 gz).div (by fun_prop) (u2 he)
 have hq:Integrable (fun t:Z=>‖K t‖):=((B7 he).const_mul (4*M^w/w)).mono' fa.norm.aestronglyMeasurable
  (Dx fun t=>by rw[b9 (dR _)];dsimp[K];rw[xm,q8,xC,qi hr,r9,wl,div_div];exact qp (by positivity) (by positivity) (I0 he t))
 have hy:=F6 (y:=y) he;have hz:=A0 (y:=y) (by linarith:1 < h0+β);let hc:(Dn y × dS y)->Z->O:=fun nc t=>(if inS nc.1.1 then f nc.1.1*((nc.1.1:O)^(-(d3 w t))) else 0)*(f nc.2.1*((nc.2.1:O)^(-(d3 (h0+β) t))))*ha (d3 (h0-β) t)*ha (d3 (h0+β) t)*K t
 have fd (σ t:Z):‖ha (d3 σ t)‖<=∑ d∈h7,qa d*(d:Z)^(-σ):=(qe _ _).trans (q4 fun d hd=>by
  rw[q8,q8,norm_real,b9 DP,B5 (by have:=(dN (dv hd).1).1;omega)];exact j4 (p8 DP (hf d)) (by positivity))
 let gb:Z:=(∑ d∈h7,qa d*(d:Z)^(-(h0-β)))*(∑ d∈h7,qa d*(d:Z)^(-(h0+β)));have fh (t:Z):‖ha (d3 (h0-β) t)*ha (d3 (h0+β) t)‖<=gb:=(by rw[q8];exact qK (fd _ t) (fd _ t) (dR _) (z7 fun _ _=>zk DP (by positivity)))
 have k1 (t:Z):4*Sfn (d3 w t)*ga (d3 (h0+β) t)*ha (d3 (h0-β) t)*ha (d3 (h0+β) t)*((M:O)^(d3 w t))/(D7 w t)=∑' nc:Dn y × dS y,hc nc t:=by
  have gr:y2 (fun h9:Dn y=>‖if inS h9.1 then f h9.1*((h9.1:O)^(-(d3 w t))) else 0‖):=hy.of_nonneg_of_le (fun _=>dR _) fun h9=>by
   split_ifs
   . exact DT hf (Dw h9.2).1 w t
   . simp;positivity
  have gq:y2 (fun c:dS y=>‖f c.1*((c.1:O)^(-(d3 (h0+β) t)))‖):=hz.of_nonneg_of_le (fun _=>dR _) fun c=>DT hf c.2.1 (h0+β) t
  rw[show 4*Sfn (d3 w t)*ga (d3 (h0+β) t)*ha (d3 (h0-β) t)*ha (d3 (h0+β) t)*((M:O)^(d3 w t))/(D7 w t)=(Sfn (d3 w t)*ga (d3 (h0+β) t))*(ha (d3 (h0-β) t)*ha (d3 (h0+β) t)*K t) by dsimp[K];ring,wb gr gq,<- tsum_mul_right]
  exact k7 fun _=>by dsimp[hc];ring
 have hm (nc:Dn y × dS y) (t:Z):‖hc nc t‖<=(nc.1.1:Z)^(-w)*(nc.2.1:Z)^(-(h0+β))*gb*‖K t‖:=by
  rw[show hc nc t=((if inS nc.1.1 then f nc.1.1*((nc.1.1:O)^(-(d3 w t))) else 0)*(f nc.2.1*((nc.2.1:O)^(-(d3 (h0+β) t)))))*(ha (d3 (h0-β) t)*ha (d3 (h0+β) t)*K t) by dsimp[hc];ring,q8,q8]
  have h1:‖if inS nc.1.1 then f nc.1.1*((nc.1.1:O)^(-(d3 w t))) else 0‖<=(nc.1.1:Z)^(-w):=by
   split_ifs
   . exact DT hf (Dw nc.1.2).1 w t
   . simp;positivity
  have h3:‖ha (d3 (h0-β) t)*ha (d3 (h0+β) t)*K t‖<=gb*‖K t‖:=by rw[q8];exact j4 (fh t) (dR _)
  exact (qK (qK h1 (DT hf nc.2.2.1 (h0+β) t) (dR _) (by positivity)) h3 (dR _) (zk (zz (q7 _) _) (zz (q7 _) _))).trans (ql (by ring))
 have fb (σ:Z):Continuous (fun t:Z=>ha (d3 σ t)):=o8 _ fun d hd=>n8 (o9 (by exact_mod_cast (show d ≠ 0 by have:=(dN (dv hd).1).1;omega)) σ)
 have hl (nc:Dn y × dS y):Integrable (hc nc):=(hq.const_mul ((nc.1.1:Z)^(-w)*(nc.2.1:Z)^(-(h0+β))*gb)).mono'
  ((((Continuous.mul (by split_ifs <;> [exact n8 (o9 (by exact_mod_cast (Dw nc.1.2).1) w);exact jW])
   (n8 (o9 (by exact_mod_cast nc.2.2.1) (h0+β)))).mul (fb (h0-β))).mul (fb (h0+β))).mul fa).aestronglyMeasurable (Dx (hm nc))
 have k0:y2 (fun nc=>∫ t:Z,‖hc nc t‖):=((hy.mul_of_nonneg hz (fun _=>by positivity) (fun _=>by positivity)).mul_right (gb*∫ t:Z,‖K t‖)).of_nonneg_of_le
  (fun _=>integral_nonneg fun _=>dR _) fun nc=>(integral_mono (hl nc).norm (hq.const_mul _) (hm nc)).trans (by rw[integral_const_mul];exact ql (by ring))
 simp_rw [k1];rw[<- integral_tsum_of_summable_integral_norm hl k0,<- tsum_mul_left]
 let W:V->V->V->V->O:=fun r l a b=>((2*qa r*qa l*((a:Z)^(-α))*((b:Z)^(-2*β)):Z):O);let N (nc:Dn y × dS y) (r l:V):=nc.1.1*(nc.2.1*r*l);have hv (nc:Dn y × dS y) {r l:V} (h5:r∈h7) (h6:l∈h7):1<=N nc r l := xc (DA (Dw nc.1.2).1) (xc (xc (DA nc.2.2.1) (dN (dv h5).1).1) (dN (dv h6).1).1)
 have gl (nc:Dn y × dS y):((1/(2*qR):Z):O)*∫ t:Z,hc nc t=if inS nc.1.1 then
    ∑ r∈h7,∑ l∈h7,if ((N nc r l:V):Z)<=M then f (N nc r l)*DF M (N nc r l)*W r l (nc.2.1*r*l) (nc.2.1*l) else 0 else 0:=by
  by_cases hS:inS nc.1.1
  .
   rw[zP hS];let C r l:O:=2*f (N nc r l)*W r l (nc.2.1*r*l) (nc.2.1*l);let P r l t:O:=((M:O)^(d3 w t))*((N nc r l:O)^(-(d3 w t)))/(D7 w t)
   have ht (t:Z):hc nc t=∑ r∈h7,∑ l∈h7,C r l*P r l t:=by
    dsimp[hc,ha,K];rw[zP hS,show ∀ (A B:O) (u v:V->O),A*(∑ r∈h7,u r)*(∑ l∈h7,v l)*B=∑ r∈h7,∑ l∈h7,A*u r*v l*B from
     fun A B u v=>by rw[qc h7 u A,ji,ji];exact D0 fun _ _=>by rw[qc,ji]]
    refine D0 fun r h5=>D0 fun l h6=>?_
    have gi:(0:Z) < nc.2.1:=by exact_mod_cast DA nc.2.2.1
    have hi:(0:Z) < r:=by exact_mod_cast (dN (dv h5).1).1
    have hh:(0:Z) < l:=by exact_mod_cast (dN (dv h6).1).1
    have gp (k:V) (v:Z) (hk:(0:Z) < k):(k:O)^(-(d3 (w+v) t))=(((k:Z)^(-v):Z):O)*((k:O)^(-(d3 w t))):=(by rw[v7 hk.le,xF,<- w3 _ _ (by exact_mod_cast hk.ne')];congr 1;dsimp[d3];push_cast;ring)
    have gd:((nc.2.1:O)^(-(d3 (h0+β) t)))*((r:O)^(-(d3 (h0-β) t)))*((l:O)^(-(d3 (h0+β) t)))=((((nc.2.1*r*l:V):Z)^(-α):Z):O)*((((nc.2.1*l:V):Z)^(-2*β):Z):O)*(((nc.2.1*r*l:V):O)^(-(d3 w t))):=by
     rw[show h0+β=w+(α+2*β) by dsimp[w];ring,show h0-β=w+α by dsimp[w];ring,gp _ (α+2*β) gi,gp _ α hi,gp _ (α+2*β) hh,x4,x4]
     have gx {k:V} (hk:(0:Z) < k):(k:Z)^(-(α+2*β))=(k:Z)^(-α)*(k:Z)^(-2*β):=by rw[<- xE hk];congr 1;ring
     rw[show (((nc.2.1*r*l:V):Z)^(-α))=(nc.2.1:Z)^(-α)*(r:Z)^(-α)*(l:Z)^(-α) by push_cast;rw[mul_rpow (by positivity) hh.le,mul_rpow gi.le hi.le],
      show (((nc.2.1*l:V):Z)^(-2*β))=(nc.2.1:Z)^(-2*β)*(l:Z)^(-2*β) by push_cast;rw[mul_rpow gi.le hh.le],gx gi,gx hh];push_cast;ring
    dsimp[C,P,W,N];rw[xV,xV,xV,x4 nc.1.1 (nc.2.1*r*l),zu,zu,zu,zu,ofReal_ofNat]
    linear_combination (4*f nc.1.1*f nc.2.1*f r*f l*((qa r:Z):O)*((qa l:Z):O)*((nc.1.1:O)^(-(d3 w t)))*(((M:O)^(d3 w t))/(D7 w t)))*gd
   simp_rw [ht]
   have hw {r l:V} (h5:r∈h7) (h6:l∈h7):Integrable (fun t=>C r l*P r l t):=by
    have fc:N nc r l ≠ 0:=Nat.ne_of_gt (hv nc h5 h6)
    exact (hq.const_mul (‖C r l‖*(N nc r l:Z)^(-w)/4)).mono'
     (n8 ((gz.mul (o9 (by exact_mod_cast fc) w)).div (by fun_prop) (u2 he))).aestronglyMeasurable
     (Dx fun t=>by simp only[K,P,q8,xm,xC,B5 fc];exact ql (by ring))
   rw[integral_finsetSum _ fun r h5=>integrable_finsetSum _ fun l h6=>hw h5 h6,qc];refine D0 fun r h5=>?_;rw[integral_finsetSum _ fun l h6=>hw h5 h6,qc];refine D0 fun l h6=>?_;rw[integral_const_mul,wf,I4 he hr (hv nc h5 h6)]
   dsimp[C,DF];split_ifs <;> [push_cast;simp];ring
  . rw[zi hS];simp[hc,hS]
 simp_rw [gl]
 let gk:Finset (Dn y × dS y):=((q6 1 ⌊M⌋₊).subtype (·∈Dn y)) ×ˢ ((q6 1 ⌊M⌋₊).subtype (fun n=>n ≠ 0 /\ ∀ p∈n.primeFactors,y < p));let B0:=gk.filter (fun nc=>inS nc.1.1)
 rw[tsum_eq_sum (s:=gk) fun nc go=>?_]
 .
  rw[<- qG];dsimp[p9]
  have gs:∑ nc∈B0,∑ r∈h7,∑ l∈h7,(if ((N nc r l:V):Z)<=M then f (N nc r l)*DF M (N nc r l)*W r l (nc.2.1*r*l) (nc.2.1*l) else 0) =∑ n∈(q6 1 ⌊M⌋₊).filter inS,∑ nc∈B0,∑ r∈h7,∑ l∈h7,if N nc r l=n then f n*DF M n*W r l (nc.2.1*r*l) (nc.2.1*l) else 0:=by
   symm;rw[z5];refine D0 fun nc go=>?_;rw[z5];refine D0 fun r h5=>?_;rw[z5];refine D0 fun l h6=>?_;have gv:inS (N nc r l):=fun j=>let ⟨p,gh,g1,gg⟩:=(dv go).2 j;⟨p,gh,g1,wx gg _⟩;by_cases ks:((N nc r l:V):Z)<=M
   . rw[zP ks,Zh (N nc r l) (fun n _ gn=>zi gn.symm) (fun h=>XS (B6 ⟨m7 ⟨hv nc h5 h6,zT ks⟩,gv⟩) h),zP rfl]
   . rw[zi ks];exact k4 fun n hn=>zi fun g2=>ks (by rw[g2];exact (yK.mpr (dN (dv hn).1).2).trans (qT hr.le))
  rw[gs];refine D0 fun n hn=>?_
  have ff:n ≠ 0:=by have:=(dN (dv hn).1).1;omega
  set h9:=f8 y n;set m:=du y n;have h8:h9*m=n:=i8 ff;have ka:=u0 y n;have hg:=a2 y n
  have gm:inS h9:=fun j=>by
   obtain ⟨p,gh,g1,gg⟩:=(dv hn).2 j;rw[<- h8] at gg
   exact (g1.dvd_mul.mp gg).elim (⟨p,gh,g1,·⟩) fun hb=>by have:=hg.2 p (mem_primeFactors.mpr ⟨g1,hb,hg.1⟩);have:=(dN gh).2.trans (fg j);omega
  have hj (c:dS y) {r l:V} (h5:r∈h7) (h6:l∈h7):c.1*r*l ≠ 0 /\ ∀ p∈(c.1*r*l).primeFactors,y < p:=by
   have hi:r ≠ 0:=by have:=(dN (dv h5).1).1;omega
   have hh:l ≠ 0:=by have:=(dN (dv h6).1).1;omega
   refine ⟨jd (jd c.2.1 hi) hh,fun p hp=>?_⟩;rw[primeFactors_mul (jd c.2.1 hi) hh,primeFactors_mul c.2.1 hi] at hp;rcases jG.mp hp with h1 | h2
   . exact (jG.mp h1).elim (c.2.2 p) ((dv h5).2 p)
   . exact (dv h6).2 p h2
  rw[show ∑ nc∈B0,∑ r∈h7,∑ l∈h7,(if N nc r l=n then f n*DF M n*W r l (nc.2.1*r*l) (nc.2.1*l) else 0) =f n*DF M n*∑ r∈h7,∑ l∈h7,∑ nc∈B0,if N nc r l=n then W r l (nc.2.1*r*l) (nc.2.1*l) else 0 by
   rw[qc,z5];refine D0 fun r _=>?_;rw[qc,z5];refine D0 fun l _=>?_;rw[qc];exact D0 fun _ _=>by split_ifs <;> simp]
  congr 1
  have vd {r l:V} (h5:r∈h7) (h6:l∈h7):(∑ nc∈B0,if N nc r l=n then W r l (nc.2.1*r*l) (nc.2.1*l) else 0)=if r ∣ m /\ l ∣ m/r then W r l m (m/r) else 0:=by
   have hi:1<=r:=(dN (dv h5).1).1;have hh:1<=l:=(dN (dv h6).1).1;by_cases hdvd:r ∣ m /\ l ∣ m/r
   .
    rw[zP hdvd];set c0:=(m/r)/l;have gj:c0*l=m/r:=ZN hdvd.2
    have hu:c0*r*l=m:=by rw[show c0*r*l=c0*l*r by ring,gj];exact ZN hdvd.1
    have hx:c0 ≠ 0 /\ ∀ p∈c0.primeFactors,y < p:=⟨fun h=>hg.1 (by change m=0;rw[<- hu,h];simp),fun p hp=>hg.2 p (mem_primeFactors.mpr ⟨prime_of_mem_primeFactors hp,Zu (dvd_of_mem_primeFactors hp) ⟨r*l,by linarith⟩,hg.1⟩)⟩;let gf:Dn y × dS y:=(⟨h9,ka⟩,⟨c0,hx⟩);have k2:gf∈B0:=B6 ⟨zN.mpr ⟨mem_subtype.mpr (m7 ⟨DA (Dw ka).1,(jc h9 (DA hg.1)).trans (by rw[h8];exact (dN (dv hn).1).2)⟩),mem_subtype.mpr (m7 ⟨DA hx.1,((je _ _).trans (je _ _)).trans ((kT m (DA (Dw ka).1)).trans (by rw[h8];exact (dN (dv hn).1).2))⟩)⟩,gm⟩
    rw[Zh gf (fun nc _ gn=>zi fun g2=>gn <| by
     have vi:=y7 nc.1.2 (hj nc.2 h5 h6) ka hg (g2.trans h8.symm)
     exact Prod.ext (Subtype.ext vi.1) (Subtype.ext (Nat.eq_of_mul_eq_mul_right (xc hi hh) (by linarith[vi.2]))))
     (fun h=>XS k2 h),zP (by dsimp[gf,N];rw[hu,h8])];dsimp[gf];rw[hu,gj]
   .
    rw[zi hdvd];refine k4 fun nc _=>zi fun g2=>hdvd ?_;have gw:nc.2.1*r*l=m:=(y7 nc.1.2 (hj nc.2 h5 h6) ka hg (g2.trans h8.symm)).2;have gu:m/r=nc.2.1*l:=Nat.div_eq_of_eq_mul_left hi (by rw[<- gw];ring)
    exact ⟨⟨nc.2.1*l,by rw[<- gw];ring⟩,⟨nc.2.1,by rw[gu,qv]⟩⟩
  rw[D0 fun r h5=>D0 fun l h6=>vd h5 h6]
  have ho (k:V) (hk:k ∣ m):k.divisors ⊆ h7:=fun d hd=>by
   have gy:=Zu (dvd_of_mem_divisors hd) hk;exact B6 ⟨m7 ⟨kF hd,(qZ (DA hg.1) gy).trans ((kT m (DA (Dw ka).1)).trans (by rw[h8];exact (dN (dv hn).1).2))⟩,fun p hp=>hg.2 p (mem_primeFactors.mpr ⟨prime_of_mem_primeFactors hp,Zu (dvd_of_mem_primeFactors hp) gy,hg.1⟩)⟩
  have gc:∑ r∈h7,∑ l∈h7,(if r ∣ m /\ l ∣ m/r then W r l m (m/r) else 0)=∑ r∈m.divisors,∑ l∈(m/r).divisors,W r l m (m/r):=(by rw[<- k8 (ho m dvd_rfl) fun r _ kb=>k4 fun _ _=>zi fun h=>kb (mem_divisors.mpr ⟨h.1,hg.1⟩)];refine D0 fun r h5=>?_;have vw:=dvd_of_mem_divisors h5;have ku:m/r ≠ 0:=fun h=>hg.1 (by have:=qm vw;rw[h,jq] at this;exact this.symm);rw[<- k8 (ho (m/r) (xU vw)) fun _ _ kb=>zi fun h=>kb (mem_divisors.mpr ⟨h.2,ku⟩)];exact D0 fun _ h6=>zP ⟨vw,dvd_of_mem_divisors h6⟩);rw[gc];symm;refine k8 (xi _ _) fun r h5 kb=>?_;simp only[q5,not_and,not_lt] at kb;rw[le_antisymm (qZ (DA hg.1) (dvd_of_mem_divisors h5)) (kb h5),Jl (DA hg.1)];simp
 .
  split_ifs with hS
  . refine k4 fun r h5=>k4 fun l h6=>zi fun ks=>go ?_;have h1:=DA (Dw nc.1.2).1;have h2:=DA nc.2.2.1;have h3:=(dN (dv h5).1).1;have h4:=(dN (dv h6).1).1;have hN:=zT ks;exact zN.mpr ⟨mem_subtype.mpr (m7 ⟨h1,(jc _ (by positivity)).trans hN⟩),mem_subtype.mpr (m7 ⟨h2,(((jc _ h3).trans (jc _ h4)).trans (kT _ h1)).trans hN⟩)⟩
  . rfl
lemma x2 {y:V} (hy:3<=y):Dk y=insert 2 ((q6 3 y).filter qh):=by
 ext p;simp only[mem_primesBelow,jn,q5,qb]
 exact ⟨fun ⟨h1,h2⟩=>if hp2:p=2 then Or.inl hp2 else Or.inr ⟨⟨by have:=h2.two_le;omega,by omega⟩,h2⟩,fun h=>h.elim (fun h=>h ▸ ⟨by omega,Nat.prime_two⟩) fun ⟨⟨_,h2⟩,h3⟩=>⟨by omega,h3⟩⟩
lemma F8 {y:V} (hy:3<=y):∏ p∈(q6 3 y).filter qh,(1-(1:Z)/(p:Z))⁻¹<=rexp 22*q0 (y:Z) := (dA zf hy).2.trans (Dg (v6 (by linarith[E1 hy]) (E1 zf)) (DV _).le)
lemma M9 {y:V} (hy:3<=y):∏ p∈Dk y,(1-(p:Z)^(-(1:Z)))⁻¹<=rexp 23*q0 (y:Z):=by
 rw[x2 hy,Qm (by simp),show (1-((2:V):Z)^(-(1:Z)))⁻¹=2 by norm_num,
  show ∏ p∈(q6 3 y).filter qh,(1-(p:Z)^(-(1:Z)))⁻¹=∏ p∈(q6 3 y).filter qh,(1-(1:Z)/(p:Z))⁻¹ from r8 fun _ _=>by rw[jM,zL]]
 have h:2*rexp 22<=rexp 23:=by rw[show (23:Z)=22+1 by norm_num,zS];nlinarith only[exp_one_gt_d9,DV 22]
 exact (Dg (F8 hy) (by norm_num)).trans <| (ql (by ring)).trans (j4 h (by linarith[E1 hy]))
lemma M8 {y:V} (hy:3<=y) :
  let h:Z:=1/(2*q0 (y:Z))
  ∏ p∈Dk y,(1-(p:Z)^(-(1-h)))⁻¹<=rexp 92*(q0 (y:Z))^4:=by
 intro h;have j:(0:Z) < y:=by exact_mod_cast (show 0 < y by omega)
 have h5:=E1 hy;have v:h<=1/2:=by dsimp[h];rw[qo (by positivity) (by norm_num)];linarith
 rw[x2 hy,Qm (by simp)]
 have h2:(1-((2:V):Z)^(-(1-h)))⁻¹<=4:=by
  have h9:(2:Z)^(-(1-h))<=3/4:=(qk (by norm_num) (by linarith:-(1-h)<=-(1/2:Z))).trans <| by
   rw[xt (by norm_num),ZK (by positivity) (by norm_num),<- xo];exact (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw[kR,ZK (by linarith) (by norm_num)];linarith
 have h7:∀ p∈(q6 3 y).filter qh,(1-(p:Z)^(-(1-h)))⁻¹<=((1-(1:Z)/(p:Z))⁻¹)^3:=fun p hp=>by
  have h4:(3:Z)<=p:=by exact_mod_cast (dN (dv hp).1).1
  have h0:(p:Z)<=y:=by exact_mod_cast (dN (dv hp).1).2
  have h1:(p:Z)^h<=2:=((zs (by linarith) h0 (by dsimp[h];positivity)).trans (ql (by
   rw[qC j];congr 1;dsimp[h];field_simp[(by linarith:q0 (y:Z) ≠ 0)]))).trans R3
  have h8:(p:Z)^(-(1-h))<=2/(p:Z):=by
   rw[show -(1-h)=h-1 by ring,yS (by linarith),xz];exact u8 h1 (by linarith)
  set x:Z:=1/(p:Z);have z:0<=x:=by dsimp[x];positivity
  have w:x<=1/3:=qd (by norm_num) h4
  have h3:(1-x)^3<=1-2*x:=by nlinarith only[z,w,qq x,show (1-2*x)-(1-x)^3=x*(1-3*x+x^2) by ring]
  rw[inv_pow];exact (wE (by linarith) (by dsimp[x] at *;linarith[show 2*(1/(p:Z))=2/(p:Z) by ring])).trans (wE (xP (by linarith) 3) h3)
 have r:∀ p∈(q6 3 y).filter qh,0<=(1-(p:Z)^(-(1-h)))⁻¹:=fun p hp =>inv_nonneg.mpr (vC.mpr (jT (by exact_mod_cast (dv hp).2.one_lt.le) (by linarith)))
 have l:∏ p∈(q6 3 y).filter qh,(1-(p:Z)^(-(1-h)))⁻¹<=rexp 66*q0 (y:Z)^3 := (kG r h7).trans <| by
   rw[prod_pow];refine (za (jC fun p hp=>inv_nonneg.mpr (vC.mpr (xR (by exact_mod_cast (dv hp).2.one_lt.le) (by positivity)))) (F8 hy) 3).trans (ql ?_);rw[zM,<- kj];norm_num
 have h6:4*rexp 66<=rexp 92:=(j4 (by linarith[E4]:(4:Z)<=rexp 4) (DV _).le).trans <| by rw[<- zS];exact exp_le_exp.mpr (by norm_num)
 refine (qK h2 l (jC r) (by norm_num)).trans ?_;rw[<- zr];exact qK h6 (jl h5 (by norm_num)) (by positivity) (DV _).le
lemma R2 {y J:V} (hy:3<=y) (Ps Qs:Fin J->V)
  (f:V →* O) (hf:∀ n,‖f n‖<=1) {M B:Z} (hM:16<=M) (hB:2<=B) :
  let inS:V->Prop:=fun n=>∀ j:Fin J,∃ p∈q6 (Ps j) (Qs j),p.Prime /\ p ∣ n;let η:Z:=B/q0 (y:Z)
  ‖(∑ n∈(q6 1 ⌊M⌋₊).filter inS,f n*DF M n) -
   ∫ α in (0:Z)..η,∫ β in (0:Z)..η,p9 y ((q6 1 ⌊M⌋₊).filter inS) f M α β‖ <=
   2*rexp (-B)*M+M*(M^(-(1/4:Z))+32*rexp 23*(q0 (y:Z)/q0 M)+rexp 92*(q0 (y:Z))^4*rexp (-q0 M/(4*q0 (y:Z)))):=by
 intro inS η;set Ly:=q0 (y:Z);set LM:=q0 M
 have hj:(0:Z) < y:=by exact_mod_cast (show 0 < y by omega)
 have fg:1<=Ly:=E1 hy
 have gq:0<=η:=by dsimp[η];positivity
 have w:0 < M:=by linarith
 have fh:1<=LM:=(le_log_iff_exp_le w).mpr (by linarith[exp_one_lt_d9]);let h7:V->Finset V:=fun m=>m.divisors.filter (· < m)
 let W:V->Z:=fun m=>∑ l∈h7 m,∑ z∈(m/l).divisors,2*qa l*qa z*(∫ α in (0:Z)..η,(m:Z)^(-α))*(∫ β in (0:Z)..η,((m/l:V):Z)^(-2*β))
 have ga:∫ α in (0:Z)..η,∫ β in (0:Z)..η,p9 y ((q6 1 ⌊M⌋₊).filter inS) f M α β=∑ n∈(q6 1 ⌊M⌋₊).filter inS,f n*DF M n*((W (du y n):Z):O):=by
  simp_rw [H9]
  have hc (n l z):Continuous (fun α:Z=>((2*qa l*qa z*(∫ β in (0:Z)..η,((du y n/l:V):Z)^(-2*β)):Z):O)*(((du y n:Z)^(-α):Z):O)):=n8 (wq.comp (by simpa using F9 (DA (a2 y n).1) (-1)));rw[qA fun n _=>((o8 _ fun l _=>o8 _ fun z _=>hc n l z).intervalIntegrable 0 η).const_mul _];refine D0 fun n _=>?_;rw[qP,qA fun l _=>(o8 _ fun z _=>hc n l z).intervalIntegrable 0 η];congr 1;dsimp[W,h7];rw[xA];refine D0 fun l _=>?_;rw[qA fun z _=>(hc n l z).intervalIntegrable 0 η,xA];refine D0 fun z _=>?_;rw[qP,x6];push_cast;ring
 have h4 (m:V) (hm:2<=m):qa m/q0 (m:Z)<=1:=(by rw[zR (jj (by exact_mod_cast (show 1 < m by omega))),<- vN (n:=m)];exact wi (f:=fun d=>qa d) (fun _ _=>DP) (mem_divisors.mpr ⟨dvd_rfl,by omega⟩))
 have g2 (m:V) (hm:m ≠ 0 /\ ∀ p∈m.primeFactors,y < p):|1-W m|<=if m=1 then 1 else 2*rexp (-B)+qa m/q0 (m:Z):=by
  by_cases hm1:m=1
  . subst hm1;rw[zP rfl];dsimp[W,h7];rw[show (Nat.divisors 1).filter (· < 1)=∅ by decide];simp
  rw[zi hm1];have ht:y < m:=let ⟨p,gb,hpm⟩:=exists_prime_and_dvd hm1;zq (hm.2 p (mem_primeFactors.mpr ⟨gb,hpm,hm.1⟩)) (qZ (DA hm.1) hpm)
  have ku:(0:Z) < m:=by exact_mod_cast DA hm.1
  have h6:0 < q0 (m:Z):=jj (by exact_mod_cast (show 1 < m by omega))
  have hq:∫ α in (0:Z)..η,(m:Z)^(-α)=(1-(m:Z)^(-η))/q0 (m:Z):=by simpa using E2 (x:=(m:Z)) (c:=1) (by exact_mod_cast (show 1 < m by omega)) jI η
  have hi (l:V) (h0:l∈h7 m):y < m/l:=by
   have k0:=dvd_of_mem_divisors (dv h0).1;have h1:=qm k0
   have gi:m/l ≠ 1:=fun h=>by rw[h,zc] at h1;have:=(dv h0).2;omega
   have gr:m/l ≠ 0:=fun h=>hm.1 (by rw[<- h1,h,jq]);obtain ⟨p,gb,gm⟩:=exists_prime_and_dvd gi;exact zq (hm.2 p (mem_primeFactors.mpr ⟨gb,Zu gm (xU k0),hm.1⟩)) (qZ (DA gr) gm)
  have hv:W m=((1-(m:Z)^(-η))/q0 (m:Z))*∑ l∈h7 m,qa l*(1-((m/l:V):Z)^(-2*η)):=by
   dsimp[W];rw[qc];refine D0 fun l h0=>?_
   have gl:1 < m/l:=by have:=hi l h0;omega
   have vd:0 < q0 ((m/l:V):Z):=jj (by exact_mod_cast gl);rw[hq,E2 (x:=((m/l:V):Z)) (c:=2) (by exact_mod_cast gl) (by norm_num) η];let A:=(1-(m:Z)^(-η))/q0 (m:Z);let ho:=(1-((m/l:V):Z)^(-2*η))/(2*q0 ((m/l:V):Z));change ∑ z∈(m/l).divisors,2*qa l*qa z*A*ho=_
   rw[show ∑ z∈(m/l).divisors,2*qa l*qa z*A*ho=(∑ z∈(m/l).divisors,qa z)*(2*qa l*A*ho) by rw[ji];exact D0 fun _ _=>by ring,vN]
   dsimp[A,ho];field_simp[vd.ne']
  have h3:∑ l∈h7 m,qa l=q0 (m:Z)-qa m:=by
   have gd:∑ l∈m.divisors,qa l=q0 (m:Z):=vN
   rw[show m.divisors=insert m (h7 m) by
    ext d;simp only[h7,jn,q5,mem_divisors]
    exact ⟨fun h=>if hdm:d=m then Or.inl hdm else Or.inr ⟨h,lt_of_le_of_ne (qZ (DA hm.1) h.1) hdm⟩,fun h=>h.elim (fun h=>by subst h;exact ⟨dvd_rfl,hm.1⟩) (·.1)⟩,xk (by simp[h7])] at gd;linarith
  have hu:0<=q0 (m:Z)-qa m:=by rw[<- h3];exact z7 fun _ _=>DP
  have h9 {k:V} {c:Z} (hk:y < k) (hc:1<=c):(k:Z)^(-c*η)<=rexp (-B) := (qX hj (by exact_mod_cast hk.le) (by nlinarith only[hc,gq])).trans <| by
    rw[qC hj,show q0 (y:Z)*(-c*η)=-c*B by dsimp[η];field_simp[(by linarith:q0 (y:Z) ≠ 0)]]
    exact exp_le_exp.mpr (by nlinarith only[hc,hB])
  have gp:W m<=1-qa m/q0 (m:Z):=(by rw[hv];have h1:(1-(m:Z)^(-η))/q0 (m:Z)<=1/q0 (m:Z):=u8 (by linarith[xd ku (-η)]) h6.le;have h2:∑ l∈h7 m,qa l*(1-((m/l:V):Z)^(-2*η))<=q0 (m:Z)-qa m:=(by rw[<- h3];exact q4 fun l _=>mul_le_of_le_one_right DP (by linarith[zz (q7 (m/l)) (-2*η)]));have gs:0<=∑ l∈h7 m,qa l*(1-((m/l:V):Z)^(-2*η)):=z7 fun l h0=>zk DP (vC.mpr (jT (by exact_mod_cast (show 1<=m/l by have:=hi l h0;omega)) (by linarith)));exact (qK h1 h2 gs (by positivity)).trans (ql (by field_simp[h6.ne'])))
  have g1:(1-rexp (-B))^2*(1-qa m/q0 (m:Z))<=W m:=by
   rw[hv]
   have fa:(m:Z)^(-η)<=rexp (-B):=by simpa using h9 ht zf
   have h1:(1-rexp (-B))/q0 (m:Z)<=(1-(m:Z)^(-η))/q0 (m:Z):=u8 (by linarith) h6.le
   have h2:(1-rexp (-B))*(q0 (m:Z)-qa m)<=∑ l∈h7 m,qa l*(1-((m/l:V):Z)^(-2*η)):=by
    rw[<- h3,qc];exact q4 fun l h0=>by rw[qv];exact Dg (by linarith[h9 (hi l h0) (by norm_num:(1:Z)<=2)]) DP
   have gx:0<=1-rexp (-B):=vC.mpr (Real.exp_le_one_iff.mpr (by linarith));exact (ql (by field_simp[h6.ne'])).trans (qK h1 h2 (zk gx hu) (zQ (by linarith) h6.le))
  have ks:=h4 m (by omega);have kb:0<=qa m/q0 (m:Z):=zQ DP h6.le;rw[qz (by linarith)];nlinarith only[g1,ks,kb,DV (-B),qq (rexp (-B))]
 rw[ga,<- xe]
 have k2 (n:V) (hn:n∈(q6 1 ⌊M⌋₊).filter inS):‖f n*DF M n-f n*DF M n*((W (du y n):Z):O)‖<=if du y n=1 then (1:Z) else 2*rexp (-B)+qa (du y n)/q0 ((du y n:V):Z):=by
  have gu:(n:Z)<=M:=(yK.mpr (dN (dv hn).1).2).trans (qT w.le)
  rw[show f n*DF M n-f n*DF M n*((W (du y n):Z):O)=f n*DF M n*(((1-W (du y n):Z):O)) by push_cast;ring,q8,q8,norm_real,norm_real,b9 (qq _),xH]
  have gf:(1-(n:Z)/M)^2<=1:=by nlinarith only[show 0<=(n:Z)/M by positivity,(zR w).mpr gu]
  exact (p8 (zl _) (jL (hf n) (qq _) gf)).trans (g2 _ (a2 y n))
 refine (qe _ _).trans <| (q4 k2).trans <| (q9 (xi _ _) fun n _ _=>by
  split_ifs
  . positivity
  . exact XU (by positivity) (zQ DP (z8 (by exact_mod_cast DA (a2 y n).1)))).trans ?_
 have hh (n:V) (hn:n∈q6 1 ⌊M⌋₊):(if du y n=1 then (1:Z) else 2*rexp (-B)+qa (du y n)/q0 ((du y n:V):Z))<=2*rexp (-B)+(if M^(1/2:Z) < (f8 y n:Z) then (1:Z) else 0)+(if (n:Z)<=M^(3/4:Z) then (1:Z) else 0)+(if (f8 y n:Z)<=M^(1/2:Z) /\ 2<=du y n then (4/LM)*qa (du y n) else 0):=by
  have gk:=a2 y n;have hg:(n:Z)=(f8 y n:Z)*(du y n:Z):=by exact_mod_cast (i8 (y:=y) (by have:=(dN hn).1;omega)).symm
  have gz:0<=(if (n:Z)<=M^(3/4:Z) then (1:Z) else 0):=by split_ifs <;> norm_num
  have gy:0<=(if (f8 y n:Z)<=M^(1/2:Z) /\ 2<=du y n then (4/LM)*qa (du y n) else 0):=by
   split_ifs
   . exact zk (by positivity) DP
   . norm_num
  by_cases hbig:M^(1/2:Z) < (f8 y n:Z)
  .
   rw[zP hbig];by_cases hm1:du y n=1
   . rw[zP hm1];linarith[DV (-B)]
   . rw[zi hm1];linarith[h4 (du y n) (by have:=gk.1;omega)]
  .
   push Not at hbig;rw[zi (not_lt.mpr hbig)]
   by_cases hm1:du y n=1
   .
    have hw:(n:Z)<=M^(3/4:Z):=by rw[hg,hm1];push_cast;rw[zc];exact hbig.trans (qk (by linarith) (by norm_num))
    rw[zP hm1,zP hw];linarith[DV (-B)]
   .
    have gn:2<=du y n:=by have:=gk.1;omega
    rw[zi hm1];by_cases hm4:(du y n:Z)<=M^(1/4:Z)
    .
     have hw:(n:Z)<=M^(3/4:Z):=by rw[hg];exact (qK hbig hm4 (q7 _) (by positivity)).trans (by rw[<- xE w];norm_num)
     rw[zP hw];linarith[h4 (du y n) gn]
    .
     push Not at hm4
     have vw:(f8 y n:Z)<=M^(1/2:Z) /\ 2<=du y n:=⟨hbig,gn⟩;rw[zP vw]
     have gc:LM/4<=q0 ((du y n:V):Z):=by have:=qM (by positivity) hm4.le;rw[j9 w] at this;dsimp[LM];linarith
     have vi:0 < q0 ((du y n:V):Z):=jj (by exact_mod_cast (show 1 < du y n by omega));have fb:qa (du y n)/q0 ((du y n:V):Z)<=(4/LM)*qa (du y n):=(by rw[qE,qv (4/LM)];exact Dg (by rw[<- zL,qo vi (by linarith)];linarith) DP);linarith
 refine (q4 hh).trans ?_;rw[qH,qH,qH]
 have ff:∑ _n∈q6 1 ⌊M⌋₊,(2*rexp (-B))<=2*rexp (-B)*M:=by simp only[qJ,qx,kC,qj];rw[qv];exact Dg (qT w.le) (by positivity)
 have fe:∑ n∈q6 1 ⌊M⌋₊,(if M^(1/2:Z) < (f8 y n:Z) then (1:Z) else 0)<=M*(rexp 92*Ly^4*rexp (-LM/(4*Ly))):=by
  let v:Z:=1/(2*Ly);let hx:=(q6 1 ⌊M⌋₊).filter (fun n=>M^(1/2:Z) < (f8 y n:Z));let hl:=(q6 1 ⌊M⌋₊).filter (fun r=>r∈Dn y /\ M^(1/2:Z) < (r:Z))
  have gj:∑ n∈q6 1 ⌊M⌋₊,(if M^(1/2:Z) < (f8 y n:Z) then (1:Z) else 0)<=∑ r∈hl,M/(r:Z):=by
   rw[<- qG];change ∑ n∈hx,(1:Z)<=_
   rw[<- qW (g:=f8 y) (t:=hl) fun n hn=>by
    have gv:=dN (dv hn).1;have hz:=u0 y n
    exact B6 ⟨m7 ⟨DA (Dw hz).1,(jc _ (DA (a2 y n).1)).trans (by rw[i8 (by omega)];exact gv.2)⟩,hz,(dv hn).2⟩]
   refine q4 fun r h5=>?_;have h8:(0:Z) < r:=by exact_mod_cast (dN (dv h5).1).1
   have hd:hx.filter (fun n=>f8 y n=r) ⊆ (q6 1 (⌊M⌋₊/r)).image (r*·):=fun n hn=>by
    simp only[hx,q5,qb,wG] at hn ⊢;have hg:=i8 (y:=y) (by omega:n ≠ 0);rw[hn.2] at hg;exact ⟨du y n,⟨DA (a2 y n).1,(qF (by exact_mod_cast h8)).mpr (by linarith[hn.1.1.2])⟩,hg⟩
   simp only[qJ,qj,zc]
   exact (yK (α:=Z).mpr (by simpa[qx] using (z4 hd).trans yD)).trans
    ((qB h8).mpr ((by exact_mod_cast qQ ⌊M⌋₊ r:((⌊M⌋₊/r:V):Z)*(r:Z)<=(⌊M⌋₊:Z)).trans (qT w.le)))
  have hr:∑ r∈hl,M/(r:Z)<=M*M^(-v/2)*∑ r∈hl,(r:Z)^(-(1-v)):=by
   rw[qc];refine q4 fun r h5=>?_;have h8:(0:Z) < r:=by exact_mod_cast (dN (dv h5).1).1
   have gh:M^(v/2)<=(r:Z)^v:=by
    have:=zs (by positivity) (dv h5).2.2.le (by dsimp[v];positivity:0<=v);rwa[<- zA w.le,show (1:Z)/2*v=v/2 by ring] at this
   rw[show M*M^(-v/2)*(r:Z)^(-(1-v))=(M/(r:Z))*((r:Z)^v/M^(v/2)) by
    rw[show -(1-v)=v-1 by ring,yS h8,xz,show -v/2=-(v/2) by ring,xt w.le];ring]
   exact ZL (by positivity) ((XT (by positivity)).mpr gh)
  have k1:v<=1/2:=by dsimp[v];rw[qo (by positivity) (by norm_num)];linarith
  refine (gj.trans hr).trans ?_
  rw[show M^(-v/2)=rexp (-LM/(4*Ly)) by rw[qC w];dsimp[v,LM];congr 1;ring]
  exact (Dg ((H5 (by linarith:0 < 1-v) fun _ hn=>(dv hn).2.1).trans (M8 hy)) (by positivity)).trans (ql (by ring))
 have fd:∑ n∈q6 1 ⌊M⌋₊,(if (n:Z)<=M^(3/4:Z) then (1:Z) else 0)<=M*M^(-(1/4:Z)):=by
  rw[<- qG];simp only[qJ,qj,zc]
  have hd:(q6 1 ⌊M⌋₊).filter (fun n:V=>(n:Z)<=M^(3/4:Z)) ⊆ q6 1 ⌊M^(3/4:Z)⌋₊:=fun n hn=>by simp only[q5,qb] at hn ⊢;exact ⟨hn.1.1,zT hn.2⟩
  exact ((yK (α:=Z).mpr (by simpa[qx] using z4 hd)).trans (qT (by positivity))).trans (ql (by rw[<- wh w.le (by norm_num)];norm_num))
 have fc:∑ n∈q6 1 ⌊M⌋₊,(if (f8 y n:Z)<=M^(1/2:Z) /\ 2<=du y n then (4/LM)*qa (du y n) else 0)<=32*rexp 23*M*(Ly/LM):=by
  let he:=(q6 1 ⌊M⌋₊).filter (fun n=>(f8 y n:Z)<=M^(1/2:Z) /\ 2<=du y n);let go:=(q6 1 ⌊M^(1/2:Z)⌋₊).filter (·∈Dn y)
  rw[<- qG];change ∑ n∈he,(4/LM)*qa (du y n)<=_;rw[<- qW (g:=f8 y) (t:=go) fun n hn=>let hz:=u0 y n;B6 ⟨m7 ⟨DA (Dw hz).1,zT (dv hn).2.1⟩,hz⟩]
  have ka:∀ r∈go,∑ n∈he.filter (fun n=>f8 y n=r),(4/LM)*qa (du y n)<=(32*M/LM)*(r:Z)^(-(1:Z)):=fun r h5=>by
   have h8:(0:Z) < r:=by exact_mod_cast (dN (dv h5).1).1
   rw[<- qc];let hp:=he.filter (fun n=>f8 y n=r)
   have h1:∑ n∈hp,qa (du y n)=∑ m∈hp.image (du y),qa m:=(kw fun a ha b hb gw=>by
    rw[wW] at ha hb;simp only[hp,he,q5,qb] at ha hb
    rw[<- i8 (y:=y) (by omega:a ≠ 0),<- i8 (y:=y) (by omega:b ≠ 0),ha.2,hb.2,gw]).symm
   have hd:hp.image (du y) ⊆ q6 1 ⌊M/(r:Z)⌋₊:=fun m hm=>by
    rcases wG.mp hm with ⟨n,hn,rfl⟩;simp only[hp,he,q5,qb] at hn;have hg:=i8 (y:=y) (by omega:n ≠ 0);rw[hn.2] at hg
    exact m7 ⟨by omega,zT ((qB h8).mpr (by
     have:(r:Z)*(du y n:Z)=(n:Z):=by exact_mod_cast hg
     linarith[(yK.mpr hn.1.1.2).trans (qT w.le)]))⟩
   have gg:∑ n∈hp,qa (du y n)<=8*(M/(r:Z)):=(by rw[h1];exact (q9 hd fun _ _ _=>DP).trans ((F7 _).trans (Dg (qT (by positivity)) (by norm_num))));exact (Dg gg (by positivity)).trans (ql (by rw[jM];ring))
  refine (q4 ka).trans ?_;rw[<- qc];exact (Dg ((H5 jI fun _ hn=>(dv hn).2).trans (M9 hy)) (by positivity)).trans (ql (by ring))
 linarith
lemma P4 (s1 s2 g1 g2 m z0 z1 z2 zm zp:O) (h1:‖zm‖ ≠ 0) (h2:‖zp‖ ≠ 0):‖4*s1*s2*g1*g2*m/(z0*z1*z2)‖=4*‖m‖*(‖zm‖*‖zp‖/(‖z0‖*‖z1‖))*(‖s1‖*‖s2‖/‖z2‖)*(‖g1/zm‖*‖g2/zp‖):=by simp only[xm,q8,xC];field_simp[h1,h2]
set_option maxHeartbeats 800000 in
lemma R1 {q:V} [vz q] (χ:qg O q)
  {K y J P Q:V} (hK:4<=K) (hy:3<=y) (hP:3<=P) (wd:P<=Q)
  (Ps Qs:Fin J->V) (fe:∀ j,3<=Ps j /\ Ps j<=Qs j /\ Qs j<=y)
  (fh:∀ i j,i ≠ j->wN (q6 (Ps i) (Qs i)) (q6 (Ps j) (Qs j)))
  {X M B u τ:Z} (fv:(K:Z)<=X)
  (gq:rexp 4<=M) (hB:2<=B) (fs:2*(B/q0 (y:Z))<=1/4)
  (fu:0<=u) (ft:u<=1) (hτ:|τ|<=X)
  (vd:∀ σ:Z,1+1/q0 M<=σ->σ<=2->∀ t':Z,|t'|<=2*X->(K:Z)^(1/4:Z)/(10*q0 M)<=‖LSeries (fun n=>χ n) ((σ:O)+I*(t':O))‖) :
  let inS:V->Prop:=fun n=>∀ j:Fin J,∃ p∈q6 (Ps j) (Qs j),p.Prime /\ p ∣ n;let η:Z:=B/q0 (y:Z)
  ‖∫ α in (0:Z)..η,∫ w in (0:Z)..η,p9 y ((q6 1 ⌊M⌋₊).filter inS) (b8 χ P Q u τ) M α w‖<=(2*10^6:Z)*rexp (24+1000*B*rexp (2*B))*(q0 (Q:Z)/q0 (P:Z))*M*(K:Z)^(-(1/8:Z)):=by
 intro inS η;let f:=b8 χ P Q u τ;have h4:∀ n,‖f n‖<=1:=t9 χ P Q fu ft τ;set LM:=q0 M;set Ly:=q0 (y:Z);set h9:=q0 (Q:Z)/q0 (P:Z)
 set K8:=(K:Z)^(-(1/8:Z));set h8:=LM^(1/2:Z);set vi:=rexp (24+1000*B*rexp (2*B));have ff:16<=M:=E4.trans gq
 have h0:0 < M:=by linarith
 have bd:4<=LM:=(le_log_iff_exp_le h0).mpr gq;have bc:1<=Ly:=E1 hy
 have h6:0<=η:=by dsimp[η];positivity
 have ha:η<=1/8:=by dsimp[η] at fs ⊢;linarith
 have hx:(0:Z) < K:=by exact_mod_cast (show 0 < K by omega)
 have fq:0<=h9:=zQ (z8 (by exact_mod_cast (show 1<=Q by omega))) (z8 (by exact_mod_cast (show 1<=P by omega)))
 set h3:Z:=1+1/LM
 have hr:1/LM<=1/4:=by rw[qo (by linarith) (by norm_num)];linarith
 have hu:1 < h3:=by dsimp[h3];linarith[show 0 < 1/LM by positivity]
 have hb:h3<=5/4:=by dsimp[h3];linarith
 let hk:Z->Z->O:=p9 y ((q6 1 ⌊M⌋₊).filter inS) f M;let h5:Z:=(10^6:Z)*vi*h9
 have ht:∀ α∈xa (0:Z) η,∀ w∈xa (0:Z) η,‖hk α w‖<=h5*M*K8*h8*M^(-α)*(1/LM+w)^(-(3/2:Z)):=fun α hα w hβ=>by
  have fd:3/4<=h3-α-w:=by dsimp[h3];linarith[hα.2,hβ.2,ha,show 0 < 1/LM by positivity]
  dsimp[hk];rw[<- P9 Ps Qs (fun j=>(fe j).2.2) f h4 ff hu hβ.1 (by linarith),q8,norm_real,b9 (by positivity)]
  set l:Z:=h3-α-w;set σ':Z:=h3+w;set h7:Z:=h3-w;set D:Z:=1/LM+w
  have ga:1+1/LM<=σ':=by dsimp[σ',h3];linarith[hβ.1]
  have ks:σ'<=2:=by dsimp[σ'];linarith[hb,hβ.2,ha]
  have r:1 < σ':=by linarith[show 0 < 1/LM by positivity]
  have g1:3/4<=h7:=by dsimp[h7];linarith[fd,hα.1]
  have hD:0 < D:=by dsimp[D];linarith[hβ.1,show 0 < 1/LM by positivity]
  let gw:=(q6 1 ⌊M⌋₊).filter (fun d=>∀ p∈d.primeFactors,y < p);let gx:O->O:=fun z=>∑' hc:Dn y,if inS hc.1 then f hc.1*((hc.1:O)^(-z)) else 0;let hz:O->O:=fun z=>∑' c:dS y,f c.1*((c.1:O)^(-z));let hj:O->O:=fun z=>∑ d∈gw,f d*((qa d:Z):O)*((d:O)^(-z));let A1:Z->Z:=fun t=>‖hj (d3 h7 t)/(d3 h7 t)‖;let A2:Z->Z:=fun t=>‖hj (d3 σ' t)/(d3 σ' t)‖;let cG:V->O:=fun d=>if ∀ p∈d.primeFactors,y < p then f d*((qa d:Z):O) else 0
  have k0:∀ v:Z,1<=v->‖∑ d∈(q6 1 ⌊M⌋₊).filter (fun d:V=>(d:Z)<=v),cG d‖<=8*v:=fun v hv=>((qe _ _).trans (q4 fun d _=>by
    dsimp[cG];split_ifs
    . rw[q8,norm_real,b9 DP];exact p8 DP (h4 d)
    . simp)).trans
   ((q9 (fun d hd=>by simp only[q5,qb] at hd ⊢;exact ⟨hd.1.1,zT hd.2⟩)
    (fun _ _ _=>DP)).trans ((F7 ⌊v⌋₊).trans (Dg (qT (by linarith)) (by norm_num))))
  have gr:∀ σ t:Z,hj (d3 σ t)=∑ d∈q6 1 ⌊M⌋₊,cG d*((d:O)^(-(d3 σ t))):=fun σ t=>by
   dsimp[hj,gw,cG];rw[qG];exact D0 fun _ _=>by split_ifs <;> simp
  have fc:∫ t:Z,A1 t^2<=100*64*M^(2*w)/D:=by
   simp_rw [A1,gr]
   have h:=N7 ff hβ.1 (by linarith[hr,hβ.2,ha]) cG k0;dsimp[h7,h3,D,LM] at h ⊢;norm_num at h ⊢;exact h
  have fb:∫ t:Z,A2 t^2<=4*64/D:=by
   simp_rw [A2,gr]
   have h:=N6 r ⌊M⌋₊ cG k0
   rw[show σ'-1=D by dsimp[σ',h3,D];ring] at h;norm_num at h ⊢;exact h
  let he:Z:=100*vi*h9*M*M^(-α)*M^(-w)*K8*h8*D^(-(1/2:Z));let hl:Z->O:=fun t=>4*gx (d3 l t)*hz (d3 σ' t)*hj (d3 h7 t)*hj (d3 σ' t)*((M:O)^(d3 l t))/(D7 l t)
  have hf:∀ t:Z,‖hl t‖<=he*(A1 t*A2 t):=fun t=>by
   have fk:=N1 hy Ps Qs fe fh f h4 hB (σ:=l) (σ':=σ') fd
    (by dsimp[l,σ'];linarith[hα.1,hβ.1])
    (by dsimp[l,σ'];dsimp[η] at hα hβ;linarith[hα.2,hβ.2,show 3*B/q0 (y:Z)=3*(B/q0 (y:Z)) by ring])
    (by dsimp[l,h3];dsimp[η] at hα hβ;linarith[hα.2,hβ.2,show 0 < 1/LM by positivity,show 2*B/q0 (y:Z)=2*(B/q0 (y:Z)) by ring]) (t:=t)
   have gn:=L6 (dR (hz (d3 σ' t))) (P6 (y:=y) h4 r (t:=t));have k1:=i9 (Dk y) (fun p hp=>(p7 hp).2) (by linarith:0 < σ');let Fu:=LSeries (fun n=>(qD n:O)*χ n*((u^d7 P Q n:Z):O)) (d3 σ' (t+τ))
   have ku:‖(∏ p∈Dk y,(1-f p*((p:O)^(-(d3 σ' t))))⁻¹)*hz (d3 σ' t)‖=‖Fu‖:=by
    rw[H7 h4 (s:=d3 σ' t) (by rw[r9];exact r)]
    congr 1;exact k7 fun n=>by
     by_cases hn:n=0;· simp[hn]
     rw[xZ hn,xZ hn];dsimp[f,b8];rw[zi hn];rw[qE,qE,<- QS,<- QS,zr,<- w3 _ _ (by exact_mod_cast hn)];congr 2;dsimp[d3];push_cast;ring
   have k2:=P7 χ hP wd fu ft (s:=d3 σ' (t+τ)) (by rw[r9];exact r)
   have hq:∀ {c:Z},0<=c->c<=25->(c*rexp 44*h9^2*LM)^(1/2:Z)<=5*rexp 22*h9*h8:=fun {c} wc wz=>by
    rw[mul_rpow (by positivity) (by linarith),mul_rpow (by positivity) (qq _),mul_rpow wc (DV _).le,show (rexp 44)^(1/2:Z)=rexp 22 by rw[<- QI];norm_num,show (h9^2)^(1/2:Z)=h9 by rw[<- qS,<- zA fq];norm_num]
    have bb:c^(1/2:Z)<=5:=by rw[<- xo];exact (ky (by norm_num)).mpr (by linarith:c<=5^2)
    gcongr
   have go:‖Fu‖^(1/2:Z)/‖d3 (l+2) t‖<=5*rexp 22*h9*h8*K8:=by
    by_cases htX:|t|<=X
    .
     have fn:=vd σ' ga ks (t+τ) ((XV t τ).trans (by linarith))
     have gv:‖Fu‖<=20*rexp 44*h9^2*LM/(K:Z)^(1/4:Z):=k2.trans <| (qp (by positivity) (by positivity) fn).trans
       (ql (by field_simp[(by positivity:(K:Z)^(1/4:Z) ≠ 0),(by linarith:LM ≠ 0)];ring))
     have fj:1<=‖d3 (l+2) t‖:=by linarith[t3 (l+2) t]
     refine (v6 (by positivity) fj).trans ((zs (dR _) gv (by norm_num)).trans ?_)
     rw[div_rpow (by positivity) (by positivity),<- zA hx.le,show (1:Z)/4*(1/2)=1/8 by norm_num,qE,<- xt hx.le]
     exact j4 (hq (by norm_num) (by norm_num)) (by positivity)
    .
     push Not at htX
     have gp:=e6 χ (s:=d3 σ' (t+τ)) (by rw[r9];exact r);rw[r9] at gp
     have gg:1+1/(σ'-1)<=2*LM:=by
      have:1/(σ'-1)<=LM:=(qn (by linarith)).mpr (by have:=(qn (by linarith:0 < LM)).mp (by linarith:1/LM<=σ'-1);linarith)
      linarith
     have gv:‖Fu‖<=4*rexp 44*h9^2*LM:=k2.trans (by rw[qE];exact (Dg (gp.trans gg) (by positivity)).trans (ql (by ring)))
     have fi:(K:Z)^(1/8:Z)<=‖d3 (l+2) t‖:=by
      have ba:|t|<=‖d3 (l+2) t‖:=by simpa[d3] using Complex.abs_im_le_norm (d3 (l+2) t)
      have be:(K:Z)^(1/8:Z)<=(K:Z):=(qk (by exact_mod_cast (show 1<=K by omega)) (by norm_num)).trans (xz _).le;linarith
     exact (xD (by positivity) ((zs (dR _) gv (by norm_num)).trans (hq (by norm_num) (by norm_num)))
      (by positivity) fi).trans (ql (by rw[qE,<- xt hx.le]))
   have gl:‖gx (d3 l t)‖*‖hz (d3 σ' t)‖/‖d3 (l+2) t‖<=10*rexp (22+1000*B*rexp (2*B))*h9*h8*K8*D^(-(1/2:Z)):=by
    have h1:‖gx (d3 l t)‖*‖hz (d3 σ' t)‖<=rexp (1000*B*rexp (2*B))*‖Fu‖^(1/2:Z)*(1+1/(σ'-1))^(1/2:Z):=by
     refine (qK fk gn (dR _) (by positivity)).trans (ql ?_);rw[<- ku,q8,mul_rpow (dR _) (dR _),div_rpow (by positivity) k1.le]
     set wo:=(∏ p∈Dk y,(1-(p:Z)^(-σ'))⁻¹)^(1/2:Z);have fp:wo ≠ 0:=(xd k1 _).ne'
     field_simp[fp]
    have fg:(1+1/(σ'-1))^(1/2:Z)<=2*D^(-(1/2:Z)):=by
     have h2:1+1/(σ'-1)<=2/D:=by
      rw[show σ'-1=D by dsimp[σ',h3,D];ring,qB hD,wy,zb,one_div_mul_cancel hD.ne']
      dsimp[D];linarith[hr,hβ.2,ha]
     refine (zs (by positivity) h2 (by norm_num)).trans ?_;rw[div_rpow (by norm_num) hD.le,qE,<- xt hD.le];exact j4 (by rw[<- xo];exact (ky (by norm_num)).mpr (by norm_num)) (by positivity)
    have fx:0 < ‖d3 (l+2) t‖:=zq (by linarith) (t3 (l+2) t)
    exact ((u8 h1 fx.le).trans (ql (by ring))).trans
     ((qK (Dg go (DV _).le) fg (by positivity) (by positivity)).trans
      (ql (by rw[zS];ring)))
   have gy:‖d3 h7 t‖*‖d3 σ' t‖/(‖d3 l t‖*‖d3 (l+1) t‖)<=2:=by
    have h1:‖d3 h7 t‖<=2*‖d3 l t‖:=(xg (dR _) (by positivity)).mp <| by
     rw[zM,j5,j5];have:h7<=3/2:=by dsimp[h7];linarith[hb,hβ.1]
     nlinarith only[g1,this,fd,qq t]
    have h2:‖d3 σ' t‖<=‖d3 (l+1) t‖:=(xg (dR _) (dR _)).mp <| by
     rw[j5,j5];have:σ'<=3/2:=by dsimp[σ'];linarith[hb,hβ.2,ha]
     nlinarith only[r,this,fd,qq t]
    rw[qn (v2 (zq (by linarith) (t3 l t)) (zq (by linarith) (t3 (l+1) t)))];linarith[qK h1 h2 (dR _) (by positivity)]
   have gm:‖(M:O)^(d3 l t)‖=rexp 1*M*M^(-α)*M^(-w):=by
    rw[qi h0,r9];dsimp[l,h3]
    rw[show 1+1/LM-α-w=(1+1/LM)+(-α)+(-w) by ring,xE h0,xE h0,xE h0,xz,show M^(1/LM)=rexp 1 by rw[qC h0];dsimp[LM];congr 1;field_simp[(by linarith:q0 M ≠ 0)]];ring
   have vw:‖d3 h7 t‖ ≠ 0:=(zq (by linarith) (t3 h7 t)).ne';have g2:‖d3 σ' t‖ ≠ 0:=(zq (by linarith) (t3 σ' t)).ne';dsimp only[hl,D7];rw[P4 _ _ _ _ _ _ _ _ _ _ vw g2,gm];refine j4 ?_ (by positivity)
   have fo:4*rexp 1*2*(10*rexp (22+1000*B*rexp (2*B)))<=100*vi:=by
    rw[show 4*rexp 1*2*(10*rexp (22+1000*B*rexp (2*B)))=80*(rexp 1*rexp (22+1000*B*rexp (2*B))) by ring,<- zS,show (1:Z)+(22+1000*B*rexp (2*B))=23+1000*B*rexp (2*B) by ring]
    dsimp[vi];linarith[exp_le_exp.mpr (by linarith:23+1000*B*rexp (2*B)<=24+1000*B*rexp (2*B)),DV (23+1000*B*rexp (2*B))]
   exact (qK (Dg gy (by positivity)) gl (by positivity) (by positivity)).trans <|
    (ql (by ring:4*(rexp 1*M*M^(-α)*M^(-w))*2*(10*rexp (22+1000*B*rexp (2*B))*h9*h8*K8*D^(-(1/2:Z)))=(4*rexp 1*2*(10*rexp (22+1000*B*rexp (2*B))))*(h9*M*M^(-α)*M^(-w)*K8*h8*D^(-(1/2:Z))))).trans
     ((j4 fo (by positivity)).trans (ql (by dsimp[he];ring)))
  have fl:∀ σ:Z,Continuous (fun t:Z=>hj (d3 σ t)):=fun σ=>o8 _ fun d hd=>n8 (o9 (by exact_mod_cast (show d ≠ 0 by have:=(dN (dv hd).1).1;omega)) σ);have hh:∀ σ:Z,0 < σ->Continuous (fun t:Z=>‖hj (d3 σ t)/(d3 σ t)‖):=fun σ hσ=>((fl σ).div (by fun_prop) (f9 hσ)).norm
  have ka:∀ σ:Z,0 < σ->Integrable (fun t:Z=>‖hj (d3 σ t)/(d3 σ t)‖^2):=fun σ hσ=>by
   let wu:Z:=∑ d∈gw,qa d*(d:Z)^(-σ);refine ((B7 hσ).const_mul (wu^2)).mono' ((hh σ hσ).pow 2).aestronglyMeasurable (Dx fun t=>?_);rw[b9 (qq _),xm,kv,j5,wl]
   refine u8 (za (dR _) ((qe _ _).trans (q4 fun d hd=>by
    have fy:d ≠ 0:=by have:=(dN (dv hd).1).1;omega
    rw[q8,q8,norm_real,b9 DP,B5 fy]
    exact j4 (p8 DP (h4 d)) (by positivity))) 2) (by positivity)
  have gu:Integrable (fun t=>A1 t^2):=ka h7 (by linarith);have gs:Integrable (fun t=>A2 t^2):=ka σ' (by linarith)
  have ho:Integrable (fun t=>A1 t*A2 t):=((gu.add gs).const_mul (1/2:Z)).mono' ((hh h7 (by linarith)).mul (hh σ' (by linarith))).aestronglyMeasurable
    (Dx fun t=>by rw[b9 (by positivity)];dsimp only[Pi.add_apply];nlinarith only[qq (A1 t-A2 t)])
  have gz:Integrable hl:=by
   refine (ho.const_mul he).mono' ?_ (Dx hf)
   have gi:Continuous (fun t:Z=>gx (d3 l t)):=continuous_tsum (fun hc=>by
     by_cases hS:inS hc.1
     . simp only[hS,↓kU];exact n8 (o9 (by exact_mod_cast (Dw hc.2).1) l)
     . simp only[hS,↓kU];exact jW)
     (F6 (by linarith:0 < l)) fun hc t=>by
      split_ifs;· exact DT h4 (Dw hc.2).1 l t
      . simp;positivity
   have gk:Continuous (fun t:Z=>hz (d3 σ' t)):=continuous_tsum (fun c=>n8 (o9 (by exact_mod_cast c.2.1) σ'))
     (A0 r) fun c t=>DT h4 c.2.1 σ' t
   have fz:Continuous (fun t:Z=>(M:O)^(d3 l t)):=(by simpa using L9 (by exact_mod_cast h0.ne') l 1);have wa:Continuous (fun t:Z=>((M:O)^(d3 l t))/(D7 l t)):=fz.div (by fun_prop) (u2 (by linarith))
   have gf:hl=fun t:Z=>(4*gx (d3 l t)*hz (d3 σ' t)*hj (d3 h7 t)*hj (d3 σ' t))*(((M:O)^(d3 l t))/(D7 l t)):=funext fun _=>by dsimp[hl];ring
   rw[gf];exact (((((n8 gi).mul gk).mul (fl h7)).mul (fl σ')).mul wa).aestronglyMeasurable
  have fa:√(∫ t:Z,A1 t^2)*√(∫ t:Z,A2 t^2)<=1280*M^w/D:=by
   refine (qK (zJ fc) (zJ fb) (zC _) (zC _)).trans (ql ?_)
   rw[<- Xt (by positivity),show (100*64*M^(2*w)/D)*(4*64/D)=(1280*(M^w/D))^2 by
    rw[zM,kv,<- qS (M^w),<- zA h0.le];push_cast;field_simp[hD.ne'];ring,
    v3 (by positivity)];ring
  have gh:‖∫ t:Z,hl t‖<=he*(1280*M^w/D):=((norm_integral_le_integral_norm _).trans (integral_mono gz.norm (ho.const_mul he) hf)).trans <| by
    rw[integral_const_mul];exact Dg ((P8 gu gs ho).trans fa) (by dsimp[he];positivity)
  refine (p8 (dR _) ((zR (by positivity)).mpr (by linarith[pi_gt_three]))).trans (gh.trans ?_)
  set kb:=vi*h9*M*K8*h8*M^(-α)*D^(-(3/2:Z))
  rw[show he*(1280*M^w/D)=128000*kb by
   have we:M^(-w)*M^w=1:=by rw[<- xE h0];simp
   have fr:D^(-(1/2:Z))/D=D^(-(3/2:Z)):=by rw[qE,<- jM,<- xE hD];norm_num
   dsimp[he,kb];rw[<- fr];linear_combination (128000*vi*h9*M*K8*h8*M^(-α)*(D^(-(1/2:Z))/D))*we,
   show h5*M*K8*h8*M^(-α)*D^(-(3/2:Z))=(10^6:Z)*kb by dsimp[h5,kb];ring]
  exact j4 (by norm_num) (zk (by positivity) (zz hD.le _))
 have gb:∀ α∈xa (0:Z) η,‖∫ w in (0:Z)..η,hk α w‖<=2*h5*M*K8*LM*M^(-α):=fun α hα=>by
  refine (N2 h6).trans ?_;have hg:ContinuousOn (fun w:Z=>(1/LM+w)^(-(3/2:Z))) (xa 0 η):=ContinuousOn.rpow_const (by fun_prop) fun w hβ=>Or.inl (by linarith[hβ.1,show 0 < 1/LM by positivity]);have hw:ContinuousOn (fun w:Z=>h5*M*K8*h8*M^(-α)*(1/LM+w)^(-(3/2:Z))) (xa 0 η):=continuousOn_const.mul hg
  have hi:=integral_mono_on (μ:=volume) h6 ((N4 y _ f M α).norm.intervalIntegrable 0 η)
   (hw.intervalIntegrable_of_Icc h6) (ht α hα)
  rw[qP] at hi
  have gc:∫ w in (0:Z)..η,(1/LM+w)^(-(3/2:Z))<=2*h8:=by
   have hd:∀ w∈wr (0:Z) η,HasDerivAt (fun x:Z=>-2*(1/LM+x)^(-(1/2:Z))) ((1/LM+w)^(-(3/2:Z))) w:=fun w hβ=>by
    rw[jP h6] at hβ
    have fm:0 < 1/LM+w:=by linarith[hβ.1,show 0 < 1/LM by positivity]
    have h1:HasDerivAt (fun x:Z=>1/LM+x) 1 w:=by simpa using (hasDerivAt_id w).const_add (1/LM)
    have h2:=((w8 (p:=-(1/2:Z)) (Or.inl fm.ne')).comp w h1).const_mul (-2)
    refine h2.congr_deriv ?_;rw[show -(1/2:Z)-1=-(3/2:Z) by norm_num];ring
   rw[integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable_of_Icc h6),show (1/LM+0)^(-(1/2:Z))=h8 by rw[xL,zL,inv_rpow (by linarith),xt (by linarith),inv_inv]]
   linarith[show 0<=2*(1/LM+η)^(-(1/2:Z)) by positivity]
  refine hi.trans ((Dg gc (by dsimp[h5];positivity)).trans (ql ?_))
  have fw:h8*h8=LM:=by dsimp[h8];rw[<- xE (by linarith)];norm_num
  linear_combination (2*h5*M*K8*M^(-α))*fw
 have hm:Continuous (fun α:Z=>∫ w in (0:Z)..η,hk α w):=by
  rw[show (fun α:Z=>∫ w in (0:Z)..η,hk α w)=_ from funext fun α=>H9 y _ f M α η]
  exact o8 _ fun n _=>n8 <| o8 _ fun _ _=>o8 _ fun _ _=>n8 <| wq.comp <|
    by simpa using F9 (DA (a2 y n).1) (-1)
 have gd:∫ α in (0:Z)..η,M^(-α)<=1/LM:=(by have h:=E2 (x:=M) (c:=1) (by linarith) jI η;simp only[ZC,zb] at h;rw[h];exact u8 (by linarith[xd h0 (-η)]) (by linarith))
 have gj:Continuous (fun α:Z=>M^(-α)):=by
  rw[show (fun α:Z=>M^(-α))=fun α=>rexp (-LM*α) from funext fun α=>by rw[qC h0];dsimp[LM];congr 1;ring];fun_prop
 change ‖∫ α in (0:Z)..η,∫ w in (0:Z)..η,hk α w‖<=_;refine (N2 h6).trans ?_
 have hi:=integral_mono_on (μ:=volume) h6 (hm.norm.intervalIntegrable 0 η)
  ((gj.const_mul (2*h5*M*K8*LM)).intervalIntegrable 0 η) gb
 rw[qP] at hi
 exact hi.trans ((Dg gd (by dsimp[h5];positivity)).trans
  (ql (by dsimp[h5];field_simp[(by linarith:LM ≠ 0)])))
lemma M7 {a:V->O} (ha:∀ n,‖a n‖<=1)
  {M E:Z} (hM:16<=M) (hE:0 < E)
  (hl:∀ M':Z,M<=M'->M'<=(3/2)*M->‖∑ n∈q6 1 ⌊M'⌋₊,a n*DF M' n‖<=E*M') :
  ‖∑ n∈q6 1 ⌊M⌋₊,a n‖<=12*E^(1/3:Z)*M+6:=by
 have h:0 < M:=by linarith
 by_cases hcase:E^(1/3:Z)<=1/4
 .
  let j:Z:=E^(1/3:Z);have v:0 < j:=xd hE _;let S2:Z->O:=fun M'=>∑ n∈q6 1 ⌊M'⌋₊,a n*(((M'-(n:Z))^2:Z):O)
  have l:∀ M':Z,M<=M'->M'<=(3/2)*M->‖S2 M'‖<=E*M'^3:=fun M' h1 h2=>by
   rw[show S2 M'=((M'^2:Z):O)*∑ n∈q6 1 ⌊M'⌋₊,a n*DF M' n by
    dsimp[S2];rw[qc];refine D0 fun n _=>?_
    rw[<- zr,qv ((M'^2:Z):O),zr,<- zu];congr 2;field_simp[(by linarith:M' ≠ 0)],
    q8,norm_real,b9 (qq M')]
   exact (Dg (hl M' h1 h2) (qq M')).trans (ql (by ring))
  let r:=M*(1+j);let w:=M*(1+2*j)
  have z:∀ {N:V} (g:V->O),⌊M⌋₊<=N->∑ n∈q6 1 N,g n=(∑ n∈q6 1 ⌊M⌋₊,g n)+∑ n∈q6 (⌊M⌋₊+1) N,g n:=fun g hN=>by
   rw[<- vt (Zi.mpr fun n h1 h2=>by simp only[qb] at h1 h2;omega)];congr 1;ext n;simp only[qb,jG];omega
  have h3:((2*j^2*M^2:Z):O)*(∑ n∈q6 1 ⌊M⌋₊,a n)=(S2 w-2*S2 r+S2 M)-(∑ n∈q6 (⌊M⌋₊+1) ⌊w⌋₊,a n*(((w-(n:Z))^2:Z):O))+2*(∑ n∈q6 (⌊M⌋₊+1) ⌊r⌋₊,a n*(((r-(n:Z))^2:Z):O)):=by
   dsimp[S2];rw[z (N:=⌊w⌋₊) _ (xB (by dsimp[w];nlinarith only[v,h])),z (N:=⌊r⌋₊) _ (xB (by dsimp[r];nlinarith only[v,h]))]
   have h6:(∑ n∈q6 1 ⌊M⌋₊,a n*(((w-(n:Z))^2:Z):O))-2*(∑ n∈q6 1 ⌊M⌋₊,a n*(((r-(n:Z))^2:Z):O))+(∑ n∈q6 1 ⌊M⌋₊,a n*(((M-(n:Z))^2:Z):O))=((2*j^2*M^2:Z):O)*∑ n∈q6 1 ⌊M⌋₊,a n:=by
    rw[qc,<- xe,<- qH,qc];exact D0 fun _ _=>by dsimp[r,w];push_cast;ring
   linear_combination -h6
  have hB:∀ {c:Z},0 < c->‖∑ n∈q6 (⌊M⌋₊+1) ⌊M*(1+c)⌋₊,a n*(((M*(1+c)-(n:Z))^2:Z):O)‖<=(c*M+2)*(c*M)^2:=fun {c} hc=>by
   have hb:M<=M*(1+c):=by nlinarith only[hc,h]
   have h1:‖∑ n∈q6 (⌊M⌋₊+1) ⌊M*(1+c)⌋₊,a n*(((M*(1+c)-(n:Z))^2:Z):O)‖<=∑ _n∈q6 (⌊M⌋₊+1) ⌊M*(1+c)⌋₊,(c*M)^2:=(qe _ _).trans (q4 fun n hn=>by
     rw[q8,norm_real,b9 (qq _)];refine (p8 (qq _) (ha n)).trans ?_;have hi:M < (n:Z):=zq (z9 M) (by exact_mod_cast (dN hn).1);have hh:(n:Z)<=M*(1+c):=(yK.mpr (dN hn).2).trans (qT (by positivity))
     nlinarith only[hi,hh])
   refine h1.trans ?_;simp only[qJ,qj];refine j4 ?_ (qq _)
   rw[show (q6 (⌊M⌋₊+1) ⌊M*(1+c)⌋₊).card=⌊M*(1+c)⌋₊ - ⌊M⌋₊ by simp[qx],zU (xB hb)]
   linarith[qT (by positivity:0<=M*(1+c)),z9 M,show M*(1+c)-M=c*M by ring]
  have hg:∀ M':Z,0<=M'->M'<=(3/2)*M->M'^3<=4*M^3:=fun _ h0 hb=>(za h0 hb 3).trans (by nlinarith only[xP h 3]);have hk:=l M zf (by linarith);have ho:=l r (by dsimp[r];nlinarith only[v,h]) (by dsimp[r];nlinarith only[hcase,h]);have hj:=l w (by dsimp[w];nlinarith only[v,h]) (by dsimp[w];nlinarith only[hcase,h]);have hp:‖∑ n∈q6 (⌊M⌋₊+1) ⌊r⌋₊,a n*(((r-(n:Z))^2:Z):O)‖<=(j*M+2)*(j*M)^2:=hB v;have hm:‖∑ n∈q6 (⌊M⌋₊+1) ⌊w⌋₊,a n*(((w-(n:Z))^2:Z):O)‖<=(2*j*M+2)*(2*j*M)^2:=hB (by positivity);have h4:=xS norm h3;rw[q8,norm_real,b9 (by positivity)] at h4
  have he:‖(2:O)*S2 r‖<=2*(E*r^3):=by rw[q8,xC];linarith
  have hf:‖(2:O)*∑ n∈q6 (⌊M⌋₊+1) ⌊r⌋₊,a n*(((r-(n:Z))^2:Z):O)‖<=2*((j*M+2)*(j*M)^2):=(by rw[q8,xC];linarith)
  have hd:=h4.le.trans <| (qU _ _).trans (qL ((xT _ _).trans
   (qL ((qU _ _).trans (qL ((xT _ _).trans (qL hj he)) hk)) hm)) hf)
  have h9:=hg r (by dsimp[r];positivity) (by dsimp[r];nlinarith only[hcase,h]);have h8:=hg w (by dsimp[w];positivity) (by dsimp[w];nlinarith only[hcase,h])
  have h7:j^3=E:=by dsimp[j];rw[<- qS,<- zA hE.le];norm_num
  refine vR ?_ (by positivity:0 < 2*j^2*M^2)
  rw[show (2*j^2*M^2)*(12*E^(1/3:Z)*M+6)=24*j^3*M^3+12*j^2*M^2 by dsimp[j];ring]
  nlinarith only[hd,hE,h9,h8,h7,xP h 3,show (2*j*M+2)*(2*j*M)^2+2*((j*M+2)*(j*M)^2)=10*j^3*M^3+12*j^2*M^2 by ring]
 .
  push Not at hcase
  have h5:‖∑ n∈q6 1 ⌊M⌋₊,a n‖<=M:=((qe _ _).trans (q4 fun n _=>ha n)).trans (by simp[qx];exact qT h.le);nlinarith only[h5,hcase,h]
lemma I6 {M₁ M₂:V} (h4:1<=M₁) (h:M₁<=M₂)
  (a:V->O) {B:Z} (hB:0<=B) (hS:∀ k∈q6 M₁ M₂,‖∑ m∈q6 M₁ k,a m‖<=B) :
  ‖∑ m∈q6 M₁ M₂,a m/(m:O)‖<=2*B/(M₁:Z):=by
 let S:V->O:=fun k=>∑ m∈q6 M₁ k,a m
 have w:∀ d:V,∑ m∈q6 M₁ (M₁+d),a m/(m:O)=S (M₁+d)/((M₁+d:V):O)+∑ k∈kP M₁ (M₁+d),S k*(((1/(k:Z)-1/((k+1:V):Z):Z):O)):=fun d=>by
  induction d with
  | zero=>simp[S]
  | succ r ih =>
   have l:q6 M₁ (M₁+(r+1))=insert (M₁+(r+1)) (q6 M₁ (M₁+r)):=by ext x;simp only[qb,jn];omega
   have h0:kP M₁ (M₁+(r+1))=insert (M₁+r) (kP M₁ (M₁+r)):=by ext x;simp only[kM,jn];omega
   have h5:S (M₁+(r+1))=S (M₁+r)+a (M₁+(r+1)):=by dsimp[S];rw[l,xk (by simp),vs]
   rw[l,xk (by simp),ih,h0,xk (by simp),h5,show M₁+r+1=M₁+(r+1) by omega];push_cast;ring
 have v:∑ k∈kP M₁ M₂,(1/(k:Z)-1/((k+1:V):Z))=1/(M₁:Z)-1/(M₂:Z):=by
  have z:∀ d:V,∑ k∈kP M₁ (M₁+d),(1/(k:Z)-1/((k+1:V):Z))=1/(M₁:Z)-1/((M₁+d:V):Z):=fun d=>by
   induction d with
   | zero=>simp
   | succ r ih =>
    rw[show kP M₁ (M₁+(r+1))=insert (M₁+r) (kP M₁ (M₁+r)) by ext x;simp only[kM,jn];omega,xk (by simp),ih,show M₁+r+1=M₁+(r+1) by omega];ring
  simpa[ZW h] using z (M₂-M₁)
 rw[show ∑ m∈q6 M₁ M₂,a m/(m:O)=S M₂/(M₂:O)+∑ k∈kP M₁ M₂,S k*(((1/(k:Z)-1/((k+1:V):Z):Z):O)) by
  simpa[ZW h] using w (M₂-M₁)]
 have h1:‖S M₂/(M₂:O)‖<=B/(M₂:Z):=(by rw[xm,zo];exact u8 (hS M₂ (m7 ⟨h,zf⟩)) (q7 _))
 have h2:‖∑ k∈kP M₁ M₂,S k*(((1/(k:Z)-1/((k+1:V):Z):Z):O))‖<=B*(1/(M₁:Z)-1/(M₂:Z)):=by
  have h6:‖∑ k∈kP M₁ M₂,S k*(((1/(k:Z)-1/((k+1:V):Z):Z):O))‖<=∑ k∈kP M₁ M₂,B*(1/(k:Z)-1/((k+1:V):Z)):=(qe _ _).trans (q4 fun k hk=>by
    have h3:=kM.mp hk;have j:0<=1/(k:Z)-1/((k+1:V):Z):=vC.mpr (qd (by exact_mod_cast (show 0 < k by omega)) (by push_cast;linarith));rw[q8,norm_real,b9 j]
    exact j4 (hS k (m7 ⟨h3.1,h3.2.le⟩)) j)
  rwa[<- qc,v] at h6
 have h7:=(qU _ _).trans (qL h1 h2)
 linarith[show 0<=B/(M₁:Z) by positivity,show B/(M₂:Z)+B*(1/(M₁:Z)-1/(M₂:Z))=B/(M₁:Z) by ring,show 2*B/(M₁:Z)=B/(M₁:Z)+B/(M₁:Z) by ring]
set_option maxHeartbeats 400000 in
theorem o2 {q:V} [vz q] (χ:qg O q)
   {a ε:Z} (k2:0 < a) (fx:a<=1/80) (hε:0 < ε) :
   ∃ hf h8:Z,16<=hf /\ 16<=h8 /\ ∀ (X:V),h8<=(X:Z) ->∀ (y J:V) (Ps Qs:Fin J->V),hf<=(y:Z)->(y:Z)<=rexp (qr (q0 (X:Z))) ->(∀ j,3<=Ps j /\ Ps j<=Qs j /\ Qs j<=y) ->(∀ i j,i ≠ j->wN (q6 (Ps i) (Qs i)) (q6 (Ps j) (Qs j))) ->
       let inS:V->Prop:=fun n=>∀ j:Fin J,∃ p∈q6 (Ps j) (Qs j),p.Prime /\ p ∣ n;let P:=z6 ((X:Z)^a);let Q:=z6 ((X:Z)^((1:Z)/40))
       ∀ (H v:V),1<=H ->2*(X:Z)^((1:Z)/2)<=(dp X H v:Z) ->(dt X H v:Z)<=(X:Z) ->∀ τ:Z,|τ|<=(X:Z) ->‖d8 (fun n=>(qD n:O)*χ n) inS P Q X H v τ‖<=ε:=by
 let Et:Z:=(ε/400)^3
 have gh:0 < Et:=by dsimp[Et];positivity
 let B':Z:=max 2 (q0 (6/Et)+1);have kb:2<=B':=qt _ _;have k0:2*rexp (-B')<=Et/3:=(by have h2:rexp (-B')<=rexp (-q0 (6/Et)):=exp_le_exp.mpr (by linarith[qs 2 (q0 (6/Et)+1)]);rw[QH (q0 _),exp_log (by positivity),QC] at h2;linarith);let w:Z:=(2*10^6:Z)*rexp (24+1000*B'*rexp (2*B'))*(1/(10*a))
 have fe:0 < w:=by dsimp[w];positivity
 let K:V:=max 4 (zX ((3*w/Et)^(8:V))+1);have fa:4<=K:=qt _ _;have gd:w*(K:Z)^(-(1/8:Z))<=Et/3:=(by have gu:(3*w/Et)^(8:V)<=(K:Z):=(zB _).trans (yK.mpr ((wH _).trans (qs 4 _)));have hr:=zs (by positivity) gu (by norm_num:(0:Z)<=1/8);rw[<- qS,<- zA (by positivity)] at hr;norm_num at hr;rw[xt (by positivity),<- qE,qn (by positivity)];have h1:=(qn gh).mp hr;nlinarith only[h1,gh,xd (by exact_mod_cast (show 0 < K by omega):(0:Z) < K) (1/8:Z)]);obtain ⟨XM7,_,fo⟩:=b6 χ fa;let hf:Z:=max 16 (rexp (10*B'))
 have h5:jH (fun X:Z=>(X^(1/2:Z))^(-(1/4:Z))) xG (nhds 0):=(tendsto_rpow_neg_atTop (by norm_num:(0:Z) < 1/8)).congr' <| by
    filter_upwards [XL (0:Z)] with X hX;rw[<- zA hX.le];norm_num
 have ha:jH (fun X:Z=>1/√(q0 X)) xG (nhds 0):=tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num:(0:Z) < 1/2) |>.congr (fun x=>(xo x).symm)).comp tendsto_log_atTop)
 have hb:jH (fun X:Z=>(q0 X)^2*rexp (-√(q0 X)/8)) xG (nhds 0):=by
  have hu:jH (fun X:Z=>√(q0 X)/8) xG xG:=((tendsto_rpow_atTop (by norm_num:(0:Z) < 1/2) |>.congr (fun x=>(xo x).symm)).comp tendsto_log_atTop).atTop_div_const (by norm_num);have hq:=((tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hu).const_mul (4096:Z);rw[jq] at hq;refine hq.congr' ?_;filter_upwards [XL (1:Z)] with X hX
  dsimp;rw[kv,show -√(q0 X)/8=-(√(q0 X)/8) by ring,show √(q0 X)^4=(q0 X)^2 by nlinarith only[sq_sqrt (z8 hX.le),qq (√(q0 X))]];ring
 obtain ⟨X1,fl⟩:=eventually_atTop.mp ((tendsto_rpow_atTop k2).eventually_ge_atTop 16);obtain ⟨X2,fk⟩:=eventually_atTop.mp (tendsto_log_atTop.eventually_ge_atTop (max 64 (16/a)));obtain ⟨X3,fj⟩:=eventually_atTop.mp (h5.eventually (w0 0 (by positivity:0 < Et/48)));obtain ⟨X4,fi⟩:=eventually_atTop.mp (ha.eventually (w0 0 (by positivity:0 < Et/(600*rexp 23))));obtain ⟨X5,fh⟩:=eventually_atTop.mp (hb.eventually (w0 0 (by positivity:0 < Et/(10*rexp 92))));obtain ⟨X6,fg⟩:=eventually_atTop.mp (h5.eventually (w0 0 (by positivity:0 < ε/400)));let h8:Z:=max (max XM7 (max (K:Z) 100)) (max (max X1 X2) (max (max X3 X4) (max X5 X6)));refine ⟨hf,h8,qt _ _,x5 (by norm_num) (x5 (qs _ _) (x5 (qs _ _) (qt _ _))),?_⟩;intro X hX y J Ps Qs hp ks gp ga inS P Q H v hH fq ka τ hτ
 obtain ⟨⟨hz,gn,fb⟩,⟨hX1',hX2'⟩,⟨hX3',hX4'⟩,⟨hX5',hX6'⟩⟩:(XM7<=(X:Z) /\ (K:Z)<=X /\ 100<=(X:Z)) /\ (X1<=X /\ X2<=X) /\ (X3<=X /\ X4<=X) /\ (X5<=X /\ X6<=X):=by simp only[h8,QW] at hX;exact hX
 set LX:=q0 (X:Z);set Ly:=q0 (y:Z);set E3:=Et^(1/3:Z)
 have r:(0:Z) < X:=by linarith
 have fd:16<=(X:Z)^a:=fl _ hX1';have h4:max 64 (16/a)<=LX:=fk _ hX2';have hj:64<=LX:=(qt _ _).trans h4;have fn:3<=P:=zT (by norm_num;linarith);have fm:P<=Q:=xB (qk (by linarith) (by linarith))
 have gw:3<=y:=by have:(16:Z)<=y:=(qt _ _).trans hp;exact_mod_cast (show (3:Z)<=y by linarith)
 have gj:10*B'<=Ly:=(le_log_iff_exp_le (by exact_mod_cast (show 0 < y by omega))).mpr ((qs _ _).trans hp);have l:Ly<=√LX:=(jm (by exact_mod_cast (show 0 < y by omega))).mpr ks
 have gv:2*(B'/Ly)<=1/4:=by rw[yb,qn (by linarith)];linarith
 have hx:q0 (Q:Z)/q0 (P:Z)<=1/(10*a):=by
  have vw:q0 (Q:Z)<=(1/40)*LX:=by
    have:=qM (by exact_mod_cast (show 0 < Q by omega)) (qT (by positivity):(Q:Z)<=(X:Z)^((1:Z)/40))
    rwa[j9 r] at this
  have g1:(a/2)*LX<=q0 (P:Z):=by
    have:=qM (by positivity) (by linarith[z9 ((X:Z)^a)]:(X:Z)^a/2<=(P:Z))
    rw[log_div (by positivity) (by norm_num),j9 r] at this;have fw:=(qn k2).mp ((qs _ _).trans h4);linarith[log_two_lt_d9]
  have h9:0 < q0 (P:Z):=by linarith[v2 (half_pos k2) (by linarith:0 < LX)]
  rw[qo h9 (by positivity)];nlinarith only[vw,g1,k2,hj]
 let au:Z->V->O:=fun u n=>if inS n then b8 χ P Q u τ n else 0
 have ho:∀ u:Z,0<=u->u<=1->∀ n:V,‖au u n‖<=1:=fun u hv ht n=>by
  dsimp[au];split_ifs;· exact t9 χ P Q hv ht τ n
  . simp
 have he:∀ u:Z,0<=u->u<=1->∀ M:Z,(X:Z)^(1/2:Z)<=M->M<=(X:Z)->‖∑ n∈q6 1 ⌊M⌋₊,au u n‖<=12*E3*M+6:=fun u hv ht M gz fy=>by
  have gq:16<=M:=E4.trans <| (le_log_iff_exp_le (by linarith[xd r (1/2:Z)])).mp <| by
    have:=qM (by positivity) gz;rw[j9 r] at this;linarith
  refine M7 (ho u hv ht) gq gh fun M' gs gr=>?_;have hd:(X:Z)^(1/2:Z)<=M':=gz.trans gs;have gb:M'<=2*(X:Z):=gr.trans (by linarith)
  have h:0 < M':=by linarith
  let LM':=q0 M'
  have h0:LX/2<=LM':=by have:=qM (by positivity) hd;rw[j9 r] at this;linarith
  have gc:rexp 4<=M':=(le_log_iff_exp_le h).mp (show 4<=LM' by linarith)
  rw[show ∑ n∈q6 1 ⌊M'⌋₊,au u n*DF M' n=∑ n∈(q6 1 ⌊M'⌋₊).filter inS,b8 χ P Q u τ n*DF M' n by
      rw[qG];exact D0 fun n _=>by dsimp[au];split_ifs <;> simp]
  have hy:=R2 gw Ps Qs (b8 χ P Q u τ) (t9 χ P Q hv ht τ) (by linarith) kb (M:=M')
  have vi:=R1 χ fa gw fn fm Ps Qs gp ga gn gc kb gv hv ht hτ
    (fun σ gl gk t' ht'=>fo (X:Z) hz M' hd gb σ gl gk t' ht')
  have fv:M'^(-(1/4:Z))<=Et/9:=(by have h1:=fj _ hX3';rw[yr,kH,qz (by positivity)] at h1;linarith[qX (by positivity) hd (by norm_num:-(1/4:Z)<=0)])
  have fu:32*rexp 23*(Ly/LM')<=Et/9:=by
    have h1:=fi _ hX4';rw[yr,kH,qz (by positivity)] at h1
    have gm:Ly/LM'<=2/√LX:=(xD (zC _) l (by linarith) h0).trans (ql <| by
        have gg:0 < √LX:=sqrt_pos.mpr (by linarith)
        field_simp[gg.ne'];linarith[mul_self_sqrt (by linarith:0<=LX)])
    have h2:=(y5 (by positivity:0 < 600*rexp 23)).mp h1;have h3:32*rexp 23*(Ly/LM')<=64*rexp 23*(1/√LX):=(Dg gm (by positivity)).trans (ql (by ring))
    nlinarith only[h2,h3,DV 23,show 0<=1/√LX by positivity]
  have ft:rexp 92*Ly^4*rexp (-LM'/(4*Ly))<=Et/9:=by
    have h1:=fh _ hX5';rw[yr,kH,qz (by positivity)] at h1;have vd:Ly^4<=LX^2:=(by have gf:=za (by linarith) l 4;nlinarith only[gf,sq_sqrt (by linarith:0<=LX),qq (√LX)]);have hl:rexp (-LM'/(4*Ly))<=rexp (-√LX/8):=(by refine exp_le_exp.mpr ?_;rw[yn,yn,neg_le_neg_iff,qo (by norm_num) (by linarith)];have gg:0 < √LX:=sqrt_pos.mpr (by linarith);have gf:=mul_self_sqrt (by linarith:0<=LX);nlinarith only[gg,l,gf,h0]);have h2:=(y5 (by positivity:0 < 10*rexp 92)).mp h1;have fc:=Dg (qK vd hl (DV _).le (by positivity)) (DV 92).le
    linarith[show rexp 92*Ly^4*rexp (-LM'/(4*Ly))=rexp 92*(Ly^4*rexp (-LM'/(4*Ly))) by ring]
  have hg:(2*10^6:Z)*rexp (24+1000*B'*rexp (2*B'))*(q0 (Q:Z)/q0 (P:Z))*M'*(K:Z)^(-(1/8:Z))<=(Et/3)*M':=(by have g2:(2*10^6:Z)*rexp (24+1000*B'*rexp (2*B'))*(q0 (Q:Z)/q0 (P:Z))<=w:=Dg hx (by positivity);exact ((j4 (j4 g2 h.le) (by positivity)).trans (ql (by ring))).trans (j4 gd h.le));let gi:=M'^(-(1/4:Z))+32*rexp 23*(Ly/LM')+rexp 92*Ly^4*rexp (-LM'/(4*Ly));have hc:2*rexp (-B')*M'+M'*gi<=(2*Et/3)*M':=(by linarith[j4 k0 h.le,Dg (show gi<=Et/3 by dsimp[gi];linarith) h.le]);linarith[(norm_le_norm_sub_add _ _).trans (qL (hy.trans hc) (vi.trans hg))]
 set M₁:=dp X H v;set M₂:=dt X H v
 by_cases hE:M₂ < M₁
 . dsimp[d8];rw[js (by omega)];simp;linarith
 push Not at hE
 have h6:1<=M₁:=by
  have:(1:Z)<=M₁:=by linarith[one_le_rpow (by linarith:(1:Z)<=X) (by norm_num:(0:Z)<=1/2)]
  exact_mod_cast this
 have h7:(M₂:Z)<=2*(M₁:Z):=by
  dsimp[M₁,M₂,dp,dt]
  linarith[zB ((X:Z)/rexp ((v:Z)/(H:Z))),qT (by positivity:0<=2*(X:Z)/rexp ((v:Z)/(H:Z))),show 2*(X:Z)/rexp ((v:Z)/(H:Z))=2*((X:Z)/rexp ((v:Z)/(H:Z))) by ring]
 have hi:d8 (fun n=>(qD n:O)*χ n) inS P Q X H v τ=∫ u in (0:Z)..1,∑ m∈q6 M₁ M₂,au u m/(m:O):=by
  dsimp[d8]
  rw[qA fun m _=>by
    dsimp[au,b8];split_ifs <;> exact (by fun_prop:Continuous _).intervalIntegrable _ _,qG]
  refine D0 fun m hm=>?_;have fr:1<=m:=x5 h6 (dN hm).1
  have gx:m ≠ 0:=by omega
  dsimp[au,b8,inS];by_cases hSm:∀ j:Fin J,∃ p∈q6 (Ps j) (Qs j),p.Prime /\ p ∣ m
  .
    simp_rw [zP hSm,zi gx]
    rw[show (fun u:Z=>(qD m:O)*χ m*((u^d7 P Q m:Z):O)*((m:O)^(-(I*(τ:O))))/(m:O))=fun u=>((qD m:O)*χ m*((m:O)^(-(I*(τ:O))))/(m:O))*((u^d7 P Q m:Z):O) from funext fun _=>by ring,qP,x6,integral_pow,show (m:O)^(-(1:O)-I*(τ:O))=(m:O)^(-(I*(τ:O)))/(m:O) by
        rw[qE,<- yY,<- w3 _ _ (by exact_mod_cast gx)];congr 1;ring];push_cast;ring
  . simp_rw [zi hSm,zero_div,vg]
 rw[hi]
 have hn:Continuous (fun u:Z=>∑ m∈q6 M₁ M₂,au u m/(m:O)):=o8 _ fun m _=>by dsimp[au,b8];split_ifs <;> fun_prop
 refine (N2 (by norm_num)).trans ?_
 have ku:∀ u∈xa (0:Z) 1,‖∑ m∈q6 M₁ M₂,au u m/(m:O)‖<=ε:=fun u hu=>by
  have go:∀ k∈q6 M₁ M₂,‖∑ m∈q6 M₁ k,au u m‖<=24*E3*(M₂:Z)+12:=fun k hk=>by
    have fs:=(dN hk).1;have gy:=(dN hk).2
    rw[show ∑ m∈q6 M₁ k,au u m=(∑ m∈q6 1 k,au u m)-∑ m∈q6 1 (M₁-1),au u m by
      rw[show q6 1 k=q6 1 (M₁-1) ∪ q6 M₁ k by ext n;simp only[qb,jG];omega,vt (Zi.mpr fun n h1 h2=>by simp only[qb] at h1 h2;omega)];ring]
    have z:(X:Z)^(1/2:Z)<=((M₁-1:V):Z):=by
      rw[zU h6,xY]
      have:(10:Z)<=(X:Z)^(1/2:Z):=by rw[<- xo];exact (le_sqrt (by norm_num) r.le).mpr (by linarith)
      linarith
    have h1:=he u hu.1 hu.2 (k:Z) (z.trans (by exact_mod_cast (show M₁-1<=k by omega))) ((yK.mpr gy).trans ka);have h2:=he u hu.1 hu.2 ((M₁-1:V):Z) z ((yK.mpr ((ws M₁ 1).trans hE)).trans ka);rw[wI] at h1 h2;refine (xT _ _).trans ?_;have h1':12*E3*(k:Z)<=12*E3*(M₂:Z):=Dg (by exact_mod_cast gy) (by positivity);have h2':12*E3*((M₁-1:V):Z)<=12*E3*(M₂:Z):=Dg (by exact_mod_cast (ws M₁ 1).trans hE) (by positivity);linarith
  refine (I6 h6 hE (au u) (by positivity) go).trans ?_
  have hh:E3=ε/400:=by dsimp[E3,Et];rw[<- qS,<- zA (by positivity)];norm_num
  have k1:24/(M₁:Z)<=ε/2:=by
    have h1:=fg _ hX6';rw[yr,kH,qz (by positivity)] at h1;have ff:((X:Z)^(1/2:Z))^(1/4:Z)<=(M₁:Z):=(by linarith[(qk (one_le_rpow (by linarith:(1:Z)<=X) (by norm_num:(0:Z)<=1/2)) (by norm_num:(1:Z)/4<=1)).trans (xz _).le]);have fp:1/(M₁:Z)<=((X:Z)^(1/2:Z))^(-(1/4:Z)):=(by rw[xt (by positivity),<- zL];exact qd (by positivity) ff)
    rw[show (24:Z)/(M₁:Z)=24*(1/(M₁:Z)) by ring];linarith
  have hw:(M₂:Z)/(M₁:Z)<=2:=(qn (by exact_mod_cast h6)).mpr h7
  rw[show 2*(24*E3*(M₂:Z)+12)/(M₁:Z)=48*E3*((M₂:Z)/(M₁:Z))+24/(M₁:Z) by ring,hh]
  nlinarith only[hw,k1,hε]
 simpa using integral_mono_on (μ:=volume) (by norm_num) (hn.norm.intervalIntegrable _ _) (jR (μ:=volume)) ku
end
section
open scoped BigOperators Nat
open Finset MeasureTheory Filter Topology Real
open Complex (I)
open intervalIntegral (integral_of_le integral_congr integral_eq_sub_of_hasDerivAt integral_comp_neg)
lemma dY {a b c:Z} (h:b<=c) (ha:0<=a):a*b<=a*c:=q1 h ha
lemma DE {a b c:Z} (h:a<=b) (hc:0<=c):a*c<=b*c:=q3 h hc
lemma dQ {x y z:Z} (hx:1<=x) (h:y<=z):x^y<=x^z:=qk hx h
lemma dT {x y:Z} (hx:0<=x) (h:x<=y) (n:V):x^n<=y^n:=za hx h n
lemma s5 {a:Z} (ha:1<=a) {di n:V} (h:di<=n):a^di<=a^n:=jl ha h
lemma g8 {a b c:Z} (ha:0<=a) (hc:0 < c) (h:c<=b):a/b<=a/c:=qp ha hc h
lemma s9 {a b c:Z} (h:a<=b) (hc:0<=c):a/c<=b/c:=qf h hc
lemma g6 {a b:Z} (ha:0 < a) (h:a<=b):1/b<=1/a:=qd ha h
lemma DD {n:V} (h:0 < n):(0:Z) < n:=xX.mpr h
lemma Di {n:V} (h:1<=n):(1:Z)<=n:=Nat.one_le_cast.mpr h
lemma DM {X Y:Type*} [jy X] [jy Y] {y:Y}:Continuous fun _:X=>y:=jW
abbrev r7:=@qP
abbrev I2:=@kk
abbrev M5:=@x6
lemma y4 {E:Type*} [wQ E] [Ql Z E] [CompleteSpace E] {a b:Z} {f g:Z->E}
 (hf:zD f volume a b) (hg:zD g volume a b) :
 ∫ x in a..b,(f x+g x)=(∫ x in a..b,f x)+∫ x in a..b,g x:=jA hf hg
lemma n7 {E:Type*} [wQ E] [Ql Z E] {f:Z->E} {a b:Z} (h:Continuous f) :
 zD f volume a b:=h.intervalIntegrable a b
lemma D2 {j:Type*} {s:Finset j} {f g:j->Z} (h:∀ i∈s,f i<=g i):∑ i∈s,f i<=∑ i∈s,g i:=q4 h
lemma dD {a b:Z} (ha:0 < a) (h:a<=b):log a<=log b:=qM ha h
lemma Dv {a b:Z} (h:a<=b):exp a<=exp b:=exp_le_exp.mpr h
lemma a8 {a:Z} (h:1<=a):0<=log a:=z8 h
lemma m3 (n:V):(0:Z)<=n:=q7 n
lemma o3 {a b:Z} (ha:0<=a) (hb:1<=b):a<=a*b:=ZL ha hb
lemma E8 {a b:Z} (ha:0<=a) (hb:1<=b):a<=b*a:=vS ha hb
lemma dO {α:Type*} {s:Finset α} {p:α->Prop} [xu p] {a:α} (h:a∈s.filter p):a∈s /\ p a:=q5.mp h
lemma u9 {α:Type*} {s:Finset α} {p:α->Prop} [xu p] {a:α} (h:a∈s /\ p a):a∈s.filter p:=q5.mpr h
lemma Dl {α:Type*} [Preorder α] [J6 α] {a b c:α} (h:c∈q6 a b):a<=c /\ c<=b:=qb.mp h
lemma l2 {α:Type*} [Preorder α] [J6 α] {a b c:α} (h:a<=c /\ c<=b):c∈q6 a b:=qb.mpr h
lemma DO {a:Z} (h:0<=a):(⌊a⌋₊:Z)<=a:=qT h
lemma f1 (a:Z):a<=⌈a⌉₊:=zB a
lemma l4 (a:Z):a < (⌊a⌋₊:Z)+1:=z9 a
lemma B3 {a:Z} (h:0<=a):(⌈a⌉₊:Z) < a+1:=zE h
lemma n6 {E:Type*} [ZM E] (x:E):0<=‖x‖:=qy x
lemma Dr (x:Z):0<=x^2:=qq x
lemma dE (x:Z):0 < exp x:=jk x
lemma u6 {x:Z} (hx:0 < x) (y:Z):0 < x^y:=xd hx y
lemma C5 {x:Z} (hx:0 < x):0 < x^2:=xO hx
lemma f0 {a b c d:Z} (h1:a<=b) (h2:c<=d) (hc:0<=c) (hb:0<=b):a*c<=b*d:=qK h1 h2 hc hb
lemma o4 {j X E:Type*} [jy X] [wg E] [jy E] [ContinuousAdd E]
 (s:Finset j) {f:j->X->E} (h:∀ i∈s,Continuous (f i)):Continuous fun a=>∑ i∈s,f i a:=kr s h
lemma f2 (a:Z):∀ᶠ x in xG,a<=x:=zx a
lemma l9 (x:Z) (n:V):x^(n:Z)=x^n:=qS x n
lemma e2 {x:Z} (hx:0 < x) (y z:Z):x^(y+z)=x^y*x^z:=xE hx y z
lemma g5 {x:Z} (hx:0<=x) (y z:Z):x^(y*z)=(x^y)^z:=zA hx y z
lemma u7 {x:Z} (hx:0<=x) (y:Z):x^(-y)=(x^y)⁻¹:=xt hx y
lemma DN {a b c:Z} (hc:0 < c):a<=b/c ↔ a*c<=b:=qB hc
lemma b7 {a b c:Z} (hc:0 < c):a/c<=b ↔ a<=b*c:=qn hc
lemma DU {α:Type*} [DivInvMonoid α] (a b:α):a/b=a*b⁻¹:=qE a b
lemma s8 {a b:Z} (hb:0 < b):a<=log b ↔ exp a<=b:=le_log_iff_exp_le hb
lemma e9 {j α:Type*} [wg α] {s:Finset j} {f g:j->α} (h:∀ x∈s,f x=g x):∑ x∈s,f x=∑ x∈s,g x:=q2 rfl h
lemma C6 {x y z:Z} (hx:0<=x) (h:x<=y) (hz:0<=z):x^z<=y^z:=zs hx h hz
lemma B2 {α:Type*} {l:Filter α} {p:α->Prop} (h:∀ x,p x):∀ᶠ x in l,p x:=Filter.Eventually.of_forall h
lemma t0 {α:Type*} {s t:Finset α} (h:s ⊆ t):s.card<=t.card:=z4 h
lemma w1 {a b c:Z}:zD (fun _=>c) volume a b:=jR
abbrev dL:=qO
abbrev p6 (q:V):=qg O q
lemma C7 {a b:Z} {f:Z->Z} (h:a<=b) (hf:∀ x∈xa a b,0<=f x) :
 0<=∫ x in a..b,f x:=wV h hf
lemma v5 {a b:Z} {f g:Z->Z} (h:a<=b) (hf:zD f volume a b) (hg:zD g volume a b)
 (j:∀ x∈xa a b,f x<=g x):∫ x in a..b,f x<=∫ x in a..b,g x:=ja h hf hg j
lemma i7 {E:Type*} [wQ E] [Ql Z E] [CompleteSpace E] {a b c:Z} {f:Z->E}
 (h1:zD f volume a b) (h2:zD f volume b c) :
 (∫ x in a..b,f x)+∫ x in b..c,f x=∫ x in a..c,f x:=kY h1 h2
def dJ (P Q j:V):Z:=((j+1:V):Z)^(4*(j+1))*log (Q:Z)^j*log (P:Z)
def dK (_P₁ Q j:V):Z:=((j+1:V):Z)^(4*(j+1)+2)*log (Q:Z)^(j+1)
def dz (h l j:V):V :=
 if j=0 then h else ⌊exp (dJ h l j)⌋₊
def dh (l h j:V):V :=
 if j=0 then h else ⌊exp (dK l h j)⌋₊
lemma H2 {x:Z} (h0:0<=x) (h1:x<=1):exp x<=1+2*x:=by have h:=convexOn_exp.2 (wn (0:Z)) (wn (1:Z)) (by linarith:0<=1-x) h0 (by ring);simp only[jK,jq,w2,zc,exp_zero] at h;nlinarith only[h,exp_one_lt_d9,h0]
lemma G9 {H:V} (hH:2<=H):exp (1/(H:Z))<=2:=(H2 (by positivity) (by linarith[g6 (by norm_num) (by exact_mod_cast hH:(2:Z)<=H)])).trans (by linarith[g6 (by norm_num) (by exact_mod_cast hH:(2:Z)<=H)])
lemma K3 (k:V):(27/10:Z)^k<=exp k:=by rw[<- zc (k:Z),exp_nat_mul];exact dT (by norm_num) (by linarith[exp_one_gt_d9]) k
lemma E9 (x y:Z) (k:V) (hx:0 < x:=by norm_num) (hy:(k:Z)=y:=by norm_num)
  (h:x<=(27/10:Z)^k:=by norm_num):log x<=y :=
 hy ▸ (jm hx).mpr (h.trans (K3 k))
lemma E7 {a b:Z} {k:V} (ha:0<=a) (hk:0 < k) (h:a^k<=b) :
  a<=b^((1:Z)/k):=by
 have j:=C6 (vD ha k) h (by positivity:(0:Z)<=1/k);rwa[<- l9,<- g5 ha,kS (Nat.cast_ne_zero.mpr hk.ne'),xz] at j
lemma Dm {n:V} (hn:16<=n):2<=log (n:Z):=by
 have h:exp 2<=16:=by
  rw[show (2:Z)=(2:V)*1 by norm_num,exp_nat_mul]
  exact (dT (dE _).le (by linarith[exp_one_lt_d9]:exp 1<=3) 2).trans (by norm_num)
 exact (s8 (by exact_mod_cast (by omega:0 < n))).mpr (h.trans (by exact_mod_cast hn))
lemma m5 {P Q:V} (h:16<=P) (l:P<=Q) (j:V) :
  log (P:Z)<=dJ P Q j:=by
 have r:=Dm h;have z:=Dm (h.trans l);have w:(1:Z)<=((j+1:V):Z)^(4*(j+1)):=zv (by exact_mod_cast (by omega:1<=j+1));have v:(1:Z)<=log (Q:Z)^j:=zv (by linarith);dsimp[dJ];nlinarith only[f0 w v (by positivity) (by positivity),r]
lemma s7 {P Q:V} (hP:16<=P) (h:P<=Q) (j:V) :
  dJ P Q j<=dK P Q j:=by
 have:=Dm hP
 have hPQ':log (P:Z)<=log (Q:Z):=dD (by exact_mod_cast (by omega:0 < P)) (by exact_mod_cast h);dsimp[dJ,dK];rw[kI (log (Q:Z)),<- zr];have l:((j+1:V):Z)^(4*(j+1))<=((j+1:V):Z)^(4*(j+1)+2):=s5 (by exact_mod_cast (by omega:1<=j+1)) (by omega);gcongr
lemma K9 {P Q:V} (h:16<=P) (l:P<=Q) (j:V) :
  dK P Q j+2<=dJ P Q (j+1):=by
 have z:=Dm h;have w:=Dm (h.trans l)
 have v:2<=dK P Q j:=by linarith[m5 h l j,s7 h l j]
 have r:((j+1:V):Z)^(4*(j+1)+2)<=((j+2:V):Z)^(4*(j+2)):=(dT (by positivity) (by exact_mod_cast (by omega:j+1<=j+2)) _).trans (s5 (by exact_mod_cast (by omega:1<=j+2)) (by omega));have h2:2*dK P Q j<=dJ P Q (j+1):=(by dsimp[dK,dJ];rw[qv 2];gcongr);linarith
lemma dI {h l:V} (r:16<=h) (v:h<=l) (j:V) :
  dz h l j<=dh h l j:=by
 by_cases hj:j=0
 . subst hj;exact v
 . simp only[dz,dh,zi hj];exact xB (Dv (s7 r v j))
lemma E6 {P Q:V} (hP:16<=P) (l:P<=Q) (j:V) :
  dh P Q j < dz P Q (j+1):=by
 have r:(dh P Q j:Z)<=exp (dK P Q j):=by
  by_cases hj:j=0
  . subst hj;simp only[dh,dK,↓kU,w2,xY,QA,zb,pow_one];rw[exp_log (by exact_mod_cast (by omega:0 < Q):(0:Z) < Q)]
  . simp only[dh,zi hj];exact DO (dE _).le
 have h:1<=exp (dK P Q j):=one_le_exp (by linarith[Dm hP,m5 hP l j,s7 hP l j])
 have w:exp (dK P Q j)+2<=exp (dJ P Q (j+1)):=by
  calc exp (dK P Q j)+2<=exp (dK P Q j)*exp 2:=by nlinarith only[h,ze (2:Z)]
    _ = exp (dK P Q j+2):=(exp_add _ _).symm
    _ <= exp (dJ P Q (j+1)):=Dv (K9 hP l j)
 have v:exp (dJ P Q (j+1))-1 < dz P Q (j+1):=(by dsimp[dz];linarith[l4 (exp (dJ P Q (j+1)))]);exact_mod_cast (by linarith:(dh P Q j:Z) < dz P Q (j+1))
lemma G6 {P Q:V} (hP:16<=P) (h:P<=Q) :
  StrictMono (dz P Q) :=
 Z9 fun j=>(dI hP h j).trans_lt (E6 hP h j)
lemma O0 {P Q:V} (hP:16<=P) (h:P<=Q) :
  StrictMono (dh P Q) :=
 Z9 fun j=>(E6 hP h j).trans_le (dI hP h (j+1))
lemma DZ {h l:V} (r:16<=h) (v:h<=l) (j:V) :
  h<=dz h l j:=by
 simpa[dz] using (G6 r v).monotone (Zf j)
lemma K6 {P Q:V} (hP:16<=P) (l:P<=Q) {i j:V} (r:i ≠ j) :
  wN (q6 (dz P Q i) (dh P Q i)) (q6 (dz P Q j) (dh P Q j)):=by
 rw[Zi];intro p hi hj;simp only[qb] at hi hj;rcases yc r with h | h
 . have:=(E6 hP l i).trans_le ((G6 hP l).monotone h);omega
 . have:=(E6 hP l j).trans_le ((G6 hP l).monotone h);omega
lemma L1 {L:Z} (hL:2<=L) :
  L-1<=log (⌊exp L⌋₊:Z) /\ log (⌊exp L⌋₊:Z)<=L:=by
 have h:(1/2)*exp L<=⌊exp L⌋₊:=by linarith[ze L,l4 (exp L)]
 refine ⟨?_,(jm (zq (by positivity) h)).mpr (DO (dE _).le)⟩;have j:=dD (by positivity) h;rw[log_mul (by norm_num) (dE _).ne',log_exp,zL,log_inv] at j;linarith[log_two_lt_d9]
lemma A9 {P Q:V} (hP:16<=P) (h:P<=Q) (j:V) :
  dJ P Q j-1<=log (dz P Q j:Z) /\ log (dz P Q j:Z)<=dJ P Q j:=by
 by_cases hj:j=0
 . subst hj;simp[dz,dJ]
 . simp only[dz,zi hj];exact L1 ((Dm hP).trans (m5 hP h j))
lemma t8 {P Q:V} (hP:16<=P) (h:P<=Q) (j:V) :
  dK P Q j-1<=log (dh P Q j:Z) /\ log (dh P Q j:Z)<=dK P Q j:=by
 by_cases hj:j=0
 . subst hj;simp[dh,dK]
 . simp only[dh,zi hj];exact L1 (((Dm hP).trans (m5 hP h j)).trans (s7 hP h j))
lemma H1 {P Q:V} (hP:16<=P) (h:P<=Q) (y:V) :
  ∃ j:V,y < dh P Q j :=
 ⟨y+1,by have:y+1<=dh P Q (y+1):=(O0 hP h).id_le (y+1);omega⟩
open Classical in
def b1 (r l y:V):V :=
 if h:∃ j:V,y < dh r l j then XW h else 0
def dF (l h J:V) (n:V):Prop := ∀ j:Fin J,∃ p∈q6 (dz l h j.1) (dh l h j.1),p.Prime /\ p ∣ n
instance (P Q J:V):xu (dF P Q J):=fun _=>Classical.propDecidable _
lemma F0 {P Q y:V} (hP:16<=P) (l:P<=Q) (hy:Q<=y) :
  1<=b1 P Q y:=by
 have j:=H1 hP l y;rw[b1,QD j];by_contra h0;have h:=Qr j
 rw[show XW j=0 by omega,dh] at h;simp at h;omega
lemma dB {h l y j:V} (r:16<=h) (w:h<=l) (hj:j < b1 h l y) :
  dh h l j<=y:=by
 have v:=H1 r w y;rw[b1,QD v] at hj;have:=Jk v hj;omega
lemma O8 {P Q y:V} (hP:16<=P) (j:P<=Q) :
  y < dh P Q (b1 P Q y):=by
 have h:=H1 hP j y;rw[b1,QD h];exact Qr h
lemma I9 (n:V) :
  ∑ j∈q6 1 n,(1:Z)/(((j+1:V):Z)^2)<=1:=by
 have h:∀ k,∑ j∈q6 1 k,(1:Z)/(((j+1:V):Z)^2)<=1-1/((k+1:V):Z):=by
  intro k;induction k with
  | zero=>simp
  | succ di ih =>
   rw[show q6 1 (di+1)=insert (di+1) (q6 1 di) by ext x;simp;omega,xk (by simp)]
   have r:(0:Z) < (di+1:V):=by positivity
   have l:(0:Z) < (di+2:V):=by positivity
   have hs:(1:Z)/(((di+2:V):Z)^2)<=1/((di+1:V):Z)-1/((di+2:V):Z):=(by rw[Xw _ _ r.ne' l.ne',qo (C5 l) (v2 r l)];push_cast;nlinarith only[r]);linarith
 linarith[h n,show (0:Z)<=1/((n+1:V):Z) by positivity]
lemma e5 {l h:V} (r:16<=l) (v:l<=h) (J:V) :
  ∑ j:Fin J,q0 (dz l h j.1:Z)/q0 (dh l h j.1:Z) <=4*(q0 (l:Z)/q0 (h:Z)):=by
 have hP:=Dm r;have hQ:=Dm (r.trans v)
 have z:∑ j∈qu J,(1:Z)/(((j+1:V):Z)^2)<=2:=by
  cases J with
  | zero=>simp
  | succ di =>
   rw[show qu (di+1)=insert 0 (q6 1 di) by ext x;simp;omega,xk (by simp)]
   linarith[I9 di,show (1:Z)/(((0+1:V):Z)^2)=1 by norm_num]
 calc ∑ j:Fin J,log (dz l h j.1:Z)/log (dh l h j.1:Z)
     = ∑ j∈qu J,log (dz l h j:Z)/log (dh l h j:Z):=Fin.sum_univ_eq_sum_range (fun j=>log (dz l h j:Z)/log (dh l h j:Z)) J
   _ <= ∑ j∈qu J,2*(log (l:Z)/log (h:Z))*(1/(((j+1:V):Z)^2)):=by
       refine D2 fun j _=>?_;have h0:2<=dK l h j:=(hP.trans (m5 r v j)).trans (s7 r v j)
       have w:dJ l h j/((1/2)*dK l h j) =
           2*(log (l:Z)/log (h:Z))*(1/(((j+1:V):Z)^2)):=by
         dsimp[dJ,dK];rw[vA,kI];field_simp[(by positivity:((j+1:V):Z) ≠ 0),(by linarith:log (h:Z) ≠ 0)];ring
       rw[<- w]
       exact xD (by linarith[m5 r v j]) (A9 r v j).2 (by linarith)
         (by linarith[(t8 r v j).1])
   _ = 2*(log (l:Z)/log (h:Z))*∑ j∈qu J,(1:Z)/(((j+1:V):Z)^2):=(qc _ _ _).symm
   _ <= 2*(log (l:Z)/log (h:Z))*2:=by gcongr
   _ = _:=by ring
lemma I7 {P Q y:V} (hP:16<=P) (h:P<=Q) (hy:Q<=y) :
  (2:Z)^b1 P Q y<=log (y:Z)+1:=by
 let J:=b1 P Q y;have r:=F0 hP h hy;have j:=dB hP h (by omega:J-1 < J)
 have l:0 < dh P Q (J-1):=by have:=DZ hP h (J-1);have:=dI hP h (J-1);omega
 have w:dK P Q (J-1)-1<=log (y:Z):=(t8 hP h (J-1)).1.trans (dD (by exact_mod_cast l) (by exact_mod_cast j))
 have v:(2:Z)^J<=dK P Q (J-1):=by
  dsimp[dK];rw[show J-1+1=J by omega]
  calc (2:Z)^J<=log (Q:Z)^J:=dT (by norm_num) (Dm (hP.trans h)) J
    _ <= (J:Z)^(4*J+2)*log (Q:Z)^J:=E8 (by positivity) (zv (by exact_mod_cast r))
 linarith
lemma K2 {P Q:V} (r:16<=P) (z:P<=Q) {j:V} (hj:1<=j) :
  dK P Q j/dJ P Q (j-1)<=exp 4*((j+1:V):Z)^6*log (Q:Z)^2:=by
 have hP:=Dm r;have hQ:=Dm (r.trans z)
 have h:(0:Z) < j:=by exact_mod_cast hj
 have l:dJ P Q (j-1)=(j:Z)^(4*j)*log (Q:Z)^(j-1)*log (P:Z):=by
  dsimp[dJ];rw[show j-1+1=j by omega]
 rw[b7 (by rw[l];positivity),l]
 have h1:(((j+1:V):Z)/j)^j<=exp 1:=by
  have w:((j+1:V):Z)/j<=exp (1/j):=by
   rw[show ((j+1:V):Z)/j=1/(j:Z)+1 by push_cast;field_simp[h.ne'];ring]
   exact ze _
  calc (((j+1:V):Z)/j)^j<=exp (1/j)^j:=dT (by positivity) w j
    _ = exp ((j:Z)*(1/j)):=(exp_nat_mul _ j).symm
    _ = exp 1:=by rw[kS h.ne']
 have h0:((j+1:V):Z)^(4*j)<=exp 4*(j:Z)^(4*j):=by
  rw[<- b7 (xP h _),<- kv,qv 4 j,v1]
  calc ((((j+1:V):Z)/j)^j)^4<=exp 1^4:=by gcongr
    _ = exp 4:=by rw[<- exp_nat_mul];norm_num
 have v:log (Q:Z)^(j+1)=log (Q:Z)^2*log (Q:Z)^(j-1):=(by rw[<- vA];congr 1;omega);dsimp[dK]
 rw[show 4*(j+1)+2=4*j+6 by omega,vA,v]
 calc ((j+1:V):Z)^(4*j)*((j+1:V):Z)^6*(log (Q:Z)^2*log (Q:Z)^(j-1))
     <= (exp 4*(j:Z)^(4*j))*((j+1:V):Z)^6*(log (Q:Z)^2*log (Q:Z)^(j-1)):=by gcongr
   _ <= _*log (P:Z):=o3 (by positivity) (by linarith)
   _ = _:=by ring
lemma O7 {P Q y:V} (hP:16<=P) (h:P<=Q) (hy:Q<=y) :
  let J:=b1 P Q y
  log (y:Z)/(60*(2*log (log (y:Z)+2)+2)^6*log (Q:Z)^2)<=dJ P Q (J-1):=by
 intro J;have h0:=F0 hP h hy;have hQ:=Dm (hP.trans h)
 have l:(0:Z) < y:=by exact_mod_cast (by omega:0 < y)
 have w:=Dm (by omega:16<=y);have r:log (y:Z)<=dK P Q J:=(dD l (by exact_mod_cast (O8 hP h (y:=y)).le)).trans (t8 hP h J).2;have z:(J:Z)<=2*log (log (y:Z)+2):=(by have h1:(J:Z)*log 2<=log (log (y:Z)+2):=(by rw[<- zw];exact dD (by positivity) (by linarith[I7 hP h hy]));nlinarith only[h1,log_two_gt_d9,m3 J])
 have h2:exp 4<=60:=by
  rw[show (4:Z)=(4:V)*1 by norm_num,exp_nat_mul]
  calc exp 1^4<=(272/100:Z)^4:=by gcongr;linarith[exp_one_lt_d9]
    _ <= 60:=by norm_num
 have j:0 < dJ P Q (J-1):=by linarith[Dm hP,m5 hP h (J-1)]
 have v:0<=log (log (y:Z)+2):=a8 (by linarith);rw[b7 (by positivity)]
 calc log (y:Z)<=dK P Q J:=r
   _ <= exp 4*((J+1:V):Z)^6*log (Q:Z)^2*dJ P Q (J-1):=(b7 j).mp (K2 hP h h0)
   _ <= 60*(2*log (log (y:Z)+2)+2)^6*log (Q:Z)^2*dJ P Q (J-1):=by gcongr;push_cast;linarith
   _ = _:=by ring
def mα (j:V):Z:=1/6-1/(24*((j+1:V):Z))
lemma O6 (j:V) (hj:1<=j) :
  mα j-mα (j-1)=1/(24*(j:Z)*((j+1:V):Z)):=by
 dsimp[mα];rw[show j-1+1=j by omega]
 field_simp[(by exact_mod_cast (by omega:j ≠ 0):(j:Z) ≠ 0),(by positivity:((j+1:V):Z) ≠ 0)];push_cast;ring
lemma K7 (j:V):0<=2*mα j /\ 2*mα j<=1/3:=by
 dsimp[mα]
 have h:=g6 (by norm_num:(0:Z) < 24)
  (by linarith[Di (km j)]:(24:Z)<=24*((j+1:V):Z))
 exact ⟨by linarith,by linarith[show 0 < 1/(24*((j+1:V):Z)) by positivity]⟩
def m4 (P j:V):V :=
 if j=0 then ⌊(P:Z)^(1/16:Z)⌋₊ else (j+1)^2*P
lemma v4 {P:V} (hP:2^16<=P) (j:V) :
  2<=m4 P j /\ (m4 P j:Z)<=((j+1:V):Z)^2*(P:Z):=by
 dsimp[m4];split_ifs
 . refine ⟨zT (by push_cast;exact E7 (by norm_num) (by norm_num) (by exact_mod_cast hP:(2:Z)^16<=P)),?_⟩;exact (DO (by positivity)).trans (((dQ (by exact_mod_cast (by omega:1<=P)) (by norm_num)).trans (xz _).le).trans (E8 (by positivity) (zv (Di (km j)))))
 . exact ⟨by nlinarith only[zv (n:=2) (by omega:1<=j+1),show 2<=P by omega],by push_cast;rfl⟩
def D6 {q:V} (h:p6 q) (n:V):O:=(qD n:O)*h n
def Df (f:V->O) (S:Finset V) (t:Z):O:=∑ n∈S,f n*((n:O)^(-(1:O)-I*(t:O)))
def f7 (P Q H:V):Finset V:=q6 (⌊(H:Z)*log (P:Z)⌋₊) (⌊(H:Z)*log (Q:Z)⌋₊)
lemma A8 {P Q H:V} (hQ:1<=Q) {M:Z} (hM:1<=M) (h:(H:Z)*log (Q:Z)<=M) :
  ((f7 P Q H).card:Z)<=2*M:=by
 have j:((f7 P Q H).card:Z)<=(⌊(H:Z)*log (Q:Z)⌋₊:Z)+1:=by exact_mod_cast (by dsimp[f7];simp[qx]:(f7 P Q H).card<=_+1)
 linarith[DO (zk (m3 H) (a8 (Di hQ)))]
def a6 (P Q J j:V) (di:V):Prop:=∀ i:Fin J,i.1 ≠ j->∃ p∈q6 (dz P Q i.1) (dh P Q i.1),p.Prime /\ p ∣ di
instance (P Q J j:V):xu (a6 P Q J j):=fun _=>Classical.propDecidable _
def g7 (Hj H' v v':V):V:=⌈((v:Z)/(Hj:Z))/log ((⌈exp ((v':Z)/(H':Z))⌉₊:V):Z)⌉₊
lemma l1 {q:V} (h:p6 q) (n:V):‖D6 h n‖<=1:=by
 by_cases hn:n=0
 . simp[D6,hn]
 . simp only[D6,q8,xw hn,Int.cast_pow,Jo,Jn,vW,vX,wK,QA,zb];exact h.norm_le_one _
lemma K5 {q:V} (h:p6 q) (a b:V) :
  D6 h (a*b)=D6 h a*D6 h b:=by
 dsimp[D6];rw[xN,yv,jo,xV];ring
lemma p5 (S:Finset V) (hS:∀ n∈S,1<=n) (c:V->O) :
  Continuous (Df c S):=by
 refine o4 _ fun n hn=>DM.mul ?_
 have h:(n:O) ≠ 0:=by exact_mod_cast (by have:=hS n hn;omega:n ≠ 0)
 rw[show (fun t:Z=>(n:O)^(-(1:O)-I*(t:O))) =fun t:Z=>dL (x3 (n:O)*(-(1:O)-I*(t:O))) from
  funext fun _=>zI h _]
 fun_prop
lemma H3 (f:V->O) (P Q H v:V):Continuous (d4 f P Q H v):=p5 _ (fun _ hp=>(dO hp).2.1.one_le) f
lemma I3 (f:V->O) (S:V->Prop) [xu S] (P Q X H v:V) (hX:1<=X) :
  Continuous (d8 f S P Q X H v) :=
 p5 _ (fun di hm=>by
  have:=(Dl (dO hm).1).1
  have h:(0:Z) < X:=by exact_mod_cast hX
  have:1<=dp X H v:=Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  omega) _
lemma I8 {M1 M2:V} (hM:1<=M1) (j:M1<=M2) (hN:M2<=2*M1) :
  ∑ di∈q6 M1 M2,(1:Z)/((di:Z)^2)<=2/(M1:Z):=by
 have h:(0:Z) < M1:=by exact_mod_cast hM
 calc ∑ di∈q6 M1 M2,(1:Z)/((di:Z)^2)
     <= ∑ _m∈q6 M1 M2,(1:Z)/((M1:Z)^2):=D2 fun di hm=>g6 (C5 h)
         (dT h.le (by exact_mod_cast (Dl hm).1) 2)
   _ = ((q6 M1 M2).card:Z)/((M1:Z)^2):=by simp[DU]
   _ <= (2*(M1:Z))/((M1:Z)^2):=by gcongr;simp[qx];exact_mod_cast (by omega:M2+1-M1<=2*M1)
   _ = 2/(M1:Z):=by field_simp[h.ne']
lemma B4 {P Q H v:V} (hP:1<=P) (hQ:1<=Q) (hH:2<=H)
  (hv:v∈f7 P Q H) :
  log (P:Z)-1/(H:Z)<=(v:Z)/(H:Z) /\
  (v:Z)/(H:Z)<=log (Q:Z) /\
  (1/2)*(P:Z)<=exp ((v:Z)/(H:Z)) /\
  exp ((v:Z)/(H:Z))<=(Q:Z):=by
 have j:(0:Z) < P:=by exact_mod_cast hP
 have l:(0:Z) < Q:=by exact_mod_cast hQ
 have h:(0:Z) < H:=by exact_mod_cast (by omega:0 < H)
 have r:=Dl hv
 have w:log (P:Z)-1/(H:Z)<=(v:Z)/(H:Z):=by
  have h1:(H:Z)*log (P:Z)-1<=v:=by
   have:(⌊(H:Z)*log (P:Z)⌋₊:Z)<=v:=by exact_mod_cast r.1
   linarith[l4 ((H:Z)*log (P:Z))]
  have h':=s9 h1 h.le;rwa[Qz,Xx _ h.ne'] at h'
 have z:(v:Z)/(H:Z)<=log (Q:Z):=(b7 h).mpr (by linarith[(yK.mpr r.2).trans (DO (by positivity))]);refine ⟨w,z,?_,(Dv z).trans (exp_log l).le⟩
 calc (1/2)*(P:Z)=(P:Z)/2:=by ring
   _ <= (P:Z)/exp (1/(H:Z)):=g8 j.le (dE _) (G9 hH)
   _ = exp (log (P:Z)-1/(H:Z)):=by rw[exp_sub,exp_log j]
   _ <= exp ((v:Z)/(H:Z)):=Dv w
lemma H4 {P Q H v:V} (hP:2<=P) (hH:2<=H)
  (w:(de P Q H v).Nonempty) :
  let Pv:=exp ((v:Z)/(H:Z));let r:=⌈Pv⌉₊;let l:=⌊Pv*exp (1/(H:Z))⌋₊
  r<=l /\ l<=2*r /\ ∀ p∈de P Q H v,r<=p /\ p<=l:=by
 intro Pv r l;obtain ⟨p0,h⟩:=w
 have j:∀ p∈de P Q H v,r<=p /\ p<=l:=fun p hp=>by
  have hb:=dM hP (by omega) hp;exact ⟨Nat.ceil_le.mpr hb.1,zT hb.2.le⟩
 refine ⟨(j p0 h).1.trans (j p0 h).2,?_,j⟩;have z:(l:Z)<=2*(r:Z):=(DO (by positivity)).trans ((dY (G9 hH) (dE _).le).trans (by linarith only [f1 Pv]));exact_mod_cast z
lemma G5 {X:V} (hX:1<=X) (H v:V) :
  let M1:=dp X H v;let M2:=dt X H v;let Pv:=exp ((v:Z)/(H:Z))
  1<=M1 /\ (X:Z)/Pv<=(M1:Z) /\ (M2:Z)<=2*(X:Z)/Pv /\ M2<=2*M1:=by
 intro M1 M2 Pv
 have h:(0:Z) < X:=by exact_mod_cast hX
 have l:(X:Z)/Pv<=M1:=f1 _;have j:(M2:Z)<=2*(X:Z)/Pv:=DO (by positivity);refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne',l,j,?_⟩;exact_mod_cast (by linarith[show 2*(X:Z)/Pv=2*((X:Z)/Pv) by ring]:(M2:Z)<=2*M1)
lemma G4 {q:V} (h:p6 q) (S:V->Prop) [xu S]
  (P Q X H v:V) :
  ∃ aR:V->O,(∀ di,‖aR di‖<=1) /\ ∀ t,d8 (D6 h) S P Q X H v t=Df aR (q6 (dp X H v) (dt X H v)) t:=by
 refine ⟨fun di=>if S di then D6 h di/((d7 P Q di+1:V):O) else 0,fun di=>?_,fun t=>?_⟩
 .
  dsimp only;split_ifs
  . rw[xm,zo];exact (zR (by positivity)).mpr ((l1 h di).trans (by exact_mod_cast (by omega:1<=d7 P Q di+1)))
  . simp
 . dsimp[d8,Df];rw[qG];exact e9 fun _ _=>by split_ifs <;> simp
lemma J4 {q:V} (χ:p6 q)
  {P Q J X j:V} {T:Z}
  (hP:16<=P) (h6:P<=Q) (hd:j < J) (he:dh P Q j<=X)
  {Hj:V} (hf:1<=Hj) (hT:1<=T) :
  let Pj:=dz P Q j;let Qj:=dh P Q j
  ∫ t in (-T)..T,‖Df (D6 χ) ((q6 X (2*X)).filter (dF P Q J)) t-∑ v∈f7 Pj Qj Hj,d4 (D6 χ) Pj Qj Hj v t*d8 (D6 χ) (a6 P Q J j) Pj Qj X Hj v t‖^2 <=40000*(T/(X:Z)+1)*(1/(Hj:Z)+1/(Pj:Z)+1/(X:Z)):=by
 intro Pj Qj;have ha:16<=Pj:=hP.trans (DZ hP h6 j);have h7:Pj<=Qj:=dI hP h6 j
 have h4:∀ p di,p.Prime->Pj<=p->p<=Qj->1<=di->(dF P Q J (p*di) ↔ a6 P Q J j di):=fun p di h0 h9 h8 _=>⟨fun h i h3=>by
   obtain ⟨r,z,w,h5⟩:=h i;rcases w.dvd_mul.mp h5 with h1 | h2
   .
    exact False.elim (Zi.mp (K6 hP h6 h3) z
     ((kh w h0).mp h1 ▸ l2 ⟨h9,h8⟩))
   . exact ⟨r,z,w,h2⟩,
  fun h i=>by
   by_cases h3:i.1=j
   . exact ⟨p,h3 ▸ l2 ⟨h9,h8⟩,h0,vj p di⟩
   . obtain ⟨r,z,w,h5⟩:=h i h3;exact ⟨r,z,w,wp h5 p⟩⟩
 have l:=l7 (by omega:2<=Pj) h7 he hf hT (D6 χ)
  (l1 χ) (fun p di _ _ _ _=>K5 χ p di) (dF P Q J) (a6 P Q J j) h4
 have hg:((q6 X (2*X)).filter (fun n=>dF P Q J n /\ d7 Pj Qj n=0))=∅:=by
  rw[eq_empty_iff_forall_notMem];intro n hn;simp only[q5,qb] at hn;obtain ⟨p,hc,h0,hb⟩:=hn.2.1 ⟨j,hd⟩
  have:0 < d7 Pj Qj n:=List.length_pos_of_mem (by
   rw[List.mem_filter,kz (by omega),vc]
   exact ⟨⟨h0,hb⟩,Dl hc⟩)
  omega
 dsimp only at l;rw[hg,XZ,vU,zero_div,xL] at l;exact l
lemma L5 {l:V} (hℓ:1<=l) :
  ((2*l)!:Z)*(12:Z)^l<=exp (2*(l:Z)*log (24*(l:Z))):=by
 have j:((2*l)!:Z)<=(2*(l:Z))^(2*l):=by exact_mod_cast Nat.factorial_le_pow (2*l)
 have h:(12:Z)^l<=(12:Z)^(2*l):=s5 (by norm_num) (by omega)
 calc ((2*l)!:Z)*(12:Z)^l
     <= (2*(l:Z))^(2*l)*(12:Z)^(2*l):=by gcongr
   _ = (24*(l:Z))^(2*l):=by rw[<- zM];congr 1;ring
   _ = exp (2*(l:Z)*log (24*(l:Z))):=by rw[<- exp_log (xP (by positivity:0 < 24*(l:Z)) (2*l)),zw];congr 1;push_cast;ring
lemma G8 (a b:O):‖a‖^2<=2*‖a-b‖^2+2*‖b‖^2:=by
 have h:‖a‖<=‖a-b‖+‖b‖:=by simpa using qU (a-b) b
 nlinarith only[(xg (n6 _) (by positivity)).mpr h,Dr (‖a-b‖-‖b‖)]
lemma G7 {h:Type*} (s:Finset h) (a b:h->O) :
  ‖∑ v∈s,a v*b v‖^2<=(s.card:Z)*∑ v∈s,‖a v‖^2*‖b v‖^2:=by
 refine ((dT (n6 _) (qe s _) 2).trans (by
  simpa using sq_sum_le_card_mul_sum_sq (s:=s) (f:=fun v=>‖a v*b v‖))).trans_eq ?_
 congr 1;exact e9 fun _ _=>by rw[zM]
lemma F5 {h:Type*} (s:Finset h) {f:h->Z->Z}
  (hf:∀ i∈s,Continuous (f i)) (a b:Z) :
  ∫ t in a..b,∑ i∈s,f i t=∑ i∈s,∫ t in a..b,f i t :=
 qA fun i hi=>(hf i hi).intervalIntegrable a b
lemma N9 {h α:Type*} [DecidableEq α] [DecidableEq h] (s:Finset h) (t:h->Finset α)
  {f:α->Z} (hf:∀ x,0<=f x):∑ x∈s.biUnion t,f x<=∑ i∈s,∑ x∈t i,f x:=by
 induction s using vx with
 | empty=>simp
 | insert a s ha ih =>
  rw[biUnion_insert,xk ha];have l:=Qv (s₁:=t a) (s₂:=s.biUnion t) (f:=f);have j:0<=∑ x∈t a ∩ s.biUnion t,f x:=z7 fun x _=>hf x;linarith
lemma dj (k:V) {c:Z} (hc:0 < c) :
  jH (fun x:Z=>(q0 x)^k/x^c) xG (nhds 0):=by
 let a:Z:=c/(2*((k+1:V):Z))
 have w:0 < a:=by positivity
 refine squeeze_zero' (eventually_atTop.mpr ⟨1,fun x hx=>zQ (vD (a8 hx) k) (by positivity)⟩)
  (eventually_atTop.mpr ⟨1,fun x hx=>?_⟩)
  (by simpa only [jq] using (tendsto_rpow_neg_atTop (by linarith:0 < c/2)).const_mul ((1/a)^k))
 have h:0 < x:=by linarith
 have j:log x<=(1/a)*x^a:=by
  have l:a*log x<=exp (a*log x):=by linarith[ze (a*log x)]
  rw[qv,<- qC h] at l;rw[yH,DN w];linarith
 have v:log x^k<=(1/a)^k*x^(c/2):=by
  have l:=dT (a8 hx) j k;rw[zM,<- l9 (x^a),<- g5 h.le] at l
  have r:a*(k:Z)<=c/2:=by
   dsimp[a];rw[J5,qo (by positivity) (by norm_num)]
   nlinarith only[hc,show (k:Z)<=(k+1:V) by exact_mod_cast (by omega:k<=k+1)]
  exact l.trans (dY (dQ hx r) (by positivity))
 calc log x^k/x^c<=((1/a)^k*x^(c/2))/x^c:=by gcongr
   _ = (1/a)^k*(x^(c/2)*x^(-c)):=by rw[u7 h.le];ring
   _ = (1/a)^k*x^(-(c/2)):=by rw[<- e2 h];congr 2;ring
lemma N8 :
  jH (fun X:Z=>(sqrt (log X)+2)/log X) xG (nhds 0):=by
 have hs:jH (fun u:Z=>sqrt u/u) xG (nhds 0):=(tendsto_rpow_neg_atTop (by norm_num:(0:Z) < 1/2)).congr' (eventually_atTop.mpr ⟨1,fun u hu=>by
   dsimp only;symm;rw[xo,DU,<- jM,<- e2 (by linarith)];congr 1;norm_num⟩)
 have j:jH (fun u:Z=>2/u) xG (nhds 0):=(by simpa[DU] using (tendsto_inv_atTop_zero (𝕜:=Z)).const_mul (2:Z));have h:=hs.add j;rw[xL] at h
 exact (h.comp tendsto_log_atTop).congr fun _=>by dsimp only[vq];ring
lemma L2 (g:Z->Z) (hg:Continuous g) {T:Z} (hT:1<=T) :
  let K:V:=⌈T⌉₊
  ∫ t in (-T)..T,g t =∑ k∈q6 (-(K:Y_)) ((K:Y_)-1),∫ t in (max (-T) (k:Z))..(min T ((k+1:Y_):Z)),g t:=by
 intro K;have l:T<=K:=f1 T
 have v:(K:Z)-1 < T:=by linarith[B3 (by linarith:0<=T)]
 let f:V->Z:=fun n=>max (-T) (min T ((-(K:Y_)+(n:Y_):Y_):Z))
 have j:∀ di,∫ t in (f 0)..(f di),g t=∑ i∈qu di,∫ t in (f i)..(f (i+1)),g t:=fun di=>by
  induction di with
  | zero=>simp
  | succ r ih=>rw[kp,<- ih,i7
    (n7 hg) (n7 hg)]
 have h:=j (2*K)
 rw[show f 0=-T by dsimp[f];push_cast;rw[xL,vH (by linarith),kV (by linarith)],show f (2*K)=T by dsimp[f];push_cast;rw[show -(K:Z)+2*K=K by ring,Qk l,kx (by linarith)]] at h
 rw[h]
 refine j3 (fun i:V=>-(K:Y_)+i) (fun k:Y_=>(k+K).toNat)
  (fun _ hi=>by simp only[qV,qb] at *;omega)
  (fun _ hk=>by simp only[qV,qb] at *;omega)
  (fun _ hi=>by simp only[qV] at *;omega)
  (fun _ hk=>by simp only[qb] at *;omega) fun i hi=>?_
 rw[qV] at hi
 have z:f i=max (-T) ((-(K:Y_)+(i:Y_):Y_):Z):=by
  dsimp[f];rw[vH];push_cast
  linarith[show (i:Z)+1<=2*K by exact_mod_cast (by omega:i+1<=2*K)]
 have w:f (i+1)=min T (((-(K:Y_)+(i:Y_)+1:Y_):Z)):=by
  dsimp[f];push_cast
  rw[show -(K:Z)+((i:Z)+1)=-(K:Z)+i+1 by ring,kx (vV (by linarith) (by linarith[m3 i]))]
 rw[z,w]
open Classical in
lemma P3 {T eps_s:Z} (hT:1<=T) (ha:0 < eps_s)
  {g B h:Z->Z} (hg:Continuous g) (hB:Continuous B) (hh:Continuous h)
  (h0:∀ t,0<=h t) (U:Set Z)
  (ho:∀ t∈xa (-T) T,g t<=B t+if t∈U then h t else 0) :
  ∃ Ue Uo:Finset Z,(∀ t∈Ue,t∈U /\ |t|<=T) /\ (∀ t1∈Ue,∀ t2∈Ue,t1 ≠ t2->1<=|t1-t2|) /\ (∀ t∈Uo,t∈U /\ |t|<=T) /\ (∀ t1∈Uo,∀ t2∈Uo,t1 ≠ t2->1<=|t1-t2|) /\ ∫ t in (-T)..T,g t <=(∫ t in (-T)..T,B t)+(∑ t∈Ue,h t)+(∑ t∈Uo,h t)+(2*T+2)*eps_s:=by
 let K:V:=⌈T⌉₊;have ku:T<=K:=f1 T
 have ka:(K:Z)-1 < T:=by linarith[B3 (by linarith:0<=T)]
 let a:Y_->Z:=fun k=>max (-T) (k:Z);let b:Y_->Z:=fun k=>min T ((k+1:Y_):Z);let w:=q6 (-(K:Y_)) ((K:Y_)-1);let j:=w.filter fun k=>(U ∩ xa (a k) (b k)).Nonempty
 have hj:∀ k∈j,∃ t∈U ∩ xa (a k) (b k),∀ u∈U ∩ xa (a k) (b k),h u<=h t+eps_s:=fun k hk=>by
  have hb:BddAbove (h '' (U ∩ xa (a k) (b k))):=(isCompact_Icc.image hh).bddAbove.mono (Set.image_mono Set.inter_subset_right)
  obtain ⟨_,⟨t,ht,rfl⟩,hy⟩:=(lt_csSup_iff hb ((dO hk).2.image h)).mp
   (by linarith:sSup (h '' (U ∩ xa (a k) (b k)))-eps_s < sSup _)
  exact ⟨t,ht,fun u hu=>by linarith[le_csSup hb (Set.mem_image_of_mem h hu)]⟩
 let z:Y_->Z:=fun k=>if hk:k∈j then (hj k hk).choose else 0
 have hi:∀ k (hk:k∈j),z k∈U ∩ xa (a k) (b k):=fun k hk=>by
  dsimp[z];rw[QD hk];exact (hj k hk).choose_spec.1
 have hr:∀ k (hk:k∈j),∀ u∈U ∩ xa (a k) (b k),h u<=h (z k)+eps_s:=fun k hk=>by
  dsimp[z];rw[QD hk];exact (hj k hk).choose_spec.2
 have h8:∀ k1∈j,∀ k2∈j,k1 ≠ k2->(Even k1 ↔ Even k2)->1<=|z k1-z k2|:=by
  intro k1 v k2 l h6 h9;have h1:=(hi k1 v).2;have h2:=(hi k2 l).2;have vw:(k1:Z)<=z k1:=(qs _ _).trans h1.1
  have g1:z k1<=(k1:Z)+1:=by simpa using h1.2.trans (xn _ _)
  have vd:(k2:Z)<=z k2:=(qs _ _).trans h2.1
  have vi:z k2<=(k2:Z)+1:=by simpa using h2.2.trans (xn _ _)
  have hd:k1+2<=k2 \/ k2+2<=k1:=by
   rcases Int.even_or_odd k1 with ⟨r,rfl⟩ | ⟨r,rfl⟩
   . rcases h9.mp ⟨r,rfl⟩ with ⟨s,rfl⟩;omega
   . rcases Int.not_even_iff_odd.mp (fun he=>Int.not_even_iff_odd.mpr ⟨r,rfl⟩ (h9.mpr he)) with ⟨s,rfl⟩;omega
  rcases hd with hw | hx
  .
   have:(k1:Z)+2<=k2:=by exact_mod_cast hw
   rw[yW,qz (by linarith)];linarith
  .
   have:(k2:Z)+2<=k1:=by exact_mod_cast hx
   rw[qz (by linarith)];linarith
 have hp:∀ (P:Y_->Prop) [xu P],(∀ k1 k2,P k1->P k2->(Even k1 ↔ Even k2)) ->
   let S:=(j.filter P).image z
   (∀ t∈S,t∈U /\ |t|<=T) /\
   (∀ t1∈S,∀ t2∈S,t1 ≠ t2->1<=|t1-t2|) /\
   ∑ t∈S,h t=∑ k∈j.filter P,h (z k):=fun P _ hP=>by
  refine ⟨fun t ht=>by
   rcases wG.mp ht with ⟨k,hk,rfl⟩;have hm:=hi k (dO hk).1
   exact ⟨hm.1,abs_le.mpr ⟨(qt _ _).trans hm.2.1,hm.2.2.trans (xM _ _)⟩⟩,
  fun t1 hf t2 hc h6=>by
   rcases wG.mp hf with ⟨k1,v,rfl⟩;rcases wG.mp hc with ⟨k2,l,rfl⟩
   exact h8 k1 (dO v).1 k2 (dO l).1 (fun e=>h6 (e ▸ rfl))
    (hP _ _ (dO v).2 (dO l).2),
  kw fun k1 v k2 l hz=>by
   by_contra h6
   have:=h8 k1 (dO v).1 k2 (dO l).1 h6
    (hP _ _ (dO v).2 (dO l).2)
   rw[hz,Xl,Xs] at this;linarith⟩
 have hE:=hp Even fun _ _ h4 h3=>iff_of_true h4 h3;have hO:=hp (fun k=>¬ Even k) fun _ _ h4 h3=>iff_of_false h4 h3;refine ⟨_,_,hE.1,hE.2.1,hO.1,hO.2.1,?_⟩;rw[L2 g hg hT,L2 B hB hT,hE.2.2,hO.2.2]
 have hv:∀ k∈w,∫ t in (a k)..(b k),g t<=(∫ t in (a k)..(b k),B t)+if k∈j then h (z k)+eps_s else 0:=fun k hk=>by
  rw[qb] at hk
  have ks:-(K:Z)<=k:=by exact_mod_cast hk.1
  have kb:(k:Z)<=K-1:=by exact_mod_cast hk.2
  have hq:a k<=b k:=max_le (vV (by linarith) (by push_cast;linarith)) (vV (by linarith) (by push_cast;linarith))
  have hn:b k-a k<=1:=by linarith[xn T ((k+1:Y_):Z),qs (-T) (k:Z),show ((k+1:Y_):Z)=k+1 by push_cast;rfl]
  by_cases hkp:k∈j
  .
   rw[zP hkp]
   have hm:=v5 hq (n7 hg)
    ((hB.add (DM (y:=h (z k)+eps_s))).intervalIntegrable (μ:=volume) _ _) fun t ht=>by
     dsimp only[Pi.add_apply];have h1:=ho t ⟨(qt _ _).trans ht.1,ht.2.trans (xM _ _)⟩;by_cases h5:t∈U
     . rw[zP h5] at h1;linarith[hr k hkp t ⟨h5,ht⟩]
     . rw[zi h5,xL] at h1;linarith[h0 (z k)]
   simp only[Pi.add_apply] at hm;rw[y4 (n7 hB) w1,I2,jK] at hm;nlinarith only[hm,hn,h0 (z k),ha]
  .
   rw[zi hkp,xL]
   exact v5 hq (n7 hg) (n7 hB) fun t ht=>by
    have hl:t ∉ U:=fun h5=>hkp (u9 ⟨l2 hk,⟨t,h5,ht⟩⟩)
    simpa[hl] using ho t ⟨(qt _ _).trans ht.1,ht.2.trans (xM _ _)⟩
 have h7:=D2 hv
 rw[qH,<- qG,show w.filter (fun k=>k∈j)=j by ext;simp[j],qH,<- qY j Even (fun k=>h (z k)),qJ,qj] at h7
 have k0:(j.card:Z)<=2*T+2:=by
  have h1:j.card<=2*K:=(t0 (xi _ _)).trans (by dsimp[w];simp[Jp];omega)
  have h2:(j.card:Z)<=2*K:=by exact_mod_cast h1
  linarith
 dsimp only[w,a,b,K] at h7
 have:=DE k0 ha.le
 linarith
def p4 {q:V} (j:p6 q) (P Q J X:V) (t:Z):Z :=
 let h:=m4 P 0;let l:=f7 P Q h
 2*‖Df (D6 j) ((q6 X (2*X)).filter (dF P Q J)) t-∑ v∈l,d4 (D6 j) P Q h v t*d8 (D6 j) (a6 P Q J 0) P Q X h v t‖^2 +
 2*(l.card:Z)*∑ v∈l,exp ((v:Z)/h)^(-1/4:Z)*‖d8 (D6 j) (a6 P Q J 0) P Q X h v t‖^2
def a7 {q:V} (l:p6 q) (P Q J X j:V) (t:Z):Z :=
 let w:=dz P Q j;let r:=dh P Q j;let h:=m4 P j;let P':=dz P Q (j-1);let Q':=dh P Q (j-1);let H':=m4 P (j-1);let z:=f7 w r h;let V':=f7 P' Q' H'
 2*‖Df (D6 l) ((q6 X (2*X)).filter (dF P Q J)) t-∑ v∈z,d4 (D6 l) w r h v t*d8 (D6 l) (a6 P Q J j) w r X h v t‖^2 +
 2*(z.card:Z)*∑ v∈z,∑ v'∈V',exp ((v:Z)/h)^(-2*mα j)*exp ((v':Z)/H')^(2*mα (j-1)*(g7 h H' v v':Z))*‖d4 (D6 l) P' Q' H' v' t^g7 h H' v v'*d8 (D6 l) (a6 P Q J j) w r X h v t‖^2
def s6 {q:V} (w:p6 q) (P Q j:V):Set Z :=
 let r:=dz P Q j;let l:=dh P Q j;let h:=m4 P j
 {t:Z | ∃ v∈f7 r l h,exp ((v:Z)/h)^(-mα j) < ‖d4 (D6 w) r l h v t‖}
lemma M4 {q:V} (χ:p6 q)
  {P1 Q1 J X:V} {T:Z}
  (hP:2^16<=P1) (z:P1<=Q1) (hJ:1<=J) (h8:Q1<=X) (hT:1<=T) :
  Continuous (p4 χ P1 Q1 J X) /\
  ∫ t in (-T)..T,p4 χ P1 Q1 J X t <=5*10^5*(T*(Q1:Z)/X+1)*((P1:Z)^(-1/16:Z)+log (Q1:Z)^2*(P1:Z)^(-1/8:Z)):=by
 let f:=D6 χ;let h:=m4 P1 0;let j:=f7 P1 Q1 h;let R:=d8 f (a6 P1 Q1 J 0) P1 Q1 X h
 have hc:16<=P1:=by omega
 have l:(0:Z) < P1:=DD (by omega);have hy:(0:Z) < Q1:=DD (by omega);have hi:(0:Z) < X:=DD (by omega);have hb:=(v4 hP 0).1
 have ha:(2:Z)<=h:=by exact_mod_cast hb
 have h9:(h:Z)<=(P1:Z)^(1/16:Z):=by dsimp[h,m4];exact DO (by positivity)
 have hp:(1/2)*(P1:Z)^(1/16:Z)<=h:=(by dsimp[h,m4] at ha ⊢;linarith[l4 ((P1:Z)^(1/16:Z))])
 have hg:=p5 ((q6 X (2*X)).filter (dF P1 Q1 J))
  (fun n hn=>by have:=(Dl (dO hn).1).1;omega) f
 have w:=fun v=>I3 f (a6 P1 Q1 J 0) P1 Q1 X h v (by omega);have h7:Continuous fun t=>2*‖Df f ((q6 X (2*X)).filter (dF P1 Q1 J)) t-∑ v∈j,d4 f P1 Q1 h v t*R v t‖^2:=DM.mul ((hg.sub (o4 j fun v _=>(H3 f P1 Q1 h v).mul (w v))).norm.pow 2);have h6:Continuous fun t=>2*(j.card:Z)*∑ v∈j,exp ((v:Z)/h)^(-1/4:Z)*‖R v t‖^2:=DM.mul (o4 j fun v _=>DM.mul ((w v).norm.pow 2));refine ⟨h7.add h6,?_⟩;dsimp only[p4];rw[y4 (n7 h7) (n7 h6)]
 have ho:∫ t in (-T)..T,2*‖Df f ((q6 X (2*X)).filter (dF P1 Q1 J)) t-∑ v∈j,d4 f P1 Q1 h v t*R v t‖^2 <=320000*(T*(Q1:Z)/X+1)*(P1:Z)^(-1/16:Z):=by
  rw[r7];have h4:=J4 χ hc z (by omega:0 < J) h8 (by omega:1<=h) hT;simp only[dz,dh,↓kU] at h4
  have hw:1/(h:Z)<=2*(P1:Z)^(-1/16:Z):=by
   rw[yn,u7 l.le,<- zL,show 2*(1/(P1:Z)^(1/16:Z))=1/((1/2)*(P1:Z)^(1/16:Z)) by ring]
   exact g6 (by positivity) hp
  have he:1/(P1:Z)<=(P1:Z)^(-1/16:Z):=(by rw[zL,<- jM,yn];exact dQ (Di (by omega)) (by norm_num));have hu:=(g6 l (by exact_mod_cast (z.trans h8):(P1:Z)<=X)).trans he
  have hr:T/(X:Z)+1<=T*Q1/X+1:=by gcongr;exact o3 (by linarith) (Di (by omega))
  calc 2*_<=2*(40000*(T/(X:Z)+1)*(1/h+1/P1+1/X)):=by gcongr
    _ <= 2*(40000*(T*Q1/X+1)*(4*(P1:Z)^(-1/16:Z))):=by gcongr;linarith
    _ = _:=by ring
 have r:=Dm (hc.trans z)
 have hx:=A8 (P:=P1) (Q:=Q1) (H:=h) (by omega)
  (by nlinarith only[h9,ha,r]) (DE h9 (by linarith))
 have hk:∀ v∈j,exp ((v:Z)/h)^(-1/4:Z)*∫ t in (-T)..T,‖R v t‖^2 <=400*(T*(Q1:Z)/X+1)*(P1:Z)^(-1/4:Z):=fun v hv=>by
  have ⟨_,_,hvl,hvh⟩:=B4 (by omega) (by omega) hb hv
  set M1:=dp X h v;set M2:=dt X h v
  have hj:∫ t in (-T)..T,‖R v t‖^2<=200*(T*(Q1:Z)/X+1):=by
   by_cases hE:M2 < M1
   .
    have h0:∀ t,R v t=0:=fun t=>by simp[R,d8,js (show ¬ dp X h v<=dt X h v by omega)]
    simp only[h0,wC,sq,jq,vg];positivity
   push Not at hE
   have ⟨hM1,hMg,_,hN2⟩:=G5 (by omega:1<=X) h v;obtain ⟨aR,hh,h5⟩:=G4 χ (a6 P1 Q1 J 0) P1 Q1 X h v;dsimp only[R,f];simp_rw [h5]
   have ht:=(D2 fun di (_:di∈q6 M1 M2)=>s9
    (by nlinarith only[hh di,n6 (aR di)]:‖aR di‖^2<=1) (Dr (di:Z))).trans (I8 hM1 hE hN2)
   have hf:1/(M1:Z)<=(Q1:Z)/X:=by
    rw[show (Q1:Z)/X=1/((X:Z)/Q1) by rw[one_div_div]]
    exact g6 (by positivity) ((g8 hi.le (dE _) hvh).trans hMg)
   have hl:(M2:Z)/M1<=2:=(b7 (DD hM1)).mpr (by exact_mod_cast hN2)
   calc _ <= (4*T+24*M2)*(2/M1):=(e1 hM1 hE (by linarith) aR).trans (by gcongr)
     _ = 8*T*(1/M1)+48*((M2:Z)/M1):=by ring
     _ <= 8*T*((Q1:Z)/X)+48*2:=by nlinarith only[hf,hl,hT]
     _ <= 200*(T*Q1/X+1):=by nlinarith only[show 0<=T*(Q1:Z)/X by positivity,show 8*T*((Q1:Z)/X)=8*(T*Q1/X) by ring]
  have hd:exp ((v:Z)/h)^(-1/4:Z)<=2*(P1:Z)^(-1/4:Z):=(by have h1:=qX (by positivity) hvl (by norm_num:(-1/4:Z)<=0);rw[mul_rpow (by norm_num) l.le] at h1;have h2:(1/2:Z)^(-1/4:Z)<=2:=(by rw[zL,inv_rpow (by norm_num),yn,u7 (by norm_num),inv_inv];exact (dQ (by norm_num) (by norm_num:(1:Z)/4<=1)).trans (by simp));exact h1.trans (by gcongr))
  calc _ <= (2*(P1:Z)^(-1/4:Z))*(200*(T*Q1/X+1)):=f0 hd hj (C7 (by linarith) fun _ _=>Dr _) (by positivity)
    _ = _:=by ring
 have hm:∫ t in (-T)..T,2*(j.card:Z)*∑ v∈j,exp ((v:Z)/h)^(-1/4:Z)*‖R v t‖^2 <=3200*(T*(Q1:Z)/X+1)*(log (Q1:Z)^2*(P1:Z)^(-1/8:Z)):=by
  rw[r7,F5 (f:=fun v t=>exp ((v:Z)/h)^(-1/4:Z)*‖R v t‖^2) j fun v _=>DM.mul ((w v).norm.pow 2)]
  simp_rw [r7]
  have hq:=(D2 hk).trans (by rw[qJ,qj]);have h3:((P1:Z)^(1/16:Z))^2*(P1:Z)^(-1/4:Z)=(P1:Z)^(-1/8:Z):=(by rw[<- l9,<- g5 l.le,<- e2 l];congr 1;norm_num)
  calc 2*(j.card:Z)*_<=2*(j.card:Z)*((j.card:Z)*(400*(T*Q1/X+1)*(P1:Z)^(-1/4:Z))):=by gcongr
    _ = 800*(T*Q1/X+1)*((j.card:Z)^2*(P1:Z)^(-1/4:Z)):=by ring
    _ <= 800*(T*Q1/X+1)*((2*((P1:Z)^(1/16:Z)*log (Q1:Z)))^2*(P1:Z)^(-1/4:Z)):=by gcongr
    _ = 3200*(T*Q1/X+1)*(log (Q1:Z)^2*(((P1:Z)^(1/16:Z))^2*(P1:Z)^(-1/4:Z))):=by ring
    _ = _:=by rw[h3]
 exact (qL ho hm).trans (by rw[<- vC];ring_nf;positivity)
lemma O1 {j:V} (hj:2<=j):((j+1:V):Z)^3<=(j:Z)^(4*j):=by
 have h:(j+1)^3<=j^(4*j):=by
  induction j,hj using zY with
  | base=>norm_num
  | succ k hk ih =>
   have v:(k+2)^3<=4*(k+1)^3:=by
    have l:4<=k*k:=by nlinarith only[hk]
    nlinarith only[l,hk,show (k+2)^3=k*k*k+6*k*k+12*k+8 by ring,show 4*(k+1)^3=4*k*k*k+12*k*k+12*k+4 by ring]
   have r:4<=(k+1)^4:=x5 (by norm_num) (wj (by omega:2<=k+1) 4)
   calc (k+2)^3<=4*(k+1)^3:=v
     _ <= (k+1)^4*(k+1)^(4*k):=vJ r (ih.trans (wj (by omega) _))
     _ = (k+1)^(4*(k+1)):=by rw[<- vA];congr 1;omega
 exact_mod_cast h
set_option maxHeartbeats 800000 in
lemma M3 {q:V} (χ:p6 q)
  {P1 Q J X j:V} {T:Z}
  (hP:2^16<=P1) (h5:P1<=Q)
  (hu:10^5*(1+log (log (Q:Z)))<=log (P1:Z))
  (fu:2*log (P1:Z)<=log (Q:Z))
  (hr:1<=j) (fb:j < J) (gm:dh P1 Q j<=X) (hT:1<=T) :
  Continuous (a7 χ P1 Q J X j) /\
  ∫ t in (-T)..T,a7 χ P1 Q J X j t<=250000*(T/(X:Z)+1)/(((j+1:V):Z)^2*P1):=by
 let f:=D6 χ;let Pj:=dz P1 Q j;let Qj:=dh P1 Q j;let Hj:=m4 P1 j;let P':=dz P1 Q (j-1);let Q':=dh P1 Q (j-1);let H':=m4 P1 (j-1);let Vj:=f7 Pj Qj Hj;let V':=f7 P' Q' H';let Rj:=d8 f (a6 P1 Q J j) Pj Qj X Hj;let hc:=d4 f P' Q' H';let ha:=dJ P1 Q j;let h7:=dK P1 Q j;let LP':=dJ P1 Q (j-1);let LQ':=dK P1 Q (j-1);let h:Z:=(j+1:V);let D:Z:=h^2*P1;let lP:=log (P1:Z);let lQ:=log (Q:Z);let h8:=log lQ;let E0:=100*h^4*lP
 have z:16<=P1:=by omega
 have hh:=Dm z;have vd:=Dm (z.trans h5);have h9:0<=h8:=a8 (by linarith)
 have h6:10^5<=lP:=by linarith
 have hd:2*10^5<=lQ:=by linarith
 have go:(0:Z) < P1:=DD (by omega);have gu:=z.trans (DZ z h5 j);have gv:=z.trans (DZ z h5 (j-1));have g2:=dI z h5 j;have hPQ':=dI z h5 (j-1);have ba:(0:Z) < X:=DD (by omega)
 have hx:(Hj:Z)=D:=by rw[show Hj=(j+1)^2*P1 by dsimp[Hj,m4];rw[zi (by omega)]];dsimp[D,h];push_cast;ring
 have gc:=(v4 hP j).1;have hy:=(v4 hP (j-1)).1;have ho:(H':Z)<=D:=(v4 hP (j-1)).2.trans (by dsimp[D,h];gcongr;omega);have gb:(0:Z) < Hj:=DD (by omega);have gd:(0:Z) < H':=DD (by omega);have w:(1:Z)<=h:=Di (km j)
 have fc:=p5 ((q6 X (2*X)).filter (dF P1 Q J))
  (fun n hn=>by have:=(Dl (dO hn).1).1;omega) f
 have gi:=fun v=>I3 f (a6 P1 Q J j) Pj Qj X Hj v (by omega);have gk:Continuous fun t=>2*‖Df f ((q6 X (2*X)).filter (dF P1 Q J)) t-∑ v∈Vj,d4 f Pj Qj Hj v t*Rj v t‖^2:=DM.mul ((fc.sub (o4 Vj fun v _=>(H3 f Pj Qj Hj v).mul (gi v))).norm.pow 2);let W (v v':V) (t:Z):=exp ((v:Z)/Hj)^(-2*mα j)*exp ((v':Z)/H')^(2*mα (j-1)*(g7 Hj H' v v':Z))*‖hc v' t^g7 Hj H' v v'*Rj v t‖^2;have ka:∀ v v':V,Continuous (W v v'):=fun v v' =>DM.mul ((((H3 f P' Q' H' v').pow _).mul (gi v)).norm.pow 2);have gj:Continuous fun t=>2*(Vj.card:Z)*∑ v∈Vj,∑ v'∈V',W v v' t:=DM.mul (o4 Vj fun v _=>o4 V' fun v' _=>ka v v');refine ⟨gk.add gj,?_⟩;dsimp only[a7];rw[y4 (n7 gk) (n7 gj)]
 have hb:D<=Pj:=by
  have h4:(4:Z)*h<=h^(4*(j+1)):=by
   have hi:2<=j+1:=by omega
   dsimp[h];exact_mod_cast (by nlinarith only[hi,show 4<=(j+1)^2 by nlinarith only[hi]]:4*(j+1)<=(j+1)^3).trans (xq (by omega) (by omega))
  have hQ:(2:Z)<=lQ^j:=vd.trans (by simpa using s5 (by linarith) hr)
  have be:2*h+lP+1<=ha:=by nlinarith only[show 4*h*2*lP<=ha by dsimp[ha,dJ];gcongr,hh,w]
  refine (yy (by positivity) (DD (by omega))).mp ?_;rw[log_mul (by positivity) go.ne',zw];push_cast;linarith[z3 (by positivity:0 < h),(A9 z h5 j).1]
 have fp:∫ t in (-T)..T,2*‖Df f ((q6 X (2*X)).filter (dF P1 Q J)) t-∑ v∈Vj,d4 f Pj Qj Hj v t*Rj v t‖^2<=240000*(T/(X:Z)+1)/D:=by
  rw[r7];have fr:=J4 χ z h5 fb gm (by omega:1<=Hj) hT;have h2:=g6 (by positivity) hb;have h3:=g6 (by positivity) (hb.trans (by exact_mod_cast (g2.trans gm):(Pj:Z)<=X))
  calc 2*_<=2*(40000*(T/(X:Z)+1)*(1/Hj+1/Pj+1/X)):=by gcongr
    _ <= 2*(40000*(T/(X:Z)+1)*(3/D)):=by gcongr;rw[hx];linarith[show 3/D=1/D+1/D+1/D by ring]
    _ = _:=by ring
 have fo:∫ t in (-T)..T,2*(Vj.card:Z)*∑ v∈Vj,∑ v'∈V',W v v' t<=10000*(T/(X:Z)+1)/D:=by
  rw[r7,F5 Vj fun v _=>o4 _ fun v' _=>ka v v']
  have fk:2<=h7:=by linarith[m5 z h5 j,s7 z h5 j]
  have hz:1<=D*h7:=by nlinarith only[Qg (zv (n:=2) w) (Di (by omega):(1:Z)<=P1),fk]
  have fj:LQ'<=h7:=by
   have:=K9 z h5 (j-1);rw[show j-1+1=j by omega] at this
   linarith[s7 z h5 j]
  have bb:=A8 (P:=Pj) (by omega) hz (f0 hx.le (t8 z h5 j).2 (a8 (Di (by omega))) (by positivity));have hV':=A8 (P:=P') (by omega) hz (f0 ho ((t8 z h5 (j-1)).2.trans fj) (a8 (Di (by omega))) (by positivity))
  have k1:∀ v∈Vj,∀ v'∈V',exp ((v:Z)/Hj)^(-2*mα j)*exp ((v':Z)/H')^(2*mα (j-1)*(g7 Hj H' v v':Z))*∫ t in (-T)..T,‖hc v' t^g7 Hj H' v v'*Rj v t‖^2<=(T/(X:Z)+1)*(800*exp (-E0)):=fun v hv v' hv'=>by
   let r:=(v:Z)/Hj;let r':=(v':Z)/H'
   set Pv:=exp r;set Pv':=exp r';set Y1:=⌈Pv'⌉₊;set l:=g7 Hj H' v v'
   have ⟨hv_lo,hv_hi,_,_⟩:=B4 (by omega) (by omega) gc hv;have ⟨hv'_lo,hv'_hi,_,_⟩:=B4 (by omega) (by omega) hy hv'
   have k2:ha-2<=r:=by linarith[(A9 z h5 j).1,xR (Di (by omega):(1:Z)<=Hj) gb.le]
   have wa:=hv_hi.trans (t8 z h5 j).2
   have fs:LP'-2<=r':=by linarith[(A9 z h5 (j-1)).1,xR (Di (by omega):(1:Z)<=H') gd.le]
   have ht:=hv'_hi.trans (t8 z h5 (j-1)).2;have fw:=h6.trans (m5 z h5 (j-1));have ga:=h6.trans (m5 z h5 j);have fy:16<=Pv':=((by norm_num:(16:Z)<=(27/10)^4).trans (by simpa using K3 4)).trans (Dv (by linarith));have gl:=f1 Pv'
   have fe:(Y1:Z)<=2*Pv':=by linarith[zE (a:=Pv') (dE _).le]
   have ff:2<=Y1:=by exact_mod_cast (by linarith:(2:Z)<=Y1)
   have hj:(0:Z) < Y1:=by linarith
   have fx:r'<=log (Y1:Z):=by rw[<- log_exp r'];exact dD (dE _) gl
   have gw:log (Y1:Z)<=r'+1:=(by have h1:=dD hj fe;rw[log_mul (by norm_num) (dE _).ne',log_exp] at h1;linarith[log_two_lt_d9])
   have hq:0 < log (Y1:Z):=by linarith
   have gg:LQ'*(h^2*lP)<=ha:=by
    dsimp[LQ',ha,dK,dJ];rw[show j-1+1=j by omega]
    have h1:=dT (m3 j) (by dsimp[h];exact_mod_cast (by omega:j<=j+1):(j:Z)<=h) (4*j+2)
    calc (j:Z)^(4*j+2)*lQ^j*(h^2*lP)<=h^(4*j+2)*lQ^j*(h^2*lP):=by gcongr
      _ = (h^(4*j+2)*h^2)*lQ^j*lP:=by ring
      _ = _:=by rw[<- vA,show 4*j+2+2=4*(j+1) by omega]
   have hw:2<=LQ':=by linarith[m5 z h5 (j-1),s7 z h5 (j-1)]
   have ks:1<=r/log (Y1:Z):=by
    rw[DN hq,zb]
    nlinarith only[show (4:Z)<=h^2*lP by nlinarith only[zv (n:=2) w,h6],hw,gg,k2,ht,gw]
   have hf:1<=l:=Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne';have gz:r/log (Y1:Z)<=l:=f1 _;have fa:(l:Z)<=r/log (Y1:Z)+1:=(B3 (by linarith)).le
   have ku:∫ t in (-T)..T,‖hc v' t^l*Rj v t‖^2<=400*((2*l)!:Z)*(12:Z)^l*(T/(X:Z)+1):=by
    set B':=de P' Q' H' v';set M1:=dp X Hj v;set M2:=dt X Hj v
    by_cases gh:B'.Nonempty /\ M1<=M2
    .
     rcases gh with ⟨gf,fm⟩;have ⟨hYZ,hZ2,hPs⟩:=H4 (by omega) hy gf;have ⟨hM1,hMg,_,hN2⟩:=G5 (by omega:1<=X) Hj v;obtain ⟨aR,fd,g1⟩:=G4 χ (a6 P1 Q J j) Pj Qj X Hj v;dsimp only[Rj,f];simp_rw [g1]
     have hm:=m9 (ℓ:=l) (fun _ hp=>(dO hp).2.1) ff hYZ hPs hZ2
      hM1 fm (by omega) hT f aR (fun p _=>l1 χ p) (fun di _=>fd di)
     have gs:Pv<=(Y1:Z)^l:=(Dv ((b7 hq).mp gz)).trans_eq (by rw[<- zw,exp_log (xP hj l)])
     have bd:(X:Z)<=(M1:Z)*(Y1:Z)^l:=by
      calc (X:Z)=((X:Z)/Pv)*Pv:=(wt (X:Z) (dE _).ne').symm
        _ <= (M1:Z)*(Y1:Z)^l:=by gcongr
     exact hm.trans (by gcongr)
    .
     have h0:∀ t,hc v' t^l*Rj v t=0:=fun t=>by
      by_cases hB:B'=∅
      . dsimp[hc,d4];rw[show de P' Q' H' v'=∅ from hB,yo,zero_pow (by omega),vr]
      .
       have:M2 < M1:=by by_contra hge;exact gh ⟨Finset.nonempty_iff_ne_empty.mpr hB,by omega⟩
       dsimp[Rj,d8];rw[js (by omega)];simp
     simp_rw [h0];simp;positivity
   have gx:Pv^(-2*mα j)*Pv'^(2*mα (j-1)*(l:Z)) <=2*exp (-2*(mα j-mα (j-1))*r+(1/3)*r'):=by
    have ⟨hα'_nn,hα'_le⟩:=K7 (j-1)
    have fl:(Y1:Z)^l<=Pv*(2*Pv'):=by
     have h1:=DE fa hq.le;rw[wy,zb,wt _ hq.ne'] at h1
     calc (Y1:Z)^l=exp ((l:Z)*log (Y1:Z)):=by rw[<- zw,exp_log (xP hj l)]
       _ <= exp (r+log (Y1:Z)):=Dv h1
       _ = Pv*Y1:=by rw[exp_add,exp_log hj]
       _ <= Pv*(2*Pv'):=by gcongr
    have fq:Pv'^(2*mα (j-1)*(l:Z))<=2*Pv^(2*mα (j-1))*Pv'^(1/3:Z):=by
     calc Pv'^(2*mα (j-1)*(l:Z))
         <= (Y1:Z)^(2*mα (j-1)*(l:Z)):=C6 (dE _).le gl (by positivity)
       _ = ((Y1:Z)^l)^(2*mα (j-1)):=by rw[<- l9,<- g5 hj.le,qv]
       _ <= (Pv*(2*Pv'))^(2*mα (j-1)):=C6 (by positivity) fl hα'_nn
       _ = Pv^(2*mα (j-1))*((2:Z)^(2*mα (j-1))*Pv'^(2*mα (j-1))):=by rw[mul_rpow (dE _).le (by positivity),mul_rpow (by norm_num) (dE _).le]
       _ <= Pv^(2*mα (j-1))*(2*Pv'^(1/3:Z)):=by
           have:=(dQ (by norm_num:(1:Z)<=2) (by linarith:2*mα (j-1)<=1)).trans (xz _).le
           have:=dQ (by linarith:(1:Z)<=Pv') hα'_le;gcongr
       _ = _:=by ring
    calc Pv^(-2*mα j)*Pv'^(2*mα (j-1)*(l:Z))
        <= Pv^(-2*mα j)*(2*Pv^(2*mα (j-1))*Pv'^(1/3:Z)):=by gcongr
      _ = 2*(Pv^(-2*mα j)*Pv^(2*mα (j-1)))*Pv'^(1/3:Z):=by ring
      _ = 2*exp (-2*(mα j-mα (j-1))*r+(1/3)*r'):=by rw[<- e2 (dE _),<- exp_mul,<- exp_mul,zr,<- exp_add];congr 2;ring
   have wo:-2*(mα j-mα (j-1))*r+(1/3)*r'+2*(l:Z)*log (24*(l:Z))<=-E0:=by
    have hk:0 < r:=by linarith
    have gy:r/(12*h^2)<=2*(mα j-mα (j-1))*r:=by
     rw[DU,qv,O6 j hr]
     have h1:(12*h^2)⁻¹<=2*(1/(24*(j:Z)*h)):=by
      rw[show 2*(1/(24*(j:Z)*h))=(12*(j:Z)*h)⁻¹ by ring]
      exact wE (by positivity) (by nlinarith only[show (j:Z)<=h by dsimp[h];exact_mod_cast (by omega:j<=j+1),w])
     gcongr
    have fh:(1/3)*r'<=r/(48*h^2):=by
     rw[DN (by positivity)]
     nlinarith only[show LQ'*(200*h^2)<=ha by nlinarith only[gg,h6,show 0<=LQ'*h^2 by positivity],k2,ht,hw,zv (n:=2) w]
    have wd:(l:Z)<=4*r/LP':=(by linarith:(l:Z)<=2*(r/log (Y1:Z))).trans ((by gcongr;linarith:2*(r/log (Y1:Z))<=2*(r/((1/2)*LP'))).trans_eq (by ring));have fv:log (24*(l:Z))<=10+6*h+2*h8:=(by have kb:24*(l:Z)<=96*(exp 4*h^6*lQ^2):=(by linarith[show 4*r/LP'=4*(r/LP') by ring]:24*(l:Z)<=96*(r/LP')).trans ((by gcongr:96*(r/LP')<=96*(h7/LP')).trans (by gcongr;exact K2 z h5 hr));have h1:=dD (by positivity) kb;rw[log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_mul (dE _).ne' (by positivity),log_exp,zw,zw] at h1;rw[log_mul (by norm_num) (by positivity)];push_cast at h1;linarith[E9 96 6 6,z3 (by positivity:0 < h)])
    have vw:384*h^2*(10+6*h+2*h8)<=LP':=by
     by_cases hi:j=1
     .
      have fn:LP'=lP:=by dsimp[LP',dJ,lP];simp only[hi,Jj,w2,xY,QA,pow_zero,zb]
      have vi:h=2:=by dsimp[h];rw[hi];norm_num
      rw[fn,vi];dsimp[lP,h8,lQ] at h9 ⊢;linarith only [hu,h9]
     .
      have he:h^3*lP<=LP':=by
       dsimp[LP',dJ];rw[show j-1+1=j by omega]
       exact (DE (O1 (by omega)) (by linarith)).trans (DE (o3 (by positivity) (zv (by linarith))) (by linarith))
      calc 384*h^2*(10+6*h+2*h8)<=384*h^2*(16*h*(1+h8)):=by gcongr;nlinarith only[w,h9]
        _ = h^3*(6144*(1+h8)):=by ring
        _ <= h^3*lP:=by gcongr;linarith
        _ <= _:=he
    have fg:2*(l:Z)*log (24*(l:Z))<=r/(48*h^2):=by
     have:0<=log (24*(l:Z)):=a8 (by linarith[Di hf])
     rw[DN (by positivity)]
     calc 2*(l:Z)*log (24*(l:Z))*(48*h^2)
         <= 2*(4*r/LP')*(10+6*h+2*h8)*(48*h^2):=by gcongr
       _ = r*(384*h^2*(10+6*h+2*h8)/LP'):=by ring
       _ <= r*1:=dY ((zR (by linarith)).mpr vw) hk.le
       _ = _:=zc _
    have fi:E0<=r/(24*h^2):=by
     have ft:=s5 w (by omega:6<=4*(j+1));have bc:=hd.trans (by simpa using s5 (by linarith) hr:lQ<=lQ^j);have hLP':4800*h^6*lP<=ha:=(by dsimp[ha,dJ];exact (by nlinarith only[show 0<=h^6*lP by positivity]:4800*h^6*lP<=h^6*(2*10^5)*lP).trans (by gcongr))
     rw[DN (by positivity)];dsimp[E0];linarith only [k2,hLP',ga,show 100*h^4*lP*(24*h^2)=2400*h^6*lP by ring]
    linarith only [gy,fh,fg,fi,show r/(12*h^2)=r/(48*h^2)+r/(48*h^2)+r/(24*h^2) by ring]
   have h1':∫ t in (-T)..T,‖hc v' t^l*Rj v t‖^2<=400*exp (2*(l:Z)*log (24*(l:Z)))*(T/(X:Z)+1):=ku.trans (by rw[zr 400];gcongr;exact L5 hf)
   calc _ <= (2*exp (-2*(mα j-mα (j-1))*r+(1/3)*r'))*(400*exp (2*(l:Z)*log (24*(l:Z)))*(T/(X:Z)+1)):=f0 gx h1' (C7 (by linarith) fun _ _=>Dr _) (by positivity)
     _ = (T/(X:Z)+1)*(800*exp (-2*(mα j-mα (j-1))*r+(1/3)*r'+2*(l:Z)*log (24*(l:Z)))):=by
         conv_rhs=>rw[exp_add]
         ring
     _ <= _:=by gcongr
  have fz:∑ v∈Vj,∫ t in (-T)..T,∑ v'∈V',W v v' t<=(Vj.card:Z)*(V'.card:Z)*((T/(X:Z)+1)*(800*exp (-E0))):=by
   calc _ <= ∑ _v∈Vj,(V'.card:Z)*((T/(X:Z)+1)*(800*exp (-E0))):=D2 fun v hv=>by
         rw[F5 V' fun v' _=>ka v v'];simp_rw [W,r7];exact (D2 fun v' hv'=>k1 v hv v' hv').trans (by rw[qJ,qj])
     _ = _:=by rw[qJ,qj];ring
  have wu:1600*(Vj.card:Z)^2*(V'.card:Z)*exp (-E0)<=10000/D:=by
   have wz:1600*(Vj.card:Z)^2*(V'.card:Z)<=12800*h^6*(P1:Z)^3*h7^3:=(by gcongr:1600*(Vj.card:Z)^2*(V'.card:Z)<=1600*(2*(D*h7))^2*(2*(D*h7))).trans_eq (by dsimp[D];ring)
   have we:log (12800*h^6*(P1:Z)^3*h7^3*D)<=E0:=by
    have hg:log h<=h:=by linarith[z3 (by positivity:0 < h)]
    have hl:log h7<=(4*h+2)*h+h*h8:=by
     dsimp[h7,dK];rw[log_mul (by positivity) (by positivity),zw,zw]
     rw[show ((4*(j+1)+2:V):Z)=4*h+2 by dsimp[h];push_cast;ring]
     nlinarith only[hg,show 0<=4*h+2 by positivity]
    dsimp[D,E0];rw[log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_mul (by positivity) go.ne',zw,zw,zw,zw];simp only[kR];have gr:(1:Z)<=h^4:=zv w;have k0:h<=h^4:=(pow_one h).symm.le.trans (s5 w (by omega));have kb:h^2<=h^4:=s5 w (by omega);have gq:h^4<=h^4*lP:=o3 (by positivity) (by dsimp[lP];linarith only [hh]);have gp:lP<=h^4*lP:=E8 (by dsimp[lP];linarith only [hh]) gr;have gn:h*h8<=h^4*lP:=f0 k0 (by dsimp[lP,h8,lQ] at h9 ⊢;linarith only [hu,h9]) h9 (by positivity);dsimp only[lP] at gq gp gn ⊢;rw[zr 100]
    linarith only [hl,show (4*h+2)*h=4*h^2+2*h by ring,E9 12800 12 12,hg,gr,k0,kb,gq,gp,gn]
   have wc:12800*h^6*(P1:Z)^3*h7^3*D*exp (-E0)<=1:=(by rw[<- exp_log (by positivity:0 < 12800*h^6*(P1:Z)^3*h7^3*D),<- exp_add,<- exp_zero];exact Dv (by linarith));rw[DN (by positivity)]
   calc 1600*(Vj.card:Z)^2*(V'.card:Z)*exp (-E0)*D
       = (1600*(Vj.card:Z)^2*(V'.card:Z))*(exp (-E0)*D):=by ring
     _ <= (12800*h^6*(P1:Z)^3*h7^3)*(exp (-E0)*D):=by gcongr
     _ = 12800*h^6*(P1:Z)^3*h7^3*D*exp (-E0):=by ring
     _ <= 10000:=by linarith
  calc 2*(Vj.card:Z)*_
      <= 2*(Vj.card:Z)*((Vj.card:Z)*(V'.card:Z)*((T/(X:Z)+1)*(800*exp (-E0)))):=by gcongr
    _ = (T/(X:Z)+1)*(1600*(Vj.card:Z)^2*(V'.card:Z)*exp (-E0)):=by ring
    _ <= (T/(X:Z)+1)*(10000/D):=by gcongr
    _ = _:=by ring
 exact (qL fp fo).trans_eq (by dsimp[D,h];ring)
set_option maxHeartbeats 800000 in
lemma O2 {q:V} [vz q] (χ:p6 q)
  {P Q X y:V} {T:Z}
  (hP:2^16<=P) (z:P<=Q) (hm:exp 40000<=X) (h8:Q<=y)
  (hd:(y:Z)<=exp (sqrt (log (X:Z))))
  (he:exp ((1/8)*sqrt (log (X:Z)))<=y)
  (g1:60*(2*log (sqrt (log (X:Z))+2)+2)^6*log (Q:Z)^2<=log (X:Z)^(1/6:Z))
  (gb:40*log (X:Z)^(2/3:Z)*log (100*log (X:Z))+sqrt (log (X:Z))+log (10^6*(P:Z)*log (X:Z)^7)<=(1/100:Z)*log (X:Z))
  (hT:1<=T) (gu:T<=X) (U':Finset Z)
  (hx:∀ t∈U',|t|<=T /\ t∈s6 χ P Q (b1 P Q y-1))
  (gf:∀ t1∈U',∀ t2∈U',t1 ≠ t2->1<=|t1-t2|) :
  (U'.card:Z)<=(X:Z)^((1:Z)/3+1/100):=by
 classical
 have w:16<=P:=by omega
 let J:=b1 P Q y;let f:=D6 χ;let PL:=dz P Q (J-1);let QL:=dh P Q (J-1);let r:=m4 P (J-1);let VL:=f7 PL QL r;let h:=log (X:Z);let sx:=sqrt h;let M2:=2*(P:Z)*h^3;have h6:=zq (dE 40000) hm;have gp:=(one_le_exp (by norm_num)).trans hm;have ga:40000<=h:=(s8 h6).mpr hm
 have h5:0 < h:=by linarith
 have gz:=F0 w z h8;have ha:(0:Z) < y:=DD (by omega)
 have gk:(1/8)*sx<=log (y:Z):=by have:=dD (dE _) he;rwa[log_exp] at this
 have h4:log (y:Z)<=sx:=by have:=dD ha hd;rwa[log_exp] at this
 have gl:sx<=(1/2)*h:=by rw[ky (by linarith)];nlinarith only[ga]
 have gx:(1/8)*h^(1/3:Z)<=dJ P Q (J-1):=by
  have hy:0<=log (log (y:Z)+2):=a8 (by linarith[zC h]);have hz:=Dm (w.trans z);have h7:=(by gcongr:60*(2*log (log (y:Z)+2)+2)^6*log (Q:Z)^2<=60*(2*log (sx+2)+2)^6*log (Q:Z)^2).trans g1
  have h3:(1/8)*h^(1/3:Z)<=log (y:Z)/h^(1/6:Z):=by
   rw[DN (by positivity)]
   have fb:h^(1/3:Z)*h^(1/6:Z)=sx:=by dsimp[sx];rw[<- e2 h5,xo];congr 1;norm_num
   linarith[show (1/8)*h^(1/3:Z)*h^(1/6:Z)=(1/8)*(h^(1/3:Z)*h^(1/6:Z)) by ring]
  exact h3.trans ((g8 (by linarith[zC h]) (by positivity) h7).trans (O7 w z h8))
 have hc:=(v4 hP (J-1)).1;have hr:(0:Z) < r:=DD (by omega);have hh:=w.trans (DZ w z (J-1));have k0:=dI w z (J-1);have hb:QL<=y:=dB w z (by omega)
 have gy:(J:Z)<=h:=by linarith[show (J:Z)<=(2:Z)^J by exact_mod_cast Nat.lt_two_pow_self.le,I7 w z h8]
 have gr:(VL.card:Z)<=M2:=by
  have hu:(r:Z)<=(J:Z)^2*P:=by simpa[show J-1+1=J by omega] using (v4 hP (J-1)).2
  have g2:log (QL:Z)<=h:=(dD (DD (by omega)) (by exact_mod_cast hb:(QL:Z)<=y)).trans (by linarith);have h2:(r:Z)*log (QL:Z)<=(P:Z)*h^3:=(f0 hu g2 (a8 (Di (by omega))) (by positivity)).trans ((by gcongr:((J:Z)^2*P)*h<=(h^2*P)*h).trans_eq (by ring));exact (A8 (by omega) (Qg (Di (by omega)) (zv (by linarith))) h2).trans_eq (by dsimp[M2];ring)
 have gh:(32:Z)<=h^(1/3:Z):=E7 (by norm_num) (by norm_num) (by norm_num;linarith)
 have ks:∀ v∈VL,((U'.filter fun t=>exp ((v:Z)/r)^(-mα (J-1)) < ‖d4 f PL QL r v t‖).card:Z) <=(X:Z)^((1:Z)/3+1/100)/M2:=fun v hv=>by
  set Uv:=U'.filter fun t=>exp ((v:Z)/r)^(-mα (J-1)) < ‖d4 f PL QL r v t‖
  set Bv:=de PL QL r v
  by_cases hB:Bv=∅
  .
   have hq:Uv=∅:=by
    rw[eq_empty_iff_forall_notMem];intro t ht;have hk:=(dO ht).2
    rw[show d4 f PL QL r v t=0 by dsimp[d4];rw[show de PL QL r v=∅ from hB,yo],wC] at hk
    linarith[u6 (dE ((v:Z)/r)) (-mα (J-1))]
   rw[hq,XZ,vU];positivity
  have ⟨hYZ,hZ2,hPs⟩:=H4 (by omega) hc (Finset.nonempty_iff_ne_empty.mpr hB)
  set Pv:=exp ((v:Z)/r);set l:=⌈Pv⌉₊;set Y2:=⌊Pv*exp (1/(r:Z))⌋₊
  have ⟨hv_lo,hv_hi,hvl,_⟩:=B4 (by omega) (by omega) hc hv;have kb:(1/16)*h^(1/3:Z)<=(v:Z)/r:=(by linarith[(A9 w z (J-1)).1,xR (Di (by omega):(1:Z)<=r) hr.le]);have gm:(v:Z)/r<=sx:=hv_hi.trans ((dD (DD (by omega)) (by exact_mod_cast hb)).trans h4)
  have ka:(2:Z)<=Pv:=by dsimp[Pv];linarith[show (16:Z)<=PL by exact_mod_cast hh]
  have hl:=f1 Pv
  have gc:(l:Z)<=2*Pv:=by linarith[zE (a:=Pv) (dE _).le]
  have gd:2<=l:=by exact_mod_cast (ka.trans hl)
  have h0:(0:Z) < l:=DD (by omega);have k2:(1/16)*h^(1/3:Z)<=log (l:Z):=kb.trans (by rw[<- log_exp ((v:Z)/r)];exact dD (dE _) hl);have hi:=zq (by positivity) k2;let j:=⌈h/log (l:Z)⌉₊;have hj:1<=j:=Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne';have vi:=f1 (h/log (l:Z));have vw:=(B3 (by positivity:0<=h/log (l:Z))).le
  have hw:(j:Z)<=17*h^(2/3:Z):=by
   have h1:h/log (l:Z)<=16*h^(2/3:Z):=(by gcongr:h/log (l:Z)<=h/((1/16)*h^(1/3:Z))).trans_eq
     (by rw[show h/((1/16)*h^(1/3:Z))=16*(h^(-(1/3:Z))*h) by rw[u7 h5.le];ring,<- vI h5.ne'];congr 2;norm_num)
   linarith[one_le_rpow (by linarith:(1:Z)<=h) (by norm_num:(0:Z)<=2/3)]
  have gv:(X:Z)<=(l:Z)^j:=by
   calc (X:Z)=exp h:=(exp_log h6).symm
     _ <= exp ((j:Z)*log (l:Z)):=Dv ((b7 hi).mp vi)
     _ = (l:Z)^j:=by rw[<- zw,exp_log (xP h0 j)]
  have gw:(l:Z)^j<=(X:Z)*l:=by
   have h1:=DE vw hi.le;rw[wy,zb,wt _ hi.ne'] at h1
   calc (l:Z)^j=exp ((j:Z)*log (l:Z)):=by rw[<- zw,exp_log (xP h0 j)]
     _ <= exp (h+log (l:Z)):=Dv h1
     _ = (X:Z)*l:=by rw[exp_add,exp_log h6,exp_log h0]
  have vd:=D4 (fun _ hp=>(dO hp).2.1) gd hYZ hPs hZ2 hj hT
   (u6 (dE _) _) Uv (fun t ht=>(hx t (dO ht).1).1)
   (fun t1 hg t2 hf ku=>gf t1 (dO hg).1 t2 (dO hf).1 ku)
   f (fun p _=>l1 χ p) (fun t ht=>(dO ht).2.le)
  have gq:(Pv^(-mα (J-1)))^(-(2*(j:Z)))<=(X:Z)^(1/3:Z)*(2*exp sx)^(1/3:Z):=by
   have ⟨h2a_nn,h2a_le⟩:=K7 (J-1)
   rw[<- g5 (dE _).le,show -mα (J-1)*-(2*(j:Z))=(j:Z)*(2*mα (J-1)) by ring]
   have hn:(l:Z)<=2*exp sx:=gc.trans (by dsimp[Pv];gcongr)
   calc Pv^((j:Z)*(2*mα (J-1)))
       <= (l:Z)^((j:Z)*(2*mα (J-1))):=C6 (dE _).le hl (by positivity)
     _ <= (l:Z)^((j:Z)*(1/3:Z)):=dQ (Di (by omega)) (by gcongr)
     _ = ((l:Z)^j)^(1/3:Z):=by rw[g5 h0.le,l9]
     _ <= ((X:Z)*l)^(1/3:Z):=by gcongr
     _ = (X:Z)^(1/3:Z)*(l:Z)^(1/3:Z):=mul_rpow h6.le h0.le
     _ <= _:=by gcongr
  have gs:(T+1+(Y2:Z)^j)/(l:Z)^j<=3*(2:Z)^j:=by
   have ho:(Y2:Z)^j<=(2:Z)^j*(l:Z)^j:=by rw[<- zM];exact dT (m3 _) (by exact_mod_cast hZ2) j
   rw[b7 (xP h0 j)]
   nlinarith only[ho,zv (n:=j) (by norm_num:(1:Z)<=2),show T+1<=2*(l:Z)^j by linarith,xP h0 j]
  have k1:log (Y2:Z)<=h:=(by have h1:=dD (DD (by omega)) ((by exact_mod_cast hZ2:(Y2:Z)<=2*l).trans ((by linarith:2*(l:Z)<=4*Pv).trans (by dsimp[Pv];gcongr)));rw[log_mul (by norm_num) (dE _).ne',log_exp] at h1;linarith[E9 4 2 2])
  have gn:1+((j:Z)*log (Y2:Z))^2<=1000*h^4:=by
   have h9:=hw.trans (dY ((dQ (by linarith) (by norm_num)).trans (xz _).le) (by norm_num))
   have h1:=dT (zk (m3 _) (a8 (Di (by omega))))
    ((f0 h9 k1 (a8 (Di (by omega))) (by positivity)).trans_eq (by ring:17*h*h=17*h^2)) 2
   linarith[zv (n:=4) (by linarith:(1:Z)<=h),show (17*h^2)^2=289*h^4 by ring]
  let M:=72*3*(2*exp sx)^(1/3:Z)*(1000*h^4);let E:=40*h^(2/3:Z)*log (100*h)
  have gj:((2*j)!:Z)*(12:Z)^j<=exp E:=by
   refine (L5 hj).trans (Dv ?_)
   have gi:24*(j:Z)<=100*h:=by
    nlinarith only[gh,show h^(2/3:Z)*h^(1/3:Z)=h by rw[<- e2 h5];norm_num,hw,zz h5.le (2/3:Z)]
   exact f0 (by linarith[zz h5.le (2/3:Z)]) (dD (by positivity) gi)
    (a8 (by linarith[Di hj])) (by positivity)
  have go:M*exp E*M2<=(X:Z)^(1/100:Z):=by
   have fa:(2*exp sx)^(1/3:Z)<=2*exp sx:=(dQ (by linarith[one_le_exp (zC h)]) (by norm_num)).trans (xz _).le
   calc M*exp E*M2<=72*3*(2*exp sx)*(1000*h^4)*exp E*M2:=by dsimp[M];gcongr
     _ = (864000*(P:Z)*h^7)*(exp sx*exp E):=by dsimp[M2];ring
     _ <= exp (log (10^6*(P:Z)*h^7))*exp (sx+E):=by rw[exp_log (by positivity),exp_add];exact DE (by nlinarith only[show 0<=(P:Z)*h^7 by positivity]) (by positivity)
     _ = exp (E+sx+log (10^6*(P:Z)*h^7)):=by rw[<- exp_add];congr 1;ring
     _ <= exp ((1/100:Z)*h):=Dv gb
     _ = (X:Z)^(1/100:Z):=by rw[qC h6,qv]
  refine vd.trans ?_;rw[DN (by positivity),e2 h6]
  calc 72*(Pv^(-mα (J-1)))^(-(2*(j:Z)))*(T+1+(Y2:Z)^j)*(1+((j:Z)*log (Y2:Z))^2)*(((2*j)!:Z)*(6:Z)^j/(l:Z)^j)*M2
      = 72*(Pv^(-mα (J-1)))^(-(2*(j:Z)))*((T+1+(Y2:Z)^j)/(l:Z)^j)*(1+((j:Z)*log (Y2:Z))^2)*(((2*j)!:Z)*(6:Z)^j)*M2:=by ring
    _ <= 72*((X:Z)^(1/3:Z)*(2*exp sx)^(1/3:Z))*(3*(2:Z)^j)*(1000*h^4)*(((2*j)!:Z)*(6:Z)^j)*M2:=by gcongr
    _ = (X:Z)^(1/3:Z)*(M*(((2*j)!:Z)*((2:Z)^j*(6:Z)^j))*M2):=by dsimp[M];ring
    _ <= (X:Z)^(1/3:Z)*(M*exp E*M2):=by rw[show (2:Z)^j*(6:Z)^j=(12:Z)^j by rw[<- zM];norm_num];gcongr
    _ <= (X:Z)^(1/3:Z)*(X:Z)^(1/100:Z):=by gcongr
 have gg:U' ⊆ VL.biUnion fun v=>U'.filter fun t=>exp ((v:Z)/r)^(-mα (J-1)) < ‖d4 f PL QL r v t‖:=fun t ht=>by
  obtain ⟨_,v,hv,hk⟩:=hx t ht;exact Qn.mpr ⟨v,hv,u9 ⟨ht,hk⟩⟩
 calc (U'.card:Z)
     <= ∑ v∈VL,((U'.filter fun t=>exp ((v:Z)/r)^(-mα (J-1)) < ‖d4 f PL QL r v t‖).card:Z):=by exact_mod_cast (t0 gg).trans Qx
   _ <= ∑ _v∈VL,(X:Z)^((1:Z)/3+1/100)/M2:=D2 ks
   _ = (VL.card:Z)*((X:Z)^((1:Z)/3+1/100)/M2):=by simp
   _ <= M2*((X:Z)^((1:Z)/3+1/100)/M2):=by gcongr
   _ = _:=Qp _ (by positivity)
def u5 (a:Z):V:=⌈4/a+1⌉₊+2
def C3 (a:Z):V:=⌈1/a⌉₊+1
def G2 (a:Z):Z :=
 let k:=u5 a;64*(5:Z)^k*(4*(k !:Z)+40*(5:Z)^k)
def G3 (a:Z):Z :=
 let l:=C3 a;72*((2:Z)^(l+2)+(2:Z)^l)*(2*(l:Z)^2+1)*((2*l)!:Z)*(6:Z)^l
def A7 (H:V) (a:Z):Z:=10^8*((2^u5 a:V):Z)*H/a^2
set_option maxHeartbeats 800000 in
lemma O3 {q:V} [vz q] (χ:p6 q)
  {HU X v:V} {a T:Z}
  (k1:2<=HU) (h7:0 < a) (gy:a<=1/80) (hz:exp 40000<=X)
  (hT:1<=T) (wa:T<=X)
  (hr:max (1000*(HU:Z)) (1000*((2^u5 a:V):Z))<=(X:Z)^(a/(8*((2^u5 a:V):Z))))
  (fa:(200+10*G2 a)*G3 a*log (X:Z)^(4*C3 a+4)*(X:Z)^(-(a/(4*((2^u5 a:V):Z))))<=1/(HU:Z)^2)
  (fb:2*(X:Z)<=((X:Z)^(a/2))^(4/a+1))
  (fq:(1/2)*(⌊(X:Z)^a⌋₊:Z)<=exp ((v:Z)/HU))
  (gp:exp ((v:Z)/HU)<=⌊(X:Z)^(1/40:Z)⌋₊)
  (TL:Finset Z) (gd:∀ t∈TL,|t|<=T)
  (gc:∀ t1∈TL,∀ t2∈TL,t1 ≠ t2->1<=|t1-t2|)
  (fc:∀ t∈TL,log (X:Z)^(-2:Z)<=‖d4 (D6 χ) (⌊(X:Z)^a⌋₊) (⌊(X:Z)^(1/40:Z)⌋₊) HU v t‖) :
  ∑ t∈TL,‖d4 (D6 χ) (⌊(X:Z)^a⌋₊) (⌊(X:Z)^(1/40:Z)⌋₊) HU v t‖^2 <=A7 HU a/((HU:Z)^2*log (X:Z)^2):=by
 classical
 let f:=D6 χ;let PU:=⌊(X:Z)^a⌋₊;let QU:=⌊(X:Z)^(1/40:Z)⌋₊;let E:Z:=4/a+1;let k0:=u5 a;let l:=C3 a;let r:Z:=((2^k0:V):Z);let lx:=log (X:Z);let Cv:=G2 a;let CL:=G3 a;let C4:=A7 HU a;let D:=(HU:Z)^2*lx^2
 have fp:0<=Cv:=by dsimp[Cv,G2];positivity
 have ft:0<=CL:=by dsimp[CL,G3];positivity
 have wo:0<=C4:=by dsimp[C4,A7];positivity
 have fh:1<=E:=by dsimp[E];linarith[show 0 < 4/a by positivity]
 have hb:3<=k0:=by have:1<=⌈E⌉₊:=Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne';dsimp[E] at this;dsimp[k0,u5];omega
 have hi:1<=l:=by dsimp[l,C3];omega
 have h5:(8:Z)<=r:=by dsimp[r];exact_mod_cast (x5 (by norm_num:8<=2^3) (xq (by norm_num) hb))
 have h6:(2:Z)<=HU:=by exact_mod_cast k1
 have h9:(0:Z) < HU:=by linarith
 have w:=zq (dE 40000) hz;have hk:=(one_le_exp (by norm_num)).trans hz;have gu:40000<=lx:=(s8 w).mpr hz
 have hj:0 < lx:=by linarith
 have h4:∀ d:Z,0 < d->d<=8*r->max (1000*(HU:Z)) (1000*r)<=(X:Z)^(a/d):=fun _ hd gs =>hr.trans (dQ hk (g8 h7.le hd gs))
 have fx:max (1000*(HU:Z)) (1000*r)<=(X:Z)^a:=by simpa using h4 1 (by norm_num) (by linarith)
 have ho:=h4 2 (by norm_num) (by linarith);have vw:=h4 4 (by norm_num) (by linarith);have hl:=qt (1000*(HU:Z)) (1000*r);have wu:=qs (1000*(HU:Z)) (1000*r)
 have wc:(1/2)*(X:Z)^a<=PU:=by linarith[l4 ((X:Z)^a)]
 have wd:16<=PU:=by exact_mod_cast (by linarith:(16:Z)<=PU)
 have ff:=DO (by positivity:0<=(X:Z)^(1/40:Z))
 set Pv:=exp ((v:Z)/HU);set Bv:=de PU QU HU v
 change ∑ t∈TL,‖d4 f PU QU HU v t‖^2<=C4/D;by_cases hB:Bv=∅
 .
  have h0:∀ t,d4 f PU QU HU v t=0:=fun t=>by dsimp[d4];rw[show de PU QU HU v=∅ from hB,yo]
  simp[h0];dsimp[C4,A7];positivity
 have ⟨hYZ,hZ2,hPs⟩:=H4 (by omega) k1 (Finset.nonempty_iff_ne_empty.mpr hB)
 set j:=⌈Pv⌉₊;set Y2:=⌊Pv*exp (1/(HU:Z))⌋₊
 have ks:exp (1/(HU:Z))<=1+2/HU:=(by simpa only [wl] using H2 (x:=1/(HU:Z)) (by positivity) (xR (by linarith) h9.le))
 have hx:(1/4)*(X:Z)^a<=j:=by linarith[f1 Pv]
 have hn:(X:Z)^(a/2)*(X:Z)^(a/2)=(X:Z)^a:=by rw[<- e2 w];congr 1;ring
 have g2:(X:Z)^(a/2)<=j:=by nlinarith only[ho,hl,h6,hn,hx,u6 w (a/2)]
 have ga:16<=j:=by exact_mod_cast (by linarith:(16:Z)<=j)
 have h3:(0:Z) < j:=DD (by omega)
 have fy:(TL.card:Z)<=CL*lx^(4*l+2):=by
  have g1:=D4 (fun _ hp=>(dO hp).2.1) (by omega:2<=j) hYZ hPs hZ2 hi hT
   (u6 hj (-2:Z)) TL gd gc f (fun p _=>l1 χ p) fc
  rw[<- g5 hj.le,show -(2:Z)*-(2*(l:Z))=((4*l:V):Z) by push_cast;ring,l9] at g1
  have fz:(T+1+(Y2:Z)^l)/(j:Z)^l<=(2:Z)^(l+2)+(2:Z)^l:=by
   have gz:(X:Z)<=(j:Z)^l:=by
    have hc:1/a+1<=l:=by dsimp[l,C3];push_cast;linarith[f1 (1/a)]
    have hv:1+a<=a*l:=by have:=dY hc h7.le;rwa[mul_add,kS h7.ne',zc] at this
    have gj:l<=k0:=by
     have:=Nat.ceil_mono (by dsimp[E];linarith[show 4/a=4*(1/a) by ring,show 0 < 1/a by positivity]:1/a<=E)
     dsimp[E] at this;dsimp[l,C3,k0,u5];omega
    have gl:(4:Z)^l<=(X:Z)^a:=by
     have hh:(4:Z)^l<=r^2:=(by dsimp[r];exact_mod_cast (by rw[show 4=2^2 by norm_num,<- v1,<- v1];exact xq (by norm_num) (by omega):4^l<=(2^k0)^2))
     calc (4:Z)^l<=((X:Z)^(a/4))^2:=hh.trans (by gcongr;linarith)
       _ = (X:Z)^(a/2):=by rw[<- l9,<- g5 w.le];congr 1;push_cast;ring
       _ <= (X:Z)^a:=dQ hk (by linarith)
    calc (X:Z)=(X:Z)*(X:Z)^a/(X:Z)^a:=by field_simp[(by positivity:(X:Z)^a ≠ 0)]
      _ <= (X:Z)^(1+a)/(4:Z)^l:=by rw[e2 w,xz];gcongr
      _ <= (X:Z)^(a*(l:Z))/(4:Z)^l:=s9 (dQ hk hv) (by positivity)
      _ = ((1/4)*(X:Z)^a)^l:=by rw[g5 w.le,l9,zM,zL,inv_pow];ring
      _ <= (j:Z)^l:=by gcongr
   have vd:(Y2:Z)^l<=(2:Z)^l*(j:Z)^l:=by rw[<- zM];exact dT (m3 _) (by exact_mod_cast hZ2) l
   have hw:(2:Z)<=(2:Z)^(l+2):=by exact_mod_cast (x5 (by norm_num:2<=2^1) (xq (by norm_num) (by omega)))
   rw[b7 (xP h3 l)]
   nlinarith only[gz,vd,hw,show T+1<=2*(X:Z) by linarith,xP h3 l]
  have fo:log (Y2:Z)<=lx:=by
   have fl:=(by linarith:(2:Z)<=(X:Z)^a).trans (dQ hk (by linarith:a<=39/40));refine dD (DD (by omega)) ?_
   calc (Y2:Z)<=Pv*exp (1/(HU:Z)):=DO (by positivity)
     _ <= (X:Z)^(1/40:Z)*2:=f0 (gp.trans ff) (G9 k1) (dE _).le (by positivity)
     _ <= (X:Z)^(1/40:Z)*(X:Z)^(39/40:Z):=by gcongr
     _ = X:=by rw[<- e2 w];norm_num
  have fr:1+((l:Z)*log (Y2:Z))^2<=(2*(l:Z)^2+1)*lx^2:=by
   have h1:=dT (zk (m3 _) (a8 (Di (by omega)))) (by gcongr:(l:Z)*log (Y2:Z)<=l*lx) 2
   nlinarith only[h1,zv (n:=2) (by linarith:(1:Z)<=lx),show ((l:Z)*lx)^2=(l:Z)^2*lx^2 by ring,Dr (l:Z)]
  calc (TL.card:Z)
      <= 72*lx^(4*l)*((T+1+(Y2:Z)^l)/(j:Z)^l)*(1+((l:Z)*log (Y2:Z))^2)*(((2*l)!:Z)*(6:Z)^l):=by linarith[g1,show 72*lx^(4*l)*(T+1+(Y2:Z)^l)*(1+((l:Z)*log (Y2:Z))^2)*(((2*l)!:Z)*(6:Z)^l/(j:Z)^l)=72*lx^(4*l)*((T+1+(Y2:Z)^l)/(j:Z)^l)*(1+((l:Z)*log (Y2:Z))^2)*(((2*l)!:Z)*(6:Z)^l) by ring]
    _ <= 72*lx^(4*l)*((2:Z)^(l+2)+(2:Z)^l)*((2*(l:Z)^2+1)*lx^2)*(((2*l)!:Z)*(6:Z)^l):=by gcongr
    _ = CL*lx^(4*l+2):=by dsimp[CL,G3,l];rw[vA];ring
 let z:=⌊(j:Z)^(1/(4*r))⌋₊;have gb:(X:Z)^(a/(8*r))<=(j:Z)^(1/(4*r)):=(by rw[<- g5 w.le];congr 1;ring:(X:Z)^(a/(8*r))=((X:Z)^(a/2))^(1/(4*r))).trans_le (C6 (by positivity) g2 (by positivity));have fw:=(by linarith:(1000:Z)<=(X:Z)^(a/(8*r))).trans gb;have go:2<=z:=zT (by rw[kR];linarith);have gk:=DO (by positivity:0<=(j:Z)^(1/(4*r)))
 have hu:(1/2)*(j:Z)^(1/(4*r))<=z:=by linarith[l4 ((j:Z)^(1/(4*r)))]
 have ka:(z:Z)^2<=(j:Z)^(1/(2*r)):=(by gcongr:(z:Z)^2<=((j:Z)^(1/(4*r)))^2).trans_eq (by rw[<- l9,<- g5 h3.le];congr 1;push_cast;ring);have hy:(1:Z)<=j:=Di (by omega);have gn:(z:Z)^2<=(j:Z)^(1/16:Z):=ka.trans (dQ hy (g6 (by norm_num) (by linarith)))
 have gm:8*z^2<=j:=by
  have h8:(8:Z)<=(j:Z)^(3/4:Z):=by
   have:=E7 (a:=(8:Z)) (b:=(j:Z)^(3:V)) (k:=4) (by norm_num) (by norm_num)
    (x5 (by norm_num:(8:Z)^4<=16^3) (dT (by norm_num) (by exact_mod_cast ga) 3))
   rwa[<- l9,<- g5 h3.le,show ((3:V):Z)*(1/(4:V))=3/4 by norm_num] at this
  have h1:=gn.trans (dQ hy (by norm_num:(1:Z)/16<=1/4));have fi:(8:Z)*(z:Z)^2<=j:=((by gcongr:8*(z:Z)^2<=(j:Z)^(3/4:Z)*(j:Z)^(1/4:Z)).trans_eq (by rw[<- e2 h3];norm_num));exact_mod_cast fi
 have fd:2*T<=((j:Z)/(2*(z:Z)^2))^E:=by
  have fm:2*(z:Z)^2<=(j:Z)^(1/4:Z):=by
   have h2:(2:Z)<=(j:Z)^(3/16:Z):=by
    have:=E7 (a:=(2:Z)) (b:=(j:Z)^(3:V)) (k:=16) (by norm_num) (by norm_num)
     (x5 (by norm_num:(2:Z)^16<=1000^3) (dT (by norm_num) (by linarith) 3))
    rwa[<- l9,<- g5 h3.le,show ((3:V):Z)*(1/(16:V))=3/16 by norm_num] at this
   exact (by gcongr:2*(z:Z)^2<=(j:Z)^(3/16:Z)*(j:Z)^(1/16:Z)).trans_eq (by rw[<- e2 h3];congr 1;norm_num)
  have ku:(X:Z)^(a/2)<=(j:Z)^(3/4:Z):=by
   have hh:(1/4:Z)<=(1/4:Z)^(3/4:Z):=(by rw[zL,inv_rpow (by norm_num)];exact wE (by positivity) ((dQ (by norm_num) (by norm_num)).trans (xz _).le))
   have h1:(X:Z)^(a/2)<=((1/4)*(X:Z)^a)^(3/4:Z):=by
    rw[mul_rpow (by norm_num) (by positivity),<- g5 w.le]
    have hq:1<=(1/4:Z)^(3/4:Z)*(X:Z)^(a/4):=by nlinarith only[vw,hl,h6,hh]
    calc (X:Z)^(a/2)<=(X:Z)^(a/2)*((1/4:Z)^(3/4:Z)*(X:Z)^(a/4)):=o3 (by positivity) hq
      _ = (1/4:Z)^(3/4:Z)*((X:Z)^(a/2)*(X:Z)^(a/4)):=by ring
      _ = _:=by rw[<- e2 w];congr 2;ring
   exact h1.trans (C6 (by positivity) hx (by norm_num))
  have gx:(X:Z)^(a/2)<=(j:Z)/(2*(z:Z)^2):=ku.trans ((by rw[DU,<- u7 h3.le,qv,<- vI h3.ne'];congr 1;norm_num:(j:Z)/(j:Z)^(1/4:Z)=(j:Z)^(3/4:Z)).symm.trans_le (by gcongr));exact (by linarith:2*T<=2*(X:Z)).trans (fb.trans (C6 (by positivity) gx (by linarith)))
 let aQ:V->O:=fun p=>if p∈Bv then f p else 0
 have ht:∀ t,d4 f PU QU HU v t=Df aQ ((q6 j Y2).filter qh) t:=fun t=>by
  dsimp[d4,Df,aQ];simp_rw [ite_mul,vr];rw[<- qG];have ha:Bv ⊆ (q6 j Y2).filter qh:=fun p hp=>u9 ⟨l2 (hPs p hp),(dO hp).2.1⟩
  rw[show ((q6 j Y2).filter qh).filter (fun p=>p∈Bv)=Bv by ext p;simp only[q5];exact ⟨fun h=>h.2,fun h=>⟨dO (ha h),h⟩⟩]
 have he:=a4 fh ga hYZ hZ2 go gm hT fd TL gd gc aQ;dsimp only[Df] at ht;simp_rw [<- ht] at he;let Sp:=120/(a*HU*j*lx)
 have gr:∑ p∈(q6 j Y2).filter qh,‖aQ p‖^2/((p:Z)^2)<=Sp:=by
  have ha:((Y2-j+1:V):Z)=(Y2:Z)-j+1:=by rw[yt,zU hYZ];simp
  have gf:(j:Z)/(2*HU)<=((Y2-j+1:V):Z):=by
   have h1:Pv*(1+1/(HU:Z))<=Pv*exp (1/(HU:Z)):=by gcongr;linarith[ze (1/(HU:Z))]
   have gh:Pv+Pv/HU-1<=Y2:=by linarith[l4 (Pv*exp (1/(HU:Z))),show Pv*(1+1/(HU:Z))=Pv+Pv/HU by ring]
   have gi:=(B3 (dE ((v:Z)/HU)).le).le
   have fj:(j:Z)/(2*HU)<=Pv/HU-1:=by
    rw[b7 (by positivity),show (Pv/HU-1)*(2*HU)=2*Pv-2*HU by field_simp[h9.ne']];linarith
   rw[ha];linarith
  have we:((Y2-j+1:V):Z)<=3*(j:Z)/HU:=by
   have gg:(Y2:Z)<=Pv+2*Pv/HU:=by
    have:=(DO (by positivity)).trans (dY ks (dE ((v:Z)/HU)).le)
    linarith[show Pv*(1+2/(HU:Z))=Pv+2*Pv/HU by ring]
   have h1:(1:Z)<=(j:Z)/HU:=(DN h9).mpr (by linarith);have fk:=s9 (by linarith[f1 Pv]:2*Pv<=2*(j:Z)) h9.le
   rw[ha];linarith[show 3*(j:Z)/HU=2*(j:Z)/HU+(j:Z)/HU by ring,f1 Pv]
  have fg:16<=Y2-j+1:=by exact_mod_cast ((DN (by positivity)).mpr (by linarith):(16:Z)<=(j:Z)/(2*HU)).trans gf
  have fu:(a/2)*lx<=log ((Y2-j+1:V):Z):=by
   have h1:(X:Z)^(a/2)<=(j:Z)/(2*HU):=by rw[DN (by positivity)];nlinarith only[ho,hl,hn,hx,u6 w (a/2)]
   rw[<- j9 w];exact dD (by positivity) (h1.trans gf)
  have fv:=n1 (by omega:2<=j) hYZ fg
  calc ∑ p∈(q6 j Y2).filter qh,‖aQ p‖^2/((p:Z)^2)
      <= ∑ _p∈(q6 j Y2).filter qh,(1:Z)/((j:Z)^2):=D2 fun p hp=>xD (by norm_num) (by dsimp[aQ];split_ifs;nlinarith only[l1 χ p,n6 (f p)];simp)
          (C5 h3) (dT h3.le (by exact_mod_cast (Dl (dO hp).1).1) 2)
    _ = (((q6 j Y2).filter qh).card:Z)/((j:Z)^2):=by simp[DU]
    _ <= (20*((Y2-j+1:V):Z)/log ((Y2-j+1:V):Z))/((j:Z)^2):=by gcongr
    _ <= (20*(3*(j:Z)/HU)/((a/2)*lx))/((j:Z)^2):=by gcongr
    _ = Sp:=by dsimp[Sp];field_simp[h7.ne',h9.ne',h3.ne',hj.ne'];ring
 have fs:(a/(16*r))*lx<=log (z:Z):=by
  have hf:(X:Z)^(a/(16*r))*(X:Z)^(a/(16*r))=(X:Z)^(a/(8*r)):=by rw[<- e2 w];congr 1;ring
  have kb:(2:Z)<=(X:Z)^(a/(16*r)):=by nlinarith only[hf,hr,hl,h6,zz w.le (a/(16*r))]
  rw[<- j9 w];exact dD (by positivity) (by nlinarith only[hf,kb,gb,hu,u6 w (a/(16*r))])
 have fe:(1000*(j:Z)/log (z:Z))*Sp<=(C4/2)/D:=by
  calc _ <= (1000*(j:Z)/((a/(16*r))*lx))*Sp:=by gcongr
    _ = (1920000*r*HU/a^2)/D:=by dsimp[Sp,D];field_simp[h7.ne',h9.ne',h3.ne',hj.ne'];ring
    _ <= (C4/2)/D:=s9 (by rw[<- vC];dsimp[C4,A7,r,k0];ring_nf;positivity) (by positivity)
 let Z0:=(z:Z)^2*(j:Z)^(1-1/r)
 have hg:(200*(TL.card:Z)*(z:Z)^2*(j:Z)^(1/4:Z)+10*Cv*(TL.card:Z)*Z0)*Sp<=(C4/2)/D:=by
  have vi:=dQ hy (by linarith[g6 (by norm_num:(0:Z) < 8) h5]:(1:Z)/4<=1-1/r)
  have fn:Z0/j<=(X:Z)^(-(a/(4*r))):=by
   calc Z0/j<=(j:Z)^(1/(2*r))*(j:Z)^(1-1/r)/j:=by dsimp[Z0];gcongr
     _ = (j:Z)^(-(1/(2*r))):=by rw[<- e2 h3,DU,<- jM (j:Z),<- e2 h3];congr 1;field_simp[(by positivity:r ≠ 0)];ring
     _ <= ((X:Z)^(a/2))^(-(1/(2*r))):=qX (by positivity) g2 (by linarith[show 0 < 1/(2*r) by positivity])
     _ = _:=by rw[<- g5 w.le];congr 1;ring
  have gq:(200+10*Cv)*(TL.card:Z)*(Z0/j)<=1/D:=by
   have h1:(200+10*Cv)*(TL.card:Z)*(Z0/j)*lx^2<=1/(HU:Z)^2:=by
    calc _ <= (200+10*Cv)*(CL*lx^(4*l+2))*(X:Z)^(-(a/(4*r)))*lx^2:=by gcongr
      _ = (200+10*Cv)*CL*lx^(4*l+4)*(X:Z)^(-(a/(4*r))):=by rw[show 4*l+4=(4*l+2)+2 by omega,vA];ring
      _ <= 1/(HU:Z)^2:=fa
   rw[DN (by positivity)]
   linarith[(DN (C5 h9)).mp h1,show (200+10*Cv)*(TL.card:Z)*(Z0/j)*D=((200+10*Cv)*(TL.card:Z)*(Z0/j)*lx^2)*(HU:Z)^2 by dsimp[D];ring]
  have gw:120/(a*HU*lx)<=C4/2:=(by have h1:120/(a*HU*lx)<=120/a:=g8 (by norm_num) h7 (by rw[zr];exact o3 h7.le (by nlinarith only[h6,gu]));have gv:1<=r*HU/a:=(DN h7).mpr (by nlinarith only[h5,h6,gy]);exact (h1.trans (o3 (by positivity) gv)).trans (by rw[<- vC];dsimp[C4,A7,r,k0];ring_nf;positivity))
  calc _ <= ((200+10*Cv)*(TL.card:Z)*Z0)*Sp:=by
        have:=dY vi (by positivity:0<=200*(TL.card:Z)*(z:Z)^2)
        exact DE (by dsimp[Z0];linarith) (by positivity)
    _ = (120/(a*HU*lx))*((200+10*Cv)*(TL.card:Z)*(Z0/j)):=by dsimp[Sp];ring
    _ <= (C4/2)*(1/D):=f0 gw gq (by positivity) (by positivity)
    _ = _:=by ring
 have hm:=he.trans (dY gr (by have:0 < log (z:Z):=jj (by exact_mod_cast (by omega:1 < z));positivity));dsimp only[Cv,G2,Z0,r,k0,u5] at hg;rw[wy,wy] at hm;rw[wy] at hg
 linarith only [hm,fe,hg,show (C4/2)/D+(C4/2)/D=C4/D by ring]
set_option maxHeartbeats 800000 in
lemma O4 {q:V} [vz q] (χ:p6 q)
  {P Q HU:V} {a eU:Z}
  (hP:2^16<=P) (h:P<=Q) (hr:2<=HU)
  (he:0 < a) (ku:a<=1/80) (fb:0 < eU) :
  ∃ y0 X0:Z,16<=y0 /\ 16<=X0 /\ ∀ (X y:V),X0<=X->y0<=y->(y:Z)<=exp (sqrt (log (X:Z)))->exp ((1/8)*sqrt (log (X:Z)))<=y->∀ T:Z,1<=T->T<=X ->
    let J:=b1 P Q y;let PU:=⌊(X:Z)^a⌋₊;let QU:=⌊(X:Z)^(1/40:Z)⌋₊
    ∀ U':Finset Z,(∀ t∈U',|t|<=T /\ t∈s6 χ P Q (J-1))->(∀ t1∈U',∀ t2∈U',t1 ≠ t2->1<=|t1-t2|)->∑ t∈U',‖∑ v∈f7 PU QU HU,d4 (D6 χ) PU QU HU v t*d8 (D6 χ) (dF P Q J) PU QU X HU v t‖^2<=eU/8:=by
 classical
 have h7:16<=P:=by omega
 have hj:(2:Z)<=HU:=by exact_mod_cast hr
 have vw:(0:Z) < HU:=by linarith
 let E:Z:=4/a+1;let k0:=u5 a;let lU:=C3 a;let k2:Z:=((2^k0:V):Z);let Cv:=G2 a;let C4:=A7 HU a;let CL:=G3 a
 have gz:0 < C4:=by dsimp[C4,A7];positivity
 let e8:=sqrt (eU/(64*C4));obtain ⟨y8,X8,_,_,gu⟩:=o2 χ he ku (sqrt_pos.mpr (by positivity):0 < e8)
 have kb:=(f2 X8).and ((f2 (exp 40000)).and
  ((tendsto_rpow_atTop (by positivity:0 < a/(8*k2))).eventually (f2 (max (1000*(HU:Z)) (1000*k2)))))
 have ka:∀ᶠ X:Z in xG,60*(2*log (sqrt (log X)+2)+2)^6*log (Q:Z)^2<=log X^(1/6:Z) /\ 40*log X^(2/3:Z)*log (100*log X)+sqrt (log X)+log (10^6*(P:Z)*log X^7)<=(1/100:Z)*log X:=by
  have gd:=((dj 6 (by norm_num:(0:Z) < 1/6)).const_mul (60*4^6*log (Q:Z)^2)).eventually
   (Xv (by norm_num:60*4^6*log (Q:Z)^2*0 < 1))
  have gc:=((dj 1 (by norm_num:(0:Z) < 1/3)).const_mul (89:Z)).eventually
   (Xv (by norm_num:(89:Z)*0 < 1/100))
  refine tendsto_log_atTop.eventually (p:=fun u=>60*(2*log (sqrt u+2)+2)^6*log (Q:Z)^2<=u^(1/6:Z) /\ 40*u^(2/3:Z)*log (100*u)+sqrt u+log (10^6*(P:Z)*u^7)<=(1/100:Z)*u) ?_;filter_upwards [gd,gc,f2 (max (10^6*(P:Z)) 16)] with u fe gb hi;have g1:=(qs _ _).trans hi;have hz:=(qt _ _).trans hi;have ff:2<=log u:=(s8 (by linarith)).mpr (((s8 (by norm_num)).mp (Dm zf)).trans (by norm_num;linarith));refine ⟨?_,?_⟩
  .
   have h4:4<=sqrt u:=by rw[le_sqrt (by norm_num) (by linarith)];norm_num;linarith
   have fo:2*sqrt u<=u:=by rw[show 2*sqrt u=sqrt (4*u) by rw[Xt (by norm_num)];norm_num,ky (by linarith)];nlinarith only[g1]
   have g2:2*log (sqrt u+2)+2<=4*log u:=by linarith[dD (by positivity) (by linarith:sqrt u+2<=u)]
   have h1:60*(2*log (sqrt u+2)+2)^6*log (Q:Z)^2<=60*(4*log u)^6*log (Q:Z)^2:=(by have:0<=log (sqrt u+2):=a8 (by linarith[zC u]);gcongr)
   have h3:(60*(4*log u)^6*log (Q:Z)^2)/u^(1/6:Z) < 1:=by
    linarith[show 60*4^6*log (Q:Z)^2*(log u^6/u^(1/6:Z))=(60*(4*log u)^6*log (Q:Z)^2)/u^(1/6:Z) by ring]
   exact h1.trans (by linarith[(y9 (by positivity:0 < u^(1/6:Z))).mp h3])
  .
   have gp:(1:Z)<=P:=Di (by omega);have h1:log (100*u)<=2*log u:=(dD (by positivity) (by nlinarith only[hz,gp,g1]:100*u<=u^2)).trans (by rw[zw];norm_num);have h2:sqrt u<=u^(2/3:Z)*log u:=(by rw[xo];exact (dQ (by linarith) (by norm_num)).trans (o3 (by positivity) (by linarith)));have h3:log (10^6*(P:Z)*u^7)<=8*(u^(2/3:Z)*log u):=(by have fa:log (10^6*(P:Z)*u^7)<=8*log u:=(dD (by positivity) (by gcongr:10^6*(P:Z)*u^7<=u*u^7)).trans_eq (by rw[show u*u^7=u^8 by ring,zw];norm_num);exact fa.trans (by gcongr;exact E8 (by linarith) (one_le_rpow (by linarith) (by norm_num))))
   have fc:40*u^(2/3:Z)*log (100*u)+sqrt u+log (10^6*(P:Z)*u^7)<=89*(u^(2/3:Z)*log u):=by
    have:=dY h1 (by positivity:0<=40*u^(2/3:Z))
    linarith[show 40*u^(2/3:Z)*(2*log u)=80*(u^(2/3:Z)*log u) by ring]
   have fg:=mul_lt_mul_of_pos_right (by simpa using gb:89*(log u/u^(1/3:Z)) < 1/100) (by linarith:0 < u);have hu:u/u^(1/3:Z)=u^(2/3:Z):=(by rw[DU,<- u7 (by linarith),qv,<- vI (by linarith)];congr 1;norm_num)
   have fh:89*(log u/u^(1/3:Z))*u=89*(u^(2/3:Z)*log u):=by rw[<- hu];ring
   linarith
 have k1:∀ᶠ X:Z in xG,400000*X^(-(79/600:Z))<=1000*log X /\ 8000*(HU:Z)^2/log X<=eU/32 /\ (200+10*Cv)*CL*log X^(4*lU+4)*X^(-(a/(4*k2)))<=1/(HU:Z)^2 /\ 2*X<=(X^(a/2))^E:=by
  have h1:∀ᶠ X:Z in xG,400000*X^(-(79/600:Z))<=1000*log X:=by
   filter_upwards [((tendsto_rpow_neg_atTop (by norm_num:(0:Z) < 79/600)).const_mul 400000).eventually
    (wm (by norm_num:400000*(0:Z) < 1000)),tendsto_log_atTop.eventually (f2 (1:Z))] with X hA hB;linarith
  have h2:∀ᶠ X:Z in xG,8000*(HU:Z)^2/log X<=eU/32:=(by simpa[DU] using ((tendsto_inv_atTop_zero (𝕜:=Z)).comp tendsto_log_atTop).const_mul (8000*(HU:Z)^2) :
    jH (fun X=>8000*(HU:Z)^2/log X) xG (nhds 0)).eventually (wm (by positivity:0 < eU/32))
  have h3:∀ᶠ X:Z in xG,(200+10*Cv)*CL*log X^(4*lU+4)*X^(-(a/(4*k2)))<=1/(HU:Z)^2:=(by have ht:jH (fun X=>(200+10*Cv)*CL*(log X^(4*lU+4)/X^(a/(4*k2)))) xG (nhds 0):=(by simpa using (dj (4*lU+4) (by positivity:0 < a/(4*k2))).const_mul ((200+10*Cv)*CL));filter_upwards [ht.eventually (wm (by positivity:0 < 1/(HU:Z)^2)),f2 (1:Z)] with X hX fp;rw[u7 (by linarith),<- DU,kd];exact hX)
  have h4:∀ᶠ X:Z in xG,2*X<=(X^(a/2))^E:=by
   have gx:2<=(a/2)*E:=by dsimp[E];field_simp[he.ne'];linarith
   filter_upwards [f2 (2:Z)] with X hX;rw[<- g5 (by linarith)];exact (by rw[show X^(2:Z)=X^(2:V) by rw[<- l9];norm_num,sq];nlinarith only[hX]:2*X<=X^(2:Z)).trans (dQ (by linarith) gx)
  exact h1.and (h2.and (h3.and h4))
 obtain ⟨Xr,z⟩:=Filter.eventually_atTop.mp (kb.and (ka.and k1));refine ⟨max (max y8 (Q:Z)) 16,max Xr 16,qs _ _,qs _ _,?_⟩;intro X y hX h9 ha hk T hT hg J PU QU U' hf hq;have ⟨⟨hX_8,hXe,hX_a⟩,⟨hld,hce⟩,⟨hSt,hSe,hTt,hTp⟩⟩:=z (X:Z) ((qt _ _).trans hX);let f:=D6 χ;let ho:=dF P Q J;let VU:=f7 PU QU HU;let l:=log (X:Z);let Qu:=d4 f PU QU HU;let Ru:=d8 f ho PU QU X HU
 have r:(0:Z) < X:=by linarith[qs Xr 16]
 have ks:40000<=l:=(s8 r).mpr hXe
 have hd:0 < l:=by linarith
 have hy:Q<=y:=by exact_mod_cast ((qs y8 (Q:Z)).trans (qt _ _)).trans h9
 have fi:1000*(HU:Z)<=(X:Z)^a:=((qt _ _).trans hX_a).trans (dQ (by linarith) (v6 he.le (by
   have:1<=2^k0:=wv;dsimp[k2];exact_mod_cast (by omega:1<=8*2^k0))))
 have fn:16<=PU:=by exact_mod_cast (by linarith[l4 ((X:Z)^a)]:(16:Z)<=PU)
 have vd:=DO (by positivity:0<=(X:Z)^(1/40:Z));have fm:PU<=QU:=xB (dQ (by linarith) (by linarith))
 have fj:(VU.card:Z)<=(HU:Z)*l:=by
  have hn:log (QU:Z)<=(1/40)*l:=(dD (DD (by omega)) vd).trans (j9 r _).le
  exact (A8 (by omega) (by nlinarith only[hj,ks]:(1:Z)<=(1/2)*(HU*l))
   (by nlinarith only[dY hn vw.le,hj,ks])).trans_eq (by ring)
 have gk:=O2 χ hP h hXe hy ha hk hld hce hT hg U' hf hq;have gy:∑ t∈U',‖∑ v∈VU,Qu v t*Ru v t‖^2<=(VU.card:Z)*∑ v∈VU,∑ t∈U',‖Qu v t‖^2*‖Ru v t‖^2:=(by rw[z5,qc];exact D2 fun t _=>G7 VU (fun v=>Qu v t) (fun v=>Ru v t))
 have ga:∀ v∈VU,∑ t∈U',‖Qu v t‖^2*‖Ru v t‖^2<=4000/l^3+(C4/((HU:Z)^2*l^2))*e8^2:=fun v hv=>by
  let TS:=U'.filter fun t=>‖Qu v t‖<=l^(-2:Z);let TL:=U'.filter fun t=>¬ ‖Qu v t‖<=l^(-2:Z);rw[<- qY U' fun t=>‖Qu v t‖<=l^(-2:Z)];have ⟨_,_,hvl,hvh⟩:=B4 (by omega) (by omega) hr hv
  set Pv:=exp ((v:Z)/HU);set w:=dp X HU v;set M2:=dt X HU v
  have vi:(X:Z)^(39/40:Z)<=w:=by
   have h1:=g8 r.le (dE _) (hvh.trans vd)
   rw[show (X:Z)/(X:Z)^(1/40:Z)=(X:Z)^(39/40:Z) by rw[DU,<- u7 r.le,qv,<- vI r.ne'];congr 1;norm_num] at h1
   exact h1.trans (f1 _)
  have gl:∑ t∈TS,‖Qu v t‖^2*‖Ru v t‖^2<=4000/l^3:=by
   by_cases hE:M2 < w
   .
    have h0:∀ t,Ru v t=0:=fun t=>by simp[Ru,d8,js (show ¬ dp X HU v<=dt X HU v by omega)]
    simp only[h0,wC,sq,jq,Z6];positivity
   push Not at hE
   have ⟨_,_,_,hN2⟩:=G5 (by exact_mod_cast (by linarith:(1:Z)<=X):1<=X) HU v
   have gv:2<=w:=by exact_mod_cast ((by linarith:(2:Z)<=(X:Z)^a).trans (dQ (by linarith) (by linarith))).trans vi
   obtain ⟨a0,hc,h8⟩:=G4 χ ho PU QU X HU v;let aR:V->O:=fun di=>if di<=M2 then a0 di else 0
   have hReq':∀ t,Ru v t=Df aR (q6 w (2*w)) t:=fun t=>by
    dsimp[Ru];rw[h8];dsimp[Df,aR];symm
    rw[<- k8 (XF hN2) fun di hm gg=>by simp[show ¬ di<=M2 from fun gh=>gg (l2 ⟨(Dl hm).1,gh⟩)]]
    exact e9 fun di hm=>by rw[zP (Dl hm).2]
   have hh:=e7 gv hT TS
    (fun t ht=>(hf t (dO ht).1).1) (fun t1 h6 t2 h5 hp=>hq t1 (dO h6).1 t2 (dO h5).1 hp) aR
   dsimp only[Df] at hReq';simp_rw [<- hReq'] at hh
   have hb:=(D2 fun di (_:di∈q6 w (2*w))=>s9
    (by dsimp[aR];split_ifs;nlinarith only[hc di,n6 (a0 di)];simp:‖aR di‖^2<=1) (Dr (di:Z))).trans (I8 (by omega) (by omega) zf)
   have fk:(TS.card:Z)<=(X:Z)^((1:Z)/3+1/100):=(yK (α:=Z).mpr (t0 (xi _ U'))).trans gk
   have gm:∑ t∈TS,‖Ru v t‖^2<=4000*l:=by
    have gq:(0:Z) < w:=DD (by omega)
    have h1:(1000*(w:Z)*(1+log (2*T+2)))*(2/w)<=3000*l:=by
     rw[show (1000*(w:Z)*(1+log (2*T+2)))*(2/w)=2000*(1+log (2*T+2)) by field_simp[gq.ne'];ring]
     have hl:=dD (by linarith) (by linarith:2*T+2<=4*(X:Z));rw[log_mul (by norm_num) r.ne'] at hl;linarith[E9 4 2 2]
    have h2:(200000*(TS.card:Z)*sqrt T)*(2/w)<=1000*l:=by
     have fd:sqrt T<=(X:Z)^(1/2:Z):=by rw[<- xo];exact zJ hg
     calc (200000*(TS.card:Z)*sqrt T)*(2/w)=(400000*((TS.card:Z)*sqrt T))/w:=by ring
       _ <= (400000*((X:Z)^((1:Z)/3+1/100)*(X:Z)^(1/2:Z)))/(X:Z)^(39/40:Z):=by gcongr
       _ = 400000*(X:Z)^(-(79/600:Z)):=by rw[<- e2 r,kd,DU,<- u7 r.le,<- e2 r];congr 2;norm_num
       _ <= 1000*l:=hSt
    have hw:=hh.trans (dY hb (by have:0<=log (2*T+2):=a8 (by linarith);positivity));rw[wy] at hw;linarith
   have gf:(l^(-2:Z))^2=1/l^4:=by
    rw[<- l9,<- g5 hd.le,show -(2:Z)*(2:V)=-((4:V):Z) by norm_num,u7 hd.le,l9,zL]
   exact ((D2 fun t ht=>DE (dT (n6 _) (dO ht).2 2) (Dr _)).trans_eq
    (by rw[<- qc,gf])).trans ((dY gm (by positivity)).trans_eq (by field_simp[hd.ne']))
  have gw:∑ t∈TL,‖Qu v t‖^2*‖Ru v t‖^2<=(C4/((HU:Z)^2*l^2))*e8^2:=by
   have gn:∀ t∈TL,‖Ru v t‖<=e8:=fun t ht=>by
    have gr:2*(X:Z)^(1/2:Z)<=w:=((by gcongr;exact (by linarith:(2:Z)<=(X:Z)^a).trans (dQ (by linarith) (by linarith:a<=19/40)) :
      2*(X:Z)^(1/2:Z)<=(X:Z)^(19/40:Z)*(X:Z)^(1/2:Z)).trans_eq
      (by rw[<- e2 r];congr 1;norm_num)).trans vi
    have gs:(M2:Z)<=X:=(DO (by positivity)).trans ((g8 (by positivity) (by norm_num) (by linarith[l4 ((X:Z)^a)]:(2:Z)<=Pv)).trans_eq (by ring))
    have hx:=gu X hX_8 y J (fun j=>dz P Q j.1) (fun j=>dh P Q j.1)
     (((qt y8 (Q:Z)).trans (qt _ _)).trans h9) ha
     (fun j=>⟨by have:=DZ h7 h j.1;omega,dI h7 h j.1,dB h7 h j.2⟩)
     (fun _ _ gi=>K6 h7 h (Fin.val_ne_of_ne gi))
     HU v (by omega) gr gs t ((hf t (dO ht).1).1.trans hg)
    have go:Ru v t=@d8 (fun n=>(qD n:O)*χ n)
      (fun n=>∀ j:Fin J,∃ p∈q6 (dz P Q j.1) (dh P Q j.1),p.Prime /\ p ∣ n)
      _ (⌊(X:Z)^a⌋₊) (⌊(X:Z)^(1/40:Z)⌋₊) X HU v t:=by
     dsimp[Ru,d8,f,D6,ho,PU,QU];congr 1;ext di;simp only[q5,qb,dF]
    rw[go];exact hx
   have fl:=O3 χ hr he ku hXe hT hg hX_a hTt hTp hvl hvh TL
    (fun t ht=>(hf t (dO ht).1).1) (fun t1 h6 t2 h5 hp=>hq t1 (dO h6).1 t2 (dO h5).1 hp)
    (fun t ht=>(ZI (dO ht).2).le)
   exact ((D2 fun t ht=>dY (dT (n6 _) (gn t ht) 2) (Dr _)).trans_eq
    (ji _ _ _).symm).trans (by gcongr)
  exact qL gl gw
 have gj:e8^2=eU/(64*C4):=sq_sqrt (by positivity)
 calc _ <= (VU.card:Z)*∑ _v∈VU,(4000/l^3+(C4/((HU:Z)^2*l^2))*e8^2):=gy.trans (dY (D2 ga) (m3 _))
   _ = (VU.card:Z)^2*(4000/l^3+(C4/((HU:Z)^2*l^2))*e8^2):=by simp;ring
   _ <= ((HU:Z)*l)^2*(4000/l^3+(C4/((HU:Z)^2*l^2))*e8^2):=by gcongr
   _ = 4000*(HU:Z)^2/l+C4*e8^2:=by field_simp[vw.ne',hd.ne']
   _ <= eU/8:=by
       rw[gj,show C4*(eU/(64*C4))=eU/64 by field_simp[gz.ne']]
       dsimp[l];linarith[hSe,show 0<=4000*(HU:Z)^2/log (X:Z) by positivity,show 8000*(HU:Z)^2/log (X:Z)=2*(4000*(HU:Z)^2/log (X:Z)) by ring]
set_option maxHeartbeats 1200000 in
theorem O5 {q:V} [vz q] (χ:p6 q)
  {P Q:V} {eU:Z}
  (hP:2^16<=P) (l:P<=Q)
  (g2:10^5*(1+log (log (Q:Z)))<=log (P:Z))
  (vw:2*log (P:Z)<=log (Q:Z)) (hb:0 < eU) :
  ∃ y0 X0:Z,16<=y0 /\ 16<=X0 /\ ∀ (X y:V),X0<=X->y0<=y->(y:Z)<=exp (sqrt (log (X:Z)))->exp ((1/8)*sqrt (log (X:Z)))<=y->∀ T:Z,1<=T->T<=X->∫ t in (-T)..T,‖Df (D6 χ) ((q6 X (2*X)).filter (dF P Q (b1 P Q y))) t‖^2 <=10^6*(T*(Q:Z)/X+1)*((P:Z)^(-1/16:Z)+log (Q:Z)^2*(P:Z)^(-1/8:Z))+eU:=by
 classical
 have ks:16<=P:=by omega
 let HU:=⌈10^7/eU⌉₊+2;have fv:2<=HU:=by omega
 let a:Z:=min (1/400:Z) (eU/(10^10*exp 20));have gp:0 < a:=lt_min (by norm_num) (by positivity);have fm:a<=1/80:=(xM _ _).trans (by norm_num);obtain ⟨yu,Xu,h7,_,gs⟩:=O4 χ hP l fv gp fm hb
 have gl:∀ᶠ X:Z in xG,Xu<=X /\ exp 400<=X /\ 10^7/eU<=X /\ max (10^7/eU) 16<=(1/2)*X^a /\ sqrt (log X)+2<=(a/2)*log X /\ (4:Z)<=X^(a/2) /\ (4:Z)<=X^(1/400:Z):=by
  have h5:∀ᶠ X:Z in xG,sqrt (log X)+2<=(a/2)*log X:=(by filter_upwards [N8.eventually (Xv (by positivity:0 < a/2)),tendsto_log_atTop.eventually (f2 (1:Z))] with X hA hB;exact ((y9 (by linarith)).mp hA).le)
  exact (f2 Xu).and ((f2 (exp 400)).and ((f2 (10^7/eU)).and
   ((((tendsto_rpow_atTop gp).const_mul_atTop (by norm_num:(0:Z) < 1/2)).eventually (f2 _)).and
    (h5.and (((tendsto_rpow_atTop (by positivity:0 < a/2)).eventually (f2 4)).and
     ((tendsto_rpow_atTop (by norm_num:(0:Z) < 1/400)).eventually (f2 4)))))))
 obtain ⟨Xr,gf⟩:=Filter.eventually_atTop.mp gl;refine ⟨max yu (Q:Z),max Xr 16,h7.trans (qt _ _),qs _ _,?_⟩;intro X y hX h8 h4 h9 T hT k1;have ⟨hX_u,hXe,hXe1,hX_a,hsa,hXa2,hX4⟩:=gf (X:Z) ((qt _ _).trans hX);have hg:yu<=y:=(qt _ _).trans h8
 have hl:Q<=y:=by exact_mod_cast (qs yu (Q:Z)).trans h8
 let J:=b1 P Q y;let h0:=dF P Q J;let f:=D6 χ;let lx:=log (X:Z);have fu:=F0 ks l hl
 have h3:(0:Z) < X:=by linarith[qs Xr 16]
 have ff:0 < lx:=zq (by norm_num) ((s8 h3).mpr hXe)
 have ku:(y:Z) < (1/2)*(X:Z)^a:=by
  have h1:exp (sqrt lx)<=(X:Z)^(a/2):=by rw[qC h3,qv];exact Dv (by linarith)
  have h2:(X:Z)^(a/2)*(X:Z)^(a/2)=(X:Z)^a:=by rw[<- e2 h3];congr 1;ring
  nlinarith only[h4,h1,h2,hXa2,u6 h3 (a/2)]
 have gm:y<=X:=(by have h2:(X:Z)^a<=X:=(dQ (by linarith) (by linarith)).trans (xz _).le;exact_mod_cast (by linarith[u6 h3 a]:(y:Z)<=X));let F:=Df f ((q6 X (2*X)).filter h0);have go:=p5 ((q6 X (2*X)).filter h0) (fun n hn=>by have:=(Dl (dO hn).1).1;omega) f;let w:=⌊(X:Z)^a⌋₊;let QU:=⌊(X:Z)^(1/40:Z)⌋₊;let VU:=f7 w QU HU;let Be:Z->Z:=fun t=>2*‖F t-∑ v∈VU,d4 f w QU HU v t*d8 f h0 w QU X HU v t‖^2;let hU:Z->Z:=fun t=>2*‖∑ v∈VU,d4 f w QU HU v t*d8 f h0 w QU X HU v t‖^2;have hf:=M4 χ hP l fu (hl.trans gm) hT
 have kb:∀ j∈q6 1 (J-1),Continuous (a7 χ P Q J X j) /\ ∫ t in (-T)..T,a7 χ P Q J X j t<=250000*(T/(X:Z)+1)/(((j+1:V):Z)^2*P):=fun j hj=>by
  have fi:=Dl hj;exact M3 χ hP l g2 vw fi.1 (by omega) ((dB ks l (by omega)).trans gm) hT
 have k2:(1/2)*(X:Z)^a<=w:=by linarith[(qs (10^7/eU) 16).trans hX_a,l4 ((X:Z)^a)]
 have ba:16<=w:=by exact_mod_cast ((qs (10^7/eU) 16).trans hX_a).trans k2
 have ft:w<=QU:=xB (dQ (by linarith) (by linarith));have fs:QU<=X:=(by exact_mod_cast ((DO (by positivity)).trans ((dQ (by linarith) (by norm_num)).trans (xz _).le:(X:Z)^(1/40:Z)<=X):(QU:Z)<=X));have hi:Continuous Be:=DM.mul ((go.sub (o4 _ fun v _=>(H3 f w QU HU v).mul (I3 f h0 w QU X HU v (by omega)))).norm.pow 2);have gb:Continuous hU:=DM.mul ((o4 _ fun v _=>(H3 f w QU HU v).mul (I3 f h0 w QU X HU v (by omega))).norm.pow 2)
 have fw:∫ t in (-T)..T,Be t<=eU/4:=by
  have fz:y < w:=by exact_mod_cast ku.trans_le k2
  have hm:∀ p di,p.Prime->w<=p->p<=QU->1<=di->(h0 (p*di) ↔ h0 di):=fun p di fd wc _ _ =>⟨fun h i=>by
    obtain ⟨r,he,hd,hu⟩:=h i;rcases hd.dvd_mul.mp hu with h1 | h2
    .
     have:=(kh hd fd).mp h1
     have:=(Dl he).2.trans (dB ks l i.2);omega
    . exact ⟨r,he,hd,h2⟩,
   fun h i=>by obtain ⟨r,he,hd,hu⟩:=h i;exact ⟨r,he,hd,wp hu p⟩⟩
  have vd:=l7 (by omega:2<=w) ft fs (by omega:1<=HU) hT f
   (l1 χ) (fun p di _ _ _ _=>K5 χ p di) h0 h0 hm
  let Q2:=⌊(X:Z)^(1/200:Z)⌋₊;have gi:w<=Q2:=xB (dQ (by linarith) ((xM _ _).trans (by norm_num)));have gh:Q2<=QU:=xB (dQ (by linarith) (by norm_num))
  have wa:(((q6 X (2*X)).filter fun n=>h0 n /\ d7 w QU n=0).card:Z)/X<=eU/10^6:=by
   have fx:(q6 X (2*X)).filter (fun n=>h0 n /\ d7 w QU n=0) ⊆
     (q6 X (2*X)).filter fun n=>∀ p∈(q6 w Q2).filter qh,¬ p ∣ n:=fun n hn=>by
    simp only[q5,qb] at hn ⊢;refine ⟨hn.1,fun p hp fe=>?_⟩
    have:0 < d7 w QU n:=List.length_pos_of_mem (by
     rw[List.mem_filter,kz (by omega),vc]
     exact ⟨⟨hp.2,fe⟩,hp.1.1,hp.1.2.trans gh⟩)
    omega
   have hBQ':100*log (Q2:Z)<=log ((2*X-X+1:V):Z):=by
    rw[show 2*X-X+1=X+1 by omega]
    have h1:log (Q2:Z)<=(1/200)*lx:=(dD (by exact_mod_cast (by omega:0 < Q2)) (DO (by positivity))).trans (j9 h3 _).le;linarith[dD h3 (by push_cast;linarith:(X:Z)<=(X+1:V))]
   have fk:=b3 (by omega:3<=w) gi (by omega:1<=X) (by omega) hBQ'
   rw[show 2*X-X+1=X+1 by omega] at fk
   have fh:log (w:Z)<=a*lx:=(dD (by exact_mod_cast (by omega:0 < w)) (DO (by positivity))).trans (j9 h3 _).le
   have g1:(1/400)*lx<=log (Q2:Z):=by
    have fa:(X:Z)^(1/400:Z)*(X:Z)^(1/400:Z)=(X:Z)^(1/200:Z):=by rw[<- e2 h3];congr 1;norm_num
    have h1:(X:Z)^(1/400:Z)<=Q2:=by nlinarith only[fa,hX4,l4 ((X:Z)^(1/200:Z)),u6 h3 (1/400:Z)]
    rw[<- j9 h3];exact dD (by positivity) h1
   have fy:log (w:Z)/log (Q2:Z)<=400*a:=by
    calc _ <= (a*lx)/((1/400)*lx):=xD (by positivity) fh (by positivity) g1
      _ = 400*a:=by field_simp[ff.ne']
   calc _ <= (((q6 X (2*X)).filter fun n=>∀ p∈(q6 w Q2).filter qh,¬ p ∣ n).card:Z)/X:=by gcongr
     _ <= ((2*exp 20+1)*((X+1:V):Z)*(log (w:Z)/log (Q2:Z)))/X:=by gcongr
     _ = (2*exp 20+1)*(((X+1:V):Z)/X)*(log (w:Z)/log (Q2:Z)):=by ring
     _ <= (3*exp 20)*2*(400*a):=by
         have wu:((X+1:V):Z)/X<=2:=(b7 h3).mpr (by push_cast;linarith)
         have gy:2*exp 20+1<=3*exp 20:=by linarith[one_le_exp (by norm_num:(0:Z)<=20)]
         gcongr
     _ <= (3*exp 20)*2*(400*(eU/(10^10*exp 20))):=by gcongr;exact xn _ _
     _ = 2400/10^10*eU:=by field_simp[(dE 20).ne'];ring
     _ <= eU/10^6:=by linarith
  have hx:∀ z:Z,0 < z->10^7/eU<=z->1/z<=eU/10^7:=fun z hz fg=>by
   rw[qo hz (by norm_num)];linarith[(b7 hb).mp fg]
  have wo:=hx HU (by positivity) (by dsimp[HU];push_cast;linarith[f1 (10^7/eU)]);have we:=hx w (by exact_mod_cast (by omega:0 < w)) (((qt _ _).trans hX_a).trans k2);have wd:=hx X h3 hXe1;dsimp only at vd;dsimp[Be,F,Df,VU,f7];rw[r7]
  calc 2*_<=2*(40000*(T/(X:Z)+1)*(1/HU+1/w+1/X+(((q6 X (2*X)).filter fun n=>h0 n /\ d7 w QU n=0).card:Z)/X)):=by gcongr
    _ <= 2*(40000*2*(eU/10^7+eU/10^7+eU/10^7+eU/10^6)):=by
        have:T/(X:Z)+1<=2:=by linarith[(zR h3).mpr k1]
        gcongr
    _ <= eU/4:=by linarith
 let Bt:Z->Z:=fun t=>p4 χ P Q J X t+(∑ j∈q6 1 (J-1),a7 χ P Q J X j t)+Be t;have gw:∀ t,0<=p4 χ P Q J X t:=fun _=>XU (by positivity) (zk (by positivity) (z7 fun _ _=>by positivity));have hw:∀ j t,0<=a7 χ P Q J X j t:=fun _ _=>XU (by positivity) (zk (by positivity) (z7 fun _ _=>z7 fun _ _=>by positivity))
 have fc:∀ t∈xa (-T) T,‖F t‖^2<=Bt t+if t∈s6 χ P Q (J-1) then hU t else 0:=fun t _=>by
  by_cases htU:t∈s6 χ P Q (J-1)
  . rw[zP htU];have h1:=G8 (F t) (∑ v∈VU,d4 f w QU HU v t*d8 f h0 w QU X HU v t);have hr:0<=∑ j∈q6 1 (J-1),a7 χ P Q J X j t:=z7 fun j _=>hw j t;dsimp[Bt,Be,hU];linarith only [h1,gw t,hr]
  .
   rw[zi htU,xL]
   have k0:∃ j < J,t ∉ s6 χ P Q j:=⟨J-1,by omega,htU⟩
   let j0:=XW k0;have gn:=Qr k0;by_cases hj0:j0=0
   .
    have vi:t ∉ s6 χ P Q 0:=hj0 ▸ gn.2;have gk:‖F t‖^2<=p4 χ P Q J X t:=(by let H0:=m4 P 0;let V0:=f7 P Q H0;let R0:=d8 f (a6 P Q J 0) P Q X H0;have h2:=G8 (F t) (∑ v∈V0,d4 f P Q H0 v t*R0 v t);have ka:‖∑ v∈V0,d4 f P Q H0 v t*R0 v t‖^2 <=(V0.card:Z)*∑ v∈V0,exp ((v:Z)/H0)^(-1/4:Z)*‖R0 v t‖^2:=(by refine (G7 V0 (fun v=>d4 f P Q H0 v t) (fun v=>R0 v t)).trans (dY (D2 fun v hv=>?_) (m3 _));have gg:‖d4 f P Q H0 v t‖<=exp ((v:Z)/H0)^(-mα 0):=ZJ fun hy=>vi ⟨v,hv,hy⟩;have hk:‖d4 f P Q H0 v t‖^2<=exp ((v:Z)/H0)^(-1/4:Z):=(dT (n6 _) gg 2).trans (by rw[<- l9,<- g5 (dE _).le];dsimp[mα];norm_num);gcongr);dsimp[p4];linarith only [h2,ka]);have hr:0<=∑ j∈q6 1 (J-1),a7 χ P Q J X j t:=z7 fun j _=>hw j t
    dsimp[Bt];linarith only [gk,hr,show 0<=Be t by positivity]
   .
    have gz:t∈s6 χ P Q (j0-1):=by
     by_contra hnt;exact Jk k0 (by omega:j0-1 < j0) ⟨by omega,hnt⟩
    obtain ⟨v',hv',fr⟩:=gz
    have gj:‖F t‖^2<=a7 χ P Q J X j0 t:=by
     let Pj:=dz P Q j0;let Qj:=dh P Q j0;let Hj:=m4 P j0;let Vj:=f7 Pj Qj Hj;let P':=dz P Q (j0-1);let Q':=dh P Q (j0-1);let H':=m4 P (j0-1);let V':=f7 P' Q' H';let Rj:=d8 f (a6 P Q J j0) Pj Qj X Hj;let h6:=d4 f P' Q' H';have h2:=G8 (F t) (∑ v∈Vj,d4 f Pj Qj Hj v t*Rj v t)
     have ka:‖∑ v∈Vj,d4 f Pj Qj Hj v t*Rj v t‖^2 <=(Vj.card:Z)*∑ v∈Vj,∑ w'∈V',exp ((v:Z)/Hj)^(-2*mα j0)*exp ((w':Z)/H')^(2*mα (j0-1)*(g7 Hj H' v w':Z))*‖h6 w' t^g7 Hj H' v w'*Rj v t‖^2:=by
      refine (G7 Vj (fun v=>d4 f Pj Qj Hj v t) (fun v=>Rj v t)).trans (dY (D2 fun v hv=>?_) (m3 _))
      have hk:‖d4 f Pj Qj Hj v t‖^2<=exp ((v:Z)/Hj)^(-2*mα j0):=(dT (n6 _) (ZJ fun hy=>gn.2 ⟨v,hv,hy⟩) 2).trans_eq
        (by dsimp[Hj,j0];rw[<- l9,<- g5 (dE _).le];congr 1;push_cast;ring)
      have ga:1<=exp ((v':Z)/H')^(2*mα (j0-1)*(g7 Hj H' v v':Z))*‖h6 v' t^g7 Hj H' v v'‖^2:=by
       have fl:1<=exp ((v':Z)/H')^mα (j0-1)*‖h6 v' t‖:=(by have h1:=dY fr.le (u6 (dE ((v':Z)/H')) (mα (j0-1))).le;rwa[<- e2 (dE _),add_neg_cancel,rpow_zero] at h1);have hh:=zv fl (n:=2*g7 Hj H' v v');rw[zM,<- l9,<- g5 (dE _).le,qv 2,v1,<- vW] at hh
       rwa[show mα (j0-1)*((g7 Hj H' v v'*2:V):Z)=2*mα (j0-1)*(g7 Hj H' v v':Z) by push_cast;ring] at hh
      have fb:exp ((v:Z)/Hj)^(-2*mα j0)*‖Rj v t‖^2 <=exp ((v:Z)/Hj)^(-2*mα j0)*exp ((v':Z)/H')^(2*mα (j0-1)*(g7 Hj H' v v':Z)) *‖h6 v' t^g7 Hj H' v v'*Rj v t‖^2:=by
       rw[q8,zM]
       calc _ <= (exp ((v:Z)/Hj)^(-2*mα j0)*‖Rj v t‖^2)*(exp ((v':Z)/H')^(2*mα (j0-1)*(g7 Hj H' v v':Z))*‖h6 v' t^g7 Hj H' v v'‖^2):=o3 (by positivity) ga
         _ = _:=by ring
      exact (DE hk (Dr _)).trans (fb.trans (wi (f:=fun w':V=>exp ((v:Z)/Hj)^(-2*mα j0)*exp ((w':Z)/H')^(2*mα (j0-1)*(g7 Hj H' v w':Z))*‖h6 w' t^g7 Hj H' v w'*Rj v t‖^2)
        (fun _ _=>by positivity) hv'))
     dsimp[a7];linarith only [h2,ka]
    have:=wi (fun j _=>hw j t) (l2 ⟨by omega,by omega⟩:j0∈q6 1 (J-1))
    dsimp[Bt];linarith only [gj,this,gw t,show 0<=Be t by positivity]
 let eps_s:=eU/(16*(2*T+2));have hc:Continuous (fun t=>∑ j∈q6 1 (J-1),a7 χ P Q J X j t):=o4 _ fun j hj=>(kb j hj).1;have gd:Continuous Bt:=(hf.1.add hc).add hi;have gc:Continuous (fun t=>‖F t‖^2):=go.norm.pow 2
 obtain ⟨Ue,Uo,gr,fp,gq,fn,ha⟩:=P3 (eps_s:=eps_s) hT (by dsimp[eps_s];positivity) gc
   gd gb (fun _=>by positivity) (s6 χ P Q (J-1)) fc
 have fq:∑ t∈Ue,hU t<=eU/4:=by
  have:=gs X y hX_u hg h4 h9 T hT k1 Ue (fun t ht=>⟨(gr t ht).2,(gr t ht).1⟩) fp
  dsimp[hU];rw[<- qc];linarith only [this]
 have fo:∑ t∈Uo,hU t<=eU/4:=by
  have:=gs X y hX_u hg h4 h9 T hT k1 Uo (fun t ht=>⟨(gq t ht).2,(gq t ht).1⟩) fn
  dsimp[hU];rw[<- qc];linarith only [this]
 have gu:∫ t in (-T)..T,(∑ j∈q6 1 (J-1),a7 χ P Q J X j t) <=250000*(T*(Q:Z)/X+1)*(P:Z)^(-1/16:Z):=by
  rw[F5 _ fun j hj=>(kb j hj).1];have gx:1/(P:Z)<=(P:Z)^(-1/16:Z):=(by rw[zL,<- jM];exact dQ (by exact_mod_cast (by omega:1<=P)) (by norm_num))
  have wz:T/(X:Z)+1<=T*Q/X+1:=by gcongr;exact o3 (by linarith) (by exact_mod_cast (by omega:1<=Q))
  calc ∑ j∈q6 1 (J-1),∫ t in (-T)..T,a7 χ P Q J X j t
      <= ∑ j∈q6 1 (J-1),250000*(T/(X:Z)+1)/(((j+1:V):Z)^2*P):=D2 fun j hj=>(kb j hj).2
    _ = (250000*(T/(X:Z)+1)*(1/P))*∑ j∈q6 1 (J-1),(1:Z)/(((j+1:V):Z)^2):=by
        rw[qc];exact e9 fun _ _=>by ring
    _ <= (250000*(T/(X:Z)+1)*(1/P))*1:=dY (I9 (J-1)) (by positivity)
    _ <= 250000*(T*Q/X+1)*(P:Z)^(-1/16:Z):=by rw[zc];gcongr
 have gv:∫ t in (-T)..T,Bt t=(∫ t in (-T)..T,p4 χ P Q J X t)+(∫ t in (-T)..T,∑ j∈q6 1 (J-1),a7 χ P Q J X j t)+∫ t in (-T)..T,Be t:=by
  dsimp[Bt]
  rw[y4 (f:=fun t=>p4 χ P Q J X t+∑ j∈q6 1 (J-1),a7 χ P Q J X j t)
    ((hf.1.add hc).intervalIntegrable _ _) (n7 hi),
   y4 (hf.1.intervalIntegrable _ _) (n7 hc)]
 have fj:(2*T+2)*eps_s=eU/16:=by dsimp[eps_s];field_simp[(by linarith:(0:Z) < 2*T+2).ne']
 have hq:0<=(T*(Q:Z)/X+1)*(P:Z)^(-1/16:Z):=by positivity
 have ho:0<=(T*(Q:Z)/X+1)*(log (Q:Z)^2*(P:Z)^(-1/8:Z)):=by positivity
 dsimp only[F,J,h0] at ha gv gu ⊢
 linarith only [ha,gv,hf.2,gu,fw,fq,fo,fj,hq,ho,hb,show (T*(Q:Z)/X+1)*((P:Z)^(-1/16:Z)+log (Q:Z)^2*(P:Z)^(-1/8:Z)) =(T*(Q:Z)/X+1)*(P:Z)^(-1/16:Z)+(T*(Q:Z)/X+1)*(log (Q:Z)^2*(P:Z)^(-1/8:Z)) by ring]
def e3 (h x:Z):Z:=max 0 (h - |x|)
def DR (h t:Z):Z :=
 if t=0 then h^2 else (2-2*cos (h*t))/t^2
lemma B1 (h t:Z):0<=DR h t:=by
 dsimp[DR];split_ifs
 . positivity
 . exact zQ (by linarith[cos_le_one (h*t)]) (Dr _)
lemma L3 {h:Z} (_hδ:0 < h) (t:Z):DR h t<=h^2:=by
 dsimp[DR];split_ifs with ht
 . exact zf
 .
  rw[b7 (sq_pos_of_ne_zero ht)]
  have l:2-2*cos (h*t)=4*sin (h*t/2)^2:=by
   have:=cos_two_mul (h*t/2);rw[show 2*(h*t/2)=h*t by ring] at this
   nlinarith only[this,sin_sq_add_cos_sq (h*t/2)]
  have j:sin (h*t/2)^2<=(h*t/2)^2:=(by rw[<- vy (sin _),<- vy (h*t/2)];exact dT (zl _) abs_sin_le_abs 2)
  linarith[show 4*(h*t/2)^2=h^2*t^2 by ring]
lemma L4 (h:Z) {t:Z} (ht:t ≠ 0):DR h t<=4/t^2:=by dsimp[DR];rw[zi ht];exact s9 (by linarith[neg_one_le_cos (h*t)]) (Dr _)
lemma F3 {h:Z} (hδ:0 < h):Integrable (DR h):=by
 have r:QY (DR h):=by
  unfold DR
  exact Measurable.ite (measurableSet_singleton 0) vu
   ((vu.sub (vu.mul (continuous_cos.measurable.comp (vu.mul measurable_id)))).div (measurable_id.pow_const 2))
 refine (integrable_inv_one_add_sq.const_mul (2*h^2+8)).mono' r.aestronglyMeasurable (B2 fun t=>?_);rw[xb (B1 h t)];by_cases ht1:|t|<=1
 .
  have j:t^2<=1:=by rw[<- vy];nlinarith only[ht1,zl t]
  exact (L3 hδ t).trans (by rw[<- DU,DN (by positivity)];nlinarith only[j,Dr h])
 .
  push Not at ht1
  have l:t ≠ 0:=fun h0=>by rw[h0,Xs] at ht1;linarith
  have j:1<=t^2:=by rw[<- vy];nlinarith only[ht1,zl t]
  exact (L4 h l).trans (by
   rw[<- DU,qo (sq_pos_of_ne_zero l) (by positivity)];nlinarith only[j,Dr h])
lemma P0 {j:Z} (hδ:0 < j) (t:Z) :
  ∫ x:Z,dL (-I*(t:O)*(x:O))*((e3 j x:Z):O)=((DR j t:Z):O):=by
 have h3:∀ x:Z,x ∉ xa (-j) j->dL (-I*(t:O)*(x:O))*((e3 j x:Z):O)=0:=fun x hx=>by
  rw[Ze,not_and_or,not_le,not_le] at hx;have h6:j<=|x|:=hx.elim (fun h=>by rw[yF (by linarith)];linarith) (fun h=>by rw[xK (by linarith)];linarith);simp[e3,kV (by linarith:j - |x|<=0)]
 rw[show ∫ x:Z,dL (-I*(t:O)*(x:O))*((e3 j x:Z):O) =∫ x in (-j)..j,dL (-I*(t:O)*(x:O))*((e3 j x:Z):O) by
  rw[integral_of_le (by linarith),setIntegral_congr_set Ioc_ae_eq_Icc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero h3).symm]
 have h2:Continuous (e3 j):=DM.max (DM.sub continuous_abs);have v:Continuous fun x:Z=>dL (-I*(t:O)*(x:O))*((e3 j x:Z):O):=(Complex.continuous_exp.comp (DM.mul wq)).mul (wq.comp h2);have h5:Continuous fun x:Z=>dL (I*(t:O)*(x:O))*((e3 j x:Z):O):=(Complex.continuous_exp.comp (DM.mul wq)).mul (wq.comp h2);rw[<- i7 (b:=0) (n7 v) (n7 v)]
 have h0:∫ x in (-j)..0,dL (-I*(t:O)*(x:O))*((e3 j x:Z):O) =∫ x in (0:Z)..j,dL (I*(t:O)*(x:O))*((e3 j x:Z):O):=by
  have w:=integral_comp_neg (a:=(0:Z)) (b:=j)
   (f:=fun x:Z=>dL (-I*(t:O)*(x:O))*((e3 j x:Z):O))
  simp only[Xn] at w;rw[<- w]
  exact integral_congr fun x _=>by dsimp[e3];rw[yP];congr 2;push_cast;ring
 rw[h0,<- y4 (n7 h5) (n7 v)]
 have h4:∀ x∈wr (0:Z) j,dL (I*(t:O)*(x:O))*((e3 j x:Z):O)+dL (-I*(t:O)*(x:O))*((e3 j x:Z):O)=(((2*cos (t*x)*(j-x):Z)):O):=fun x hx=>by
  rw[jP hδ.le] at hx
  rw[show e3 j x=j-x by dsimp[e3];rw[qz hx.1,kx (by linarith[hx.2])]]
  have l:dL (I*(t:O)*(x:O))+dL (-I*(t:O)*(x:O))=((2*cos (t*x):Z):O):=by
   have w:dL (I*(t:O)*(x:O))+dL (-I*(t:O)*(x:O))=2*XM ((t*x:Z):O):=(by rw[XM];field_simp;congr 1 <;> congr 1 <;> push_cast <;> ring)
   rw[w,<- Complex.ofReal_cos,zu,Complex.ofReal_ofNat]
  push_cast at l ⊢;linear_combination ((j:O)-(x:O))*l
 rw[integral_congr h4,M5];congr 1;by_cases ht:t=0
 . subst ht;simp only[DR,↓kU];have hd:∀ x∈wr (0:Z) j,HasDerivAt (fun x:Z=>2*j*x-x^2) (2*cos (0*x)*(j-x)) x:=fun x _ =>(((hasDerivAt_id x).const_mul (2*j)).sub (hasDerivAt_pow 2 x)).congr_deriv (by simp;ring);rw[integral_eq_sub_of_hasDerivAt hd ((by fun_prop:Continuous fun x:Z=>2*cos (0*x)*(j-x)).intervalIntegrable _ _)];ring
 .
  simp only[DR,zi ht]
  have hd:∀ x∈wr (0:Z) j,HasDerivAt (fun x:Z=>2*(j-x)*sin (t*x)/t-2*cos (t*x)/t^2) (2*cos (t*x)*(j-x)) x:=fun x _=>by
   have r:HasDerivAt (fun x:Z=>t*x) t x:=by simpa using (hasDerivAt_id x).const_mul t
   have z:HasDerivAt (fun x:Z=>sin (t*x)) (cos (t*x)*t) x:=(hasDerivAt_sin (t*x)).comp x r;have l:HasDerivAt (fun x:Z=>cos (t*x)) (-sin (t*x)*t) x:=(hasDerivAt_cos (t*x)).comp x r
   have w:HasDerivAt (fun x:Z=>2*(j-x)) (-2) x:=by simpa using ((hasDerivAt_const x j).sub (hasDerivAt_id x)).const_mul 2
   exact (((w.mul z).div_const t).sub ((l.const_mul 2).div_const (t^2))).congr_deriv (by field_simp[ht];ring)
  rw[integral_eq_sub_of_hasDerivAt hd ((by fun_prop:Continuous fun x:Z=>2*cos (t*x)*(j-x)).intervalIntegrable _ _)];simp[qv t j];ring
open Classical in
lemma O9 {A B:V} {j:Z} (hA:1<=A) (hr:A<=B) (hδ:0 < j)
  (S:Finset V) (hS:S ⊆ q6 A B) (a:V->O) :
  ∫ u in (log (A:Z)-j)..(log (B:Z)),‖∑ n∈filter (fun n:V=>u < log (n:Z) /\ log (n:Z)<=u+j) S,a n/(n:O)‖^2 =(1/(2*qR))*∫ t:Z,DR j t*‖Df a S t‖^2:=by
 have hf:(0:Z) < A:=by exact_mod_cast hA
 have ha:log (A:Z)-j<=log (B:Z):=by linarith[dD hf (by exact_mod_cast hr:(A:Z)<=B)]
 have he:Continuous fun x:Z=>((e3 j x:Z):O):=wq.comp (DM.max (DM.sub continuous_abs))
 have hl:Integrable fun x:Z=>((e3 j x:Z):O):=he.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-j) (b:=j)) fun x hx=>by
   by_contra hnot;simp only[Ze,not_and_or,not_le] at hnot
   have ht:j<=|x|:=hnot.elim (fun h=>by rw[yF (by linarith)];linarith) (fun h=>by rw[xK (by linarith)];linarith)
   exact (Function.mem_support.mp hx) (by dsimp[e3];rw[kV (by linarith)];simp))
 have hc:Integrable fun t:Z=>((DR j t:Z):O):=(F3 hδ).ofReal;have h6:=Dt he hl hc (P0 hδ);apply Complex.ofReal_injective
 have h8:(((1/(2*qR))*∫ t:Z,DR j t*‖Df a S t‖^2:Z):O) =∑ di∈S,∑ n∈S,(a di/(di:O))*x1 O (a n/(n:O))*((e3 j (log ((n:Z)/di)):Z):O):=by
  rw[zu,show ((∫ t:Z,DR j t*‖Df a S t‖^2:Z):O) =∫ t:Z,((DR j t*‖Df a S t‖^2:Z):O) from (integral_ofReal (𝕜:=O)).symm]
  have h0:∀ k∈S,∀ t:Z,(k:O)^(-(1:O)-I*(t:O))=(k:O)⁻¹*dL (-I*(t:O)*((log (k:Z):Z):O)):=fun k hk t=>by
   have hj:1<=k:=hA.trans (Dl (hS hk)).1
   have z:(0:Z) < k:=by exact_mod_cast hj
   rw[zI (by exact_mod_cast (by omega:k ≠ 0)),show (k:O)=((k:Z):O) by simp,<- Complex.ofReal_log z.le,show ((log (k:Z):Z):O)*(-(1:O)-I*(t:O)) =(((-log (k:Z):Z)):O)+(-I*(t:O)*((log (k:Z):Z):O)) by push_cast;ring,zG,<- Complex.ofReal_exp,exp_neg,exp_log z,Complex.ofReal_inv,Complex.ofReal_natCast]
  have h7:∀ t:Z,((DR j t*‖Df a S t‖^2:Z):O) =∑ di∈S,∑ n∈S,(a di/(di:O))*x1 O (a n/(n:O))*(dL (I*(t:O)*((log ((n:Z)/di):Z):O))*((DR j t:Z):O)):=fun t=>by
   dsimp[Df];rw[zu,yJ,<- Zb,ki,x8,qc]
   refine e9 fun di hm=>by
    rw[qc];refine e9 fun n hn=>?_
    have r:(0:Z) < di:=by exact_mod_cast (hA.trans (Dl (hS hm)).1)
    have v:(0:Z) < n:=by exact_mod_cast (hA.trans (Dl (hS hn)).1)
    have hq:x1 O ((n:O)^(-(1:O)-I*(t:O)))=(n:O)⁻¹*dL (I*(t:O)*((log (n:Z):Z):O)):=(by rw[h0 n hn t,xV,map_inv₀,map_natCast,<- Zs];simp only[xV,map_neg,Complex.conj_I,Complex.conj_ofReal];congr 2;ring);rw[xV,h0 di hm t,hq,log_div v.ne' r.ne',map_div₀,map_natCast,DU,DU]
    have hp:dL (-I*(t:O)*((log (di:Z):Z):O))*dL (I*(t:O)*((log (n:Z):Z):O)) =dL (I*(t:O)*(((log (n:Z)-log (di:Z):Z)):O)):=by rw[<- zG];congr 1;push_cast;ring
    linear_combination ((DR j t:Z):O)*a di*(di:O)⁻¹*x1 O (a n)*(n:O)⁻¹*hp
  have hb:∀ di n:V,Integrable fun t:Z=>(a di/(di:O))*x1 O (a n/(n:O))*(dL (I*(t:O)*((log ((n:Z)/di):Z):O))*((DR j t:Z):O)):=fun di n =>Integrable.const_mul ((F3 hδ).mono'
    (((Complex.continuous_exp.comp ((DM.mul wq).mul DM)).aestronglyMeasurable).mul hc.aestronglyMeasurable)
    (B2 fun t=>by
     dsimp only[Pi.mul_apply,vq]
     rw[q8,zW,xb (B1 j t),show I*(t:O)*((log ((n:Z)/di):Z):O)=((t*log ((n:Z)/di):Z):O)*I by push_cast;ring,jg,zb])) _
  simp_rw [h7]
  rw[integral_finsetSum _ fun di _=>integrable_finsetSum _ fun n _=>hb di n,qc];refine e9 fun di _=>?_;rw[integral_finsetSum _ fun n _=>hb di n,qc];refine e9 fun n _=>?_;rw[integral_const_mul,<- zr,qv (((1/(2*qR):Z):O)),zr,h6]
 have h9:((∫ u in (log (A:Z)-j)..(log (B:Z)),‖∑ n∈filter (fun n:V=>u < log (n:Z) /\ log (n:Z)<=u+j) S,a n/(n:O)‖^2:Z):O) =∑ di∈S,∑ n∈S,(a di/(di:O))*x1 O (a n/(n:O))*((e3 j (log ((n:Z)/di)):Z):O):=by
  let h1 (di n:V):=QR (max (log (di:Z)) (log (n:Z))-j) (min (log (di:Z)) (log (n:Z)));let l (di n:V) (u:Z):O:=(a di/(di:O))*x1 O (a n/(n:O))*((Qq (h1 di n) (fun _=>(1:Z)) u:Z):O);rw[<- M5]
  have hg:∀ u:Z,((‖∑ n∈filter (fun n:V=>u < log (n:Z) /\ log (n:Z)<=u+j) S,a n/(n:O)‖^2:Z):O) =∑ di∈S,∑ n∈S,l di n u:=fun u=>by
   rw[yJ,<- Zb,ki,qG,qG,x8];refine e9 fun di _=>e9 fun n _=>?_;have w:(u < log (di:Z) /\ log (di:Z)<=u+j) /\ (u < log (n:Z) /\ log (n:Z)<=u+j) ↔ u∈h1 di n:=(by simp only[h1,Set.mem_Ico,v8,QW,lt_min_iff];tauto);dsimp[l]
   by_cases hm:u < log (di:Z) /\ log (di:Z)<=u+j <;> by_cases hn:u < log (n:Z) /\ log (n:Z)<=u+j
   . simp[hm,hn,vK (w.mp ⟨hm,hn⟩)]
   . simp[hm,hn,jb (fun h=>hn (w.mpr h).2)]
   . simp[hm,hn,jb (fun h=>hm (w.mpr h).1)]
   . simp[hm,hn,jb (fun h=>hm (w.mpr h).1)]
  have hd:∀ di n:V,zD (l di n) volume (log (A:Z)-j) (log (B:Z)):=fun di n=>by
   refine ZX ?_ _;have h2:zD (Qq (h1 di n) (fun _=>(1:O))) volume (log (A:Z)-j) (log (B:Z)):=IntegrableOn.intervalIntegrable (by rw[jP ha];exact (integrableOn_const (hs:=measure_Icc_lt_top.ne)).indicator va)
   exact h2.congr fun u _=>by by_cases hu:u∈h1 di n <;> simp[hu]
  simp_rw [hg]
  rw[qA (f:=fun di u=>∑ n∈S,l di n u) fun di _=>by
   have:(fun u=>∑ n∈S,l di n u)=∑ n∈S,l di n:=by ext u;simp
   rw[this];exact IntervalIntegrable.sum S fun n _=>hd di n]
  refine e9 fun di hm=>?_;rw[qA fun n _=>hd di n];refine e9 fun n hn=>?_;dsimp[l];rw[r7,M5];congr 2;have h5:=Dl (hS hm);have hh:=Dl (hS hn)
  have r:(0:Z) < di:=by exact_mod_cast (hA.trans h5.1)
  have v:(0:Z) < n:=by exact_mod_cast (hA.trans hh.1)
  set c:=max (log (di:Z)) (log (n:Z))-j;set d:=min (log (di:Z)) (log (n:Z))
  rw[integral_of_le ha,integral_indicator va,setIntegral_const,jK,zc,Measure.real_def,Measure.restrict_apply va]
  have hi:volume (QR c d ∩ vh (log (A:Z)-j) (log (B:Z)))=volume (QR c d):=by
   have h4:log (A:Z)-j<=c:=by dsimp[c];linarith[qt (log (di:Z)) (log (n:Z)),dD hf (by exact_mod_cast h5.1:(A:Z)<=di)]
   have h3:d<=log (B:Z):=min_le_of_left_le (dD r (by exact_mod_cast h5.2));exact le_antisymm (measure_mono Set.inter_subset_left) ((by rw[volume_Ico,volume_Ioo]:volume (QR c d)=volume (Set.Ioo c d)).le.trans (measure_mono fun u hu=>⟨⟨hu.1.le,hu.2⟩,wP h4 hu.1,hu.2.le.trans h3⟩))
  rw[hi,volume_Ico]
  have ho:d-c=j - |log ((n:Z)/di)|:=by
   dsimp[c,d];rw[log_div v.ne' r.ne'];rcases y1 (log (di:Z)) (log (n:Z)) with h | h
   . rw[Qk h,kx h,qz (by linarith)];ring
   . rw[vH h,kV h,ju (by linarith)];ring
  rw[ho];dsimp[e3]
  by_cases hnon:0<=j - |log ((n:Z)/di)|
  . rw[ENNReal.toReal_ofReal hnon,kx hnon]
  . rw[ENNReal.ofReal_of_nonpos (le_of_not_ge hnon),ENNReal.toReal_zero,kV (le_of_not_ge hnon)]
 rw[h9,h8]
lemma P2 {A B:V} {z T1:Z} (hA:1<=A) (hr:A<=B) (hB:B<=4*A)
  (hδ:0 < z) (hw:1<=T1) (S:Finset V) (hS:S ⊆ q6 A B) (a:V->O) (ha:∀ n∈S,‖a n‖<=1) :
  ∫ t:Z,DR z t*‖Df a S t‖^2 <=z^2*(∫ t in (-T1)..T1,‖Df a S t‖^2)+256/(T1*A)+2048/T1^2:=by
 let F:=Df a S;have l:=p5 S (fun n hn=>hA.trans (Dl (hS hn)).1) a
 have hq:∀ t:Z,‖F t‖<=S.card:=fun t=>(qe _ _).trans ((D2 fun n hn=>by
  have h9:1<=n:=hA.trans (Dl (hS hn)).1
  have h4:(0:Z) < n:=by exact_mod_cast h9
  rw[q8,show (n:O)=((n:Z):O) by simp,qi h4,show (-(1:O)-I*(t:O)).re=-1 by simp,jM]
  exact jL (ha n hn) (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast h9)):∑ n∈S,_<=∑ _n∈S,(1:Z)).trans (by simp))
 let g:Z->Z:=fun t=>DR z t*‖F t‖^2
 have h:Integrable g:=((F3 hδ).const_mul ((S.card:Z)^2)).mono'
   ((F3 hδ).aestronglyMeasurable.mul (l.norm.pow 2).aestronglyMeasurable)
   (B2 fun t=>by
    rw[xb (zk (B1 z t) (Dr _)),qv ((S.card:Z)^2)]
    exact dY (dT (n6 _) (hq t) 2) (B1 z t))
 have v:(0:Z) < A:=by exact_mod_cast hA
 have hc:0 < T1:=by linarith
 have h5:∀ U:Z,0 < U->∫ t in (-U)..U,‖F t‖^2<=(4*U+96*A)*(4/A):=fun U hU=>by
  let b:V->O:=fun n=>if n∈S then a n else 0
  have h7:∀ t,F t=Df b (q6 A B) t:=fun t=>by
   dsimp[F,Df,b];symm;rw[<- k8 hS (fun _ _ hn=>by simp[hn])];exact e9 fun _ hn=>by simp[hn]
  simp_rw [h7]
  have ho:∑ n∈q6 A B,‖b n‖^2/((n:Z)^2)<=4/A:=by
   calc _ <= ∑ _n∈q6 A B,(1:Z)/((A:Z)^2):=D2 fun n hn=>xD (by norm_num) (by
         dsimp[b];split_ifs with hj
         . nlinarith only[ha n hj,n6 (a n)]
         . simp)
         (C5 v) (dT v.le (by exact_mod_cast (Dl hn).1) 2)
     _ = ((q6 A B).card:Z)/((A:Z)^2):=by simp[DU]
     _ <= (4*(A:Z))/((A:Z)^2):=by gcongr;simp[qx];exact_mod_cast (by omega:B+1-A<=4*A)
     _ = 4/A:=by field_simp[v.ne']
  exact (e1 hA hr hU b).trans (f0 (by linarith[show (B:Z)<=4*A by exact_mod_cast hB]) ho (z7 fun _ _=>by positivity) (by positivity))
 have hm:∀ N:V,∫ t in (-((2:Z)^N*T1))..((2:Z)^N*T1),g t <=z^2*(∫ t in (-T1)..T1,‖F t‖^2)+(128/(T1*A))*(2-2*((1/2:Z)^N))+(1536/T1^2)*(4/3-(4/3)*((1/4:Z)^N)):=by
  intro N;induction N with
  | zero =>
   simp only[pow_zero,zb,zc,Xl,jq,xL];rw[<- r7]
   exact v5 (by linarith) h.intervalIntegrable
    ((DM.mul (l.norm.pow 2)).intervalIntegrable _ _) fun t _=>DE (L3 hδ t) (Dr _)
  | succ k ih =>
   set U:=(2:Z)^k*T1;have j:0 < U:=by positivity
   rw[show (2:Z)^(k+1)*T1=2*U by dsimp[U];rw[kI];ring]
   have hu:∫ t in (-(2*U))..(2*U),g t=(∫ t in (-(2*U))..(-U),g t)+(∫ t in (-U)..U,g t)+(∫ t in U..(2*U),g t):=(by rw[i7 h.intervalIntegrable h.intervalIntegrable,i7 h.intervalIntegrable h.intervalIntegrable])
   have h8:∀ p q:Z,p<=q->(∀ t∈xa p q,U<=|t|)->∫ t in p..q,g t<=(4/U^2)*∫ t in p..q,‖F t‖^2:=fun p q hi h6=>by
    rw[<- r7];refine v5 hi h.intervalIntegrable ((DM.mul (l.norm.pow 2)).intervalIntegrable _ _) fun t ht=>?_;have w:=h6 t ht
    have hg:t ≠ 0:=fun h0=>by rw[h0,Xs] at w;linarith
    have hf:U^2<=t^2:=by rw[<- vy t];exact dT j.le w 2
    exact DE ((L4 z hg).trans (g8 (by norm_num) (C5 j) hf)) (Dr _)
   have hl:=h8 (-(2*U)) (-U) (by linarith) fun t ht=>by rw[ju (by linarith[ht.2])];linarith[ht.2]
   have hh:=h8 U (2*U) (by linarith) fun t ht=>by rw[qz (by linarith[ht.1])];exact ht.1
   have r:∀ p q,zD (fun t=>‖F t‖^2) volume p q:=fun p q=>(l.norm.pow 2).intervalIntegrable p q;have hp:(∫ t in (-(2*U))..(-U),‖F t‖^2)+(∫ t in (-U)..U,‖F t‖^2)+(∫ t in U..(2*U),‖F t‖^2)=∫ t in (-(2*U))..(2*U),‖F t‖^2:=(by rw[i7 (r _ _) (r _ _),i7 (r _ _) (r _ _)]);have hk:0<=∫ t in (-U)..U,‖F t‖^2:=C7 (by linarith) fun _ _=>Dr _
   have h1:(∫ t in (-(2*U))..(-U),g t)+(∫ t in U..(2*U),g t)<=(4/U^2)*∫ t in (-(2*U))..(2*U),‖F t‖^2:=by
    nlinarith only[hl,hh,hp,hk,show 0<=4/U^2 by positivity]
   have h3:(4/U^2)*((4*(2*U)+96*A)*(4/A))=(128/(T1*A))*((1/2:Z)^k)+(1536/T1^2)*((1/4:Z)^k):=by
    dsimp[U]
    rw[one_div_pow,one_div_pow,show (4:Z)^k=((2:Z)^k)^2 by rw[show (4:Z)=2^2 by norm_num,<- v1,qv,v1]]
    field_simp[hc.ne',v.ne',(by positivity:(2:Z)^k ≠ 0)];ring
   have hv:=h1.trans ((dY (h5 (2*U) (by linarith)) (by positivity)).trans h3.le)
   have he:(128/(T1*A))*(2-2*(1/2:Z)^k)+(128/(T1*A))*(1/2:Z)^k=(128/(T1*A))*(2-2*(1/2:Z)^(k+1)):=by rw[kI];ring
   have hd:(1536/T1^2)*(4/3-(4/3)*(1/4:Z)^k)+(1536/T1^2)*(1/4:Z)^k=(1536/T1^2)*(4/3-(4/3)*(1/4:Z)^(k+1)):=by rw[kI];ring
   linarith
 have hb:jH (fun N:V=>(2:Z)^N*T1) xG xG:=(tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:Z) < 2)).atTop_mul_const hc
 refine le_of_tendsto (intervalIntegral_tendsto_integral h (tendsto_neg_atTop_atBot.comp hb) hb)
  (B2 fun N=>(hm N).trans ?_)
 have h1:(128/(T1*A))*(2-2*((1/2:Z)^N))<=256/(T1*A):=by rw[<- vC];ring_nf;positivity
 have h2:(1536/T1^2)*(4/3-(4/3)*((1/4:Z)^N))<=2048/T1^2:=by rw[<- vC];ring_nf;positivity
 linarith
set_option maxHeartbeats 800000 in
open Classical in
theorem i3 {q:V} [vz q] (χ:qg O q)
  {h0 v:V} {εU:Z}
  (ga:2^16<=h0) (hz:h0<=v)
  (hw:10^5*(1+q0 (q0 (v:Z)))<=q0 (h0:Z))
  (hh:2*q0 (h0:Z)<=q0 (v:Z))
  (gg:0 < εU) :
  ∃ he vd:Z,16<=he /\ 16<=vd /\ ∀ (X y h R:V),vd<=(X:Z)->he<=(y:Z) ->(y:Z)<=qI (qr (q0 (X:Z))) ->qI ((1/4)*qr (q0 (X:Z)))<=(y:Z) ->1<=R->R<=h->v<=h->4*h<=X ->
    let J:=b1 h0 v y;let w:=dF h0 v J;let f:V->O:=fun n=>(qD n:O)*χ n
    ∑ x∈q6 X (2*X),‖∑ n∈(q6 (x+1) (x+h)).filter w,f n‖^2 <=(X:Z)*(h:Z)^2*(10^8*(R:Z)^2*((h0:Z)^(-1/16:Z)+(q0 (v:Z))^2*(h0:Z)^(-1/8:Z))+10^4*(R:Z)*εU+10^5/(R:Z)+10^4/(h:Z)+10^4*(h:Z)/(X:Z)):=by
 obtain ⟨he,Xm,vi,_,fd⟩:=O5 χ ga hz hw hh gg;refine ⟨he,max Xm 64,vi,x5 (by norm_num) (qs _ _),?_⟩;intro X y h R hX hi hj hk ha gf bm bv J w f;have bi:Xm<=X:=(qt _ _).trans hX;have uj:(64:Z)<=X:=(qs _ _).trans hX
 have l:(0:Z) < X:=by linarith
 have h7:(0:Z) < R:=by exact_mod_cast ha
 have ks:1<=h:=ha.trans gf
 have h4:(0:Z) < h:=by exact_mod_cast ks
 let e0:Z:=(h0:Z)^(-1/16:Z)+log (v:Z)^2*(h0:Z)^(-1/8:Z);let S:=(q6 X (4*X)).filter w;let F4:=Df f S;let F1:=Df f ((q6 X (2*X)).filter w);let F2:=Df f ((q6 (2*X) (4*X)).filter w);let sI:V->O:=fun x=>∑ n∈(q6 (x+1) (x+h)).filter w,f n;let T1:Z:=(R:Z)*X/h;have hq:1<=T1:=(DN h4).mpr (by nlinarith only[show (h:Z)<=X by exact_mod_cast (by omega:h<=X),show (1:Z)<=R by exact_mod_cast ha]);have ku:T1<=X:=(b7 h4).mpr (by rw[qv (X:Z)];exact DE (by exact_mod_cast gf) l.le)
 have bn:∫ t in (-T1)..T1,‖F4 t‖^2<=12*10^6*(R:Z)*e0+6*εU+2*(R:Z)/((h:Z)*X):=by
  have bo:=fd X y bi hi hj ((Dv (by linarith[zC (log (X:Z))])).trans hk) T1 hq ku
  have fk:=fd (2*X) y (by push_cast;linarith) hi
   (hj.trans (Dv (zJ (dD l (by push_cast;linarith))))) (by
    have we:log ((2*X:V):Z)<=2*log (X:Z):=(by rw[jo,kR,log_mul (by norm_num) l.ne'];linarith[dD (by norm_num:(0:Z) < 2) (by linarith:(2:Z)<=X)])
    have fc:sqrt (log ((2*X:V):Z))<=2*sqrt (log (X:Z)):=by
     have h1:=zJ we;rw[Xt (by norm_num)] at h1
     have gb:sqrt 2<=2:=by rw[ky (by norm_num)];norm_num
     nlinarith only[h1,gb,zC (log (X:Z))]
    exact (Dv (by linarith)).trans hk) T1 hq (ku.trans (by push_cast;linarith))
  have bk:T1*(v:Z)/X+1<=2*R:=by
   rw[show T1*(v:Z)/X=(R:Z)*((v:Z)/h) by dsimp[T1];field_simp[l.ne',h4.ne']]
   nlinarith only[(zR h4).mpr (by exact_mod_cast bm:(v:Z)<=h),show (1:Z)<=R by exact_mod_cast ha]
  have gv:T1*(v:Z)/((2*X:V):Z)+1<=2*R:=(by linarith[g8 (by positivity:0<=T1*(v:Z)) l (by push_cast;linarith:(X:Z)<=(2*X:V))])
  have hg:0<=e0:=by dsimp[e0];positivity
  have bu:∫ t in (-T1)..T1,‖F1 t‖^2<=2*10^6*(R:Z)*e0+εU:=(by refine bo.trans ?_;dsimp[e0] at hg ⊢;nlinarith only[bk,hg])
  have bt:∫ t in (-T1)..T1,‖F2 t‖^2<=2*10^6*(R:Z)*e0+εU:=by
   rw[show 2*(2*X)=4*X by omega] at fk;refine fk.trans ?_;dsimp[e0] at hg ⊢;nlinarith only[gv,hg]
  have fz:∀ t:Z,‖F4 t‖^2<=3*‖F1 t‖^2+3*‖F2 t‖^2+3/(4*(X:Z)^2):=fun t=>by
   let c:O:=if w (2*X) then f (2*X)*(((2*X:V):O)^(-(1:O)-I*(t:O))) else 0
   have gx:F4 t=F1 t+F2 t-c:=by
    dsimp[F4,F1,F2,S,Df,c]
    have fs:(q6 X (4*X)).filter w=(q6 X (2*X)).filter w ∪ (q6 (2*X) (4*X)).filter w:=by
     ext n;simp only[q5,qb,jG];constructor
     . rintro ⟨⟨h1,h2⟩,hs⟩;by_cases fg:n<=2*X;exact Or.inl ⟨⟨h1,fg⟩,hs⟩;exact Or.inr ⟨⟨by omega,h2⟩,hs⟩
     . rintro (⟨⟨h1,h2⟩,hs⟩ | ⟨⟨h1,h2⟩,hs⟩) <;> exact ⟨⟨by omega,by omega⟩,hs⟩
    have wu:(q6 X (2*X)).filter w ∩ (q6 (2*X) (4*X)).filter w=if w (2*X) then {2*X} else ∅:=by
     split_ifs with h2
     .
      ext n;simp only[mem_inter,q5,qb,vm]
      exact ⟨fun h=>by omega,fun h=>by subst h;exact ⟨⟨⟨by omega,zf⟩,h2⟩,⟨⟨zf,by omega⟩,h2⟩⟩⟩
     . ext n;simp only[mem_inter,q5,qb,notMem_empty,iff_false];intro ⟨⟨⟨_,_⟩,hs⟩,⟨⟨_,_⟩,_⟩⟩;exact h2 (show n=2*X by omega ▸ hs)
    have hp:=Qv (s₁:=(q6 X (2*X)).filter w) (s₂:=(q6 (2*X) (4*X)).filter w)
     (f:=fun n=>f n*((n:O)^(-(1:O)-I*(t:O))))
    rw[<- fs,wu] at hp
    have fv:∑ n∈(if w (2*X) then ({2*X}:Finset V) else ∅),f n*((n:O)^(-(1:O)-I*(t:O))) =
      if w (2*X) then f (2*X)*(((2*X:V):O)^(-(1:O)-I*(t:O))) else 0:=by split_ifs <;> simp
    rw[fv] at hp;linear_combination hp
   have be:‖c‖<=1/(2*(X:Z)):=by
    dsimp[c];split_ifs
    .
     have gy:(0:Z) < ((2*X:V):Z):=by exact_mod_cast (by omega:0 < 2*X)
     rw[q8,show ((2*X:V):O)=(((2*X:V):Z):O) by simp,qi gy,show (-(1:O)-I*(t:O)).re=-1 by simp,jM,<- zL,jo,kR]
     exact (DE (l1 χ (2*X)) (by positivity)).trans (zb _).le
    . rw[wC];positivity
   have ho:‖F4 t‖<=‖F1 t‖+‖F2 t‖+‖c‖:=by rw[gx];linarith[xT (F1 t+F2 t) c,qU (F1 t) (F2 t)]
   have bx:‖F4 t‖^2<=3*‖F1 t‖^2+3*‖F2 t‖^2+3*‖c‖^2:=by nlinarith only[(xg (n6 _) (by positivity)).mpr ho,Dr (‖F1 t‖-‖F2 t‖),Dr (‖F1 t‖-‖c‖),Dr (‖F2 t‖-‖c‖)]
   have hr:‖c‖^2<=1/(4*(X:Z)^2):=(dT (n6 _) be 2).trans (by ring_nf;exact zf)
   linarith[show 3*(1/(4*(X:Z)^2))=3/(4*(X:Z)^2) by ring]
  have bf:=p5 S (fun n hn=>by have:=(Dl (dO hn).1).1;omega) f;have k2:=p5 ((q6 X (2*X)).filter w) (fun n hn=>by have:=(Dl (dO hn).1).1;omega) f;have hr:=p5 ((q6 (2*X) (4*X)).filter w) (fun n hn=>by have:=(Dl (dO hn).1).1;omega) f
  have hf:=v5 (a:=-T1) (b:=T1) (by linarith)
   ((bf.norm.pow 2).intervalIntegrable _ _)
   ((((DM.mul (k2.norm.pow 2)).add (DM.mul (hr.norm.pow 2))).add DM).intervalIntegrable _ _)
   fun t _=>fz t
  simp only[Pi.add_apply,Pi.mul_apply,Pi.pow_apply] at hf
  rw[y4 (f:=fun t=>3*‖F1 t‖^2+3*‖F2 t‖^2) (g:=fun _=>3/(4*(X:Z)^2))
    (((DM.mul (k2.norm.pow 2)).add (DM.mul (hr.norm.pow 2))).intervalIntegrable _ _) w1,
   y4 (f:=fun t=>3*‖F1 t‖^2) (g:=fun t=>3*‖F2 t‖^2)
    ((DM.mul (k2.norm.pow 2)).intervalIntegrable _ _) ((DM.mul (hr.norm.pow 2)).intervalIntegrable _ _),
   r7,r7,I2,jK] at hf
  have uc:(T1 - -T1)*(3/(4*(X:Z)^2))<=2*(R:Z)/((h:Z)*X):=by
   rw[show (T1 - -T1)*(3/(4*(X:Z)^2))=(3/2)*(R:Z)/((h:Z)*X) by dsimp[T1];field_simp[l.ne',h4.ne'];ring]
   exact s9 (by linarith) (by positivity)
  linarith
 let L:=X/R+1
 have ud:X < R*L:=by dsimp[L];nlinarith only[qN X R,x7 X ha]
 have uf:(L:Z)<=(X:Z)/R+1:=by
  have:((X/R:V):Z)<=(X:Z)/R:=(DN h7).mpr (by exact_mod_cast qQ X R)
  dsimp[L];push_cast;linarith
 let j (r:V):=X+r*L;let Br (r:V):=min (2*X) (X+(r+1)*L-1)
 have gs:q6 X (2*X) ⊆ (qu R).biUnion fun r=>q6 (j r) (Br r):=fun x hx=>by
  have h9:=Dl hx
  refine Qn.mpr ⟨(x-X)/L,qV.mpr (kg (by rw[qv];omega)),l2 ⟨by dsimp[j];have:=qQ (x-X) L;omega,vV h9.2 (by
     have k0:x-X < ((x-X)/L+1)*L:=(by rw[wy,zb,qv ((x-X)/L) L];linarith only [qN (x-X) L,x7 (x-X) (by positivity:0 < L)])
     omega)⟩⟩
 have ft:∑ x∈q6 X (2*X),‖sI x‖^2<=∑ r∈qu R,∑ x∈q6 (j r) (Br r),‖sI x‖^2:=(q9 gs fun _ _ _=>Dr _).trans (N9 _ _ fun _=>Dr _);let Ee:Z:=6*(9+(h:Z)^2/(R:Z)^2+256*(h:Z)^4/(X:Z)^2);let Mr:Z:=12*10^6*(R:Z)*e0+6*εU+2*(R:Z)/((h:Z)*X)+256/((R:Z)*h)+2048/(R:Z)^2
 have bh:∀ r∈qu R,∑ x∈q6 (j r) (Br r),‖sI x‖^2 <=6*(X:Z)*(h:Z)^2*Mr+((q6 (j r) (Br r)).card:Z)*Ee:=by
  intro r _;by_cases gc:Br r < j r
  . rw[js (by omega),yo,XZ,vU,vr,xL];dsimp[Mr,e0];positivity
  push Not at gc
  have kb:X<=j r:=Xy X _;have bp:Br r<=2*X:=xM _ _
  have fl:(0:Z) < j r:=by exact_mod_cast (by omega:0 < j r)
  let δ:=log (1+(h:Z)/j r);have gd:0 < δ:=jj (by linarith[show 0 < (h:Z)/j r by positivity]);have bb:δ<=(h:Z)/X:=(by linarith[z3 (by positivity:0 < 1+(h:Z)/j r)]:δ<=(h:Z)/j r).trans (g8 h4.le l (by exact_mod_cast kb));let G:Z->Z:=fun u=>‖∑ n∈filter (fun n:V=>u < log (n:Z) /\ log (n:Z)<=u+δ) S,f n/(n:O)‖^2
  have h8:∀ a b:Z,zD G volume a b:=fun a b=>by
   have wd:QY G:=by
    rw[show G=fun u:Z=>‖∑ n∈S,Qq (QR (log (n:Z)-δ) (log (n:Z))) (fun _=>f n/(n:O)) u‖^2 by
     ext u;dsimp[G];congr 2;rw[qG];refine e9 fun n _=>?_;by_cases hc:u < log (n:Z) /\ log (n:Z)<=u+δ
     . rw[zP hc,vK (Set.mem_Ico.mpr ⟨by linarith,hc.1⟩)]
     . rw[zi hc,jb fun hm=>hc ⟨hm.2,by linarith[hm.1]⟩]]
    exact ((Qy S fun _ _=>vu.indicator va).norm).pow_const 2
   refine (w1 (c:=(S.card:Z)^2)).mono_fun' wd.aestronglyMeasurable (B2 fun u=>?_);dsimp only[G];rw[xb (Dr _)]
   refine dT (n6 _) ((qe _ _).trans ((D2 (g:=fun _=>(1:Z)) fun n hn=>by
    have wc:1<=n:=by have:=(Dl (dO (dO hn).1).1).1;omega
    rw[xm,zo]
    exact (zR (by exact_mod_cast (by omega:0 < n))).mpr ((l1 χ n).trans (by exact_mod_cast wc))).trans
    (by simpa using (yK (α:=Z)).mpr (t0 (xi _ _))))) 2
  have g2:∀ x∈q6 (j r) (Br r),‖sI x‖^2 <=32*(X:Z)^3*(∫ u in (log (x:Z))..(log ((x+1:V):Z)),G u)+Ee:=fun x hx=>by
   have h9:=Dl hx;have fp:X<=x:=kb.trans h9.1;have hl:x<=2*X:=h9.2.trans bp
   have h5:(0:Z) < x:=by exact_mod_cast (by omega:0 < x)
   have hb:(0:Z) < (x+1:V):=by positivity
   have fe:log (x:Z)<=log ((x+1:V):Z):=dD h5 (by push_cast;linarith)
   have ff:1/(4*(X:Z))<=log ((x+1:V):Z)-log (x:Z):=by
    rw[<- log_div hb.ne' h5.ne',show ((x+1:V):Z)/x=1+1/(x:Z) by push_cast;field_simp[h5.ne']]
    have gr:exp (1/(2*(x:Z)))<=1+1/(x:Z):=by
     have:=H2 (by positivity) ((zR (by positivity)).mpr (by linarith[show (1:Z)<=x by exact_mod_cast (by omega:1<=x)]:(1:Z)<=2*x))
     linarith[show 2*(1/(2*(x:Z)))=1/(x:Z) by ring]
    exact (g6 (by positivity) (by linarith[show (x:Z)<=2*X by exact_mod_cast hl]:2*(x:Z)<=4*X)).trans ((s8 (by positivity)).mpr gr)
   have fx:∀ u∈xa (log (x:Z)) (log ((x+1:V):Z)),‖sI x‖^2<=8*(X:Z)^2*G u+Ee:=fun u hu=>by
    let Ix:=(q6 (x+1) (x+h)).filter w;let Ju:=filter (fun n:V=>u < log (n:Z) /\ log (n:Z)<=u+δ) S
    have fa:(x:Z)<=exp u:=by rw[<- exp_log h5];exact Dv hu.1
    have fb:exp u<=(x:Z)+1:=by have:=Dv hu.2;rwa[exp_log hb,yt,xY] at this
    have fh:exp δ=1+(h:Z)/j r:=exp_log (by positivity)
    have gi:(x:Z)+h<=exp (u+δ):=by
     rw[exp_add,fh]
     have h2:(h:Z)<=(x:Z)*((h:Z)/j r):=by rw[yb,DN fl];nlinarith only[show (j r:Z)<=x by exact_mod_cast h9.1,h4]
     nlinarith only[h2,DE fa (by positivity:0<=1+(h:Z)/j r)]
    have gj:exp (u+δ)<=(x:Z)+h+2+(h:Z)/R:=by
     rw[exp_add,fh]
     have ht:(x:Z)-j r+1<=L:=by
      have h1:x<=X+(r+1)*L-1:=h9.2.trans (xn _ _)
      have h2:x-j r+1<=L:=by have:1<=L:=km _;dsimp[j];rw[show (r+1)*L=r*L+L by ring] at h1;omega
      have h3:((x-j r+1:V):Z)<=L:=by exact_mod_cast h2
      rwa[yt,zU h9.1,xY] at h3
     have fm:(h:Z)*((x:Z)-j r+1)/j r<=(h:Z)/R+1:=by
      calc (h:Z)*((x:Z)-j r+1)/j r<=(h:Z)*L/X:=xD (by positivity) (dY ht h4.le) l (by exact_mod_cast kb)
        _ <= (h:Z)*((X:Z)/R+1)/X:=by gcongr
        _ = (h:Z)/R+(h:Z)/X:=by field_simp[l.ne',h7.ne']
        _ <= (h:Z)/R+1:=by linarith[(zR l).mpr (by exact_mod_cast (by omega:h<=X):(h:Z)<=X)]
     have u4:((x:Z)+1)*(1+(h:Z)/j r)=(x:Z)+h+1+(h:Z)*((x:Z)-j r+1)/j r:=by field_simp[fl.ne'];ring
     linarith[DE fb (by positivity:0<=1+(h:Z)/j r)]
    have fj:∀ n∈Ju,x+1<=n /\ (n:Z)<=(x:Z)+h+2+(h:Z)/R:=fun n hn=>by
     have hn':=dO hn;have bz:=Dl (dO hn'.1).1
     have z:(0:Z) < n:=by exact_mod_cast (by omega:0 < n)
     have k1:(x:Z) < n:=fa.trans_lt (by rw[<- exp_log z];exact exp_lt_exp.mpr hn'.2.1)
     exact ⟨by have:x < n:=Nat.cast_lt.mp k1;omega,x5 (by rw[<- exp_log z];exact Dv hn'.2.2) gj⟩
    have ub:‖(∑ n∈Ix,f n)-∑ n∈Ju,f n‖<=3+(h:Z)/R:=by
     have ba:(∑ n∈Ix,f n)-∑ n∈Ju,f n=(∑ n∈Ix \ Ju,f n)-∑ n∈Ju \ Ix,f n:=(by have h1:=Zv (inter_subset_left (s₁:=Ix) (s₂:=Ju)) (f:=f);have h2:=Zv (inter_subset_left (s₁:=Ju) (s₂:=Ix)) (f:=f);rw[sdiff_inter_self_left] at h1 h2;rw[inter_comm] at h2;linear_combination h2-h1)
     have fw:Ix \ Ju ⊆ {x+1}:=fun n hn=>by
      have h1:=dO (mem_sdiff.mp hn).1;have wa:=Dl h1.1
      have z:(0:Z) < n:=by exact_mod_cast (by omega:0 < n)
      have hy:log (n:Z)<=u+δ:=by rw[<- log_exp (u+δ)];exact dD z ((by exact_mod_cast wa.2:(n:Z)<=(x:Z)+h).trans gi)
      have hv:log (n:Z)<=u:=ZJ fun k0=>(mem_sdiff.mp hn).2 (u9 ⟨u9 ⟨l2 ⟨by omega,by omega⟩,h1.2⟩,k0,hy⟩)
      have hnle':n<=x+1:=by exact_mod_cast ((by rw[<- exp_log z];exact Dv hv:(n:Z)<=exp u).trans fb)
      exact vm.mpr (by omega)
     have gb:Ju \ Ix ⊆ q6 (x+h+1) (x+h+2+⌊(h:Z)/R⌋₊):=fun n hn=>by
      have h6:=fj n (mem_sdiff.mp hn).1
      have k1:x+h < n:=by by_contra fg;exact (mem_sdiff.mp hn).2 (u9 ⟨l2 ⟨h6.1,by omega⟩,(dO (dO (mem_sdiff.mp hn).1).1).2⟩)
      have:n < x+h+2+⌊(h:Z)/R⌋₊+1:=by exact_mod_cast (by push_cast;linarith[l4 ((h:Z)/R)]:(n:Z) < ((x+h+2+⌊(h:Z)/R⌋₊+1:V):Z))
      exact l2 ⟨by omega,by omega⟩
     have k2:((Ix \ Ju).card:Z)<=1:=by exact_mod_cast (t0 fw).trans (by simp)
     have hr:((Ju \ Ix).card:Z)<=2+(h:Z)/R:=(by exact_mod_cast (t0 gb).trans (by simp[qx];omega):((Ju \ Ix).card:Z)<=2+⌊(h:Z)/R⌋₊).trans (by linarith[DO (by positivity:0<=(h:Z)/R)]);have h6:∀ A:Finset V,‖∑ n∈A,f n‖<=A.card:=fun A=>(qe _ _).trans ((D2 fun n _=>l1 χ n).trans (by simp));rw[ba];exact (xT _ _).trans (by linarith[h6 (Ix \ Ju),h6 (Ju \ Ix)])
    have ua:‖(∑ n∈Ju,f n)-(x:O)*∑ n∈Ju,f n/(n:O)‖<=16*(h:Z)^2/X:=by
     rw[qc,<- xe]
     have fi:Ju ⊆ q6 (x+1) (x+2*h+2):=fun n hn=>by
      have h6:=fj n hn
      have:(n:Z)<=((x+2*h+2:V):Z):=by push_cast;linarith[v6 h4.le (by exact_mod_cast ha:(1:Z)<=R)]
      exact l2 ⟨h6.1,by exact_mod_cast this⟩
     have ug:(Ju.card:Z)<=4*h:=by
      have:(Ju.card:Z)<=2*(h:Z)+2:=by exact_mod_cast (t0 fi).trans (by simp[qx];omega)
      linarith[show (1:Z)<=h by exact_mod_cast ks]
     calc _ <= ∑ n∈Ju,‖f n-(x:O)*(f n/(n:O))‖:=qe _ _
       _ <= ∑ _n∈Ju,(4*(h:Z)/X):=D2 fun n hn=>by
           have h6:=Dl (fi hn);have z:(0:Z) < n:=by exact_mod_cast (by omega:0 < n)
           have go:f n-(x:O)*(f n/(n:O))=f n*(((((n:Z)-x)/n:Z)):O):=by push_cast;field_simp[(by exact_mod_cast (by omega:n ≠ 0):(n:O) ≠ 0)]
           have bw:(x:Z)<=n:=by exact_mod_cast (by omega:x<=n)
           rw[go,q8,zW,xb (zQ (by linarith) z.le)]
           have gp:(n:Z)-x<=4*h:=by linarith[show (n:Z)<=(x:Z)+2*h+2 by exact_mod_cast h6.2,show (1:Z)<=h by exact_mod_cast ks]
           exact (DE (l1 χ n) (zQ (by linarith) z.le)).trans ((zb _).le.trans (xD (by positivity) gp l (by exact_mod_cast (by omega:X<=n))))
       _ = (Ju.card:Z)*(4*(h:Z)/X):=by simp
       _ <= (4*(h:Z))*(4*(h:Z)/X):=by gcongr
       _ = 16*(h:Z)^2/X:=by ring
    have ho:‖sI x‖<=(2*(X:Z))*‖∑ n∈Ju,f n/(n:O)‖+(3+(h:Z)/R+16*(h:Z)^2/X):=by
     have h1:‖sI x‖<=‖(x:O)*∑ n∈Ju,f n/(n:O)‖+‖(∑ n∈Ix,f n)-∑ n∈Ju,f n‖+‖(∑ n∈Ju,f n)-(x:O)*∑ n∈Ju,f n/(n:O)‖:=by
      have hd:sI x=((x:O)*∑ n∈Ju,f n/(n:O))+((∑ n∈Ix,f n)-∑ n∈Ju,f n)+((∑ n∈Ju,f n)-(x:O)*∑ n∈Ju,f n/(n:O)):=by dsimp[sI,Ix];ring
      conv_lhs=>rw[hd]
      exact (qU _ _).trans (qL (qU _ _) zf)
     have h2:‖(x:O)*∑ n∈Ju,f n/(n:O)‖<=(2*(X:Z))*‖∑ n∈Ju,f n/(n:O)‖:=(by rw[q8,zo];exact DE (by exact_mod_cast hl) (n6 _));linarith
    have gn:=(xg (n6 _) (by positivity)).mpr ho
    have fc:(3+(h:Z)/R+16*(h:Z)^2/X)^2<=3*(9+(h:Z)^2/(R:Z)^2+256*(h:Z)^4/(X:Z)^2):=by
     nlinarith only[Dr ((3:Z)-(h:Z)/R),Dr ((3:Z)-16*(h:Z)^2/X),Dr ((h:Z)/R-16*(h:Z)^2/X),show ((h:Z)/R)^2=(h:Z)^2/(R:Z)^2 by ring,show (16*(h:Z)^2/X)^2=256*(h:Z)^4/(X:Z)^2 by ring]
    dsimp[G,Ee];nlinarith only[gn,fc,Dr ((2*(X:Z))*‖∑ n∈Ju,f n/(n:O)‖-(3+(h:Z)/R+16*(h:Z)^2/X))]
   have hf:=v5 fe w1 (((h8 _ _).const_mul (8*(X:Z)^2)).add w1) fx;rw[I2,jK,y4 ((h8 _ _).const_mul _) w1,r7,I2,jK] at hf;have wz:0 < log ((x+1:V):Z)-log (x:Z):=zq (by positivity) ff;have bs:=(yV wz).mpr (by linarith:(log ((x+1:V):Z)-log (x:Z))*(‖sI x‖^2-Ee) <=8*(X:Z)^2*∫ u in (log (x:Z))..(log ((x+1:V):Z)),G u);have uh:0<=∫ u in (log (x:Z))..(log ((x+1:V):Z)),G u:=C7 fe fun _ _=>Dr _
   have fq:(8*(X:Z)^2*∫ u in (log (x:Z))..(log ((x+1:V):Z)),G u)/(log ((x+1:V):Z)-log (x:Z)) <=32*(X:Z)^3*∫ u in (log (x:Z))..(log ((x+1:V):Z)),G u:=by
    calc _ <= (8*(X:Z)^2*∫ u in (log (x:Z))..(log ((x+1:V):Z)),G u)/(1/(4*(X:Z))):=g8 (by positivity) (by positivity) ff
      _ = _:=by field_simp[l.ne'];ring
   linarith
  have gl:∑ x∈q6 (j r) (Br r),∫ u in (log (x:Z))..(log ((x+1:V):Z)),G u =∫ u in (log ((j r:V):Z))..(log ((Br r+1:V):Z)),G u:=by
   have gu:∀ k,∑ x∈q6 (j r) (j r+k),∫ u in (log (x:Z))..(log ((x+1:V):Z)),G u =∫ u in (log ((j r:V):Z))..(log ((j r+k+1:V):Z)),G u:=fun k=>by
    induction k with
    | zero=>simp
    | succ di ih =>
     rw[show q6 (j r) (j r+(di+1))=insert (j r+di+1) (q6 (j r) (j r+di)) by ext y;simp only[qb,jn];omega,xk (by simp only[qb];omega),ih,vs,i7 (h8 _ _) (h8 _ _),show j r+di+1+1=j r+(di+1)+1 by omega]
   simpa[show j r+(Br r-j r)=Br r by omega] using gu (Br r-j r)
  have fu:∫ u in (log ((j r:V):Z))..(log ((Br r+1:V):Z)),G u <=∫ u in (log (X:Z)-δ)..(log ((4*X:V):Z)),G u:=by
   have h1:log (X:Z)-δ<=log ((j r:V):Z):=by linarith[dD l (by exact_mod_cast kb:(X:Z)<=j r)]
   have h3:log ((Br r+1:V):Z)<=log ((4*X:V):Z):=dD (by positivity) (by exact_mod_cast (by omega:Br r+1<=4*X));have fo:=i7 (a:=log (X:Z)-δ) (b:=log ((j r:V):Z)) (c:=log ((Br r+1:V):Z)) (h8 _ _) (h8 _ _);have fn:=i7 (a:=log (X:Z)-δ) (b:=log ((Br r+1:V):Z)) (c:=log ((4*X:V):Z)) (h8 _ _) (h8 _ _);have ka:∀ u,0<=G u:=fun _=>Dr _;linarith[C7 h1 fun u _=>ka u,C7 h3 fun u _=>ka u]
  have fy:=O9 (by omega:1<=X) (by omega:X<=4*X) gd S (xi _ _) f;have br:=P2 (by omega:1<=X) (by omega:X<=4*X) zf gd hq S (xi _ _) f (fun n _=>l1 χ n)
  have wo:∫ t:Z,DR δ t*‖F4 t‖^2<=((h:Z)^2/(X:Z)^2)*Mr:=by
   have gh:δ^2<=(h:Z)^2/(X:Z)^2:=by rw[<- kv];exact dT gd.le bb 2
   have h1:=f0 gh bn (C7 (by linarith) fun _ _=>Dr _) (by positivity)
   have h2:256/(T1*X)=((h:Z)^2/(X:Z)^2)*(256/((R:Z)*h)):=by dsimp[T1];field_simp[l.ne',h4.ne',h7.ne']
   have h3:2048/T1^2=((h:Z)^2/(X:Z)^2)*(2048/(R:Z)^2):=by dsimp[T1];field_simp[l.ne',h4.ne',h7.ne']
   dsimp[F4,Mr] at h1 ⊢;linarith
  have bg:32*(X:Z)^3*(1/(2*qR))<=6*(X:Z)^3:=(by nlinarith only[g6 (by norm_num:(0:Z) < 6) (by linarith[pi_gt_three]:6<=2*qR),xP l 3])
  have ui:32*(X:Z)^3*∫ u in (log ((j r:V):Z))..(log ((Br r+1:V):Z)),G u<=6*(X:Z)*(h:Z)^2*Mr:=by
   have ka:0<=∫ t:Z,DR δ t*‖F4 t‖^2:=integral_nonneg fun t=>zk (B1 δ t) (Dr _)
   calc _ <= 32*(X:Z)^3*((1/(2*qR))*∫ t:Z,DR δ t*‖F4 t‖^2):=dY (fu.trans fy.le) (by positivity)
     _ = (32*(X:Z)^3*(1/(2*qR)))*∫ t:Z,DR δ t*‖F4 t‖^2:=by ring
     _ <= (6*(X:Z)^3)*(((h:Z)^2/(X:Z)^2)*Mr):=f0 bg wo ka (by positivity)
     _ = _:=by field_simp[l.ne']
  calc ∑ x∈q6 (j r) (Br r),‖sI x‖^2
      <= ∑ x∈q6 (j r) (Br r),(32*(X:Z)^3*(∫ u in (log (x:Z))..(log ((x+1:V):Z)),G u)+Ee):=D2 g2
    _ = 32*(X:Z)^3*(∑ x∈q6 (j r) (Br r),∫ u in (log (x:Z))..(log ((x+1:V):Z)),G u)+((q6 (j r) (Br r)).card:Z)*Ee:=by rw[qH,<- qc,qJ,qj]
    _ <= _:=by rw[gl];linarith
 have bd:∑ r∈qu R,((q6 (j r) (Br r)).card:Z)<=2*X:=by
  have bc:Zj (↑(qu R):Set V) fun r=>q6 (j r) (Br r):=fun r1 _ r2 _ gc=>by
   dsimp only[yE];rw[Zi];intro x g1 vw;have h1:=Dl g1;have h2:=Dl vw;rcases yc gc with k0 | k1
   .
    have hB:=h1.2.trans (xn _ _)
    have:X+(r1+1)*L<=j r2:=by dsimp[j];nlinarith only[k0]
    have:1<=(r1+1)*L:=xc (km _) (km _)
    omega
   .
    have hB:=h2.2.trans (xn _ _)
    have:X+(r2+1)*L<=j r1:=by dsimp[j];nlinarith only[k1]
    have:1<=(r2+1)*L:=xc (km _) (km _)
    omega
  have gm:(qu R).biUnion (fun r=>q6 (j r) (Br r)) ⊆ q6 X (2*X):=fun x hx=>by
   rcases Qn.mp hx with ⟨r,_,fr⟩;have h:=Dl fr;exact l2 ⟨(Xy X _).trans h.1,h.2.trans (xM _ _)⟩
  exact_mod_cast (by rw[<- card_biUnion bc];exact (t0 gm).trans (by simp[qx];omega):∑ r∈qu R,(q6 (j r) (Br r)).card<=2*X)
 have gk:∑ x∈q6 X (2*X),‖sI x‖^2<=(R:Z)*(6*(X:Z)*(h:Z)^2*Mr)+2*(X:Z)*Ee:=ft.trans ((D2 bh).trans (by
   rw[qH,qJ,wO,qj,<- ji]
   exact qL zf (DE bd (by dsimp[Ee];positivity))))
 have gw:(R:Z)<=h:=by exact_mod_cast gf
 have gq:(h:Z)<=X:=by exact_mod_cast (by omega:h<=X)
 have bq:(1:Z)<=R:=by exact_mod_cast ha
 have gz:(1:Z)<=h:=by exact_mod_cast ks
 have bj:(R:Z)*(6*(X:Z)*(h:Z)^2*Mr) <=(X:Z)*(h:Z)^2*(72*10^6*(R:Z)^2*e0+36*(R:Z)*εU+12*(h:Z)/X+1536/h+12288/R):=by
  rw[show (R:Z)*(6*(X:Z)*(h:Z)^2*Mr)=(X:Z)*(h:Z)^2*(72*10^6*(R:Z)^2*e0+36*(R:Z)*εU+12*((R:Z)^2/((h:Z)*X))+1536/h+12288/R) by
   dsimp[Mr];field_simp[h7.ne',h4.ne',l.ne'];ring]
  have ue:(R:Z)^2/((h:Z)*X)<=(h:Z)/X:=(by rw[qo (by positivity) l];nlinarith only[dT h7.le gw 2,l]);exact dY (by linarith[show 12*(h:Z)/X=12*((h:Z)/X) by ring]) (by positivity)
 have bl:2*(X:Z)*Ee<=(X:Z)*(h:Z)^2*(108/h+12/R+3072*(h:Z)/X):=by
  rw[show 2*(X:Z)*Ee=(X:Z)*(h:Z)^2*(108/(h:Z)^2+12/(R:Z)^2+3072*(h:Z)^2/(X:Z)^2) by
   dsimp[Ee];field_simp[h4.ne',h7.ne',l.ne'];ring]
  have h1:108/(h:Z)^2<=108/h:=g8 (by norm_num) h4 (by nlinarith only[gz]);have h2:12/(R:Z)^2<=12/R:=g8 (by norm_num) h7 (by nlinarith only[bq]);have h3:3072*(h:Z)^2/(X:Z)^2<=3072*(h:Z)/X:=(by rw[qo (C5 l) l];nlinarith only[gq,v2 h4 l]);exact dY (by linarith) (by positivity)
 refine gk.trans ((qL bj bl).trans ?_);rw[<- mul_add];refine dY ?_ (by positivity);rw[<- vC];dsimp[e0];ring_nf;positivity
end
section
open scoped BigOperators
open Finset Complex Filter Topology
lemma i5 (h:Z):‖d1 h-1‖<=2*qR*|h|:=by
 unfold d1
 rw[show (2*qR*I*(h:O))=((2*qR*h:Z):O)*I by push_cast;ring]
 have l:∀ t∈wr (0:Z) (2*qR*h),HasDerivAt (fun x:Z=>qO ((x:O)*I)) (I*qO ((t:O)*I)) t:=fun t _ =>((Qh ((t:O)*I)).comp t (Complex.ofRealCLM.hasDerivAt.mul_const I)).congr_deriv
   (by simp[Complex.ofRealCLM_apply];ring)
 rw[show qO (((2*qR*h:Z):O)*I)-1=∫ t in (0:Z)..(2*qR*h),I*qO ((t:O)*I) by
  rw[zg l ((by fun_prop:Continuous _).intervalIntegrable _ _)];simp]
 have j:=j2 (a:=(0:Z)) (b:=2*qR*h)
  (f:=fun x:Z=>I*qO ((x:O)*I)) (C:=1) fun t _=>by
   rw[q8,Complex.norm_I,zb,jg]
 simpa[kH,k6,xK Real.pi_pos] using j
lemma t6 (a:Y_) {q:V} (hq:1<=q) (n:V) :
  d1 (((a:Z)/q)*n)=d1 (((a:Z)/q)*((n % q:V):Z)):=by
 have j:(q:Z) ≠ 0:=by exact_mod_cast (show q ≠ 0 by omega)
 have h:(n:Z)=q*((n/q:V):Z)+((n % q:V):Z):=by exact_mod_cast (qN n q).symm
 rw[show ((a:Z)/q)*n=((a*((n/q:V):Y_):Y_):Z)+((a:Z)/q)*((n % q:V):Z) by
  rw[h,yv,Int.cast_natCast];field_simp[j],De,n3,zb]
lemma dg {n:V} (hn:1<=n) :
  ‖(qD n:O)‖=1:=by
 rw[xw (by omega)];push_cast;simp
set_option maxHeartbeats 1200000 in
lemma i6 {W h4 z l h7 R:V} {δ:Z}
  (hW:2<=W) (ue:2^16<=h4) (hWP₁:W < h4) (hf:h4<=z)
  (bj:10^5*(1+q0 (q0 (z:Z)))<=q0 (h4:Z))
  (fk:2*q0 (h4:Z)<=q0 (z:Z))
  (gx:W*z<=l) (bv:l<=h7) (hR1:1<=R) (hRQ:R<=z) (hδ:0 < δ) :
  ∃ fe:V,2*h7<=fe /\ ∀ N ≥ fe,∀ (q:V) (a:Y_) (α:Z),1<=q->q<=W->|α-(a:Z)/q|<=(W:Z)/(q*h7) ->∑ x∈q6 1 N,‖d5 (2*h7) x α‖ <=((2*h7:V):Z)*N *(2*qR*W*l/h7+(l:Z)/h7 +200*(2*qI 20+1)*(q0 (h4:Z)/q0 (z:Z)) +16*W*qr
          (10^8*(R:Z)^2*((h4:Z)^(-(1:Z)/16)+(q0 (z:Z))^2*(h4:Z)^(-(1:Z)/8)) +10^4*R*(h4:Z)^(-(1:Z)/16)+10^5/R+10^4/z) +
        20/(z:Z)+δ/4):=by
 classical
 have gp:16<=h4:=by omega
 have fd:(0:Z) < z:=by exact_mod_cast (show 0 < z by omega)
 have he:(0:Z) < W:=by exact_mod_cast (show 0 < W by omega)
 have ba:(2:Z)<=W:=by exact_mod_cast hW
 have gd:1<=l:=by nlinarith only[gx,hW,show 1<=z by omega]
 have ht:(0:Z) < l:=by exact_mod_cast gd
 have k2:(0:Z) < h7:=by exact_mod_cast (show 0 < h7 by omega)
 let lv:V->O:=fun n=>(qD n:O);let ug:Z:=(h4:Z)^(-(1:Z)/16)
 have ka:=fun (q':V) (hq':1<=q') =>have:vz q':=⟨by omega⟩
  fun (χ:qg O q')=>i3 χ ue hf bj fk (by positivity:0 < ug)
 let wc:=fun q' hq' χ=>(ka q' hq' χ).choose;let wu:=fun q' hq' χ=>(ka q' hq' χ).choose_spec.choose;have hw:=fun q' hq' χ=>(ka q' hq' χ).choose_spec.choose_spec;let g2:=fun (F:(q':V)->1<=q'->qg O q'->Z) =>16+∑ r∈q6 1 W,if hr:1<=r then ∑ ψ:qg O r,F r hr ψ else 0
 have ks:∀ F,(∀ r hr ψ,16<=F r hr ψ) ->16<=g2 F /\ ∀ q' hq',q'<=W->∀ χ,F q' hq' χ<=g2 F:=fun F hF=>by
  have hnn:∀ r∈q6 1 W,0<=if hr:1<=r then ∑ ψ:qg O r,F r hr ψ else 0:=fun r _=>by
   split_ifs with hr
   . exact z7 fun ψ _=>by linarith[hF r hr ψ]
   . exact zf
  refine ⟨by dsimp[g2];linarith[z7 hnn],fun q' hq' gz χ=>?_⟩
  have h1:=wi (f:=fun ψ=>F q' hq' ψ) (fun ψ _=>by linarith[hF q' hq' ψ]) (y3 χ);have h2:=wi hnn (qb.mpr ⟨hq',gz⟩);rw[QD hq'] at h2;dsimp[g2];linarith
 let hy:=g2 wc;let hh:=g2 wu;have ⟨hYmax_ge16,hy0_le_max⟩:=ks wc (fun r hr ψ=>(hw r hr ψ).1);have ⟨hXmax_ge16,hX0_le_max⟩:=ks wu (fun r hr ψ=>(hw r hr ψ).2.1);let η:Z:=δ/(256*W)
 have hη:0 < η:=by positivity
 let h0:V:=max (zX (2*(W:Z)*(hh+4*l+10^4*l/η^2+100*W/δ+1)))
  (max ((2*W)^4) (zX (qI (max 2500 ((2*q0 (hy+z+2))^2)))+1))
 have hd:1<=h0:=(zv (by omega:1<=2*W)).trans ((qt _ _).trans (qs _ _));let h8:Z:=10^8*(R:Z)^2*((h4:Z)^(-(1:Z)/16)+(q0 (z:Z))^2*(h4:Z)^(-(1:Z)/8)) +10^4*R*ug+10^5/R+10^4/z
 have wa:0<=h8:=by positivity
 let h6:Z:=12*(2*qI 20+1)*(q0 (h4:Z)/q0 (z:Z)) +2*W*qr h8+2/z+δ/64
 have gb:∀ (X:V),h0<=X->∀ (q:V) (a:Y_),1<=q->q<=W ->∑ u∈q6 X (2*X),‖∑ n∈q6 (u+1) (u+l),lv n*d1 (((a:Z)/q)*n)‖<=(X:Z)*l*h6:=fun X hX q a fa gz=>by
  let β:Z:=(a:Z)/q;let IX:=q6 X (2*X);have ui:=hd.trans hX
  have ha:(0:Z) < X:=by exact_mod_cast ui
  have hc:2*(W:Z)*(hh+4*l+10^4*l/η^2+100*W/δ+1)<=X := (zB _).trans (by exact_mod_cast (qt _ _).trans hX)
  have wo:((2*W:V):Z)^4<=X:=by exact_mod_cast ((qt _ _).trans (qs _ _)).trans hX
  have ku:max 2500 ((2*q0 (hy+z+2))^2)<=q0 (X:Z) := (ve ha).mpr ((zB _).trans
    (by exact_mod_cast (wH _).trans (((qs _ _).trans (qs _ _)).trans hX)))
  have gl:=(qt _ _).trans ku;let hl:=qr (q0 (X:Z));let y:V:=z6 (qI ((1/2)*hl));let J:V:=b1 h4 z y;let hv:=dF h4 z J;let Is:=fun u=>(q6 (u+1) (u+l)).filter hv
  let kb:=fun b u=>(Is u).filter (· % q=b)
  have gg:50<=hl:=by
   rw[show (50:Z)=qr 2500 by rw[show (2500:Z)=50^2 by norm_num,v3 (by norm_num)]]
   exact zJ gl
  have ga:qI ((1/4)*hl)<=y:=by
   have h1:(2:Z)<=qI ((1/4)*hl):=by linarith[ze ((1/4)*hl)]
   have uh:qI ((1/4)*hl)*qI ((1/4)*hl)=qI ((1/2)*hl):=by rw[<- zS];congr 1;ring
   nlinarith only[h1,uh,z9 (qI ((1/2)*hl))]
  have ho:(y:Z)<=qI ((1/2)*hl):=qT (jk _).le;have uk:hy+z+1<=y:=(by have h1:2*q0 (hy+z+2)<=hl:=(by rw[<- v3 (zk (by norm_num) (z8 (by linarith)))];exact zJ ((qs _ _).trans ku));have h2:hy+z+2<=qI ((1/2)*hl):=(by rw[<- kN (by linarith:0 < hy+z+2)];exact Real.exp_le_exp.mpr (by linarith));linarith[z9 (qI ((1/2)*hl))])
  have h4H1_X:4*l<=X:=by
   exact_mod_cast (show 4*(l:Z)<=X by
    nlinarith only[ba,hc,hXmax_ge16,ht,show 0<=hh+10^4*l/η^2+100*W/δ+1 by positivity])
  let gr:=(q6 X (3*X)).filter (fun n=>¬ hv n)
  have fi:∑ u∈IX,‖∑ n∈q6 (u+1) (u+l),lv n*d1 (β*n)‖ <=(∑ u∈IX,‖∑ n∈Is u,lv n*d1 (β*n)‖) +12*(2*qI 20+1)*X*l*(q0 (h4:Z)/q0 (z:Z)):=by
   have hpt:∀ u∈IX,‖∑ n∈q6 (u+1) (u+l),lv n*d1 (β*n)‖ <=‖∑ n∈Is u,lv n*d1 (β*n)‖+(((q6 (u+1) (u+l)).filter (fun n=>¬ hv n)).card:Z):=fun u _=>by
    rw[<- qY (q6 (u+1) (u+l)) hv];refine (qU _ _).trans (qL zf ((qe _ _).trans ((q4 (g:=fun _=>(1:Z)) fun n hn=>?_).trans (by simp))));rw[q8,dg (by have:=(qb.mp (q5.mp hn).1).1;omega),d9,zc]
   have gh:∑ u∈IX,(((q6 (u+1) (u+l)).filter (fun n=>¬ hv n)).card:Z)<=l*(gr.card:Z):=by
    have up:∑ u∈IX,((q6 (u+1) (u+l)).filter (fun n=>¬ hv n)).card<=l*gr.card:=by
      have wz:∀ u∈IX,((q6 (u+1) (u+l)).filter (fun n=>¬ hv n)).card =∑ n∈gr,if u+1<=n /\ n<=u+l then 1 else 0:=fun u hu=>by
       have ⟨hu1,hu2⟩:=qb.mp hu;rw[card_eq_sum_ones,<- qG];congr 1;ext n;simp only[gr,q5,qb]
       exact ⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨⟨⟨by omega,by omega⟩,h3⟩,⟨h1,h2⟩⟩,fun ⟨⟨_,h3⟩,h1⟩=>⟨h1,h3⟩⟩
      rw[q2 rfl wz,z5];refine (q4 (g:=fun _=>l) fun n _=>?_).trans (by simp[qv]);rw[<- qG,qJ,jK,zc]
      exact (z4 (show IX.filter (fun u=>u+1<=n /\ n<=u+l) ⊆ q6 (n-l) (n-1) from
       fun u hu=>by simp only[IX,q5,qb] at hu ⊢;omega)).trans (by simp[qx];omega)
    exact_mod_cast up
   have gi:(gr.card:Z)<=12*(2*qI 20+1)*X*(q0 (h4:Z)/q0 (z:Z)):=by
    let gy:=fun j:Fin J=>(q6 X (3*X)).filter (fun n=>∀ p∈(q6 (dz h4 z j.1) (dh h4 z j.1)).filter qh,¬ p ∣ n)
    have uv:gr ⊆ ye.biUnion gy:=fun n hn=>by
      simp only[gr,q5,qb] at hn
      obtain ⟨j,hj⟩:∃ j:Fin J,∀ p∈q6 (dz h4 z j.1) (dh h4 z j.1),¬ (p.Prime /\ p ∣ n):=by simpa[hv,dF] using hn.2
      exact Qn.mpr ⟨j,y3 j,q5.mpr ⟨qb.mpr hn.1,fun p hp bc=>hj p (q5.mp hp).1 ⟨(q5.mp hp).2,bc⟩⟩⟩
    have fl:(gr.card:Z)<=∑ j:Fin J,((gy j).card:Z):=by exact_mod_cast (z4 uv).trans Qx
    have gn:3*X-X+1=2*X+1:=by omega
    have ua:∀ j:Fin J,((gy j).card:Z) <=(2*qI 20+1)*(3*X)*(q0 (dz h4 z j.1:Z)/q0 (dh h4 z j.1:Z)):=fun j=>by
      have hPj3:3<=dz h4 z j.1:=by have:=DZ gp hf j.1;omega
      have hPQj:=dI gp hf j.1;have uz:=dB gp hf j.2
      have hBQ:100*q0 (dh h4 z j.1:Z)<=q0 ((3*X-X+1:V):Z):=by
       rw[gn]
       have h1:q0 (dh h4 z j.1:Z)<=(1/2)*hl := (qM (by exact_mod_cast (show 0 < dh h4 z j.1 by omega)) (by exact_mod_cast uz:(dh h4 z j.1:Z)<=y)).trans
           (by have:=qM (by linarith) ho;rwa[yq] at this)
       have h2:50*hl<=q0 (X:Z):=by nlinarith only[Real.mul_self_sqrt (by linarith:0<=q0 (X:Z)),gg,zC (q0 (X:Z))]
       linarith[qM ha (show (X:Z)<=((2*X+1:V):Z) by push_cast;linarith)]
      have hcr:=b3 hPj3 hPQj ui (by omega:X<=3*X) hBQ;rw[gn] at hcr;refine hcr.trans (q3 (q1 (by push_cast;linarith[show (1:Z)<=X by exact_mod_cast ui]) (by positivity)) ?_)
      exact zQ (z8 (by exact_mod_cast (show 1<=dz h4 z j.1 by omega)))
       (z8 (by exact_mod_cast (show 1<=dh h4 z j.1 by omega)))
    exact ((fl.trans (q4 fun j _=>ua j)).trans_eq (qc _ _ _).symm).trans
      ((q1 (e5 gp hf J) (by positivity)).trans_eq (by ring))
   have htot:∑ u∈IX,‖∑ n∈q6 (u+1) (u+l),lv n*d1 (β*n)‖ <=(∑ u∈IX,‖∑ n∈Is u,lv n*d1 (β*n)‖)+(l:Z)*(12*(2*qI 20+1)*X*(q0 (h4:Z)/q0 (z:Z))) := (q4 hpt).trans (by rw[qH];exact qL zf (gh.trans (q1 gi ht.le)))
   linarith[show (l:Z)*(12*(2*qI 20+1)*X*(q0 (h4:Z)/q0 (z:Z))) =12*(2*qI 20+1)*X*l*(q0 (h4:Z)/q0 (z:Z)) by ring]
  have gj:∑ u∈IX,‖∑ n∈Is u,lv n*d1 (β*n)‖<=∑ b∈qu q,∑ u∈IX,‖∑ n∈kb b u,lv n‖:=by
   rw[z5];refine q4 fun u _=>?_;rw[<- qW (g:=fun n=>n % q) (t:=qu q) (fun n _=>qV.mpr (x7 n fa))];refine (qe _ _).trans (q4 fun b _=>?_)
   rw[show ∑ n∈kb b u,lv n*d1 (β*n)=d1 (β*b)*∑ n∈kb b u,lv n by
    rw[qc];exact q2 rfl fun n hn=>by dsimp[β];rw[t6 a fa n,(q5.mp hn).2];ring,
    q8,d9,zb]
  have ud:∀ b∈qu q,∑ u∈IX,‖∑ n∈kb b u,lv n‖<=(X:Z)*l*(2*qr h8+2*η+2/(W*z)+1/X):=fun b hb=>by
   let w:=Q8 b q;let q':=q/w;let b':=b/w;have wd:=wZ b q;have gw:=yz b q;have h5:1<=w:=Nat.gcd_pos_of_pos_right b fa;have g1:w<=q:=qZ fa gw;have we:=g1.trans gz;have go:1<=q':=xx g1 h5;have bt:q'<=W:=(je q w).trans gz;have hdq':w*q'=q:=qm gw;have hdb':w*b'=b:=qm wd
   have fb:b' < q':=by have:=qV.mp hb;nlinarith only[this,hdb',hdq',h5]
   have:vz q':=⟨by omega⟩
   have fw:IsUnit (b':ZMod q'):=(ZMod.isUnit_iff_coprime b' q').mpr (Nat.coprime_div_gcd_div_gcd h5)
   have vd:∀ m,hv (w*m) ↔ hv m:=fun m =>⟨fun h j=>by
      obtain ⟨p,bq,bp,bc⟩:=h j;rcases bp.dvd_mul.mp bc with h1 | h2
      . have:=(DZ gp hf j.1).trans (qb.mp bq).1;have:=qZ h5 h1;omega
      . exact ⟨p,bq,bp,h2⟩,
     fun h j=>by obtain ⟨p,bq,bp,bc⟩:=h j;exact ⟨p,bq,bp,wp bc w⟩⟩
   let h:=l/w;have uj:z<=h:=(qF h5).mpr (by linarith[(jF z we).trans gx])
   have gc:∀ n,n % q=b->w ∣ n:=fun n hn=>by
    rw[show n=q*(n/q)+b by have:=qN n q;omega];exact dvd_add (wx gw _) wd
   let hg:=fun (χ:qg O q') (v:V)=>∑ m∈(q6 (v+1) (v+h)).filter hv,lv m*χ m
   have fg:(0:Z) < q'.totient:=by exact_mod_cast Nat.totient_pos.mpr go
   have fn:((q'.totient:V):O) ≠ 0:=by exact_mod_cast (Nat.totient_pos.mpr go).ne'
   have bx:∀ u∈IX,‖∑ n∈kb b u,lv n‖<=(1/(q'.totient:Z))*∑ χ:qg O q',‖hg χ (u/w)‖+1:=fun u _=>by
    let gq:=((q6 (u/w+1) ((u+l)/w)).filter hv).filter (fun m:V=>(m:ZMod q')=(b':ZMod q'));let bs:=((q6 (u/w+1) (u/w+h)).filter hv).filter (fun m:V=>(m:ZMod q')=(b':ZMod q'))
    have uw:∑ n∈kb b u,lv n=lv w*∑ m∈gq,lv m:=by
      rw[qc];refine j3 (fun n=>n/w) (fun m=>w*m) ?_ ?_ ?_ ?_ ?_
      .
       intro n hn;simp only[kb,Is,gq,q5,qb] at hn ⊢;have br:=qm (gc n hn.2)
       have uq:(n/w) % q'=b':=ko h5 (by
         have h2:=Zo w (n/w) q';rw[br,hdq',hn.2] at h2;omega)
       refine ⟨⟨⟨by have:=kg (show u < w*(n/w) by omega);omega,xJ hn.1.1.2⟩,(vd _).mp (br.symm ▸ hn.1.2)⟩,?_⟩
       rw[yN,uq,wX fb]
      .
       intro m hm;simp only[kb,Is,gq,q5,qb] at hm ⊢;have h1:=qN u w;have h2:=x7 u h5;have h3:=qQ (u+l) w;have hmod':=(yN m b' q').mp hm.2;rw[wX fb] at hmod'
       exact ⟨⟨⟨by nlinarith only[hm.1.1.1,h1,h2],by nlinarith only[hm.1.1.2,h3,h5]⟩,(vd m).mpr hm.1.2⟩,by rw[<- hdq',Zo,hmod',hdb']⟩
      . intro n hn;exact qm (gc n (q5.mp hn).2)
      . intro m _;exact zZ m h5
      .
       intro n hn;have br:=qm (gc n (q5.mp hn).2)
       dsimp[lv];conv_lhs=>rw[<- br];rw[xN,yv]
    rw[uw,q8,dg h5,zb];have bf:u/w+h<=(u+l)/w:=(qF h5).mpr (by dsimp[h];nlinarith only[qQ u w,qQ l w])
    have hup_hi:(u+l)/w<=u/w+h+1:=by
      have:=kg (show u+l < w*(u/w+h+2) by
       dsimp[h];nlinarith only[qN u w,x7 u h5,qN l w,x7 l h5]);omega
    have bz:‖∑ m∈gq,lv m‖<=‖∑ m∈bs,lv m‖+1:=by
      rw[<- Zv (XD _ (XD _ (XF bf)))];refine (qU _ _).trans ?_;rw[vs];refine qL zf ?_
      have hz:gq \ bs ⊆ {u/w+h+1}:=fun m hm=>by
       have h1:=mem_sdiff.mp hm;have hb1:=q5.mp h1.1;have hb2:=q5.mp hb1.1;have hI:=qb.mp hb2.1
       have:¬ m<=u/w+h:=fun hle=>h1.2 (q5.mpr ⟨q5.mpr ⟨qb.mpr ⟨hI.1,hle⟩,hb2.2⟩,hb1.2⟩)
       exact vm.mpr (by omega)
      refine (qe _ _).trans ((q4 (g:=fun _=>(1:Z)) fun m hm=>?_).trans
       (by simp only[qJ,qj,zc];exact_mod_cast (z4 hz).trans (by simp)))
      rw[dg (by rw[vm.mp (hz hm)];exact Nat.le_add_left 1 _)]
    have u4:∑ m∈bs,lv m=(1/((q'.totient:V):O))*∑ χ:qg O q',χ (b':ZMod q')⁻¹*hg χ (u/w):=by
      dsimp[bs,hg];rw[qG]
      have wz:∀ m∈(q6 (u/w+1) (u/w+h)).filter hv,(if (m:ZMod q')=(b':ZMod q') then lv m else 0) =(1/((q'.totient:V):O))*∑ χ:qg O q',χ (b':ZMod q')⁻¹*(lv m*χ m):=fun m _=>by
       rw[show ∑ χ:qg O q',χ (b':ZMod q')⁻¹*(lv m*χ m) =lv m*∑ χ:qg O q',χ (b':ZMod q')⁻¹*χ m by rw[qc];exact q2 rfl fun _ _=>by ring,ZZ (R:=O) fw (m:ZMod q')]
       by_cases hm:(m:ZMod q')=(b':ZMod q')
       . rw[zP hm,zP hm.symm];field_simp[fn]
       . rw[zi hm,zi (Ne.symm hm)];simp
      rw[q2 rfl wz,<- qc,z5];congr 1;exact q2 rfl fun _ _=>(qc _ _ _).symm
    refine bz.trans (qL ?_ zf);rw[u4,q8,xm,wK,zo];exact q1 ((qe _ _).trans (q4 fun χ _=>by rw[q8];exact kf (qy _) (χ.norm_le_one _))) (by positivity)
   let X':=X/w;let IX':=q6 X' (2*X')
   have k1:(X:Z)/(2*W)<=X':=by
    have h1:(X:Z)/w-1<=X':=by
      rw[v8,qn (by exact_mod_cast h5)]
      have:(X:Z) < (X':Z)*w+w:=by exact_mod_cast (show X < X'*w+w by dsimp[X'];nlinarith only[qN X w,x7 X h5])
      linarith
    have h2:=qp ha.le (by exact_mod_cast h5:(0:Z) < w) (by exact_mod_cast we:(w:Z)<=W)
    have h3:(2:Z)<=(X:Z)/W:=(qB he).mpr
      (by nlinarith only[hc,hXmax_ge16,he,show 0<=4*(l:Z)+10^4*l/η^2+100*W/δ+1 by positivity])
    linarith[show (X:Z)/W=2*((X:Z)/(2*W)) by ring]
   have fm:hh<=X':=((qB (by positivity)).mpr (by nlinarith only[hc,he,show 0<=4*(l:Z)+10^4*l/η^2+100*W/δ+1 by positivity])).trans k1
   have fz:1<=X':=by exact_mod_cast (show (1:Z)<=X' by linarith)
   have fc:(0:Z) < X':=by exact_mod_cast fz
   have vi:(h:Z)<=l:=by exact_mod_cast je l w
   have h4hX':4*h<=X':=(by have h1:4*(l:Z)<=X':=((qB (by positivity)).mpr (by nlinarith only[hc,he,show 0<=hh+10^4*(l:Z)/η^2+100*W/δ+1 by positivity])).trans k1;exact_mod_cast (show 4*(h:Z)<=X' by linarith))
   have ut:∀ v,((IX.filter (·/w=v)).card:Z)<=w:=fun v=>by
    exact_mod_cast (z4 (show IX.filter (·/w=v) ⊆ q6 (w*v) (w*v+w-1) from fun u hu=>by
      simp only[IX,q5,qb] at hu ⊢;have h1:=qN u w;have h2:=x7 u h5;rw[hu.2] at h1;omega)).trans (by simp[qx];omega)
   have fu:∀ χ:qg O q',∑ u∈IX,‖hg χ (u/w)‖<=(X:Z)*l*(2*qr h8+2*η+1/X):=fun χ=>by
    have bk:∑ u∈IX,‖hg χ (u/w)‖<=(w:Z)*(∑ v∈IX',‖hg χ v‖)+l:=by
      have ur:∀ u∈IX,u/w∈q6 X' (2*X'+1):=fun u hu=>by
       have bb:=qb.mp hu
       have hlt:u < w*(2*X'+2):=by dsimp[X'];nlinarith only[bb.2,qN X w,x7 X h5]
       exact qb.mpr ⟨xJ bb.1,by have:=kg hlt;omega⟩
      rw[<- qW ur,show q6 X' (2*X'+1)=insert (2*X'+1) IX' by ext v;simp only[IX',qb,jn];omega,xk (by simp only[IX',qb];omega),vs]
      have vw:∀ v,∑ u∈IX.filter (·/w=v),‖hg χ (u/w)‖<=(w:Z)*‖hg χ v‖:=fun v=>by
       rw[show ∑ u∈IX.filter (·/w=v),‖hg χ (u/w)‖=((IX.filter (·/w=v)).card:Z)*‖hg χ v‖ by
         rw[<- qj,<- qJ];exact q2 rfl fun u hu=>by rw[(q5.mp hu).2]]
       exact q3 (ut v) (qy _)
      refine qL (by rw[qc];exact q4 fun v _=>vw v) ((vw _).trans ?_)
      have fs:‖hg χ (2*X'+1)‖<=h:=(qe _ _).trans ((q4 (g:=fun _=>(1:Z)) fun m _=>by
       by_cases hm:m=0
       . simp[lv,hm]
       . rw[q8,dg (by omega),zb];exact χ.norm_le_one _).trans
       (by simp only[qJ,qj,zc];exact_mod_cast (z4 (xi _ _)).trans (by simp[qx])))
      exact (q1 fs (q7 _)).trans (by exact_mod_cast jQ l w)
    have hy_le_X':(y:Z)<=qI (qr (q0 (X':Z))):=by
      have ft:(1/2)*q0 (X:Z)<=q0 (X':Z):=by
       have h1:(X:Z)^((1:Z)/2)<=X':=by
         have uh:(X:Z)^((1:Z)/2)*(X:Z)^((1:Z)/2)=X:=by rw[<- xE ha];norm_num
         have hr:=Real.rpow_le_rpow (by positivity) (by push_cast at wo;exact wo:(2*(W:Z))^4<=X) (by norm_num:(0:Z)<=1/2)
         rw[<- qS,<- zA (by positivity),show ((4:V):Z)*((1:Z)/2)=((2:V):Z) by norm_num,qS] at hr
         exact ((qB (by positivity)).mpr (by nlinarith only[uh,hr,ba,Real.rpow_pos_of_pos ha ((1:Z)/2)])).trans k1
       rw[<- j9 ha];exact qM (by positivity) h1
      have h1:=zJ ft;rw[Real.sqrt_mul (by norm_num)] at h1
      have h12:(1/2:Z)<=qr (1/2:Z):=by rw[Jd (by norm_num) (by norm_num)];norm_num
      exact ho.trans (Real.exp_le_exp.mpr (by nlinarith only[h1,h12,zC (q0 (X:Z))]))
    have hy_ge_X':qI ((1/4)*qr (q0 (X':Z)))<=y := (Real.exp_le_exp.mpr (by linarith[zJ (qM fc (by exact_mod_cast je X w:(X':Z)<=X))])).trans ga
    have hmr:=(hw q' go χ).2.2 X' y h R ((hX0_le_max q' go bt χ).trans fm)
      ((hy0_le_max q' go bt χ).trans (by linarith)) hy_le_X' hy_ge_X' hR1 (hRQ.trans uj) uj h4hX'
    have hmr':∑ v∈IX',‖hg χ v‖^2<=(X':Z)*(h:Z)^2*(h8+η^2):=(by have hQinv:=qp (by norm_num:(0:Z)<=10^4) fd (by exact_mod_cast uj:(z:Z)<=h);have hhX':10^4*(h:Z)/X'<=η^2:=(by have h2:10^4*(l:Z)/η^2<=X':=((qB (by positivity)).mpr (by nlinarith only[hc,he,show 0<=hh+4*(l:Z)+100*W/δ+1 by positivity])).trans k1;rw[qn fc];nlinarith only[(qn (xO hη)).mp h2,vi]);exact hmr.trans (q1 (by dsimp[h8];linarith) (by positivity)))
    have uc:(IX'.card:Z)<=2*X':=by simp[IX',qx];exact_mod_cast (show 2*X'+1-X'<=2*X' by omega)
    have hcs:(∑ v∈IX',‖hg χ v‖)^2<=(2*(X':Z)*h*qr (h8+η^2))^2:=by
      have h1:=sq_sum_le_card_mul_sum_sq.trans (qK uc hmr' (z7 fun _ _=>qq _) (by positivity));rw[zM,zM,zM,Jb (by positivity)]
      nlinarith only[h1,show 0<=(X':Z)^2*(h:Z)^2*(h8+η^2) by positivity]
    have us:∑ v∈IX',‖hg χ v‖<=2*(X':Z)*h*(qr h8+η) := ((xg (z7 fun _ _=>qy _) (by positivity)).mp hcs).trans
       (q1 ((ky (by positivity)).mpr (by nlinarith only[Jb wa,zC h8,hη])) (by positivity))
    have uu:(w:Z)*(2*(X':Z)*h)<=2*X*l:=by
      nlinarith only[show (w:Z)*X'<=X by exact_mod_cast jQ X w,vi,q7 (α:=Z) h,ha]
    have h1:=bk.trans (qL (q1 us (by positivity)) zf);have h2:(w:Z)*(2*(X':Z)*h*(qr h8+η))+l<=(2*X*l)*(qr h8+η)+l := qL (by rw[<- zr];exact q3 uu (by positivity)) zf;exact (h1.trans h2).trans_eq (by field_simp[ha.ne'])
   have gv:(Fintype.card (qg O q'):Z)=q'.totient:=(by rw[<- Nat.card_eq_fintype_card,Xa])
   have bn:(IX.card:Z)<=2*X:=by simp[IX,qx];exact_mod_cast (show 2*X+1-X<=2*X by omega)
   have uo:2*(X:Z)<=(X:Z)*l*(2/(W*z)):=by
    nlinarith only[show (2:Z)<=(l:Z)*(2/(W*z)) by rw[yb,qB (by positivity)];linarith[show (W:Z)*z<=l by exact_mod_cast gx],ha]
   calc _ <= ∑ u∈IX,((1/(q'.totient:Z))*∑ χ:qg O q',‖hg χ (u/w)‖+1):=q4 bx
     _ = (1/(q'.totient:Z))*∑ χ:qg O q',(∑ u∈IX,‖hg χ (u/w)‖)+(IX.card:Z):=by rw[qH,<- qc,z5,qJ,qj,zc]
     _ <= (1/(q'.totient:Z))*∑ _χ:qg O q',((X:Z)*l*(2*qr h8+2*η+1/X))+2*X :=
         qL (q1 (q4 fun χ _=>fu χ) (by positivity)) bn
     _ = (X:Z)*l*(2*qr h8+2*η+1/X)+2*X:=by rw[qJ,card_univ,qj,gv];field_simp[fg.ne']
     _ <= _:=by linarith
  have hW_X:(W:Z)/X<=δ/128:=by
   have h1:100*(W:Z)/δ*(2*W)<=X:=by nlinarith only[hc,he,show 0<=hh+4*(l:Z)+10^4*l/η^2+1 by positivity]
   have h2:200*(W:Z)/δ<=X:=by nlinarith only[h1,ba,show 0 < (W:Z)/δ by positivity,show 100*(W:Z)/δ*(2*W)=(200*(W:Z)/δ)*W by ring]
   rw[qo ha (by norm_num)];linarith[(qn hδ).mp h2]
  have hWη:2*(W:Z)*η=δ/128:=by dsimp[η];field_simp[he.ne'];try ring
  have bh:∑ b∈qu q,∑ u∈IX,‖∑ n∈kb b u,lv n‖<=(X:Z)*l*(2*W*qr h8+2/z+δ/64):=by
   have h1:∑ b∈qu q,∑ u∈IX,‖∑ n∈kb b u,lv n‖<=(q:Z)*((X:Z)*l*(2*qr h8+2*η+2/(W*z)+1/X)):=(by simpa using q4 ud);have h2:=h1.trans (q3 (by exact_mod_cast gz:(q:Z)<=W) (by positivity))
   have h3:(W:Z)*((X:Z)*l*(2*qr h8+2*η+2/(W*z)+1/X)) =(X:Z)*l*(2*W*qr h8+2*W*η+2/z+W/X):=(by field_simp[he.ne',fd.ne',ha.ne'];try ring)
   rw[h3] at h2;exact h2.trans (q1 (by linarith) (by positivity))
  dsimp[h6];linarith[fi,gj,bh]
 let fe:=max (max (2*h7) (h0+2*h7)) (zX (100*((h0+2*h7:V):Z)/δ)+1);refine ⟨fe,(qt _ _).trans (qt _ _),fun N hN q a α fa gz fx=>?_⟩;have un:2*h7<=N:=((qt _ _).trans (qt _ _)).trans hN;have be:h0+2*h7<=N:=((qs _ _).trans (qt _ _)).trans hN
 have uf:(0:Z) < N:=by exact_mod_cast (show 0 < N by omega)
 let L:=2*h7;let K:=L/l;let M:=N+L;have hq:=qQ L l
 have fo:L-K*l < l:=by
  have:=qN L l;have:=x7 L gd;dsimp[K];rw[show (L/l)*l=l*(L/l) by ring];omega
 let bd:Z:=(a:Z)/q;let h9:V->O:=fun u=>∑ n∈q6 (u+1) (u+l),lv n*d1 (bd*n);let gf:Z:=2*qR*W*l/h7
 have ff:∀ x∈q6 1 N,‖d5 L x α‖<=(∑ k∈qu K,‖h9 (x-1+k*l)‖)+gf*L+l:=fun x hx=>by
  have hx1:=(qb.mp hx).1;dsimp[d5]
  rw[show qu L=qu (K*l) ∪ kP (K*l) L by ext i;simp only[qV,jG,kM];have:K*l<=L:=hq;omega,vt (Zi.mpr fun i h1 h2=>by simp only[qV,kM] at h1 h2;omega)]
  have fp:‖∑ i∈kP (K*l) L,(db (x+i):O)*d1 (α*((x+i:V):Z))‖<=l := (qe _ _).trans ((q4 (g:=fun _=>(1:Z)) fun i _=>by
    rw[q8,d9,zc,zW,xH];exact dl _).trans
    (by simp only[qJ,vl,qj,zc];exact_mod_cast fo.le))
  have gm:∑ i∈qu (K*l),(db (x+i):O)*d1 (α*((x+i:V):Z)) =∑ k∈qu K,∑ j∈qu l,(db (x+k*l+j):O)*d1 (α*((x+k*l+j:V):Z)):=by
   rw[<- w5];refine j3 (fun i=>(i/l,i % l)) (fun p=>p.1*l+p.2) ?_ ?_ ?_ ?_ ?_
   . intro i hi;rw[zN,qV,qV];exact ⟨kg (by rw[qv];exact qV.mp hi),x7 i gd⟩
   . intro p hp;rw[zN,qV,qV] at hp;rw[qV];nlinarith only[hp.1,hp.2]
   . intro i _;rw[qv,qN]
   .
    intro p hp;rw[zN,qV,qV] at hp
    ext <;> dsimp <;> rw[qv p.1 l]
    . rw[XI gd,XB hp.2,xL]
    . rw[XH,wX hp.2]
   . intro i _;dsimp only;rw[add_assoc x,qv (i/l),qN]
  have fv:∀ k∈qu K,‖∑ j∈qu l,(db (x+k*l+j):O)*d1 (α*((x+k*l+j:V):Z))‖ <=‖h9 (x-1+k*l)‖+gf*l:=fun k _=>by
   let u:=x-1+k*l;let B:=x+k*l;let df:=α-bd
   have bo:h9 u=∑ j∈qu l,(db (B+j):O)*d1 (bd*((B+j:V):Z)):=by
    dsimp only[h9];refine j3 (· - B) (B+·) ?_ ?_ ?_ ?_ ?_
    . intro n hn;simp only[qb,qV] at hn ⊢;dsimp[u,B] at hn ⊢;omega
    . intro j hj;simp only[qb,qV] at hj ⊢;dsimp[u,B] at hj ⊢;omega
    . intro n hn;simp only[qb] at hn;dsimp[u,B] at hn ⊢;omega
    . intro j _;omega
    . intro n hn;simp only[qb] at hn;rw[show B+(n-B)=n by dsimp[u,B] at hn ⊢;omega];simp[db,lv]
   have bi:∑ j∈qu l,(db (B+j):O)*d1 (α*((B+j:V):Z)) =d1 (df*((u+1:V):Z))*h9 u +∑ j∈qu l,(db (B+j):O)*d1 (bd*((B+j:V):Z))*d1 (df*((u+1:V):Z))*(d1 (df*j)-1):=by
    rw[bo,qc,<- qH];refine q2 rfl fun j _=>?_
    rw[show d1 (α*((B+j:V):Z))=d1 (bd*((B+j:V):Z))*d1 (df*((u+1:V):Z))*d1 (df*j) by
      rw[<- De,<- De];congr 1
      rw[show ((B+j:V):Z)=((u+1:V):Z)+j by exact_mod_cast (show B+j=u+1+j by dsimp[u,B];omega)];dsimp[df];ring];ring
   rw[bi];refine (qU _ _).trans (qL (by rw[q8,d9,zb]) ?_);refine (qe _ _).trans ((q4 (g:=fun _=>gf) fun j hj=>?_).trans (by simp only[qJ,wO,qj];ring_nf;exact zf));rw[q8,q8,q8,d9,d9,zc,zc,zW,xH];refine (kf (qy _) (dl _)).trans ((i5 _).trans ?_);rw[k6,Nat.abs_cast j];have uy:=qp he.le k2 (by nlinarith only[show (1:Z)<=q by exact_mod_cast fa,k2]:(h7:Z)<=q*h7);have h1:=qK (fx.trans uy) (by exact_mod_cast (qV.mp hj).le:(j:Z)<=l) (q7 j) (by positivity)
   dsimp[gf];linarith[q1 h1 (by positivity:0<=2*qR),show 2*qR*(((W:Z)/h7)*l)=2*qR*W*l/h7 by ring]
  refine (qU _ _).trans (qL ?_ fp);rw[gm];refine (qe _ _).trans ((q4 fv).trans ?_);rw[qH,qJ,wO,qj]
  nlinarith only[show (K:Z)*l<=L by exact_mod_cast hq,show 0<=gf by positivity]
 have gk:∑ x∈q6 1 N,∑ k∈qu K,‖h9 (x-1+k*l)‖<=(K:Z)*∑ u∈q6 0 M,‖h9 u‖:=(by rw[z5];refine (q4 (g:=fun _=>∑ u∈q6 0 M,‖h9 u‖) fun k hk=>?_).trans (by simp);have hkH:k*l<=L:=(jF l (qV.mp hk).le).trans hq;rw[<- kw (f:=fun u=>‖h9 u‖) (fun _ h1 _ h2 heq=>by simp only[wW,qb] at h1 h2;omega)];exact q9 (fun u hu=>by rcases wG.mp hu with ⟨x,hx,rfl⟩;simp only[qb] at hx ⊢;omega) (fun _ _ _=>qy _))
 have fj:∑ u∈q6 0 (h0-1),‖h9 u‖<=(h0:Z)*l := (q4 (g:=fun _=>(l:Z)) fun u _=>(qe _ _).trans
   ((q4 (g:=fun _=>(1:Z)) fun n hn=>by rw[q8,dg (by have:=(qb.mp hn).1;omega),d9,zc]).trans
   (by simp[qx]))).trans (by simp[qx];exact q3 (by exact_mod_cast (show h0-1+1<=h0 by omega)) ht.le)
 let D:=jE 2 (M/h0);let k0:=fun m=>q6 (h0*2^m) (2*(h0*2^m))
 have gu:q6 h0 M ⊆ (qu (D+1)).biUnion k0:=fun u hu=>by
  have bb:=qb.mp hu;let m:=jE 2 (u/h0);have hm_le:m<=D:=yj (xJ bb.2);have fq:2^m<=u/h0:=jN 2 (xx bb.1 hd).ne';have fr:u/h0 < 2^(m+1):=wT (by norm_num) (u/h0)
  refine Qn.mpr ⟨m,qV.mpr (by omega),qb.mpr ⟨by nlinarith only[qQ u h0,fq],?_⟩⟩
  nlinarith only[qN u h0,x7 u hd,show 2^(m+1)=2*2^m by rw[kI];ring,fr]
 have um:0<=q0 (h4:Z):=z8 (by exact_mod_cast (show 1<=h4 by omega));have ul:0<=q0 (z:Z):=z8 (by exact_mod_cast (show 1<=z by omega))
 have bw:0<=h6:=by dsimp[h6];positivity
 have bm:∑ u∈q6 h0 M,‖h9 u‖<=4*N*l*h6:=by
  have fh:∑ m∈qu (D+1),((h0*2^m:V):Z)<=2*M:=by
   have ub:∀ n,∑ m∈qu (n+1),(2^m:V)=2^(n+1)-1:=fun n=>by
    induction n with | zero=>simp | succ k ih=>rw[kp,ih,kI];have:=wv (n:=k+1);omega
   have h2D:h0*2^D<=M:=by nlinarith only[jN 2 (xx (show h0<=M by omega) hd).ne',qQ M h0]
   exact_mod_cast (show ∑ m∈qu (D+1),h0*2^m<=2*M by
    rw[<- qc,ub D];exact (zV h0 (by rw[kI];omega:2^(D+1)-1<=2*2^D)).trans (by linarith))
  have ux:∀ k,∑ u∈(qu k).biUnion k0,‖h9 u‖<=∑ m∈qu k,∑ u∈k0 m,‖h9 u‖:=fun k=>by
   induction k with
   | zero=>simp
   | succ r ih =>
    rw[Finset.range_add_one,biUnion_insert,xk (by simp)];linarith[Qv (s₁:=k0 r) (s₂:=(qu r).biUnion k0) (f:=fun u=>‖h9 u‖),z7 (s:=k0 r ∩ (qu r).biUnion k0) (f:=fun u=>‖h9 u‖) fun _ _=>qy _]
  calc ∑ u∈q6 h0 M,‖h9 u‖
      <= ∑ m∈qu (D+1),∑ u∈k0 m,‖h9 u‖:=(q9 gu fun _ _ _=>qy _).trans (ux (D+1))
    _ <= ∑ m∈qu (D+1),((h0*2^m:V):Z)*l*h6 :=
        q4 fun m _=>gb _ (jc h0 (by positivity)) q a fa gz
    _ = (∑ m∈qu (D+1),((h0*2^m:V):Z))*(l*h6):=by rw[ji];exact q2 rfl fun _ _=>by ring
    _ <= (4*N)*(l*h6):=q3 (fh.trans (by linarith[show (M:Z)<=2*N by exact_mod_cast (show N+L<=2*N by omega)])) (by positivity)
    _ = _:=by ring
 have fy:(h0:Z)<=(δ/16)*N:=(by have h1:100*((h0+2*h7:V):Z)/δ<=N:=(zB _).trans (by exact_mod_cast (wH _).trans ((qs _ _).trans hN));have h2:=(qn hδ).mp h1;push_cast at h2;nlinarith only[h2,k2,hδ])
 have gs:∑ x∈q6 1 N,∑ k∈qu K,‖h9 (x-1+k*l)‖<=(L:Z)*N*(4*h6+δ/16):=by
  have h1:∑ u∈q6 0 M,‖h9 u‖<=(N:Z)*l*(4*h6+δ/16):=by
   rw[show q6 0 M=q6 0 (h0-1) ∪ q6 h0 M by ext u;simp only[qb,jG];omega,vt (Zi.mpr fun u h1 h2=>by simp only[qb] at h1 h2;omega)]
   nlinarith only[fj,bm,q3 fy ht.le]
  have h2:(K:Z)*((N:Z)*l*(4*h6+δ/16))=((K*l:V):Z)*N*(4*h6+δ/16):=by push_cast;ring
  exact ((gk.trans (q1 h1 (q7 _))).trans_eq h2).trans
   (q3 (q3 (by exact_mod_cast hq:((K*l:V):Z)<=L) (q7 _)) (by positivity))
 have bl:∑ x∈q6 1 N,‖d5 L x α‖<=(L:Z)*N*(4*h6+δ/16)+N*(gf*L)+N*l := (q4 ff).trans (by
   rw[qH,qH,qJ,qJ,qx,show N+1-1=N by omega,qj,qj]
   exact qL (qL gs zf) zf)
 have bu:(N:Z)*l<=(L:Z)*N*((l:Z)/h7):=by
  rw[show (L:Z)=2*h7 by dsimp[L];push_cast;rfl];field_simp[k2.ne'];nlinarith only[uf,ht]
 have h4C:4*h6+δ/16<=200*(2*qI 20+1)*(q0 (h4:Z)/q0 (z:Z))+16*W*qr h8+20/z+δ/4:=by
  dsimp[h6];have:0<=(2*qI 20+1)*(q0 (h4:Z)/q0 (z:Z)):=by positivity
  have:0<=(W:Z)*qr h8:=by positivity
  have:0<=1/(z:Z):=by positivity
  linarith[show 2/(z:Z)=2*(1/(z:Z)) by ring,show 20/(z:Z)=20*(1/(z:Z)) by ring]
 change _<=(L:Z)*N*_
 have bg:(L:Z)*N*(4*h6+δ/16)+N*(gf*L)+N*l<=(L:Z)*N*(gf+(l:Z)/h7+(4*h6+δ/16)):=by linarith
 exact bl.trans (bg.trans (q1 (by dsimp only[h8,ug,gf] at h4C ⊢;linarith) (by positivity)))
set_option maxHeartbeats 800000 in
theorem C2 (δ_in:Z) (gd:0 < δ_in) :
  ∃ r fm:V,1<=r /\ ∀ N ≥ fm,∀ α:Z,∑ x∈q6 1 N,‖d5 (2*r) x α‖<=δ_in*((2*r:V):Z)*N:=by
 let l:=min δ_in 1;have hc:0 < l:=lt_min gd jI;have hx:l<=1:=xn _ _;have fo:l<=δ_in:=xM _ _;let j:=zX (qI (200/l^2+20))+1
 have fq:2<=j:=by have:=Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (jk (200/l^2+20))).ne';omega
 let he:=fun W:Z =>10^8*(2*10^10*W^2/l^2)^2*(W^(-(25:Z))+(q0 W)^6*W^(-(50:Z))) +10^4*(2*10^10*W^2/l^2)*W^(-(25:Z))
 have fk:∀ᶠ W:Z in xG,qI 40<=W /\ 10^5*(1+3*q0 (q0 W))<=400*q0 W /\ ((j+2:V):Z)*q0 W+10<=(q0 W)^3 /\ q0 (4000*W^2/l)<=(q0 W)^3 /\ 40*(2*(j:Z)*q0 W+2)*qr ((1+2*(q0 W)^3)/W)<=l/2 /\ 200*(2*qI 20+1)*(800/(q0 W)^2)<=l/20 /\ (10^10*W^2/l^2+4)<=(1/2)*qI ((q0 W)^3) /\ 20/((1/2)*qI ((q0 W)^3))<=l/20 /\ 10^4/((1/2)*qI ((q0 W)^3))<=l^2/(16384*W^2) /\ he W<=l^2/(16384*W^2):=by
  have h1:=zx (qI 40)
  have h2:∀ᶠ W:Z in xG,10^5*(1+3*q0 (q0 W))<=400*q0 W:=by
   have fw:jH (fun u:Z=>(10^5:Z)/u) xG (nhds 0):=by simpa[qE] using (tendsto_inv_atTop_zero (𝕜:=Z)).const_mul (10^5:Z)
   have fv:jH (fun u:Z=>3*10^5*(q0 u/u)) xG (nhds 0):=by simpa using (dj 1 jI).const_mul (3*10^5:Z)
   have ht:jH (fun u:Z=>(10^5+3*10^5*q0 u)/u) xG (nhds 0):=(by have go:=fw.add fv;rw[xL] at go;exact go.congr' (eventually_atTop.mpr ⟨1,fun _ _=>by dsimp;ring⟩));filter_upwards [(ht.comp QJ).eventually (wm (by norm_num:(0:Z) < 400)),QJ.eventually (zx (1:Z))] with W hA hB;linarith[(qn (by linarith)).mp hA]
  have h3:∀ᶠ W:Z in xG,((j+2:V):Z)*q0 W+10<=(q0 W)^3:=by
   filter_upwards [QJ.eventually (zx ((j+12:V):Z))] with W hW
   have h1:(1:Z)<=q0 W:=by linarith[show (1:Z)<=((j+12:V):Z) by exact_mod_cast (by omega:1<=j+12)]
   have h2:((j+2:V):Z)+10<=q0 W:=by push_cast at hW ⊢;linarith
   nlinarith only[h1,h2,show (q0 W)^2<=(q0 W)^3 by nlinarith only[h1]]
  have h4:∀ᶠ W:Z in xG,q0 (4000*W^2/l)<=(q0 W)^3:=by
   filter_upwards [QJ.eventually (zx (max 4 (q0 (4000/l)+2))),zx (1:Z)] with W hp k1;have gf:q0 (4000*W^2/l)=q0 (4000/l)+2*q0 W:=(by rw[mul_div_right_comm,QF (by positivity) (by positivity),zw];norm_num);have h4':=(qt _ _).trans hp;have gu:=(qs _ _).trans hp
   nlinarith only[gf,h4',gu,show (q0 W)^2<=(q0 W)^3 by nlinarith only[h4']]
  have h5:∀ᶠ W:Z in xG,40*(2*(j:Z)*q0 W+2)*qr ((1+2*(q0 W)^3)/W)<=l/2:=by
   have ht:jH (fun W:Z=>(40*(2*(j:Z)+2)*2)*((q0 W)^3/W^((1:Z)/2))) xG (nhds 0):=(by simpa using (dj 3 (by norm_num:(0:Z) < 1/2)).const_mul (40*(2*(j:Z)+2)*2));filter_upwards [ht.eventually (wm (by positivity:0 < l/2)),QJ.eventually (zx (1:Z)),zx (1:Z)] with W hA hz k1
   have h2:qr ((1+2*(q0 W)^3)/W)<=2*(q0 W)^2/W^((1:Z)/2):=by
    rw[Real.sqrt_div (by positivity),<- Real.sqrt_eq_rpow];refine qf ((ky (by positivity)).mpr ?_) (zC W)
    nlinarith only[jl hz (by omega:3<=4),zv hz (n:=4),show (2*(q0 W)^2)^2=4*(q0 W)^4 by ring]
   exact ((qK (q1 (by nlinarith only[hz]:2*(j:Z)*q0 W+2<=(2*(j:Z)+2)*q0 W) (by norm_num))
    h2 (zC _) (by positivity)).trans_eq (by ring)).trans hA
  have h6:∀ᶠ W:Z in xG,200*(2*qI 20+1)*(800/(q0 W)^2)<=l/20:=by
   have h':jH (fun W:Z=>(160000*(2*qI 20+1))*(q0 W)^(-(2:Z))) xG (nhds 0):=(by simpa using ((tendsto_rpow_neg_atTop (by norm_num:(0:Z) < 2)).comp QJ).const_mul (160000*(2*qI 20+1)))
   have ht:jH (fun W:Z=>(160000*(2*qI 20+1))/(q0 W)^2) xG (nhds 0) := h'.congr' (QJ.eventually (zx (1:Z)) |>.mono fun W hW=>by
      dsimp;rw[show -(2:Z)=-((2:V):Z) by norm_num,Real.rpow_neg (by linarith),qS,<- qE])
   filter_upwards [ht.eventually (wm (by positivity:0 < l/20))] with W hW
   linarith[show 200*(2*qI 20+1)*(800/(q0 W)^2)=(160000*(2*qI 20+1))/(q0 W)^2 by ring]
  have fl:∀ᶠ W:Z in xG,(10^10*W^2/l^2+4)<=(1/2)*qI ((q0 W)^3) /\ 20/((1/2)*qI ((q0 W)^3))<=l/20 /\ 10^4/((1/2)*qI ((q0 W)^3))<=l^2/(16384*W^2):=by
   let M0:Z:=2*max (10^10/l^2+4) (max (400/l) (10^4*16384/l^2))
   have gk:0 < M0:=by dsimp[M0];positivity
   filter_upwards [QJ.eventually (zx (max 4 (q0 M0+4))),zx (1:Z)] with W hp k1;have h4':=(qt _ _).trans hp;have gs:=(qs _ _).trans hp
   have gb:M0*W^2<=qI ((q0 W)^3):=by
    rw[show M0*W^2=qI (q0 M0+2*q0 W) by
      rw[zS,kN gk,show 2*q0 W=((2:V):Z)*q0 W by norm_num,<- zw,kN (by positivity)]]
    exact Real.exp_le_exp.mpr (by nlinarith only[h4',gs,show (q0 W)^2<=(q0 W)^3 by nlinarith only[h4']])
   have ho:(1:Z)<=W^2:=zv k1;refine ⟨?_,?_,?_⟩
   .
    have we:10^10/l^2+4<=M0/2:=by dsimp[M0];linarith[qt (10^10/l^2+4) (max (400/l) (10^4*16384/l^2))]
    nlinarith only[we,gb,ho,show 0<=10^10/l^2 by positivity,show 10^10*W^2/l^2=(10^10/l^2)*W^2 by ring]
   .
    have wd:400/l<=M0/2:=by dsimp[M0];linarith[(qt (400/l) (10^4*16384/l^2)).trans (qs (10^10/l^2+4) _)]
    rw[qo (by positivity) (by norm_num)];nlinarith only[(qn hc).mp wd,gb,ho,hc]
   .
    have wc:10^4*16384/l^2<=M0/2:=by dsimp[M0];linarith[(qs (400/l) (10^4*16384/l^2)).trans (qs (10^10/l^2+4) _)]
    rw[qo (by positivity) (by positivity)]
    have gr:10^4*(16384*W^2)<=(M0/2)*W^2*l^2:=by nlinarith only[(qn (xO hc)).mp wc,ho]
    nlinarith only[gr,gb,xO hc]
  have fa:∀ᶠ W:Z in xG,he W<=l^2/(16384*W^2):=by
   have ht:jH (fun W:Z=>(10^32/l^4)*W^(-(19:Z))) xG (nhds 0):=(by simpa using (tendsto_rpow_neg_atTop (by norm_num:(0:Z) < 19)).const_mul (10^32/l^4));filter_upwards [ht.eventually (wm (by positivity:0 < l^2/16384)),zx (1:Z)] with W hA k1
   have z:0 < W:=by linarith
   have fp:(q0 W)^6*W^(-(50:Z))<=W^(-(25:Z)):=by
    have h1:=q3 (za (z8 k1) (by linarith[z3 z]) 6) (by positivity:0<=W^(-(50:Z)))
    have h2:W^6*W^(-(50:Z))=W^(-(44:Z)):=by rw[<- qS,<- xE z];norm_num
    exact (h1.trans_eq h2).trans (qk k1 (by norm_num))
   have fc:1/l^2<=1/l^4:=(qo (xO hc) (xP hc 4)).mpr (by
    have fd:l^2<=1:=by nlinarith only[hc,hx]
    nlinarith only[fd,xO hc])
   have fh:W^6*W^(-(25:Z))=W^(-(19:Z)):=by rw[<- qS,<- xE z];norm_num
   have fg:W^4*W^(-(25:Z))<=W^(-(19:Z)):=by rw[<- qS,<- xE z];exact qk k1 (by norm_num)
   have h1':10^8*(2*10^10*W^2/l^2)^2*(W^(-(25:Z))+(q0 W)^6*W^(-(50:Z)))*W^2<=(8*10^28/l^4)*W^(-(19:Z)) := ((q3 (q1 (show W^(-(25:Z))+(q0 W)^6*W^(-(50:Z))<=2*W^(-(25:Z)) by linarith) (by positivity)) (by positivity)).trans_eq
      (show _=(8*10^28/l^4)*(W^6*W^(-(25:Z))) by ring)).trans_eq (by rw[fh])
   have h2':10^4*(2*10^10*W^2/l^2)*W^(-(25:Z))*W^2<=(2*10^14/l^4)*W^(-(19:Z)) := (show _=(2*10^14*(1/l^2))*(W^4*W^(-(25:Z))) by ring).trans_le
      ((qK (q1 fc (by norm_num)) fg (by positivity) (by positivity)).trans_eq (by ring))
   have ff:he W*W^2<=(10^32/l^4)*W^(-(19:Z)):=by
    dsimp[he];have:0<=W^(-(19:Z))/l^4:=by positivity
    linarith[show (8*10^28/l^4)*W^(-(19:Z))=8*10^28*(W^(-(19:Z))/l^4) by ring,
      show (2*10^14/l^4)*W^(-(19:Z))=2*10^14*(W^(-(19:Z))/l^4) by ring,
      show (10^32/l^4)*W^(-(19:Z))=10^32*(W^(-(19:Z))/l^4) by ring]
   rw[qB (by positivity)]
   linarith[(qB (by norm_num:(0:Z) < 16384)).mp (ff.trans hA),show he W*(16384*W^2)=he W*W^2*16384 by ring]
  filter_upwards [h1,h2,h3,h4,h5,h6,fl,fa] with W h1 h2 h3 h4 h5 h6 ⟨h7,h8,h9⟩ fa;exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,fa⟩
 obtain ⟨W_raw,gv⟩:=Filter.eventually_atTop.mp fk;let W:V:=max (zX W_raw) 2
 have k0:2<=W:=qs _ _;have z:(0:Z) < W:=by exact_mod_cast (show 0 < W by omega)
 have ⟨hW_e40,hW_logPQ,hW_mexp,hW_logH0,hW_min2,hW_maj3,hW_RQ,hW_20Q,hW_10Q,hW_maj4⟩ := gv (W:Z) ((zB W_raw).trans (by exact_mod_cast qt (zX W_raw) 2));let LW:=q0 (W:Z);let EW:=qI (LW^3);have hf:40<=LW:=(ve z).mpr hW_e40;let w:=W^400;let v:=z6 EW;let ha:=W*v;let R0:Z:=10^10*(W:Z)^2/l^2;let R:=zX R0+1;let K0:Z:=1000*(ha:Z)/l;let r:=W*(zX K0+1);let h:=W^j;have ku:2^16<=w:=(xq (by norm_num) (by omega)).trans (wj k0 400)
 have gi:W < w:=by dsimp[w];exact lt_of_eq_of_lt (pow_one W).symm (Nat.pow_lt_pow_right (by omega) (by omega))
 have fb:(40:Z)^3<=LW^3:=za (by norm_num) hf 3
 have h0:(1/2)*EW<=v:=by have:=ze (LW^3);dsimp[v,EW];linarith[z9 EW]
 have hq:(v:Z)<=EW:=qT (jk _).le
 have hb:1<=v:=by exact_mod_cast (show (1:Z)<=v by linarith[ze (LW^3)])
 have hd:q0 (w:Z)=400*LW:=by dsimp[w,LW];rw[vk,zw];norm_num
 have gq:-1<=q0 (1/2:Z):=(by rw[QG (by norm_num) (by norm_num),Jc,zero_sub];linarith[(Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith[ze (1:Z)]:(2:Z)<=qI 1)]);have gc:LW^3-1<=q0 (v:Z):=(by have h1:=qM (by positivity) h0;rw[QF (by norm_num) (jk _).ne',yq] at h1;linarith)
 have hk:(1/2)*LW^3<=q0 (v:Z):=by linarith
 have hl:q0 (v:Z)<=LW^3:=by have h1:=qM (by exact_mod_cast hb) hq;rwa[yq] at h1
 have ks:2*q0 (w:Z)<=q0 (v:Z):=(by rw[hd];have gz:1600<=LW^2:=(by nlinarith only[hf]);nlinarith only[gz,hf,hk]);have gj:w<=v:=(by have h1:(w:Z)<=v:=(yy (by exact_mod_cast (show 0 < w by omega)) (by exact_mod_cast hb)).mp (by linarith[hd]);exact_mod_cast h1);have gg:10^5*(1+q0 (q0 (v:Z)))<=q0 (w:Z):=(by rw[hd];have h1:=qM (by linarith[hd]) hl;rw[zw] at h1;push_cast at h1;linarith)
 have fz:R<=v:=by
  have gx:(R:Z)<=R0+2:=by dsimp[R];push_cast;linarith[zE (by positivity:0<=R0)]
  dsimp[R0,EW,LW] at gx h0;exact_mod_cast (show (R:Z)<=v by linarith)
 have hg:1<=ha:=by dsimp[ha];nlinarith only[k0,hb]
 have hh:ha<=r:=by
  have h1:(ha:Z)<=K0:=(qB hc).mpr (by nlinarith only[hc,hx,show (0:Z) < ha by exact_mod_cast hg])
  have h2:ha<=zX K0:=by exact_mod_cast (h1.trans (zB _))
  dsimp[r];nlinarith only[k0,h2]
 have hi:=hg.trans hh;obtain ⟨N₀_maj,hu,fj⟩:=i6 k0 ku gi gj gg ks zf hh (by omega) fz hc
 have hn:W*h<=r:=by
  have h1:((W*h:V):Z)<=v:=(yy (by positivity) (by exact_mod_cast hb)).mp (by
   rw[show W*h=W^(j+1) from (Zt W j).symm,vk,zw]
   have:((j+1:V):Z)*LW<=((j+2:V):Z)*LW:=by push_cast;nlinarith only[hf]
   linarith)
  exact ((by exact_mod_cast h1:W*h<=v).trans (by dsimp[ha];nlinarith only[k0,hb])).trans hh
 refine ⟨r,N₀_maj,hi,fun N hN α=>?_⟩;have vd:=hu.trans hN;let hj:=r/W
 have hy:W*hj=r:=by dsimp only[hj,r];rw[zZ _ (by omega)]
 have k2:1<=hj:=by dsimp only[hj,r];rw[zZ _ (by omega)];omega
 obtain ⟨q,a,fn,fx,fe,hr⟩:=p3 α k2
 have hw:|α-(a:Z)/q|<=(W:Z)/(q*r):=by
  rwa[show 1/((q:Z)*hj)=(W:Z)/(q*r) by
   rw[<- show (W:Z)*hj=r by exact_mod_cast hy]
   field_simp[z.ne',(by exact_mod_cast fn:(0:Z) < q).ne',(by exact_mod_cast k2:(0:Z) < hj).ne']] at hr
 by_cases hqW:q<=W
 .
  have hm:=fj N hN q a α fn hqW hw
  have ka:(0:Z) < r:=by exact_mod_cast hi
  have gn:1000*(W:Z)*ha/l<=r:=by
   have h1:K0<=((zX K0+1:V):Z):=by push_cast;linarith[zB K0]
   rw[show (r:Z)=(W:Z)*((zX K0+1:V):Z) from jo W _]
   linarith[q1 h1 z.le,show (W:Z)*K0=1000*(W:Z)*ha/l by dsimp[K0];ring]
  have vw:(W:Z)*ha/r<=l/1000:=(qo ka (by norm_num)).mpr (by linarith[(qn hc).mp gn])
  have bc:2*qR*W*ha/r<=l/20:=by
   rw[show 2*qR*W*ha/r=2*qR*((W:Z)*ha/r) by ring]
   exact (qK (by linarith[Real.pi_lt_four]:2*qR<=8) vw (by positivity) (by norm_num)).trans (by linarith)
  have bb:(ha:Z)/r<=l/20 := (qf (vS (by positivity) (by exact_mod_cast (show 1<=W by omega):(1:Z)<=W)) ka.le).trans (by linarith)
  have ba:200*(2*qI 20+1)*(q0 (w:Z)/q0 (v:Z))<=l/20:=by
   have hv:0 < LW:=by linarith
   have h1:q0 (w:Z)/q0 (v:Z)<=800/LW^2:=(by rw[hd];exact (qp (by positivity) (by positivity) hk).trans_eq (by field_simp[hv.ne'];ring));exact (q1 h1 (by positivity)).trans hW_maj3
  have wz:16*W*qr
    (10^8*(R:Z)^2*((w:Z)^(-(1:Z)/16)+(q0 (v:Z))^2*(w:Z)^(-(1:Z)/8)) +10^4*R*(w:Z)^(-(1:Z)/16)+10^5/R+10^4/v)<=l/4:=by
   have gw:R0<=R:=by dsimp[R];push_cast;linarith[zB R0]
   have g1:(R:Z)<=2*R0:=(by have wo:(2:Z)<=R0:=(qB (xO hc)).mpr (by nlinarith only[hc,hx,show (4:Z)<=(W:Z)^2 by exact_mod_cast (show 4<=W^2 by nlinarith only[k0])]);dsimp[R];push_cast;linarith[zE (by positivity:0<=R0)])
   have fi:(w:Z)^(-(1:Z)/16)=(W:Z)^(-(25:Z)):=by dsimp[w];rw[vk,<- qS,<- zA z.le];congr 1;norm_num
   have wa:(w:Z)^(-(1:Z)/8)=(W:Z)^(-(50:Z)):=by dsimp[w];rw[vk,<- qS,<- zA z.le];congr 1;norm_num
   have kb:(q0 (v:Z))^2<=LW^6:=(za (z8 (by exact_mod_cast hb)) hl 2).trans_eq (by ring)
   have hA:10^8*(R:Z)^2*((w:Z)^(-(1:Z)/16)+(q0 (v:Z))^2*(w:Z)^(-(1:Z)/8)) +10^4*R*(w:Z)^(-(1:Z)/16)<=l^2/(16384*(W:Z)^2):=by
    rw[fi,wa]
    have h1:=qK (q1 (za (q7 _) g1 2) (by norm_num:(0:Z)<=10^8))
      (qL (zf:(W:Z)^(-(25:Z))<=_) (q3 kb (by positivity:(0:Z)<=(W:Z)^(-(50:Z))))) (by positivity) (by positivity)
    have h2:=q3 (q1 g1 (by norm_num:(0:Z)<=10^4)) (by positivity:0<=(W:Z)^(-(25:Z)));dsimp[he,R0,LW] at hW_maj4 h1 h2 ⊢
    rw[show 2*(10^10*(W:Z)^2/l^2)=2*10^10*(W:Z)^2/l^2 by ring] at h1 h2
    linarith
   have hB:10^5/(R:Z)<=l^2/(16384*(W:Z)^2):=by
    have h1:10^5/(R:Z)<=10^5/R0:=qp (by norm_num) (by positivity) gw
    have h2:10^5/R0=10^5*l^2/(10^10*(W:Z)^2):=by dsimp[R0];field_simp[(xO hc).ne',z.ne']
    rw[h2] at h1;exact h1.trans ((qo (by positivity) (by positivity)).mpr (by nlinarith only[xO hc,xO z]))
   have hC:=(qp (by norm_num:(0:Z)<=10^4) (by positivity) h0).trans hW_10Q
   have vi:10^8*(R:Z)^2*((w:Z)^(-(1:Z)/16)+(q0 (v:Z))^2*(w:Z)^(-(1:Z)/8)) +10^4*R*(w:Z)^(-(1:Z)/16)+10^5/R+10^4/v<=(l/(64*(W:Z)))^2:=by
    linarith[show (l/(64*(W:Z)))^2=4*(l^2/(16384*(W:Z)^2)) by ring,show 0<=l^2/(16384*(W:Z)^2) by positivity]
   exact (q1 ((zJ vi).trans (v3 (by positivity)).le) (by positivity)).trans_eq (by field_simp[z.ne'];try ring)
  have wu:=(qp (by norm_num:(0:Z)<=20) (by positivity) h0).trans hW_20Q;refine hm.trans ((q1 (c:=δ_in) ?_ (by positivity)).trans_eq (by ring));linarith
 .
  push Not at hqW
  have g2:W<=h:=le_self_pow₀ (by omega) (by omega);have gy:h<=N:=(kT h (by omega)).trans (hn.trans (by omega))
  have fy:3<=W:=by exact_mod_cast (show (3:Z)<=W by linarith[ze (40:Z)])
  have ga:200/l^2<=∑ p∈(q6 W h).filter qh,(1:Z)/p:=by
   have h1:=(Dd fy g2).1
   have hv:0 < q0 (W:Z):=by dsimp[LW] at hf;linarith
   rw[show q0 (h:Z)/q0 (W:Z)=j by dsimp[h];rw[vk,zw];field_simp[hv.ne']] at h1
   have fu:200/l^2+20<=q0 (j:Z):=(ve (by positivity)).mpr
    (by dsimp[j];push_cast;linarith[zB (qI (200/l^2+20))])
   linarith
  have gp:=i4 k0 zf g2 hn vd gy hqW fx fe hw
   (((qB (xO hc)).mpr (by nlinarith only[hc,hx])).trans ga)
  dsimp only at gp
  have ft:4/qr (∑ p∈(q6 W h).filter qh,(1:Z)/p)<=l/2:=by
   have gz:8/l<=qr (∑ p∈(q6 W h).filter qh,(1:Z)/p) := ((Jd (by positivity) (by positivity)).mpr (by rw[kv];exact qf (by norm_num) (qq l))).trans (zJ ga)
   exact (qp (by norm_num) (by positivity) gz).trans_eq (by field_simp[hc.ne'];try ring)
  have fs:40*((jE 2 h+1:V):Z)*qr ((1+q0 (r:Z))/W)<=l/2:=by
   have gh:((jE 2 h+1:V):Z)<=2*(j:Z)*LW+2:=by
    have h1:=qM (by positivity) (by exact_mod_cast jN 2 (by dsimp[h];positivity):(2:Z)^(jE 2 h)<=h)
    rw[zw,show (h:Z)=(W:Z)^j by dsimp[h];push_cast;rfl,zw] at h1
    push_cast;nlinarith only[h1,show (1/2:Z)<=q0 2 by linarith[Real.log_two_gt_d9],q7 (α:=Z) (jE 2 h)]
   have fr:q0 (r:Z)<=2*LW^3:=by
    have gm:(r:Z)<=(4000*(W:Z)^2/l)*EW:=by
      have h1:((zX K0+1:V):Z)<=K0+2:=by push_cast;linarith[zE (by positivity:0<=K0)]
      have h2:(2:Z)<=3*K0:=by dsimp[K0];rw[yb,qB hc];nlinarith only[hc,hx,show (1:Z)<=ha by exact_mod_cast hg]
      have h3:(r:Z)<=(W:Z)*(4*K0):=(by rw[show (r:Z)=(W:Z)*((zX K0+1:V):Z) from jo W _];exact q1 (by linarith) z.le)
      have gl:(ha:Z)<=(W:Z)*EW:=by dsimp[ha];rw[jo];exact q1 hq z.le
      exact (h3.trans (q1 (q1 (qf (q1 gl (by norm_num)) hc.le) (by norm_num)) z.le)).trans_eq (by ring)
    have h1:=qM (by exact_mod_cast hi) gm;rw[QF (by positivity) (jk _).ne',yq] at h1;linarith
   exact (qK (q1 gh (by norm_num))
    (zJ (qf (by linarith) z.le)) (zC _) (by positivity)).trans hW_min2
  refine gp.trans ((q1 (c:=δ_in) ?_ (by positivity)).trans_eq (by ring));linarith
end
end ChowlaWork
theorem OMA.solution :
  type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point :=
 ChowlaWork.t7 ChowlaWork.C2
end
