import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
noncomputable section
open scoped BigOperators
open MeasureTheory Set Filter
namespace HuckelEnergy59
def kernel (a t:ℝ):ℝ := Real.log (1+(a*t)^2)/t^2
lemma kernel_nonneg (a t:ℝ):0≤ kernel a t:=by
  unfold kernel
  exact div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg (a*t)])) (sq_nonneg _)
lemma kernel_one_small (t:ℝ) (ht:0<t):kernel 1 t≤1:=by
  unfold kernel
  rw [one_mul,div_le_iff₀ (sq_pos_of_pos ht),one_mul]
  have H:=Real.log_le_sub_one_of_pos (show 0<1+t^2 by positivity)
  linarith
lemma log_one_add_sq_bound {t:ℝ} (ht:1≤ t):
    Real.log (1+t^2)≤6*Real.sqrt t:=by
  have hp:0<t:=by linarith
  have hs:0<Real.sqrt t:=Real.sqrt_pos.2 hp
  have hs1:1≤ Real.sqrt t:=by
    exact (Real.le_sqrt (by norm_num) hp.le).2 (by simpa)
  have H1:1+t^2≤2*t^2:=by nlinarith
  have H2:=Real.log_le_log (show 0<1+t^2 by positivity) H1
  rw [Real.log_mul (by norm_num) (ne_of_gt (sq_pos_of_pos hp)),Real.log_pow] at H2
  have H3:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have H4:=Real.log_le_sub_one_of_pos hs
  have He:Real.log t=2*Real.log (Real.sqrt t):=by
    calc Real.log t = Real.log ((Real.sqrt t)^2) := by rw [Real.sq_sqrt hp.le]
      _ = 2*Real.log (Real.sqrt t) := by rw [Real.log_pow]; norm_num
  rw [He] at H2
  norm_num at H2
  linarith
lemma kernel_one_large {t:ℝ} (ht:1<t):
    kernel 1 t ≤ 6*t ^ (-(3/2):ℝ) := by
  have hp:0<t:=by linarith
  have H:=log_one_add_sq_bound ht.le
  unfold kernel
  rw [one_mul]
  have He:Real.sqrt t/t^2=t ^ (-(3/2):ℝ):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_sub hp]
    norm_num
  calc Real.log (1+t^2)/t^2 ≤ (6*Real.sqrt t)/t^2 :=
        div_le_div_of_nonneg_right H (sq_nonneg _)
    _ = _ := by rw [mul_div_assoc,He]
lemma measurable_kernel (a:ℝ):Measurable (kernel a):=by
  unfold kernel
  fun_prop
lemma integrable_kernel_one : IntegrableOn (kernel 1) (Ioi (0:ℝ)):=by
  have hsmall:IntegrableOn (kernel 1) (Ioc (0:ℝ) 1):=by
    have H:IntegrableOn (fun _ : ℝ=> (1:ℝ)) (Ioc (0:ℝ) 1) :=
      integrableOn_const (by exact measure_Ioc_lt_top.ne)
    apply H.mono' (measurable_kernel 1).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg 1 t)]
    exact kernel_one_small t ht.1
  have hlarge:IntegrableOn (kernel 1) (Ioi (1:ℝ)):=by
    have H:IntegrableOn (fun t:ℝ=>6*t^(-(3/2):ℝ)) (Ioi (1:ℝ)):=
      (integrableOn_Ioi_rpow_of_lt (by norm_num: (-(3/2):ℝ)< -1) (by norm_num: (0:ℝ)<1)).const_mul 6
    apply H.mono' (measurable_kernel 1).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg 1 t)]
    exact kernel_one_large ht
  have he:Ioc (0:ℝ) 1 ∪ Ioi 1=Ioi 0:=by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · linarith
    · intro h
      by_cases ht:t≤1
      · exact Or.inl ⟨h,ht⟩
      · exact Or.inr (lt_of_not_ge ht)
  rw [←he]
  exact hsmall.union hlarge
lemma kernel_scale (a t:ℝ) (ha:0<a):
    kernel a t=a^2*kernel 1 (a*t):=by
  by_cases ht:t=0
  · simp [ht,kernel]
  · unfold kernel
    rw [one_mul]
    field_simp
lemma integrable_kernel (a:ℝ) (ha:0≤ a):IntegrableOn (kernel a) (Ioi (0:ℝ)):=by
  rcases ha.eq_or_lt with rfl|ha
  · have hz:kernel 0 = 0 := by funext t; simp [kernel]
    rw [hz]
    exact integrable_zero ℝ ℝ _
  · have H:IntegrableOn (fun t=>kernel 1 (a*t)) (Ioi (0:ℝ)):=
      (integrableOn_Ioi_comp_mul_left_iff (kernel 1) 0 ha).2 (by simpa using integrable_kernel_one)
    have H' := H.const_mul (a^2)
    have he:kernel a=(fun t=>a^2*kernel 1 (a*t)):=funext (fun t=>kernel_scale a t ha)
    rw [he]
    exact H'
def C:ℝ:=∫ t in Ioi (0:ℝ),kernel 1 t
lemma C_pos:0<C:=by
  unfold C
  rw [integral_pos_iff_support_of_nonneg (kernel_nonneg 1) integrable_kernel_one]
  have hsub:Ioo (0:ℝ) 1⊆Function.support (kernel 1):=by
    intro t ht
    apply ne_of_gt
    unfold kernel
    rw [one_mul]
    exact div_pos (Real.log_pos (by nlinarith [sq_pos_of_pos ht.1])) (sq_pos_of_pos ht.1)
  have H:0<volume.restrict (Ioi (0:ℝ)) (Ioo (0:ℝ) 1):=by
    rw [Measure.restrict_apply measurableSet_Ioo,show Ioo (0:ℝ) 1 ∩ Ioi 0=Ioo 0 1 by ext t; simp only [mem_inter_iff,mem_Ioo,mem_Ioi]; tauto,Real.volume_Ioo]
    norm_num
  exact H.trans_le (measure_mono hsub)
lemma integral_kernel (a:ℝ) (ha:0≤ a):
    (∫ t in Ioi (0:ℝ),kernel a t)=a*C:=by
  rcases ha.eq_or_lt with rfl|ha
  · simp [kernel]
  · simp_rw [kernel_scale a _ ha]
    rw [integral_const_mul,integral_comp_mul_left_Ioi _ 0 ha,mul_zero]
    unfold C
    rw [smul_eq_mul]
    field_simp
theorem sum_le_of_product {ι κ:Type*} [Fintype ι] [Fintype κ]
    (a:ι→ℝ) (b:κ→ℝ) (ha:∀ i,0≤ a i) (hb:∀ j,0≤ b j)
    (hprod:∀ t>0, (∏ i, (1+(a i*t)^2))≤∏ j,(1+(b j*t)^2)):
    (∑ i,a i)≤∑ j,b j:=by
  classical
  have hA:IntegrableOn (fun t=>∑ i,kernel (a i) t) (Ioi (0:ℝ)):=
    integrable_finsetSum _ (fun i _=>integrable_kernel (a i) (ha i))
  have hB:IntegrableOn (fun t=>∑ j,kernel (b j) t) (Ioi (0:ℝ)):=
    integrable_finsetSum _ (fun j _=>integrable_kernel (b j) (hb j))
  have hmono:∀ t∈Ioi (0:ℝ),(∑ i,kernel (a i) t)≤∑ j,kernel (b j) t:=by
    intro t ht
    have hlog:=Real.log_le_log (Finset.prod_pos (fun i _=>show 0<1+(a i*t)^2 by positivity)) (hprod t ht)
    rw [Real.log_prod (fun i _=>ne_of_gt (show 0<1+(a i*t)^2 by positivity)),
        Real.log_prod (fun j _=>ne_of_gt (show 0<1+(b j*t)^2 by positivity))] at hlog
    simp only [kernel,←Finset.sum_div]
    exact div_le_div_of_nonneg_right hlog (sq_nonneg _)
  have H:=setIntegral_mono_on hA hB measurableSet_Ioi hmono
  rw [integral_finsetSum _ (fun i _=>integrable_kernel (a i) (ha i)),
      integral_finsetSum _ (fun j _=>integrable_kernel (b j) (hb j))] at H
  simp_rw [integral_kernel _ (ha _)] at H
  simp_rw [integral_kernel _ (hb _)] at H
  rw [←Finset.sum_mul,←Finset.sum_mul] at H
  exact le_of_mul_le_mul_right H C_pos
end HuckelEnergy59
end

noncomputable section
open scoped BigOperators
open Matrix Unitary
namespace HuckelMatrixEnergy59
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def energy (A:Matrix ι ι ℂ):ℝ := (A.charpoly.roots.map fun z=>‖z‖).sum
lemma energy_eq_eigen_sum (A:Matrix ι ι ℂ) (hA:A.IsHermitian):
    energy A=∑ i,|hA.eigenvalues i|:=by
  unfold energy
  rw [hA.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  change (Finset.univ.val.map (fun i=>‖((hA.eigenvalues i):ℂ)‖)).sum=_
  simp
lemma det_shift_eigen (A:Matrix ι ι ℂ) (hA:A.IsHermitian) (c:ℂ):
    (1+c•A).det=∏ i,(1+c*(hA.eigenvalues i:ℂ)):=by
  let D:Matrix ι ι ℂ:=Matrix.diagonal (fun i=>(hA.eigenvalues i:ℂ))
  let U:=hA.eigenvectorUnitary
  have hD:A=conjStarAlgAut ℂ _ U D:=hA.spectral_theorem
  have hshift:1+c•A=conjStarAlgAut ℂ _ U (1+c•D):=by
    rw [map_add,map_one,map_smul,←hD]
  rw [hshift,conjStarAlgAut_apply]
  have hu:((star (U:Matrix ι ι ℂ))*(U:Matrix ι ι ℂ)).det=1:=by
    rw [Unitary.coe_star_mul_self,Matrix.det_one]
  rw [Matrix.det_mul] at hu
  rw [Matrix.det_mul,Matrix.det_mul]
  have he:(1+c•D:Matrix ι ι ℂ)=Matrix.diagonal (fun i=>1+c*(hA.eigenvalues i:ℂ)):=by
    ext i j
    by_cases hij:i=j
    · subst j
      simp [D,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
    · simp [D,Matrix.one_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne,hij]
  rw [he,Matrix.det_diagonal]
  calc _ = ((star (U:Matrix ι ι ℂ)).det*(U:Matrix ι ι ℂ).det)*
      ∏ i,(1+c*(hA.eigenvalues i:ℂ)) := by ring
    _ = _ := by rw [hu,one_mul]
lemma norm_sq_factor (t x:ℝ):
    ‖(1+(t:ℂ)*Complex.I*(x:ℂ))‖^2=1+(|x| *t)^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring_nf
  rw [sq_abs]
lemma det_shift_norm_sq (A:Matrix ι ι ℂ) (hA:A.IsHermitian) (t:ℝ):
    ‖(1+((t:ℂ)*Complex.I)•A).det‖^2=
      ∏ i,(1+(|hA.eigenvalues i| *t)^2):=by
  rw [det_shift_eigen A hA,norm_prod,←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  exact norm_sq_factor t (hA.eigenvalues i)
theorem energy_le_of_det_shift (A B:Matrix ι ι ℂ) (hA:A.IsHermitian) (hB:B.IsHermitian)
    (h:∀ t:ℝ,0<t→‖(1+((t:ℂ)*Complex.I)•A).det‖≤‖(1+((t:ℂ)*Complex.I)•B).det‖):
    energy A≤ energy B:=by
  rw [energy_eq_eigen_sum A hA,energy_eq_eigen_sum B hB]
  apply HuckelEnergy59.sum_le_of_product (fun i=>|hA.eigenvalues i|) (fun i=>|hB.eigenvalues i|)
      (fun _=>abs_nonneg _) (fun _=>abs_nonneg _)
  intro t ht
  rw [←det_shift_norm_sq A hA,←det_shift_norm_sq B hB]
  exact pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2
end HuckelMatrixEnergy59
end

noncomputable section
open scoped BigOperators
open Matrix Equiv
namespace HuckelCycleDet59
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def adj (E:ι→ι→Prop):Matrix ι ι ℂ :=fun i j=>if E i j then 1 else 0
def good (E:ι→ι→Prop) (σ:Perm ι):Prop :=∀ i,σ i≠i→E (σ i) i
lemma cycle_phase (n:ℕ) (hn:n%4=2):
    (-1:ℂ)^(n+1)*Complex.I^n=1:=by
  have he:n=4*(n/4)+2:=by omega
  have hi:Complex.I^4=1:=by
    rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]
    norm_num
  have hm:(-1:ℂ)^4=1:=by norm_num
  conv_lhs => rw [he]
  simp only [pow_add,pow_mul,hi,hm,one_pow,pow_one,one_mul,Complex.I_sq]
  norm_num
lemma multiset_phase (s:Multiset ℕ) (hs:∀ n∈s,n%4=2):
    (-1:ℂ)^(s.sum+s.card)*Complex.I^s.sum=1:=by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    have hn:=hs n (by simp)
    have ht:=ih (fun m hm=>hs m (by simp [hm]))
    rw [Multiset.sum_cons,Multiset.card_cons]
    rw [show n+s.sum+(s.card+1)=(n+1)+(s.sum+s.card) by omega,pow_add,pow_add Complex.I]
    calc _ = ((-1:ℂ)^(n+1)*Complex.I^n)*((-1:ℂ)^(s.sum+s.card)*Complex.I^s.sum):=by ring
      _=1:=by rw [cycle_phase n hn,ht,mul_one]
theorem perm_phase (σ:Perm ι) (h:∀ n∈σ.cycleType,n%4=2):
    ((↑(Perm.sign σ):ℤ):ℂ)*Complex.I^σ.support.card=1:=by
  rw [Perm.sign_of_cycleType,←Perm.sum_cycleType]
  push_cast
  exact multiset_phase _ h
lemma diag_shift_apply (E:ι→ι→Prop) (hirr:∀ i,¬E i i) (c:ℂ) (i:ι):
    (1+c•adj E:Matrix ι ι ℂ) i i=1:=by
  simp [adj,hirr i,Matrix.one_apply,Matrix.smul_apply]
lemma off_shift_apply (E:ι→ι→Prop) (c:ℂ) {i j:ι} (hne:i≠j):
    (1+c•adj E:Matrix ι ι ℂ) i j=if E i j then c else 0:=by
  simp [adj,Matrix.one_apply,Matrix.smul_apply,hne]
lemma shift_prod (E:ι→ι→Prop) (hirr:∀ i,¬E i i) (σ:Perm ι) (c:ℂ):
    (∏ i,(1+c•adj E:Matrix ι ι ℂ) (σ i) i)=
      if good E σ then c^σ.support.card else 0:=by
  classical
  by_cases hg:good E σ
  · rw [if_pos hg]
    rw [←Finset.prod_subset (Finset.subset_univ σ.support) (f:=fun i=>(1+c•adj E:Matrix ι ι ℂ) (σ i) i)]
    · rw [←Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      have hne:=Perm.mem_support.mp hi
      rw [off_shift_apply E c hne,if_pos (hg i hne)]
    · intro i _ hi
      have he:σ i=i:=Perm.notMem_support.mp hi
      rw [he,diag_shift_apply E hirr]
  · rw [if_neg hg]
    unfold good at hg
    push Not at hg
    obtain ⟨i,hne,hno⟩:=hg
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [off_shift_apply E c hne,if_neg hno]
lemma weighted_shift_prod_norm (E:ι→ι→Prop) (hirr:∀ i,¬E i i) (M:Matrix ι ι ℂ)
    (hM:∀ i j,‖M i j‖=if E i j then 1 else 0) (σ:Perm ι) (c:ℂ):
    ‖∏ i,(1+c•M:Matrix ι ι ℂ) (σ i) i‖=
      if good E σ then ‖c‖^σ.support.card else 0:=by
  classical
  have hdiag (i:ι):M i i=0:=norm_eq_zero.mp (by rw [hM,if_neg (hirr i)])
  have hnorm (i j:ι) (hne:i≠j):‖(1+c•M:Matrix ι ι ℂ) i j‖=if E i j then ‖c‖ else 0:=by
    simp [Matrix.one_apply,hne,Matrix.smul_apply,smul_eq_mul,norm_mul,hM]
  rw [norm_prod]
  by_cases hg:good E σ
  · rw [if_pos hg]
    rw [←Finset.prod_subset (Finset.subset_univ σ.support) (f:=fun i=>‖(1+c•M:Matrix ι ι ℂ) (σ i) i‖)]
    · rw [←Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      have hne:=Perm.mem_support.mp hi
      rw [hnorm _ _ hne,if_pos (hg i hne)]
    · intro i _ hi
      have he:σ i=i:=Perm.notMem_support.mp hi
      simp [he,Matrix.one_apply,Matrix.smul_apply,hdiag]
  · rw [if_neg hg]
    unfold good at hg
    push Not at hg
    obtain ⟨i,hne,hno⟩:=hg
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hnorm _ _ hne,if_neg hno]
lemma norm_sign (σ:Perm ι):‖((↑(Perm.sign σ):ℤ):ℂ)‖=1:=by
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [h]
theorem det_shift_le (E:ι→ι→Prop) (hirr:∀ i,¬E i i) (M:Matrix ι ι ℂ)
    (hM:∀ i j,‖M i j‖=if E i j then 1 else 0)
    (hcycle:∀ σ:Perm ι,good E σ→∀ n∈σ.cycleType,n%4=2)
    (t:ℝ) (ht:0≤ t):
    ‖(1+((t:ℂ)*Complex.I)•M).det‖≤‖(1+((t:ℂ)*Complex.I)•adj E).det‖:=by
  classical
  let c:ℂ:=(t:ℂ)*Complex.I
  let S:ℝ:=∑ σ:Perm ι,if good E σ then t^σ.support.card else 0
  have hS:0≤ S:=Finset.sum_nonneg (fun σ _=>by split_ifs <;> positivity)
  have hc:‖c‖=t:=by simp [c,abs_of_nonneg ht]
  have hbound:‖(1+c•M).det‖≤ S:=by
    rw [Matrix.det_apply']
    calc _ ≤ ∑ σ:Perm ι,‖((↑(Perm.sign σ):ℤ):ℂ)*(∏ i,(1+c•M:Matrix ι ι ℂ) (σ i) i)‖:=norm_sum_le _ _
      _=S:=by
        simp_rw [norm_mul,norm_sign,one_mul,weighted_shift_prod_norm E hirr M hM,hc]
        rfl
  have hdet:(1+c•adj E).det=(S:ℂ):=by
    rw [Matrix.det_apply']
    unfold S
    push_cast
    apply Finset.sum_congr rfl
    intro σ _
    rw [shift_prod E hirr σ c]
    split_ifs with hg
    · have H:=perm_phase σ (hcycle σ hg)
      dsimp [c]
      rw [mul_pow]
      calc _ = (((↑(Perm.sign σ):ℤ):ℂ)*Complex.I^σ.support.card)*(t:ℂ)^σ.support.card:=by ring
        _=_:=by rw [H,one_mul]; norm_cast
    · simp
  change ‖(1+c•M).det‖≤‖(1+c•adj E).det‖
  rwa [hdet,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hS]
theorem energy_le_of_cycles (E:ι→ι→Prop) (hirr:∀ i,¬E i i) (M:Matrix ι ι ℂ)
    (hM:∀ i j,‖M i j‖=if E i j then 1 else 0)
    (hHerm:M.IsHermitian) (hAdj:(adj E).IsHermitian)
    (hcycle:∀ σ:Perm ι,good E σ→∀ n∈σ.cycleType,n%4=2):
    HuckelMatrixEnergy59.energy M≤ HuckelMatrixEnergy59.energy (adj E):=
  HuckelMatrixEnergy59.energy_le_of_det_shift M (adj E) hHerm hAdj
    (fun t ht=>det_shift_le E hirr M hM hcycle t ht.le)
end HuckelCycleDet59
end

noncomputable section
open scoped BigOperators
open Matrix Equiv
namespace HuckelH2Bridge59
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
local instance (p:Prop):Decidable p:=Classical.propDecidable p
lemma edge_symm (H:Finset (ℤ×ℤ)) (u v:ℤ×ℤ×Bool):
    IsEdge H u v↔IsEdge H v u := by
  unfold IsEdge
  rw [Finset.inter_comm (cellsOf v) (cellsOf u),ne_comm]
theorem hamiltonian_hermitian (H:Finset (ℤ×ℤ))
    (θ:ℤ×ℤ×Bool→ℤ×ℤ×Bool→ℝ) (hs:∀ u v,θ v u= -θ u v):
    (hamiltonian H θ).IsHermitian:=by
  rw [Matrix.IsHermitian.ext_iff]
  intro u v
  unfold hamiltonian
  by_cases h:IsEdge H u v
  · have hh: IsEdge H v u:=(edge_symm H u v).mp h
    rw [if_pos hh,if_pos h]
    change (starRingEnd ℂ) (Complex.exp (Complex.I*(θ v u:ℂ)))=_
    rw [←Complex.exp_conj,hs u v]
    congr 1
    simp
  · have hh:¬IsEdge H v u:=fun ha=>h ((edge_symm H u v).mpr ha)
    rw [if_neg hh,if_neg h,star_zero]
lemma hamiltonian_norm (H:Finset (ℤ×ℤ)) (θ:ℤ×ℤ×Bool→ℤ×ℤ×Bool→ℝ)
    (u v:verts H):‖hamiltonian H θ u v‖=if IsEdge H u v then 1 else 0 := by
  unfold hamiltonian
  split_ifs with h
  · rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  · norm_num
lemma hamiltonian_zero (H:Finset (ℤ×ℤ)):
    hamiltonian H (fun _ _=>0)=HuckelCycleDet59.adj (fun u v:verts H=>IsEdge H u v):=by
  ext u v
  simp [hamiltonian,HuckelCycleDet59.adj]
def CataCycleParity : Prop :=
  ∀ H:Finset (ℤ×ℤ),IsBenzenoid H→2≤ H.card→
    (∀ v∈verts H,(cellsOf v∩H).card≤2)→
      ∀ σ:Perm (verts H),HuckelCycleDet59.good (fun u v:verts H=>IsEdge H u v) σ→
      ∀ n∈σ.cycleType,n%4=2
theorem H2_of_cycle_parity (h:CataCycleParity):H2:=by
  intro H hB hcard hC θ hs _
  let E:verts H→verts H→Prop:=fun u v=>IsEdge H u v
  have hirr (u:verts H):¬E u u:=by simp [E,IsEdge]
  have hA:=hamiltonian_hermitian H θ hs
  have hB0:=hamiltonian_hermitian H (fun _ _=>0) (by simp)
  rw [hamiltonian_zero] at hB0
  have he:=HuckelCycleDet59.energy_le_of_cycles E hirr (hamiltonian H θ)
    (hamiltonian_norm H θ) hA hB0 (h H hB hcard hC)
  change traceAbs (hamiltonian H θ)≤_
  rw [hamiltonian_zero]
  exact he
end HuckelH2Bridge59
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators
namespace HuckelLattice59
abbrev V := ℤ×ℤ×Bool
abbrev Cell := ℤ×ℤ
lemma vertex_cell_iff (v:V) (c:Cell):
    v∈corners c↔c∈cellsOf v:=by
  rcases v with ⟨a,b,s⟩
  rcases c with ⟨x,y⟩
  cases s <;> simp [corners,cellsOf,Prod.ext_iff] <;> omega
lemma vertex_membership (H:Finset Cell) (v:V):
    v∈verts H↔∃ c∈H,c∈cellsOf v :=by
  simp only [verts,Finset.mem_biUnion,vertex_cell_iff]
lemma cells_card (v:V):(cellsOf v).card=3:=by
  rcases v with ⟨a,b,s⟩
  cases s <;> simp [cellsOf,Finset.card_insert_of_notMem,Prod.ext_iff]
lemma same_orientation_inter_le_one (u v:V) (hne:u≠v) (hs:u.2.2=v.2.2):
    (cellsOf u∩cellsOf v).card≤1:=by
  rcases u with ⟨a,b,s⟩
  rcases v with ⟨x,y,t⟩
  change s=t at hs
  subst t
  by_contra! hn
  obtain ⟨p,q,hp,hq,hpq⟩:=Finset.one_lt_card_iff.mp hn
  rcases p with ⟨p₁,p₂⟩
  rcases q with ⟨q₁,q₂⟩
  cases s <;> simp only [cellsOf,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,
    Prod.mk.injEq,not_and] at hp hq hpq hne <;> grind
theorem edge_opposite_orientation (H:Finset Cell) (u v:V) (h:IsEdge H u v):
    u.2.2≠v.2.2:=by
  intro he
  have H:=same_orientation_inter_le_one u v h.1 he
  have hcard:=h.2.1
  omega
lemma opposite_shared_two_iff (a b x y:ℤ):
    (cellsOf (a,b,true)∩cellsOf (x,y,false)).card=2↔
      (x=a∧y=b)∨(x=a-1∧y=b)∨(x=a∧y=b-1):=by
  constructor
  · intro h
    have hn:1<(cellsOf (a,b,true)∩cellsOf (x,y,false)).card:=by omega
    obtain ⟨p,q,hp,hq,hpq⟩:=Finset.one_lt_card_iff.mp hn
    rcases p with ⟨p₁,p₂⟩
    rcases q with ⟨q₁,q₂⟩
    simp only [cellsOf,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,
      Prod.mk.injEq,not_and] at hp hq hpq
    grind
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · simp [cellsOf,Finset.insert_inter,Finset.singleton_inter,Prod.ext_iff,Finset.card_insert_of_notMem]
    · simp [cellsOf,Finset.insert_inter,Finset.singleton_inter,Prod.ext_iff,Finset.card_insert_of_notMem]
    · simp [cellsOf,Finset.insert_inter,Finset.singleton_inter,Prod.ext_iff,Finset.card_insert_of_notMem]
end HuckelLattice59
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelLattice59
namespace HuckelPureTriadGeo74
abbrev Cell:=ℤ×ℤ
abbrev V:=ℤ×ℤ×Bool
def cellIso (a b:ℤ) (s:Bool):Cell≃Cell where
  toFun c:=if s then (c.1+a,c.2+b) else (a+1-c.1,b+1-c.2)
  invFun c:=if s then (c.1-a,c.2-b) else (a+1-c.1,b+1-c.2)
  left_inv c:=by rcases c with ⟨x,y⟩;cases s <;> simp [Prod.ext_iff] <;> omega
  right_inv c:=by rcases c with ⟨x,y⟩;cases s <;> simp [Prod.ext_iff] <;> omega
def vertexIso (a b:ℤ) (s:Bool):V≃V where
  toFun v:=if s then (v.1+a,v.2.1+b,v.2.2) else (a-v.1,b-v.2.1,!v.2.2)
  invFun v:=if s then (v.1-a,v.2.1-b,v.2.2) else (a-v.1,b-v.2.1,!v.2.2)
  left_inv v:=by rcases v with ⟨x,y,t⟩;cases s <;> cases t <;> simp [Prod.ext_iff] <;> omega
  right_inv v:=by rcases v with ⟨x,y,t⟩;cases s <;> cases t <;> simp [Prod.ext_iff] <;> omega
lemma cells_map (a b:ℤ) (s:Bool) (v:V):
    cellsOf (vertexIso a b s v)=(cellsOf v).map (cellIso a b s).toEmbedding:=by
  rcases v with ⟨x,y,t⟩
  ext c
  rcases c with ⟨u,w⟩
  cases s <;> cases t <;> simp [cellsOf,vertexIso,cellIso,Finset.mem_map,Prod.ext_iff] <;> omega
def mapH (a b:ℤ) (s:Bool) (H:Finset Cell):Finset Cell:=
  H.map (cellIso a b s).toEmbedding
def H0:Finset Cell:={(0,0),(0,1),(1,0)}
lemma H0_map (a b:ℤ) (s:Bool):mapH a b s H0=cellsOf (a,b,s):=by
  ext c
  rcases c with ⟨u,v⟩
  cases s <;> simp [mapH,H0,cellsOf,cellIso,Finset.mem_map,Prod.ext_iff] <;> omega
end HuckelPureTriadGeo74
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
namespace HuckelPureFaceAdj74
abbrev Cell:=ℤ×ℤ
lemma cell_adj_symm (c d:Cell):cellAdj c d↔cellAdj d c:=by
  rcases c with ⟨a,b⟩
  rcases d with ⟨x,y⟩
  simp [cellAdj,Prod.ext_iff]
  omega
lemma cell_graph_rel (c d:Cell):cellGraph.Adj c d↔cellAdj c d:=by
  unfold cellGraph SimpleGraph.fromRel
  simp only [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,h|h⟩
    · exact h
    · exact (cell_adj_symm d c).mp h
  · intro h
    refine ⟨?_,Or.inl h⟩
    intro he
    subst d
    rcases c with ⟨a,b⟩
    simp [cellAdj,Prod.ext_iff] at h
def neighbors (a b:ℤ):Finset Cell :=
  {(a+1,b),(a,b+1),(a-1,b+1),(a-1,b),(a,b-1),(a+1,b-1)}
lemma mem_neighbors (a b:ℤ) (c:Cell):c∈neighbors a b↔cellAdj (a,b) c:=by
  rcases c with ⟨x,y⟩
  simp [neighbors,cellAdj,Prod.ext_iff]
  omega
end HuckelPureFaceAdj74
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelLattice59
namespace HuckelPureIso74
set_option maxHeartbeats 1200000 in
abbrev Cell:=ℤ×ℤ
set_option maxHeartbeats 1200000 in
abbrev V:=ℤ×ℤ×Bool
set_option maxHeartbeats 1200000 in
structure Iso where
  cell : Cell ≃ Cell
  vertex : V ≃ V
  cells_map : ∀ v, cellsOf (vertex v)=(cellsOf v).map cell.toEmbedding
set_option maxHeartbeats 1200000 in
def mapH (e:Iso) (H:Finset Cell):Finset Cell:=H.map e.cell.toEmbedding
set_option maxHeartbeats 1200000 in
lemma verts_mem_map (e:Iso) (H:Finset Cell) (v:V):
    e.vertex v∈verts (mapH e H)↔v∈verts H:=by
  rw [vertex_membership,vertex_membership,e.cells_map]
  unfold mapH
  constructor
  · rintro ⟨c,hc,hcv⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp hc
    obtain ⟨w,hw,he⟩:=Finset.mem_map.mp hcv
    exact ⟨d,hd,e.cell.injective he ▸ hw⟩
  · rintro ⟨c,hc,hcv⟩
    exact ⟨e.cell c,Finset.mem_map.mpr ⟨c,hc,rfl⟩,Finset.mem_map.mpr ⟨c,hcv,rfl⟩⟩
set_option maxHeartbeats 1200000 in
def vertsIso (e:Iso) (H:Finset Cell):verts H≃verts (mapH e H) where
  toFun v:=⟨e.vertex v.val,(verts_mem_map e H v.val).mpr v.property⟩
  invFun v:=⟨e.vertex.symm v.val,(verts_mem_map e H _).mp (by simpa using v.property)⟩
  left_inv v:=Subtype.ext (by simp)
  right_inv v:=Subtype.ext (by simp)
set_option maxHeartbeats 1200000 in
lemma edges_map (e:Iso) (H:Finset Cell) (u v:V):
    IsEdge (mapH e H) (e.vertex u) (e.vertex v)↔IsEdge H u v:=by
  unfold IsEdge
  rw [ne_eq,e.vertex.injective.eq_iff,e.cells_map,e.cells_map,←Finset.map_inter,Finset.card_map]
  unfold mapH
  constructor
  · rintro ⟨hne,hcard,c,hc,hcH⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp hc
    obtain ⟨w,hw,he⟩:=Finset.mem_map.mp hcH
    exact ⟨hne,hcard,d,hd,e.cell.injective he ▸ hw⟩
  · rintro ⟨hne,hcard,c,hc,hcH⟩
    exact ⟨hne,hcard,e.cell c,Finset.mem_map.mpr ⟨c,hc,rfl⟩,Finset.mem_map.mpr ⟨c,hcH,rfl⟩⟩
set_option maxHeartbeats 1200000 in
theorem energy_map (e:Iso) (H:Finset Cell) (θ:V→V→ℝ):
    traceAbs (hamiltonian (mapH e H) θ)=
      traceAbs (hamiltonian H (fun u v=>θ (e.vertex u) (e.vertex v))):=by
  classical
  have he:(hamiltonian (mapH e H) θ).submatrix (vertsIso e H) (vertsIso e H)=
      hamiltonian H (fun u v=>θ (e.vertex u) (e.vertex v)):=by
    ext u v
    simp only [hamiltonian,Matrix.submatrix_apply,vertsIso,Equiv.coe_fn_mk]
    rw [if_congr (edges_map e H u v) rfl rfl]
  unfold traceAbs
  rw [←he]
  have h:=Matrix.charpoly_reindex (vertsIso e H).symm (hamiltonian (mapH e H) θ)
  change ((hamiltonian (mapH e H) θ).submatrix (vertsIso e H) (vertsIso e H)).charpoly=(hamiltonian (mapH e H) θ).charpoly at h
  rw [h]
set_option maxHeartbeats 1200000 in
def ZeroFlux (H:Finset Cell):Prop :=
  ∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ)≤ traceAbs (hamiltonian H fun _ _=>0)
set_option maxHeartbeats 1200000 in
theorem zeroFlux_map (e:Iso) (H:Finset Cell) (h:ZeroFlux H):ZeroFlux (mapH e H):=by
  intro θ hs
  rw [energy_map,energy_map]
  exact h _ (fun u v=>hs _ _)
set_option maxHeartbeats 1200000 in
def reflCell : Cell≃Cell where
  toFun c:=(c.2,c.1)
  invFun c:=(c.2,c.1)
  left_inv c:=by rcases c with ⟨a,b⟩;rfl
  right_inv c:=by rcases c with ⟨a,b⟩;rfl
set_option maxHeartbeats 1200000 in
def reflVertex : V≃V where
  toFun v:=(v.2.1,v.1,v.2.2)
  invFun v:=(v.2.1,v.1,v.2.2)
  left_inv v:=by rcases v with ⟨a,b,s⟩;rfl
  right_inv v:=by rcases v with ⟨a,b,s⟩;rfl
set_option maxHeartbeats 1200000 in
def reflection : Iso where
  cell:=reflCell
  vertex:=reflVertex
  cells_map v:=by
    rcases v with ⟨a,b,s⟩
    ext c;rcases c with ⟨x,y⟩
    cases s <;> simp [cellsOf,reflCell,reflVertex,Finset.mem_map,Prod.ext_iff] <;> omega
set_option maxHeartbeats 1200000 in
def rotCell : Cell≃Cell where
  toFun c:=(1-c.1-c.2,c.1)
  invFun c:=(c.2,1-c.1-c.2)
  left_inv c:=by rcases c with ⟨a,b⟩;simp [Prod.ext_iff] <;> omega
  right_inv c:=by rcases c with ⟨a,b⟩;simp [Prod.ext_iff] <;> omega
set_option maxHeartbeats 1200000 in
def rotVertex : V≃V where
  toFun v:=(-v.1-v.2.1-(if v.2.2 then 0 else 1),v.1,v.2.2)
  invFun v:=(v.2.1,-v.1-v.2.1-(if v.2.2 then 0 else 1),v.2.2)
  left_inv v:=by rcases v with ⟨a,b,s⟩;cases s <;> simp [Prod.ext_iff] <;> omega
  right_inv v:=by rcases v with ⟨a,b,s⟩;cases s <;> simp [Prod.ext_iff] <;> omega
set_option maxHeartbeats 1200000 in
def rotation : Iso where
  cell:=rotCell
  vertex:=rotVertex
  cells_map v:=by
    rcases v with ⟨a,b,s⟩
    ext c;rcases c with ⟨x,y⟩
    cases s <;> simp [cellsOf,rotCell,rotVertex,Finset.mem_map,Prod.ext_iff] <;> omega
set_option maxHeartbeats 1200000 in
def translate (a b:ℤ) (s:Bool):Iso where
  cell:=HuckelPureTriadGeo74.cellIso a b s
  vertex:=HuckelPureTriadGeo74.vertexIso a b s
  cells_map:=HuckelPureTriadGeo74.cells_map a b s
set_option maxHeartbeats 1200000 in
def H0:Finset Cell:=HuckelPureTriadGeo74.H0
set_option maxHeartbeats 1200000 in
def HA:Finset Cell:=insert (0,2) H0
set_option maxHeartbeats 1200000 in
def HB:Finset Cell:=insert (1,1) H0
set_option maxHeartbeats 1200000 in
lemma rot_H0:mapH rotation H0=H0:=by decide
set_option maxHeartbeats 1200000 in
lemma refl_H0:mapH reflection H0=H0:=by decide
set_option maxHeartbeats 1200000 in
lemma near_class (c:Cell)
    (hc:c∉H0) (h:∃ d∈H0,cellAdj d c):
    c∈({(-1,0),(-1,1),(-1,2),(0,-1),(0,2),(1,-1),(1,1),(2,-1),(2,0)}:Finset Cell):=by
  obtain ⟨⟨a,b⟩,hd,hc'⟩:=h
  let Q:Finset Cell:=(H0.biUnion fun d=>HuckelPureFaceAdj74.neighbors d.1 d.2) \ H0
  have he:Q={(-1,0),(-1,1),(-1,2),(0,-1),(0,2),(1,-1),(1,1),(2,-1),(2,0)}:=by decide
  rw [←he]
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(a,b),hd,(HuckelPureFaceAdj74.mem_neighbors a b c).mpr hc'⟩,hc⟩
set_option maxHeartbeats 1200000 in
lemma nine_shapes (c:Cell) (hc:c∉H0) (h:∃ d∈H0,cellAdj d c)
    (hA:ZeroFlux HA) (hB:ZeroFlux HB):ZeroFlux (insert c H0):=by
  have hx:=near_class c hc h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (show mapH rotation HA=insert (-1,0) H0 by decide) ▸ zeroFlux_map rotation HA hA
  · exact (show mapH rotation HB=insert (-1,1) H0 by decide) ▸ zeroFlux_map rotation HB hB
  · exact (show mapH reflection (mapH rotation (mapH rotation HA))=insert (-1,2) H0 by decide) ▸
      zeroFlux_map reflection _ (zeroFlux_map rotation _ (zeroFlux_map rotation HA hA))
  · exact (show mapH reflection (mapH rotation HA)=insert (0,-1) H0 by decide) ▸
      zeroFlux_map reflection _ (zeroFlux_map rotation HA hA)
  · exact hA
  · exact (show mapH rotation (mapH rotation HB)=insert (1,-1) H0 by decide) ▸
      zeroFlux_map rotation _ (zeroFlux_map rotation HB hB)
  · exact hB
  · exact (show mapH rotation (mapH rotation HA)=insert (2,-1) H0 by decide) ▸
      zeroFlux_map rotation _ (zeroFlux_map rotation HA hA)
  · exact (show mapH reflection HA=insert (2,0) H0 by decide) ▸ zeroFlux_map reflection HA hA
end HuckelPureIso74
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelLattice59 HuckelPureFaceAdj74
namespace HuckelPureFourClass74
abbrev Cell:=ℤ×ℤ
abbrev V:=ℤ×ℤ×Bool
lemma translate_adj (a b:ℤ) (s:Bool) (u v:Cell):
    cellAdj ((translate a b s).cell u) ((translate a b s).cell v)↔cellAdj u v:=by
  rcases u with ⟨x,y⟩;rcases v with ⟨z,w⟩
  cases s <;> simp [HuckelPureIso74.translate,HuckelPureTriadGeo74.cellIso,cellAdj,Prod.ext_iff] <;> omega
lemma translate_H0 (a b:ℤ) (s:Bool):mapH (translate a b s) H0=cellsOf (a,b,s):=
  HuckelPureTriadGeo74.H0_map a b s
lemma neighbor_of_extra (T:Finset Cell) (c:Cell) (hc:c∉T) (hT:T.Nonempty)
    (h:(cellGraph.induce (↑(insert c T):Set Cell)).Connected):
    ∃ d∈T,cellAdj d c:=by
  classical
  obtain ⟨v,hv⟩:=hT
  let C: (↑(insert c T):Set Cell):=⟨c,by simp⟩
  let V: (↑(insert c T):Set Cell):=⟨v,by simp [hv]⟩
  have hne:C≠V:=by
    intro he
    have hcv:c=v:=congrArg Subtype.val he
    exact hc (hcv ▸ hv)
  have hr:=h.preconnected C V
  obtain ⟨w,hw⟩:=hr.nonempty_neighborSet_left hne
  have hcw:cellGraph.Adj c w.val:=hw
  have hwne:w.val≠c:=by
    intro he
    rw [he] at hcw
    exact hcw.ne rfl
  have hm:w.val∈insert c T:=w.property
  have hd:w.val∈T:=(Finset.mem_insert.mp hm).resolve_left hwne
  exact ⟨w.val,hd,(cell_graph_rel _ _).mp hcw.symm⟩
theorem pericondensed_four (H:Finset Cell) (hB:IsBenzenoid H) (hcard:H.card=4)
    (hperi:∃v∈verts H,(cellsOf v∩H).card=3)
    (hA:ZeroFlux HA) (hB0:ZeroFlux HB):ZeroFlux H:=by
  classical
  obtain ⟨⟨a,b,s⟩,hv,hv3⟩:=hperi
  let T:=cellsOf (a,b,s)
  have ht:T.card=3:=cells_card _
  have hsub:T⊆H:=by
    have he:T∩H=T:=Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by simpa [T,hv3] using ht.le)
    exact he ▸ Finset.inter_subset_right
  have hnot:¬H⊆T:=by intro hn;have :=Finset.card_le_card hn;omega
  obtain ⟨c,hc,hnotc⟩:=Finset.not_subset.mp hnot
  have he:insert c T=H:=Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hc,hsub⟩) (by rw [Finset.card_insert_of_notMem hnotc];omega)
  have hconn:(cellGraph.induce (↑(insert c T):Set Cell)).Connected:=he ▸ hB.2.1
  obtain ⟨d,hd,hadj⟩:=neighbor_of_extra T c hnotc (Finset.card_pos.mp (by omega)) hconn
  let e:=translate a b s
  let x:=e.cell.symm c
  have hm:mapH e (insert x H0)=H:=by
    unfold mapH
    rw [Finset.map_insert]
    have hT:H0.map e.cell.toEmbedding=T:=translate_H0 a b s
    rw [hT,show e.cell.toEmbedding x=c by exact e.cell.apply_symm_apply c,he]
  have hx:x∉H0:=by
    intro hh
    have hcT:c∈T:=by
      change c∈cellsOf (a,b,s)
      rw [←translate_H0 a b s]
      exact Finset.mem_map.mpr ⟨x,hh,e.cell.apply_symm_apply c⟩
    exact hnotc hcT
  have hd0:d∈mapH e H0:=by rw [translate_H0];exact hd
  obtain ⟨y,hy,hyd⟩:=Finset.mem_map.mp hd0
  have hxy:cellAdj y x:=(translate_adj a b s y x).mp (by
    change cellAdj (e.cell y) (e.cell x)
    rw [show e.cell y=d from hyd,show e.cell x=c from e.cell.apply_symm_apply c]
    exact hadj)
  rw [←hm]
  exact zeroFlux_map e _ (nine_shapes x hx ⟨y,hy,hxy⟩ hA hB0)
end HuckelPureFourClass74
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelLattice59 HuckelPureFaceAdj74 HuckelPureIso74
namespace HuckelPureFiveStructure74
abbrev Cell:=ℤ×ℤ
lemma crossing (H T:Finset Cell) (hsub:T⊆H) (hne:T.Nonempty) (hproper:¬H⊆T)
    (hc:(cellGraph.induce (↑H:Set Cell)).Connected):
    ∃ c∈H, c∉T∧∃ d∈T,cellAdj d c:=by
  classical
  obtain ⟨d,hd⟩:=hne
  obtain ⟨c,hcH,hcT⟩:=Finset.not_subset.mp hproper
  let D:(↑H:Set Cell):=⟨d,hsub hd⟩
  let C:(↑H:Set Cell):=⟨c,hcH⟩
  by_contra! h
  obtain ⟨w⟩:=hc.preconnected D C
  have step (u v:(↑H:Set Cell)) (he:(cellGraph.induce (↑H:Set Cell)).Adj u v) (hu:u.val∈T):v.val∈T:=by
    by_contra hn
    exact h v.val v.property hn u.val hu ((cell_graph_rel _ _).mp he)
  have all {u v:(↑H:Set Cell)} (p:(cellGraph.induce (↑H:Set Cell)).Walk u v) (hu:u.val∈T):v.val∈T:=by
    induction p with
    | nil=>exact hu
    | cons ha p ih=>exact ih (step _ _ ha hu)
  exact hcT (all w hd)
theorem five_extension (H:Finset Cell) (hb:IsBenzenoid H) (h5:H.card=5)
    (hp:∃v∈verts H,(cellsOf v∩H).card=3):
    ∃ v : ℤ×ℤ×Bool, ∃ c d:Cell, c∉cellsOf v∧d∉insert c (cellsOf v)∧
      (∃ a∈cellsOf v,cellAdj a c)∧(∃ b∈insert c (cellsOf v),cellAdj b d)∧
      H=insert d (insert c (cellsOf v)):=by
  classical
  obtain ⟨v,hv,hv3⟩:=hp
  let T:=cellsOf v
  have ht:T.card=3:=cells_card _
  have hsub:T⊆H:=by
    have he:T∩H=T:=Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by simpa [T,hv3] using ht.le)
    exact he ▸ Finset.inter_subset_right
  obtain ⟨c,hcH,hcT,hc⟩:=crossing H T hsub (Finset.card_pos.mp (by omega)) (by intro h;have:=Finset.card_le_card h;omega) hb.2.1
  have hsub2:insert c T⊆H:=Finset.insert_subset_iff.mpr ⟨hcH,hsub⟩
  have ht2:(insert c T).card=4:=by rw [Finset.card_insert_of_notMem hcT,ht]
  obtain ⟨d,hdH,hdT,hd⟩:=crossing H (insert c T) hsub2 (Finset.card_pos.mp (by omega)) (by intro h;have:=Finset.card_le_card h;omega) hb.2.1
  refine ⟨v,c,d,hcT,hdT,hc,hd,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hdH,hsub2⟩)
  rw [Finset.card_insert_of_notMem hdT,ht2,h5]
end HuckelPureFiveStructure74
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelPureFourClass74 HuckelLattice59 HuckelPureFiveStructure74
namespace HuckelPureFiveClass74
abbrev Cell:=ℤ×ℤ
abbrev V:=ℤ×ℤ×Bool
def shapes:Fin 10→Finset Cell:=![{(0,0),(0,1),(0,2),(0,3),(1,0)},{(0,0),(0,1),(0,2),(0,3),(1,1)},{(0,0),(0,1),(0,2),(1,0),(1,1)},{(0,0),(0,1),(0,2),(1,0),(1,2)},{(0,0),(0,1),(0,2),(1,0),(2,0)},{(0,0),(0,1),(0,2),(1,1),(1,2)},{(0,0),(0,1),(0,2),(1,1),(2,1)},{(0,0),(0,1),(1,1),(1,2),(2,1)},{(0,1),(0,2),(1,0),(1,1),(2,1)},{(0,1),(0,2),(1,1),(2,0),(2,1)}]
def near (H:Finset Cell):Finset Cell:=
  (H.biUnion (fun p=>HuckelPureFaceAdj74.neighbors p.1 p.2)) \ H
lemma mem_near (H:Finset Cell) (c:Cell):
    c∈near H↔(∃ d∈H,cellAdj d c)∧c∉H:=by
  simp [near,HuckelPureFaceAdj74.mem_neighbors]
def pairs:Finset (Cell×Cell):=(near H0).biUnion (fun c=>(near (insert c H0)).image (fun d=>(c,d)))
lemma mem_pairs (c d:Cell): (c,d)∈pairs↔c∈near H0∧d∈near (insert c H0):=by
  simp [pairs]
def rotateN : Fin 3→Finset Cell→Finset Cell
  | 0,H=>H
  | 1,H=>mapH rotation H
  | 2,H=>mapH rotation (mapH rotation H)
structure W where
  c:Cell
  d:Cell
  ix:Fin 10
  r:Fin 3
  f:Bool
  a:ℤ
  b:ℤ
  s:Bool
  deriving DecidableEq
def target (w:W):Finset Cell:=insert w.d (insert w.c H0)
def transform (w:W):Finset Cell:=
  mapH (translate w.a w.b w.s) (if w.f then mapH reflection (rotateN w.r (shapes w.ix)) else rotateN w.r (shapes w.ix))
def ws:List W:=[
⟨((-1),0),((-2),0),0,1,false,0,0,true⟩,
⟨((-1),0),((-2),1),3,1,false,0,0,true⟩,
⟨((-1),0),((-1),(-1)),7,0,false,(-1),(-1),true⟩,
⟨((-1),0),((-1),1),2,0,true,(-1),0,true⟩,
⟨((-1),0),((-1),2),4,1,false,0,0,true⟩,
⟨((-1),0),(0,(-1)),9,2,false,(-1),1,true⟩,
⟨((-1),0),(0,2),6,0,true,(-1),0,true⟩,
⟨((-1),0),(1,(-1)),8,0,false,0,0,false⟩,
⟨((-1),0),(1,1),5,0,true,(-1),0,true⟩,
⟨((-1),0),(2,(-1)),6,2,true,1,(-1),true⟩,
⟨((-1),0),(2,0),1,0,true,(-1),0,true⟩,
⟨((-1),1),((-2),1),5,1,false,(-2),0,false⟩,
⟨((-1),1),((-2),2),5,2,true,(-2),1,false⟩,
⟨((-1),1),((-1),0),2,0,true,(-1),0,true⟩,
⟨((-1),1),((-1),2),2,2,false,(-1),1,true⟩,
⟨((-1),1),(0,(-1)),8,0,true,0,0,false⟩,
⟨((-1),1),(0,2),8,0,true,(-1),0,true⟩,
⟨((-1),1),(1,(-1)),2,2,false,0,(-1),false⟩,
⟨((-1),1),(1,1),2,0,true,0,0,false⟩,
⟨((-1),1),(2,(-1)),5,2,true,1,(-1),true⟩,
⟨((-1),1),(2,0),5,1,false,1,0,true⟩,
⟨((-1),2),((-2),2),3,2,true,0,0,true⟩,
⟨((-1),2),((-2),3),0,2,true,0,0,true⟩,
⟨((-1),2),((-1),0),4,1,false,0,0,true⟩,
⟨((-1),2),((-1),1),2,2,false,(-1),1,true⟩,
⟨((-1),2),((-1),3),7,1,true,(-1),2,true⟩,
⟨((-1),2),(0,(-1)),6,2,false,(-1),1,true⟩,
⟨((-1),2),(0,2),9,0,true,(-1),0,true⟩,
⟨((-1),2),(1,(-1)),5,2,false,(-1),1,true⟩,
⟨((-1),2),(1,1),8,1,false,1,0,true⟩,
⟨((-1),2),(2,(-1)),1,2,false,(-1),1,true⟩,
⟨((-1),2),(2,0),6,1,false,1,0,true⟩,
⟨(0,(-1)),((-1),(-1)),7,0,true,(-1),(-1),true⟩,
⟨(0,(-1)),((-1),0),9,2,false,(-1),1,true⟩,
⟨(0,(-1)),((-1),1),8,0,true,0,0,false⟩,
⟨(0,(-1)),((-1),2),6,2,false,(-1),1,true⟩,
⟨(0,(-1)),(0,(-2)),0,1,true,0,0,true⟩,
⟨(0,(-1)),(0,2),1,0,false,0,(-1),true⟩,
⟨(0,(-1)),(1,(-2)),3,1,true,0,0,true⟩,
⟨(0,(-1)),(1,(-1)),2,0,false,0,(-1),true⟩,
⟨(0,(-1)),(1,1),5,0,false,0,(-1),true⟩,
⟨(0,(-1)),(2,(-1)),4,1,true,0,0,true⟩,
⟨(0,(-1)),(2,0),6,0,false,0,(-1),true⟩,
⟨(0,2),((-1),0),6,0,true,(-1),0,true⟩,
⟨(0,2),((-1),1),8,0,true,(-1),0,true⟩,
⟨(0,2),((-1),2),9,0,true,(-1),0,true⟩,
⟨(0,2),((-1),3),7,2,false,(-1),2,true⟩,
⟨(0,2),(0,(-1)),1,0,false,0,(-1),true⟩,
⟨(0,2),(0,3),0,0,false,0,0,true⟩,
⟨(0,2),(1,(-1)),5,1,true,0,1,true⟩,
⟨(0,2),(1,1),2,0,false,0,0,true⟩,
⟨(0,2),(1,2),3,0,false,0,0,true⟩,
⟨(0,2),(2,(-1)),6,1,true,0,1,true⟩,
⟨(0,2),(2,0),4,0,false,0,0,true⟩,
⟨(1,(-1)),((-1),0),8,0,false,0,0,false⟩,
⟨(1,(-1)),((-1),1),2,2,false,0,(-1),false⟩,
⟨(1,(-1)),((-1),2),5,2,false,(-1),1,true⟩,
⟨(1,(-1)),(0,(-1)),2,0,false,0,(-1),true⟩,
⟨(1,(-1)),(0,2),5,1,true,0,1,true⟩,
⟨(1,(-1)),(1,(-2)),5,1,true,0,(-2),false⟩,
⟨(1,(-1)),(1,1),2,0,false,0,0,false⟩,
⟨(1,(-1)),(2,(-2)),5,2,false,1,(-2),false⟩,
⟨(1,(-1)),(2,(-1)),2,2,false,0,0,true⟩,
⟨(1,(-1)),(2,0),8,0,false,0,(-1),true⟩,
⟨(1,1),((-1),0),5,0,true,(-1),0,true⟩,
⟨(1,1),((-1),1),2,0,true,0,0,false⟩,
⟨(1,1),((-1),2),8,1,false,1,0,true⟩,
⟨(1,1),(0,(-1)),5,0,false,0,(-1),true⟩,
⟨(1,1),(0,2),2,0,false,0,0,true⟩,
⟨(1,1),(1,(-1)),2,0,false,0,0,false⟩,
⟨(1,1),(1,2),5,0,false,0,1,false⟩,
⟨(1,1),(2,(-1)),8,1,false,(-1),0,false⟩,
⟨(1,1),(2,0),2,0,true,0,0,true⟩,
⟨(1,1),(2,1),5,0,true,1,0,false⟩,
⟨(2,(-1)),((-1),0),6,2,true,1,(-1),true⟩,
⟨(2,(-1)),((-1),1),5,2,true,1,(-1),true⟩,
⟨(2,(-1)),((-1),2),1,2,false,(-1),1,true⟩,
⟨(2,(-1)),(0,(-1)),4,1,true,0,0,true⟩,
⟨(2,(-1)),(0,2),6,1,true,0,1,true⟩,
⟨(2,(-1)),(1,(-1)),2,2,false,0,0,true⟩,
⟨(2,(-1)),(1,1),8,1,false,(-1),0,false⟩,
⟨(2,(-1)),(2,(-2)),3,2,false,0,0,true⟩,
⟨(2,(-1)),(2,0),9,0,false,0,(-1),true⟩,
⟨(2,(-1)),(3,(-2)),0,2,false,0,0,true⟩,
⟨(2,(-1)),(3,(-1)),7,1,false,2,(-1),true⟩,
⟨(2,0),((-1),0),1,0,true,(-1),0,true⟩,
⟨(2,0),((-1),1),5,1,false,1,0,true⟩,
⟨(2,0),((-1),2),6,1,false,1,0,true⟩,
⟨(2,0),(0,(-1)),6,0,false,0,(-1),true⟩,
⟨(2,0),(0,2),4,0,false,0,0,true⟩,
⟨(2,0),(1,(-1)),8,0,false,0,(-1),true⟩,
⟨(2,0),(1,1),2,0,true,0,0,true⟩,
⟨(2,0),(2,(-1)),9,0,false,0,(-1),true⟩,
⟨(2,0),(2,1),3,0,true,0,0,true⟩,
⟨(2,0),(3,(-1)),7,2,true,2,(-1),true⟩,
⟨(2,0),(3,0),0,0,true,0,0,true⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair_census : pairs=(ws.map (fun w=>(w.c,w.d))).toFinset:=by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transform_census :∀ w∈ws,transform w=target w:=by decide
lemma zeroFlux_rotate (r:Fin 3) (H:Finset Cell) (h:ZeroFlux H):ZeroFlux (rotateN r H):=by
  fin_cases r
  · exact h
  · exact zeroFlux_map rotation H h
  · exact zeroFlux_map rotation _ (zeroFlux_map rotation H h)
lemma zeroFlux_transform (w:W) (h:ZeroFlux (shapes w.ix)):ZeroFlux (transform w):=by
  unfold transform
  apply zeroFlux_map
  split
  · exact zeroFlux_map reflection _ (zeroFlux_rotate _ _ h)
  · exact zeroFlux_rotate _ _ h
theorem zeroFlux_canonical (c d:Cell) (hc:c∈near H0) (hd:d∈near (insert c H0))
    (all:∀ i:Fin 10,ZeroFlux (shapes i)):ZeroFlux (insert d (insert c H0)):=by
  have hm:(c,d)∈pairs:=(mem_pairs c d).mpr ⟨hc,hd⟩
  rw [pair_census,List.mem_toFinset] at hm
  obtain ⟨w,hw,he⟩:=List.mem_map.mp hm
  have ht:=transform_census w hw
  have hh:=zeroFlux_transform w (all w.ix)
  rw [ht,target,show w.c=c from congrArg Prod.fst he,show w.d=d from congrArg Prod.snd he] at hh
  exact hh
theorem zeroFlux_five (H:Finset Cell) (hb:IsBenzenoid H) (h5:H.card=5)
    (hp:∃v∈verts H,(cellsOf v∩H).card=3)
    (all:∀ i:Fin 10,ZeroFlux (shapes i)):ZeroFlux H:=by
  classical
  obtain ⟨⟨a,b,s⟩,c,d,hc,hd,hac,hbd,hH⟩:=five_extension H hb h5 hp
  let e:=translate a b s
  let x:=e.cell.symm c
  let y:=e.cell.symm d
  have hT:mapH e H0=cellsOf (a,b,s):=translate_H0 a b s
  have hx:e.cell x=c:=e.cell.apply_symm_apply c
  have hy:e.cell y=d:=e.cell.apply_symm_apply d
  have hT2:mapH e (insert x H0)=insert c (cellsOf (a,b,s)):=by
    unfold mapH at *
    rw [Finset.map_insert,hT];exact congrArg (fun t=>insert t (cellsOf (a,b,s))) hx
  have hTx:x∉H0:=by
    intro hm
    exact hc (hT ▸ Finset.mem_map.mpr ⟨x,hm,hx⟩)
  have hTy:y∉insert x H0:=by
    intro hm
    exact hd (hT2 ▸ Finset.mem_map.mpr ⟨y,hm,hy⟩)
  have hxadj:∃ z∈H0,cellAdj z x:=by
    obtain ⟨z,hz,h⟩:=hac
    have hm:z∈mapH e H0:=hT.symm ▸ hz
    obtain ⟨u,hu,he⟩:=Finset.mem_map.mp hm
    exact ⟨u,hu,(translate_adj a b s _ _).mp (by change cellAdj (e.cell u) (e.cell x);rw [show e.cell u=z from he,hx];exact h)⟩
  have hyadj:∃ z∈insert x H0,cellAdj z y:=by
    obtain ⟨z,hz,h⟩:=hbd
    have hm:z∈mapH e (insert x H0):=hT2.symm ▸ hz
    obtain ⟨u,hu,he⟩:=Finset.mem_map.mp hm
    exact ⟨u,hu,(translate_adj a b s _ _).mp (by change cellAdj (e.cell u) (e.cell y);rw [show e.cell u=z from he,hy];exact h)⟩
  have hcanon:=zeroFlux_canonical x y ((mem_near _ _).mpr ⟨hxadj,hTx⟩) ((mem_near _ _).mpr ⟨hyadj,hTy⟩) all
  have hh:=zeroFlux_map e _ hcanon
  have hm:mapH e (insert y (insert x H0))=H:=by
    rw [hH]
    unfold mapH at *
    rw [Finset.map_insert,hT2];exact congrArg (fun t=>insert t (insert c (cellsOf (a,b,s)))) hy
  exact hm ▸ hh
end HuckelPureFiveClass74
end

section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelPureFourClass74 HuckelPureFiveClass74
namespace HuckelPureIsoCompose105
abbrev Cell:=ℤ×ℤ
abbrev V:=ℤ×ℤ×Bool
def identity:Iso where
  cell:=Equiv.refl Cell
  vertex:=Equiv.refl V
  cells_map v:=by simp
def compose (f g:Iso):Iso where
  cell:=f.cell.trans g.cell
  vertex:=f.vertex.trans g.vertex
  cells_map v:=by
    change cellsOf (g.vertex (f.vertex v))=(cellsOf v).map (f.cell.trans g.cell).toEmbedding
    rw [g.cells_map,f.cells_map,Finset.map_map]
    congr 1
lemma map_identity (H:Finset Cell):mapH identity H=H:=by simp [mapH,identity]
lemma map_compose (f g:Iso) (H:Finset Cell):mapH (compose f g) H=mapH g (mapH f H):=by
  unfold mapH
  rw [Finset.map_map]
  congr 1
lemma map_insert (f:Iso) (c:Cell) (H:Finset Cell):mapH f (insert c H)=insert (f.cell c) (mapH f H):=by
  unfold mapH
  rw [Finset.map_insert]
  rfl
def AdjPres (f:Iso):Prop:=∀ u v:Cell,cellAdj (f.cell u) (f.cell v)↔cellAdj u v
lemma identity_adj:AdjPres identity:=by intro u v;rfl
lemma compose_adj (f g:Iso) (hf:AdjPres f) (hg:AdjPres g):AdjPres (compose f g):=by
  intro u v
  change cellAdj (g.cell (f.cell u)) (g.cell (f.cell v))↔_
  rw [hg,hf]
lemma reflection_adj:AdjPres reflection:=by
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [reflection,reflCell,cellAdj,Prod.ext_iff] <;> omega
lemma rotation_adj:AdjPres rotation:=by
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [HuckelPureIso74.rotation,rotCell,cellAdj,Prod.ext_iff] <;> omega
lemma translated_adj (a b:ℤ) (s:Bool):AdjPres (translate a b s):=translate_adj a b s
def rotateIso : Fin 3→Iso
  | 0=>identity
  | 1=>rotation
  | 2=>compose rotation rotation
lemma rotateIso_adj (r:Fin 3):AdjPres (rotateIso r):=by
  fin_cases r
  · exact identity_adj
  · exact rotation_adj
  · exact compose_adj _ _ rotation_adj rotation_adj
lemma rotateIso_map (r:Fin 3) (H:Finset Cell):mapH (rotateIso r) H=rotateN r H:=by
  fin_cases r
  · exact map_identity H
  · rfl
  · exact map_compose _ _ H
def witnessIso (w:W):Iso:=compose (compose (rotateIso w.r) (if w.f then reflection else identity)) (translate w.a w.b w.s)
lemma witnessIso_adj (w:W):AdjPres (witnessIso w):=by
  apply compose_adj
  · apply compose_adj _ _ (rotateIso_adj _)
    split <;> first | exact reflection_adj | exact identity_adj
  · exact translated_adj _ _ _
lemma witnessIso_map (w:W):mapH (witnessIso w) (shapes w.ix)=transform w:=by
  unfold witnessIso transform
  rw [map_compose,map_compose,rotateIso_map]
  cases h:w.f <;> simp [h,map_identity]
end HuckelPureIsoCompose105
end

section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelPureFourClass74 HuckelPureFiveClass74 HuckelPureIsoCompose105
namespace HuckelPureFiveCanonical105
abbrev Cell:=ℤ×ℤ
abbrev V:=ℤ×ℤ×Bool
theorem pair_iso (c d:Cell) (hc:c∈near H0) (hd:d∈near (insert c H0)):
    ∃ i:Fin 10,∃ f:Iso,AdjPres f∧mapH f (shapes i)=insert d (insert c H0):=by
  have hm:(c,d)∈pairs:=(mem_pairs c d).mpr ⟨hc,hd⟩
  rw [pair_census,List.mem_toFinset] at hm
  obtain ⟨w,hw,he⟩:=List.mem_map.mp hm
  refine ⟨w.ix,witnessIso w,witnessIso_adj w,?_⟩
  rw [witnessIso_map,transform_census w hw,target,show w.c=c from congrArg Prod.fst he,show w.d=d from congrArg Prod.snd he]
theorem extended_triad_iso (a b:ℤ) (s:Bool) (c d:Cell)
    (hc:c∉cellsOf (a,b,s)) (hd:d∉insert c (cellsOf (a,b,s)))
    (hac:∃ x∈cellsOf (a,b,s),cellAdj x c) (hbd:∃ x∈insert c (cellsOf (a,b,s)),cellAdj x d):
    ∃ i:Fin 10,∃ f:Iso,AdjPres f∧mapH f (shapes i)=insert d (insert c (cellsOf (a,b,s))):=by
  classical
  let e:=translate a b s
  let x:=e.cell.symm c
  let y:=e.cell.symm d
  have hT:mapH e H0=cellsOf (a,b,s):=translate_H0 a b s
  have hx:e.cell x=c:=e.cell.apply_symm_apply c
  have hy:e.cell y=d:=e.cell.apply_symm_apply d
  have hT2:mapH e (insert x H0)=insert c (cellsOf (a,b,s)):=by rw [map_insert,hT,hx]
  have hTx:x∉H0:=by
    intro hm
    exact hc (hT ▸ Finset.mem_map.mpr ⟨x,hm,hx⟩)
  have hTy:y∉insert x H0:=by
    intro hm
    exact hd (hT2 ▸ Finset.mem_map.mpr ⟨y,hm,hy⟩)
  have hxadj:∃ z∈H0,cellAdj z x:=by
    obtain ⟨z,hz,h⟩:=hac
    have hm:z∈mapH e H0:=hT.symm ▸ hz
    obtain ⟨u,hu,he⟩:=Finset.mem_map.mp hm
    exact ⟨u,hu,(translate_adj a b s _ _).mp (by change cellAdj (e.cell u) (e.cell x);rw [show e.cell u=z from he,hx];exact h)⟩
  have hyadj:∃ z∈insert x H0,cellAdj z y:=by
    obtain ⟨z,hz,h⟩:=hbd
    have hm:z∈mapH e (insert x H0):=hT2.symm ▸ hz
    obtain ⟨u,hu,he⟩:=Finset.mem_map.mp hm
    exact ⟨u,hu,(translate_adj a b s _ _).mp (by change cellAdj (e.cell u) (e.cell y);rw [show e.cell u=z from he,hy];exact h)⟩
  obtain ⟨i,f,hf,he⟩:=pair_iso x y ((mem_near _ _).mpr ⟨hxadj,hTx⟩) ((mem_near _ _).mpr ⟨hyadj,hTy⟩)
  refine ⟨i,compose f e,compose_adj _ _ hf (translated_adj _ _ _),?_⟩
  rw [map_compose,he,map_insert,hy,hT2]
end HuckelPureFiveCanonical105
end

section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelPureIsoCompose105 HuckelPureFiveCanonical105
namespace HuckelPureSixClass105
abbrev Cell:=ℤ×ℤ
def shapes:Fin 45→Finset Cell:=![{(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)},{(0,0),(0,1),(0,2),(0,3),(0,4),(1,1)},{(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)},{(0,0),(0,1),(0,2),(0,3),(1,0),(1,2)},{(0,0),(0,1),(0,2),(0,3),(1,0),(1,3)},{(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)},{(0,0),(0,1),(0,2),(0,3),(1,1),(1,3)},{(0,0),(0,1),(0,2),(0,3),(1,1),(2,0)},{(0,0),(0,1),(0,2),(0,3),(1,2),(1,3)},{(0,0),(0,1),(0,2),(0,3),(1,2),(2,2)},{(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)},{(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)},{(0,0),(0,1),(0,2),(1,0),(1,1),(2,1)},{(0,0),(0,1),(0,2),(1,0),(1,2),(1,3)},{(0,0),(0,1),(0,2),(1,0),(1,2),(2,0)},{(0,0),(0,1),(0,2),(1,0),(1,2),(2,1)},{(0,0),(0,1),(0,2),(1,0),(1,2),(2,2)},{(0,0),(0,1),(0,2),(1,1),(1,2),(1,3)},{(0,0),(0,1),(0,2),(1,1),(1,2),(2,0)},{(0,0),(0,1),(0,2),(1,1),(1,2),(2,1)},{(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)},{(0,0),(0,1),(0,2),(1,1),(2,0),(2,1)},{(0,0),(0,1),(0,2),(1,1),(2,0),(3,0)},{(0,0),(0,1),(0,2),(1,1),(2,1),(2,2)},{(0,0),(0,1),(0,2),(1,1),(2,1),(3,0)},{(0,0),(0,1),(0,2),(1,1),(2,1),(3,1)},{(0,0),(0,1),(0,2),(1,2),(1,3),(2,2)},{(0,0),(0,1),(0,3),(1,0),(1,1),(1,2)},{(0,0),(0,1),(1,0),(1,1),(1,2),(2,1)},{(0,0),(0,1),(1,0),(1,1),(1,2),(2,2)},{(0,0),(0,1),(1,1),(1,2),(1,3),(2,1)},{(0,0),(0,1),(1,1),(1,2),(1,3),(2,2)},{(0,0),(0,1),(1,1),(1,2),(2,0),(2,1)},{(0,0),(0,1),(1,1),(1,2),(2,1),(3,1)},{(0,0),(0,1),(1,1),(2,1),(2,2),(3,1)},{(0,1),(0,2),(0,3),(1,0),(1,2),(2,2)},{(0,1),(0,2),(1,0),(1,1),(1,2),(2,0)},{(0,1),(0,2),(1,0),(1,1),(2,1),(3,1)},{(0,1),(0,2),(1,0),(1,2),(1,3),(2,2)},{(0,1),(0,2),(1,1),(1,2),(1,3),(2,0)},{(0,1),(0,2),(1,1),(2,0),(2,1),(3,1)},{(0,1),(0,2),(1,1),(2,1),(2,2),(3,0)},{(0,1),(0,2),(1,1),(2,1),(3,0),(3,1)},{(0,1),(1,1),(1,2),(1,3),(2,1),(3,0)},{(0,1),(1,1),(1,2),(2,0),(2,1),(3,1)}]
structure W where
  i:Fin 10
  c:Cell
  ix:Fin 45
  r:Fin 3
  f:Bool
  a:ℤ
  b:ℤ
  s:Bool
  deriving DecidableEq
def target (w:W):Finset Cell:=insert w.c (HuckelPureFiveClass74.shapes w.i)
def transform (w:W):Finset Cell:=mapH (translate w.a w.b w.s) (if w.f then mapH reflection (HuckelPureFiveClass74.rotateN w.r (shapes w.ix)) else HuckelPureFiveClass74.rotateN w.r (shapes w.ix))
def ws:List W:=[⟨0,((-1),0),25,0,true,(-1),0,true⟩,
⟨0,((-1),1),37,0,true,(-1),0,true⟩,
⟨0,((-1),2),40,0,true,(-1),0,true⟩,
⟨0,((-1),3),42,0,true,(-1),0,true⟩,
⟨0,((-1),4),34,2,false,(-1),3,true⟩,
⟨0,(0,(-1)),1,0,false,0,(-1),true⟩,
⟨0,(0,4),0,0,false,0,0,true⟩,
⟨0,(1,(-1)),8,1,true,0,2,true⟩,
⟨0,(1,1),2,0,false,0,0,true⟩,
⟨0,(1,2),3,0,false,0,0,true⟩,
⟨0,(1,3),4,0,false,0,0,true⟩,
⟨0,(2,(-1)),9,1,true,0,2,true⟩,
⟨0,(2,0),5,0,false,0,0,true⟩,
⟨1,((-1),0),33,0,true,(-1),0,true⟩,
⟨1,((-1),1),40,2,false,0,(-1),false⟩,
⟨1,((-1),2),44,0,true,(-1),0,true⟩,
⟨1,((-1),3),40,0,true,0,2,false⟩,
⟨1,((-1),4),33,2,false,(-1),3,true⟩,
⟨1,(0,(-1)),1,1,true,0,2,true⟩,
⟨1,(0,4),1,0,false,0,0,true⟩,
⟨1,(1,(-1)),6,1,true,0,2,true⟩,
⟨1,(1,0),2,0,false,0,0,true⟩,
⟨1,(1,2),2,1,true,0,2,true⟩,
⟨1,(1,3),6,0,false,0,0,true⟩,
⟨1,(2,0),7,0,false,0,0,true⟩,
⟨1,(2,1),7,1,true,0,2,true⟩,
⟨2,((-1),0),19,0,true,(-1),0,true⟩,
⟨2,((-1),1),36,1,false,1,0,true⟩,
⟨2,((-1),2),36,0,false,0,1,false⟩,
⟨2,((-1),3),19,2,false,(-1),2,true⟩,
⟨2,(0,(-1)),2,1,true,0,1,true⟩,
⟨2,(0,3),2,0,false,0,0,true⟩,
⟨2,(1,(-1)),10,1,true,0,1,true⟩,
⟨2,(1,2),10,0,false,0,0,true⟩,
⟨2,(2,(-1)),12,1,true,0,1,true⟩,
⟨2,(2,0),11,0,false,0,0,true⟩,
⟨2,(2,1),12,0,false,0,0,true⟩,
⟨3,((-1),0),23,0,true,(-1),0,true⟩,
⟨3,((-1),1),32,0,true,0,1,false⟩,
⟨3,((-1),2),21,0,true,0,1,false⟩,
⟨3,((-1),3),41,0,true,(-1),0,true⟩,
⟨3,(0,(-1)),6,0,false,0,(-1),true⟩,
⟨3,(0,3),3,0,false,0,0,true⟩,
⟨3,(1,(-1)),27,1,true,0,(-1),false⟩,
⟨3,(1,1),10,0,false,0,0,true⟩,
⟨3,(1,3),13,0,false,0,0,true⟩,
⟨3,(2,(-1)),35,1,true,0,2,true⟩,
⟨3,(2,0),14,0,false,0,0,true⟩,
⟨3,(2,1),15,0,false,0,0,true⟩,
⟨3,(2,2),16,0,false,0,0,true⟩,
⟨4,((-1),0),7,1,false,1,0,true⟩,
⟨4,((-1),1),18,1,false,1,0,true⟩,
⟨4,((-1),2),21,1,false,1,0,true⟩,
⟨4,((-1),3),22,1,false,1,0,true⟩,
⟨4,(0,(-1)),7,1,true,0,1,true⟩,
⟨4,(0,3),5,0,false,0,0,true⟩,
⟨4,(1,(-1)),18,1,true,0,1,true⟩,
⟨4,(1,1),11,0,false,0,0,true⟩,
⟨4,(1,2),14,0,false,0,0,true⟩,
⟨4,(2,(-1)),21,1,true,0,1,true⟩,
⟨4,(2,1),14,0,true,0,0,true⟩,
⟨4,(3,(-1)),22,1,true,0,1,true⟩,
⟨4,(3,0),5,0,true,0,0,true⟩,
⟨5,((-1),0),29,0,false,0,1,false⟩,
⟨5,((-1),1),28,0,false,0,1,false⟩,
⟨5,((-1),2),12,0,true,0,1,false⟩,
⟨5,((-1),3),39,0,false,0,2,false⟩,
⟨5,(0,(-1)),8,0,false,0,(-1),true⟩,
⟨5,(0,3),2,1,true,0,2,true⟩,
⟨5,(1,(-1)),27,0,false,0,1,false⟩,
⟨5,(1,0),10,0,false,0,0,true⟩,
⟨5,(1,3),17,0,false,0,0,true⟩,
⟨5,(2,0),18,0,false,0,0,true⟩,
⟨5,(2,1),19,0,false,0,0,true⟩,
⟨5,(2,2),20,0,false,0,0,true⟩,
⟨6,((-1),0),30,0,true,(-1),0,true⟩,
⟨6,((-1),1),40,2,true,(-2),1,false⟩,
⟨6,((-1),2),39,1,false,(-2),1,false⟩,
⟨6,((-1),3),43,0,true,(-1),0,true⟩,
⟨6,(0,(-1)),9,0,false,0,(-1),true⟩,
⟨6,(0,3),7,1,true,0,2,true⟩,
⟨6,(1,(-1)),35,0,false,0,(-1),true⟩,
⟨6,(1,0),12,0,false,0,0,true⟩,
⟨6,(1,2),19,0,false,0,0,true⟩,
⟨6,(2,0),21,0,false,0,0,true⟩,
⟨6,(2,2),23,0,false,0,0,true⟩,
⟨6,(3,0),24,0,false,0,0,true⟩,
⟨6,(3,1),25,0,false,0,0,true⟩,
⟨7,((-1),0),31,0,true,(-1),0,true⟩,
⟨7,((-1),1),42,2,true,2,0,true⟩,
⟨7,((-1),2),41,2,true,2,0,true⟩,
⟨7,(0,(-1)),26,0,false,0,(-1),true⟩,
⟨7,(0,2),19,0,false,0,0,true⟩,
⟨7,(0,3),22,2,false,0,2,true⟩,
⟨7,(1,(-1)),38,0,false,0,(-1),true⟩,
⟨7,(1,0),28,0,false,0,0,true⟩,
⟨7,(1,3),30,0,false,0,0,true⟩,
⟨7,(2,0),32,0,false,0,0,true⟩,
⟨7,(2,2),29,0,true,1,1,false⟩,
⟨7,(3,0),24,2,true,2,0,true⟩,
⟨7,(3,1),33,0,false,0,0,true⟩,
⟨8,((-1),1),44,0,false,(-1),0,true⟩,
⟨8,((-1),2),12,2,true,(-1),1,false⟩,
⟨8,((-1),3),39,2,false,1,(-1),false⟩,
⟨8,(0,0),12,0,false,0,0,true⟩,
⟨8,(0,3),18,1,true,0,2,true⟩,
⟨8,(1,(-1)),39,1,true,0,2,true⟩,
⟨8,(1,2),36,1,false,(-1),1,false⟩,
⟨8,(2,(-1)),18,2,false,1,(-1),false⟩,
⟨8,(2,0),36,0,true,0,0,true⟩,
⟨8,(2,2),32,0,false,1,1,false⟩,
⟨8,(3,0),32,2,true,2,0,true⟩,
⟨8,(3,1),37,0,false,0,0,true⟩,
⟨9,((-1),1),40,0,false,1,1,false⟩,
⟨9,((-1),2),28,1,false,(-1),1,false⟩,
⟨9,((-1),3),40,1,true,1,(-1),false⟩,
⟨9,(0,0),21,0,false,0,0,true⟩,
⟨9,(0,3),21,1,true,0,2,true⟩,
⟨9,(1,0),36,0,true,0,0,true⟩,
⟨9,(1,2),36,0,true,1,1,false⟩,
⟨9,(2,(-1)),21,1,true,1,(-1),false⟩,
⟨9,(2,2),21,0,false,1,1,false⟩,
⟨9,(3,(-1)),40,1,true,0,2,true⟩,
⟨9,(3,0),28,1,false,2,0,true⟩,
⟨9,(3,1),40,0,false,0,0,true⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem extension_census (i:Fin 10):HuckelPureFiveClass74.near (HuckelPureFiveClass74.shapes i)=((ws.filter (fun w=>w.i=i)).map W.c).toFinset:=by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem transform_census:∀ w∈ws,transform w=target w:=by decide +kernel
def witnessIso (w:W):Iso:=compose (compose (rotateIso w.r) (if w.f then reflection else identity)) (translate w.a w.b w.s)
lemma witnessIso_adj (w:W):AdjPres (witnessIso w):=by
  apply compose_adj
  · apply compose_adj _ _ (rotateIso_adj _)
    split <;> first | exact reflection_adj | exact identity_adj
  · exact translated_adj _ _ _
lemma witnessIso_map (w:W):mapH (witnessIso w) (shapes w.ix)=transform w:=by
  unfold witnessIso transform
  rw [map_compose,map_compose,rotateIso_map]
  cases h:w.f <;> simp [h,map_identity]
theorem extension_iso (i:Fin 10) (c:Cell) (hc:c∈HuckelPureFiveClass74.near (HuckelPureFiveClass74.shapes i)):
    ∃ j:Fin 45,∃ f:Iso,AdjPres f∧mapH f (shapes j)=insert c (HuckelPureFiveClass74.shapes i):=by
  rw [extension_census,List.mem_toFinset] at hc
  obtain ⟨w,hw,he⟩:=List.mem_map.mp hc
  have hi:w.i=i:=of_decide_eq_true (List.mem_filter.mp hw).2
  refine ⟨w.ix,witnessIso w,witnessIso_adj w,?_⟩
  rw [witnessIso_map,transform_census w (List.mem_filter.mp hw).1,target,hi,he]
end HuckelPureSixClass105
end

section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelLattice59 HuckelPureFaceAdj74 HuckelPureFiveStructure74 HuckelPureIso74 HuckelPureIsoCompose105 HuckelPureFiveCanonical105
namespace HuckelPureSixStructure105
abbrev Cell:=ℤ×ℤ
theorem six_extension (H:Finset Cell) (hb:IsBenzenoid H) (h6:H.card=6)
    (hp:∃v∈verts H,(cellsOf v∩H).card=3):
    ∃ v:ℤ×ℤ×Bool, ∃ c d e:Cell, c∉cellsOf v∧d∉insert c (cellsOf v)∧e∉insert d (insert c (cellsOf v))∧
      (∃ a∈cellsOf v,cellAdj a c)∧(∃ b∈insert c (cellsOf v),cellAdj b d)∧(∃ z∈insert d (insert c (cellsOf v)),cellAdj z e)∧
      H=insert e (insert d (insert c (cellsOf v))):=by
  classical
  obtain ⟨v,hv,hv3⟩:=hp
  let T:=cellsOf v
  have ht:T.card=3:=cells_card _
  have hsub:T⊆H:=by
    have he:T∩H=T:=Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by simpa [T,hv3] using ht.le)
    exact he ▸ Finset.inter_subset_right
  obtain ⟨c,hcH,hcT,hc⟩:=crossing H T hsub (Finset.card_pos.mp (by omega)) (by intro h;have:=Finset.card_le_card h;omega) hb.2.1
  have hsub2:insert c T⊆H:=Finset.insert_subset_iff.mpr ⟨hcH,hsub⟩
  have ht2:(insert c T).card=4:=by rw [Finset.card_insert_of_notMem hcT,ht]
  obtain ⟨d,hdH,hdT,hd⟩:=crossing H (insert c T) hsub2 (Finset.card_pos.mp (by omega)) (by intro h;have:=Finset.card_le_card h;omega) hb.2.1
  have hsub3:insert d (insert c T)⊆H:=Finset.insert_subset_iff.mpr ⟨hdH,hsub2⟩
  have ht3:(insert d (insert c T)).card=5:=by rw [Finset.card_insert_of_notMem hdT,ht2]
  obtain ⟨e,heH,heT,he⟩:=crossing H (insert d (insert c T)) hsub3 (Finset.card_pos.mp (by omega)) (by intro h;have:=Finset.card_le_card h;omega) hb.2.1
  refine ⟨v,c,d,e,hcT,hdT,heT,hc,hd,he,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨heH,hsub3⟩)
  rw [Finset.card_insert_of_notMem heT,ht3,h6]
theorem canonical_six_iso (H:Finset Cell) (hb:IsBenzenoid H) (h6:H.card=6)
    (hp:∃v∈verts H,(cellsOf v∩H).card=3):
    ∃ j:Fin 45,∃ f:Iso,AdjPres f∧mapH f (HuckelPureSixClass105.shapes j)=H:=by
  classical
  obtain ⟨⟨a,b,s⟩,c,d,e,hc,hd,he,hac,hbd,hce,hH⟩:=six_extension H hb h6 hp
  obtain ⟨i,f,hf,hm⟩:=extended_triad_iso a b s c d hc hd hac hbd
  let x:=f.cell.symm e
  have hx:f.cell x=e:=f.cell.apply_symm_apply e
  have hn:x∉HuckelPureFiveClass74.shapes i:=by
    intro h
    exact he (hm ▸ Finset.mem_map.mpr ⟨x,h,hx⟩)
  have hna:∃ z∈HuckelPureFiveClass74.shapes i,cellAdj z x:=by
    obtain ⟨z,hz,h⟩:=hce
    rw [←hm] at hz
    obtain ⟨y,hy,hyz⟩:=Finset.mem_map.mp hz
    refine ⟨y,hy,(hf _ _).mp ?_⟩
    rw [show f.cell y=z from hyz,hx]
    exact h
  obtain ⟨j,g,hg,heq⟩:=HuckelPureSixClass105.extension_iso i x ((HuckelPureFiveClass74.mem_near _ _).mpr ⟨hna,hn⟩)
  refine ⟨j,compose g f,compose_adj _ _ hg hf,?_⟩
  rw [map_compose,heq,map_insert,hx,hm,←hH]
end HuckelPureSixStructure105
end

section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelPureSixStructure105
namespace HuckelPureSixOtherClass105
def multi (H:Finset (ℤ×ℤ)):Prop:=
  ∃ u∈verts H,∃ v∈verts H,u≠v∧(cellsOf u∩H).card=3∧(cellsOf v∩H).card=3
lemma triple_iff (e:Iso) (H:Finset (ℤ×ℤ)) (v:ℤ×ℤ×Bool):
    (cellsOf (e.vertex v)∩mapH e H).card=3↔(cellsOf v∩H).card=3:=by
  rw [e.cells_map,mapH,←Finset.map_inter,Finset.card_map]
lemma multi_preimage (e:Iso) (H:Finset (ℤ×ℤ)) (h:multi (mapH e H)):multi H:=by
  obtain ⟨u,hu,v,hv,huv,hu3,hv3⟩:=h
  let a:=e.vertex.symm u
  let b:=e.vertex.symm v
  have ha:e.vertex a=u:=e.vertex.apply_symm_apply u
  have hb:e.vertex b=v:=e.vertex.apply_symm_apply v
  refine ⟨a,(verts_mem_map e H a).mp (ha.symm ▸ hu),b,(verts_mem_map e H b).mp (hb.symm ▸ hv),?_,(triple_iff e H a).mp (ha.symm ▸ hu3),(triple_iff e H b).mp (hb.symm ▸ hv3)⟩
  intro hab
  exact huv (ha.symm.trans ((congrArg e.vertex hab).trans hb))
def tripleVerts (H:Finset (ℤ×ℤ)) := (verts H).filter (fun v => (cellsOf v∩H).card=3)
lemma multi_card (H:Finset (ℤ×ℤ)) (h:multi H):2≤(tripleVerts H).card:=by
  obtain ⟨u,hu,v,hv,huv,hu3,hv3⟩:=h
  have hsub : ({u,v}:Finset (ℤ×ℤ×Bool))⊆tripleVerts H:=by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨hu,hu3⟩
    · exact Finset.mem_filter.mpr ⟨hv,hv3⟩
  have hc:=Finset.card_le_card hsub
  simpa [huv] using hc
def other (j:Fin 45):Prop:=j=2∨j=3∨j=10∨j=11∨j=12∨j=19∨j=21∨j=28∨j=36∨j=40∨j=42
def adjacent (j:Fin 45):Prop:=j=8∨j=17∨j=18∨j=20∨j=27∨j=29∨j=32∨j=37∨j=39∨j=44
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem multi_indices_card (j:Fin 45) : 2≤(tripleVerts (HuckelPureSixClass105.shapes j)).card → other j ∨ adjacent j:=by
  fin_cases j <;> unfold other adjacent <;> decide +kernel
theorem multi_indices (j:Fin 45) (h:multi (HuckelPureSixClass105.shapes j)):other j∨adjacent j:=
  multi_indices_card j (multi_card _ h)
abbrev V:=ℤ×ℤ×Bool
abbrev Cell:=ℤ×ℤ
def adjPair (H:Finset Cell):Prop:=
  ∃ u∈tripleVerts H,∃ v∈tripleVerts H,u≠v∧(cellsOf u∩cellsOf v).card=2∧(tripleVerts H).card=2
def siteAdjPair (H:Finset Cell):Prop:=
  ∃ u v:V,cellsOf u⊆H∧cellsOf v⊆H∧
    (u≠v∧(cellsOf u∩cellsOf v).card=2)∧
    ∀ w:V,cellsOf w⊆H → w=u∨w=v
lemma triple_subset (H:Finset Cell) (v:V):v∈tripleVerts H↔cellsOf v⊆H:=by
  unfold tripleVerts
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_,h⟩
    have he:cellsOf v∩H=cellsOf v:=Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h,HuckelLattice59.cells_card])
    exact Finset.inter_eq_left.mp he
  · intro h
    have he:cellsOf v∩H=cellsOf v:=Finset.inter_eq_left.mpr h
    have hv:(cellsOf v).card=3:=HuckelLattice59.cells_card v
    obtain ⟨c,hc⟩:=Finset.card_pos.mp (by omega : 0<(cellsOf v).card)
    exact ⟨(HuckelLattice59.vertex_membership H v).mpr ⟨c,h hc,hc⟩,by rw [he,hv]⟩
lemma adjPair_site (H:Finset Cell) (h:adjPair H):siteAdjPair H:=by
  obtain ⟨u,hu,v,hv,hne,h2,hc⟩:=h
  have hsub:({u,v}:Finset V)⊆tripleVerts H:=by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hu
    · rw [Finset.mem_singleton] at hx
      exact hx ▸ hv
  have hEq:({u,v}:Finset V)=tripleVerts H:=Finset.eq_of_subset_of_card_le hsub (by rw [hc];simp [hne])
  refine ⟨u,v,(triple_subset H u).mp hu,(triple_subset H v).mp hv,⟨hne,h2⟩,?_⟩
  intro w hw
  have hmem: w∈tripleVerts H:=(triple_subset H w).mpr hw
  rw [←hEq] at hmem
  simpa using hmem
lemma triple_image (e:Iso) (H:Finset Cell):tripleVerts (mapH e H)=(tripleVerts H).map e.vertex.toEmbedding:=by
  ext x
  let v:=e.vertex.symm x
  have he:e.vertex v=x:=e.vertex.apply_symm_apply x
  rw [←he]
  unfold tripleVerts
  rw [Finset.mem_filter,verts_mem_map,triple_iff]
  constructor
  · intro h
    exact Finset.mem_map.mpr ⟨v,Finset.mem_filter.mpr h,rfl⟩
  · intro h
    obtain ⟨w,hw,hw'⟩:=Finset.mem_map.mp h
    have heq:w=v:=e.vertex.injective hw'
    subst w
    exact Finset.mem_filter.mp hw
lemma adjPair_map (e:Iso) (H:Finset Cell) (h:adjPair H):adjPair (mapH e H):=by
  obtain ⟨u,hu,v,hv,hne,h2,hc⟩:=h
  refine ⟨e.vertex u,?_,e.vertex v,?_,fun h=>hne (e.vertex.injective h),?_,?_⟩
  · rw [triple_image];exact Finset.mem_map.mpr ⟨u,hu,rfl⟩
  · rw [triple_image];exact Finset.mem_map.mpr ⟨v,hv,rfl⟩
  · rw [e.cells_map,e.cells_map,←Finset.map_inter,Finset.card_map,h2]
  · rw [triple_image,Finset.card_map,hc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem adjacent_indices (j:Fin 45) (h:adjacent j):adjPair (HuckelPureSixClass105.shapes j):=by
  unfold adjacent at h
  rcases h with h|h|h|h|h|h|h|h|h|h
  · subst j; exact ⟨(0,2,false),by decide +kernel,(0,2,true),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · subst j; exact ⟨(0,1,false),by decide +kernel,(0,1,true),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · subst j; exact ⟨(0,1,false),by decide +kernel,(0,1,true),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · subst j; exact ⟨(0,1,false),by decide +kernel,(0,1,true),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · subst j; exact ⟨(0,0,false),by decide +kernel,(0,0,true),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · subst j; exact ⟨(0,0,false),by decide +kernel,(0,0,true),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · subst j; exact ⟨(1,0,false),by decide +kernel,(1,1,true),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · subst j; exact ⟨(0,0,false),by decide +kernel,(0,1,true),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · subst j; exact ⟨(0,1,false),by decide +kernel,(0,1,true),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · subst j; exact ⟨(1,0,false),by decide +kernel,(1,1,true),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem other_canonical (H:Finset Cell) (hb:IsBenzenoid H) (h6:H.card=6)
    (hm:multi H) (hno:¬siteAdjPair H):
    ∃ j:Fin 45,∃ e:Iso, mapH e (HuckelPureSixClass105.shapes j)=H∧other j:=by
  obtain ⟨u,hu,v,hv,hne,hu3,hv3⟩:=hm
  obtain ⟨j,e,_,he⟩:=canonical_six_iso H hb h6 ⟨u,hu,hu3⟩
  have hm':multi (mapH e (HuckelPureSixClass105.shapes j)):=he.symm ▸ (show multi H from ⟨u,hu,v,hv,hne,hu3,hv3⟩)
  have hj:=multi_indices j (multi_preimage e _ hm')
  refine ⟨j,e,he,?_⟩
  rcases hj with hj|hj
  · exact hj
  · have hh:=adjPair_map e _ (adjacent_indices j hj)
    exact False.elim (hno (he ▸ adjPair_site _ hh))
end HuckelPureSixOtherClass105
end

section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelPureSixOtherClass105
namespace HuckelPureSixOtherCount106
lemma subset_multi (H:Finset (ℤ×ℤ)) (h:∃ u v:(ℤ×ℤ×Bool),u≠v∧cellsOf u⊆H∧cellsOf v⊆H):multi H:=by
  obtain ⟨u,v,hne,hu,hv⟩:=h
  have hu':u∈tripleVerts H:=(triple_subset H u).mpr hu
  have hv':v∈tripleVerts H:=(triple_subset H v).mpr hv
  unfold tripleVerts at hu' hv'
  exact ⟨u,(Finset.mem_filter.mp hu').1,v,(Finset.mem_filter.mp hv').1,hne,
    (Finset.mem_filter.mp hu').2,(Finset.mem_filter.mp hv').2⟩
lemma card_iso (e:Iso) (H:Finset (ℤ×ℤ)):(verts H).card=(verts (mapH e H)).card:=by
  simpa using Fintype.card_congr (vertsIso e H)
def nV (j:Fin 45):ℕ:=(verts (HuckelPureSixClass105.shapes j)).card
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem class1 (j:Fin 45):other j→nV j≤22→j=10∨j=11∨j=36:=by
  intro h hc
  unfold other at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  all_goals subst j <;> revert hc <;> unfold nV <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem class2 (j:Fin 45):other j→nV j=23→j=2∨j=12∨j=19∨j=28:=by
  intro h hc
  unfold other at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  all_goals subst j <;> revert hc <;> unfold nV <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem class3 (j:Fin 45):other j→24≤ nV j→j=3∨j=21∨j=40∨j=42:=by
  intro h hc
  unfold other at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  all_goals subst j <;> revert hc <;> unfold nV <;> decide +kernel
end HuckelPureSixOtherCount106
end

section
namespace HuckelGramPolyBase77
def elemSym : List ℕ→ℕ→ℕ
  | _,0=>1
  | [],_+1=>0
  | x::xs,k+1=>elemSym xs (k+1)+x*elemSym xs k
abbrev Poly:=List ℤ
abbrev PTable:=List (ℕ×Poly)
def coefAt (p:Poly) (k:ℕ):ℤ:=(p[k]?).getD 0
def addPad : Poly→Poly→Poly
  | [],q=>q
  | p,[]=>p
  | x::xs,y::ys=>(x+y)::addPad xs ys
lemma coefAt_addPad (p q:Poly) (k:ℕ):
    coefAt (addPad p q) k=coefAt p k+coefAt q k:=by
  induction p generalizing q k with
  | nil=>simp [addPad,coefAt]
  | cons x xs ih=>
    cases q with
    | nil=>simp [addPad,coefAt]
    | cons y ys=>
      cases k with
      | zero=>simp [addPad,coefAt]
      | succ k=>exact ih ys k
lemma coefAt_scale (c:ℤ) (p:Poly) (k:ℕ):
    coefAt (p.map (c*·)) k=c*coefAt p k:=by
  induction p generalizing k with
  | nil=>simp [coefAt]
  | cons x xs ih=>
    cases k with
    | zero=>simp [coefAt]
    | succ k=>exact ih k
def fixedPoly : List ℕ→Poly
  | []=>[1]
  | x::xs=>let p:=fixedPoly xs;addPad p (0::p.map (fun y=>(x:ℤ)*y))
lemma coefAt_fixed (ds:List ℕ) (k:ℕ):coefAt (fixedPoly ds) k=(elemSym ds k:ℤ):=by
  induction ds generalizing k with
  | nil=>cases k <;> simp [fixedPoly,coefAt,elemSym]
  | cons x xs ih=>
    rw [fixedPoly,coefAt_addPad]
    cases k with
    | zero=>rw [ih];simp [coefAt,elemSym]
    | succ k=>
      change coefAt (fixedPoly xs) (k+1)+coefAt ((fixedPoly xs).map ((x:ℤ)*·)) k=_
      rw [coefAt_scale,ih,ih,elemSym]
      rfl
lemma coefAt_shift (m:ℕ) (p:Poly) (k:ℕ):
    coefAt (List.replicate m 0++p) k=if m≤ k then coefAt p (k-m) else 0:=by
  induction m generalizing k with
  | zero=>simp
  | succ m ih=>
    cases k with
    | zero=>simp [coefAt,List.replicate_succ]
    | succ k=>
      simp only [List.replicate_succ,List.cons_append,coefAt,List.getElem?_cons_succ,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]
      exact ih k
def rowPoly (m:ℕ) (sg:ℤ) (ds:List ℕ):Poly:=
  List.replicate m 0++(fixedPoly ds).map (sg*·)
lemma coefAt_rowPoly (m:ℕ) (sg:ℤ) (ds:List ℕ) (k:ℕ):
    coefAt (rowPoly m sg ds) k=sg*((if m≤ k then elemSym ds (k-m) else 0:ℕ):ℤ):=by
  rw [rowPoly,coefAt_shift,coefAt_scale,coefAt_fixed]
  split_ifs <;> simp
end HuckelGramPolyBase77
end

section
open HuckelGramPolyBase77
namespace HuckelGramPolyAgg77
abbrev NTable:=List (ℕ×ℤ)
def addN (key:ℕ) (v:ℤ):NTable→NTable
  | []=>[(key,v)]
  | (j,w)::xs=>if key=j then (j,w+v)::xs else (j,w)::addN key v xs
def aggN (t:NTable):NTable:=t.foldl (fun a p=>addN p.1 p.2 a) []
def addP (key:ℕ) (p:Poly):PTable→PTable
  | []=>[(key,p)]
  | (j,q)::xs=>if key=j then (j,addPad q p)::xs else (j,q)::addP key p xs
def select (k:ℕ) (t:PTable):NTable:=t.map (fun p=>(p.1,coefAt p.2 k))
lemma select_addP (k j:ℕ) (p:Poly) (t:PTable):
    select k (addP j p t)=addN j (coefAt p k) (select k t):=by
  induction t with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨i,q⟩
    by_cases h:j=i
    · simp [select,addP,addN,h,coefAt_addPad]
    · simp only [addP,h,if_false]
      change (i,coefAt q k)::select k (addP j p xs)=_
      rw [ih]
      simp [select,addN,h]
def polyAgg (t:PTable):PTable:=t.foldl (fun a p=>addP p.1 p.2 a) []
lemma select_fold (k:ℕ) (t acc:PTable):
    select k (t.foldl (fun a p=>addP p.1 p.2 a) acc)=
      (select k t).foldl (fun a p=>addN p.1 p.2 a) (select k acc):=by
  induction t generalizing acc with
  | nil=>rfl
  | cons p t ih=>
    rw [List.foldl_cons,ih,select_addP]
    rfl
lemma select_polyAgg (k:ℕ) (t:PTable):select k (polyAgg t)=aggN (select k t):=select_fold k t []
end HuckelGramPolyAgg77
end

section
namespace HuckelWidePack74
def base (r:ℕ):ℕ:=2*r+1
def pack (r:ℕ):List ℤ→ℕ
  | []=>0
  | x::xs=>(x+(r:ℤ)).toNat+base r*pack r xs
def unpack (r:ℕ):ℕ→ℕ→List ℤ
  | 0,_=>[]
  | m+1,b=>(Int.ofNat (b%base r)-(r:ℤ))::unpack r m (b/base r)
def signedPack (r:ℕ):List ℤ→ℤ
  | []=>0
  | x::xs=>x+(base r:ℤ)*signedPack r xs
def offset (r:ℕ):ℕ→ℕ
  | 0=>0
  | m+1=>r+base r*offset r m
lemma unpack_pack (r:ℕ) (xs:List ℤ) (h:∀ x∈xs,-(r:ℤ)≤ x∧x≤(r:ℤ)):
    unpack r xs.length (pack r xs)=xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:((x+(r:ℤ)).toNat:ℤ)=x+(r:ℤ):=Int.toNat_of_nonneg (by omega)
    have hlt:(x+(r:ℤ)).toNat<base r:=by unfold base;omega
    have hm:((x+(r:ℤ)).toNat+base r*pack r xs)%base r=(x+(r:ℤ)).toNat:=by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
    have hd:((x+(r:ℤ)).toNat+base r*pack r xs)/base r=pack r xs:=by
      rw [Nat.add_mul_div_left _ _ (by unfold base;omega),Nat.div_eq_of_lt hlt,zero_add]
    simp only [List.length_cons,pack,unpack,hm,hd,ih (fun z hz=>h z (by simp [hz]))]
    congr 1
    change ((x+(r:ℤ)).toNat:ℤ)-(r:ℤ)=x
    rw [ht];ring
lemma signed_offset_pack (r:ℕ) (xs:List ℤ) (h:∀ x∈xs,-(r:ℤ)≤ x∧x≤(r:ℤ)):
    (pack r xs:ℤ)=signedPack r xs+(offset r xs.length:ℤ):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:((x+(r:ℤ)).toNat:ℤ)=x+(r:ℤ):=Int.toNat_of_nonneg (by omega)
    simp only [pack,signedPack,List.length_cons,offset,Nat.cast_add,Nat.cast_mul]
    rw [ht,ih (fun z hz=>h z (by simp [hz]))]
    ring
lemma signedPack_neg (r:ℕ) (xs:List ℤ):signedPack r (xs.map Neg.neg)= -signedPack r xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,signedPack,ih];ring
lemma signedPack_add (r:ℕ) (xs ys:List ℤ) (hl:xs.length=ys.length):
    signedPack r (List.zipWith (·+·) xs ys)=signedPack r xs+signedPack r ys:=by
  induction xs generalizing ys with
  | nil=>
    cases ys with
    | nil=>rfl
    | cons y ys=>simp at hl
  | cons x xs ih=>
    cases ys with
    | nil=>simp at hl
    | cons y ys=>
      simp only [List.zipWith_cons_cons,signedPack,ih ys (by simpa using hl)]
      ring
lemma signedPack_zero (r m:ℕ):signedPack r (List.replicate m 0)=0:=by
  induction m with
  | zero=>rfl
  | succ m ih=>simp [List.replicate_succ,signedPack,ih]
lemma unpack_signed (r:ℕ) (xs:List ℤ) (h:∀ x∈xs,-(r:ℤ)≤ x∧x≤(r:ℤ)):
    unpack r xs.length (offset r xs.length+(signedPack r xs).natAbs)=
      (if 0 ≤ signedPack r xs then xs else xs.map Neg.neg):=by
  by_cases he:0 ≤ signedPack r xs
  · rw [if_pos he]
    have hh:=signed_offset_pack r xs h
    have hc:((signedPack r xs).natAbs:ℤ)=signedPack r xs:=Int.natAbs_of_nonneg he
    have hp:offset r xs.length+(signedPack r xs).natAbs=pack r xs:=by omega
    rw [hp]
    exact unpack_pack _ _ h
  · rw [if_neg he]
    have hn:∀ x∈xs.map Neg.neg,-(r:ℤ)≤ x∧x≤(r:ℤ):=by
      intro x hx
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
      have :=h a ha
      omega
    have hh:=signed_offset_pack r (xs.map Neg.neg) hn
    rw [signedPack_neg,List.length_map] at hh
    have hc:((signedPack r xs).natAbs:ℤ)= -signedPack r xs:=Int.ofNat_natAbs_of_nonpos (by omega)
    have hp:offset r xs.length+(signedPack r xs).natAbs=pack r (xs.map Neg.neg):=by omega
    rw [hp]
    simpa using unpack_pack r (xs.map Neg.neg) hn
end HuckelWidePack74
end

noncomputable section
open scoped BigOperators ComplexOrder
open Matrix Equiv
namespace HuckelBipartiteDet61
variable {X Y:Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
theorem block_det_shift (B:Matrix X Y ℂ) (t:ℝ):
    (1+((t:ℂ)*Complex.I)•(Matrix.fromBlocks 0 B Bᴴ 0)).det=
      (1+(t:ℂ)^2•(Bᴴ*B)).det:=by
  rw [Matrix.fromBlocks_smul,smul_zero,smul_zero,←Matrix.fromBlocks_one,Matrix.fromBlocks_add]
  simp only [add_zero,zero_add]
  rw [Matrix.det_fromBlocks_one₁₁,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have he:((t:ℂ)*Complex.I)*((t:ℂ)*Complex.I)= -(t:ℂ)^2:=by
    calc _=(t:ℂ)^2*Complex.I^2:=by ring
      _=_:=by rw [Complex.I_sq];ring
  rw [he,neg_smul,sub_neg_eq_add]
theorem block_det_pos (B:Matrix X Y ℂ) (t:ℝ):
    0<(1+((t:ℂ)*Complex.I)•(Matrix.fromBlocks 0 B Bᴴ 0)).det:=by
  rw [block_det_shift]
  have he:(t:ℂ)^2•(Bᴴ*B)=
      ((t:ℂ)•B)ᴴ*((t:ℂ)•B):=by
    rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  rw [he]
  exact (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)).det_pos
theorem bipartite_det_pos (M:Matrix X X ℂ) (hM:M.IsHermitian) (color:X→Bool)
    (hz:∀ i j,color i=color j→M i j=0) (t:ℝ):
    0<(1+((t:ℂ)*Complex.I)•M).det:=by
  classical
  let L:Type _ := {i:X // color i=true}
  let R:Type _ := {i:X // ¬color i=true}
  let e:L⊕R≃X:=Equiv.sumCompl (fun i=>color i=true)
  let B:Matrix L R ℂ:=fun i j=>M i.val j.val
  have he:M.submatrix e e=Matrix.fromBlocks 0 B Bᴴ 0:=by
    ext i j
    cases i with
    | inl i=>
      cases j with
      | inl j=>exact hz i.val j.val (i.property.trans j.property.symm)
      | inr j=>rfl
    | inr i=>
      cases j with
      | inl j=>exact ((Matrix.IsHermitian.ext_iff.mp hM) _ _).symm
      | inr j=>
        have hi:color i.val=false:=Bool.eq_false_iff.mpr i.property
        have hj:color j.val=false:=Bool.eq_false_iff.mpr j.property
        exact hz _ _ (hi.trans hj.symm)
  have hshift:(1+((t:ℂ)*Complex.I)•M).submatrix e e=
      1+((t:ℂ)*Complex.I)•(Matrix.fromBlocks 0 B Bᴴ 0):=by
    rw [←he]
    ext i j
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,e.injective.eq_iff]
  have hd:((1+((t:ℂ)*Complex.I)•M).submatrix e e).det=(1+((t:ℂ)*Complex.I)•M).det:=
    Matrix.det_submatrix_equiv_self e _
  rw [←hd,hshift]
  exact block_det_pos B t
theorem bipartite_det_norm_eq_re (M:Matrix X X ℂ) (hM:M.IsHermitian) (color:X→Bool)
    (hz:∀ i j,color i=color j→M i j=0) (t:ℝ):
    ‖(1+((t:ℂ)*Complex.I)•M).det‖=((1+((t:ℂ)*Complex.I)•M).det).re:=by
  have h:=bipartite_det_pos M hM color hz t
  have hr:=Complex.pos_iff.mp h
  have he:((1+((t:ℂ)*Complex.I)•M).det)=((((1+((t:ℂ)*Complex.I)•M).det).re):ℂ):=by
    apply Complex.ext <;> simp [hr.2]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
  simp
end HuckelBipartiteDet61
end

noncomputable section
namespace HuckelThreeHex60
def loss (z:ℂ):ℝ:=1-z.re
lemma loss_nonneg (z:ℂ) (hz:‖z‖=1):0≤ loss z:=by
  unfold loss
  linarith [Complex.re_le_norm z]
lemma loss_norm (z:ℂ) (hz:‖z‖=1):
    ‖1-z‖^2=2*loss z:=by
  have H:=Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at H
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.sub_re,Complex.sub_im,loss]
  nlinarith only [H]
theorem triple_loss (x y z:ℂ) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1):
    loss (x*y*z)≤3*(loss x+loss y+loss z):=by
  have hxyz:‖x*y*z‖=1:=by simp [norm_mul,hx,hy,hz]
  have he:1-x*y*z=(1-x)+x*(1-y)+x*y*(1-z):=by ring
  have H:‖1-x*y*z‖≤‖1-x‖+‖1-y‖+‖1-z‖:=by
    rw [he]
    calc _ ≤ ‖(1-x)+x*(1-y)‖+‖x*y*(1-z)‖:=norm_add_le _ _
      _ ≤ (‖1-x‖+‖x*(1-y)‖)+‖x*y*(1-z)‖:=add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by simp [norm_mul,hx,hy]
  have Hsq:=pow_le_pow_left₀ (norm_nonneg _) H 2
  have Hcs:(‖1-x‖+‖1-y‖+‖1-z‖)^2≤3*(‖1-x‖^2+‖1-y‖^2+‖1-z‖^2):=by
    nlinarith [sq_nonneg (‖1-x‖-‖1-y‖),sq_nonneg (‖1-x‖-‖1-z‖),sq_nonneg (‖1-y‖-‖1-z‖)]
  have HH:=Hsq.trans Hcs
  rw [loss_norm _ hxyz,loss_norm _ hx,loss_norm _ hy,loss_norm _ hz] at HH
  linarith
def P (t:ℝ) (x y z:ℂ):ℝ:=
  1+15*t^2+84*t^4+
  (220+2*(x.re+y.re+z.re))*t^6+
  (273+12*(x.re+y.re+z.re))*t^8+
  (141+20*(x.re+y.re+z.re)+2*((x*y).re+(x*z).re+(y*z).re))*t^10+
  (20+8*(x.re+y.re+z.re)+4*((x*y).re+(x*z).re+(y*z).re)-2*(x*y*z).re)*t^12
theorem three_polynomial_max (t:ℝ) (x y z:ℂ)
    (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1):
    P t x y z≤ P t 1 1 1:=by
  let S:=loss x+loss y+loss z
  let T:=loss (x*y)+loss (x*z)+loss (y*z)
  have hs:0≤ S:=by dsimp [S]; positivity [loss_nonneg x hx,loss_nonneg y hy,loss_nonneg z hz]
  have ht:0≤ T:=by
    dsimp [T]
    exact add_nonneg (add_nonneg (loss_nonneg _ (by simp [norm_mul,hx,hy])) (loss_nonneg _ (by simp [norm_mul,hx,hz]))) (loss_nonneg _ (by simp [norm_mul,hy,hz]))
  have h12:0≤8*S+4*T-2*loss (x*y*z):=by linarith [triple_loss x y z hx hy hz]
  have H:
      P t 1 1 1-P t x y z =
       2*S*t^6+12*S*t^8+(20*S+2*T)*t^10+(8*S+4*T-2*loss (x*y*z))*t^12:=by
    unfold P S T loss
    simp
    ring
  apply sub_nonneg.mp
  rw [H]
  positivity
end HuckelThreeHex60
end

noncomputable section
open scoped BigOperators
open HuckelThreeHex60
namespace HuckelFluxCertificate61
theorem norm_prod_sub_le {I:Type*} (s:Finset I) (z:I→ℂ)
    (h:∀ i∈s,‖z i‖=1):
    ‖1-∏ i∈s,z i‖≤∑ i∈s,‖1-z i‖:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih=>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    have H1:=h a (Finset.mem_insert_self ..)
    have H2:=ih (fun i hi=>h i (Finset.mem_insert_of_mem hi))
    have he:1-z a*(∏ i∈s,z i)=(1-z a)+z a*(1-∏ i∈s,z i):=by ring
    rw [he]
    calc _ ≤ ‖1-z a‖+‖z a*(1-∏ i∈s,z i)‖:=norm_add_le _ _
      _ = ‖1-z a‖+‖1-∏ i∈s,z i‖:=by simp [H1]
      _ ≤ _ :=add_le_add le_rfl H2
theorem loss_prod {I:Type*} (s:Finset I) (z:I→ℂ)
    (h:∀ i∈s,‖z i‖=1):
    loss (∏ i∈s,z i)≤(s.card:ℝ)*∑ i∈s,loss (z i):=by
  have hprod:‖∏ i∈s,z i‖=1:=by rw [norm_prod];exact Finset.prod_eq_one h
  have H:=pow_le_pow_left₀ (norm_nonneg _) (norm_prod_sub_le s z h) 2
  have Hcs:(∑ i∈s,‖1-z i‖)^2≤(s.card:ℝ)*∑ i∈s,‖1-z i‖^2:=by
    have H0:=Finset.sum_mul_sq_le_sq_mul_sq s (fun _=>(1:ℝ)) (fun i=>‖1-z i‖)
    simpa using H0
  have HH:=H.trans Hcs
  rw [loss_norm _ hprod] at HH
  have he:(∑ i∈s,‖1-z i‖^2)=2*∑ i∈s,loss (z i):=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi=>loss_norm _ (h i hi))
  rw [he] at HH
  nlinarith only [HH]
lemma loss_star (z:ℂ):loss (star z)=loss z:=by
  unfold loss
  change 1-((starRingEnd ℂ) z).re=_
  rw [Complex.conj_re]
theorem certified_loss {P N J:Type*} [Fintype P] [Fintype N] [Fintype J]
    [DecidableEq P] [DecidableEq N]
    (pos:P→ℂ) (neg:N→ℂ)
    (hpos:∀ p,‖pos p‖=1)
    (a:P→ℝ) (b:N→ℝ)
    (target:J→N) (grp:J→Finset P) (orient:J→P→Bool)
    (w:J→ℝ) (hw:∀ j,0≤ w j)
    (hprod:∀ j,neg (target j)=∏ p∈grp j,if orient j p then pos p else star (pos p))
    (hrow:∀ n,(∑ j∈Finset.univ.filter (fun j=>target j=n),w j)=b n)
    (hcap:∀ p,(∑ j∈Finset.univ.filter (fun j=>p∈grp j),w j*((grp j).card:ℝ))≤ a p):
    (∑ n,b n*loss (neg n))≤∑ p,a p*loss (pos p):=by
  classical
  have hb (j:J):loss (neg (target j))≤((grp j).card:ℝ)*∑ p∈grp j,loss (pos p):=by
    rw [hprod j]
    have H:=loss_prod (grp j) (fun p=>if orient j p then pos p else star (pos p))
      (fun p _=>by split_ifs <;> simp [hpos])
    have he (p:P): loss (if orient j p then pos p else star (pos p))=loss (pos p):=by
      split_ifs
      · rfl
      · exact loss_star _
    simpa only [he] using H
  have HA:(∑ n,b n*loss (neg n))=∑ j,w j*loss (neg (target j)):=by
    simp_rw [←hrow,Finset.sum_mul,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp [Finset.sum_ite_eq',Finset.mem_univ]
  have HB:(∑ j,w j*((grp j).card:ℝ)*(∑ p∈grp j,loss (pos p)))=
      ∑ p,(∑ j∈Finset.univ.filter (fun j=>p∈grp j),w j*((grp j).card:ℝ))*loss (pos p):=by
    simp_rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [←Finset.sum_filter]
    congr 1
    ext p
    simp
  rw [HA]
  calc _ ≤ ∑ j,w j*((grp j).card:ℝ)*(∑ p∈grp j,loss (pos p)):=by
        apply Finset.sum_le_sum
        intro j _
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hb j) (hw j)
    _ = _:=HB
    _ ≤ _:=Finset.sum_le_sum (fun p _=>mul_le_mul_of_nonneg_right (hcap p) (loss_nonneg _ (hpos p)))
end HuckelFluxCertificate61
end

noncomputable section
open scoped BigOperators
open Matrix Equiv HuckelCycleDet59 HuckelThreeHex60 HuckelBipartiteDet61
namespace HuckelFourier61
variable {X:Type*} [Fintype X] [DecidableEq X]
local instance (p:Prop):Decidable p:=Classical.propDecidable p
def weighted (E:X→X→Prop) (z:X→X→ℂ):Matrix X X ℂ :=
  fun i j=>if E i j then z i j else 0
def monomial (z:X→X→ℂ) (σ:Perm X):ℂ:=∏ i∈σ.support,z (σ i) i
def csign (σ:Perm X):ℝ:=((↑(Perm.sign σ):ℤ):ℝ)*(-1)^(σ.support.card/2)
theorem even_support_of_flip (E:X→X→Prop) (color:X→Bool)
    (flip:∀ i j,E i j→color i≠color j) (σ:Perm X) (hs:good E σ):
    σ.support.card%2=0:=by
  classical
  let T:=σ.support.filter (fun i=>color i=true)
  let F:=σ.support.filter (fun i=>¬color i=true)
  have hs0 (i:X):σ i∈σ.support↔i∈σ.support:=by
    simp only [Perm.mem_support,σ.injective.ne_iff]
  have he:T.image σ=F:=by
    ext j
    simp only [T,F,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨i,⟨hi,hci⟩,rfl⟩
      exact ⟨(hs0 i).mpr hi,fun h=>flip _ _ (hs i (Perm.mem_support.mp hi)) (h.trans hci.symm)⟩
    · rintro ⟨hj,hcj⟩
      let i:=σ.symm j
      have hej:σ i=j:=σ.apply_symm_apply j
      have hi:i∈σ.support:=(hs0 i).mp (hej ▸ hj)
      have hcolor:color i=true:=by
        by_contra! h
        have H1:color i=false:=Bool.eq_false_iff.mpr h
        have H2:color j=false:=Bool.eq_false_iff.mpr hcj
        exact flip _ _ (hs i (Perm.mem_support.mp hi)) (by rw [hej,H1,H2])
      exact ⟨i,⟨hi,hcolor⟩,hej⟩
  have hcards:T.card=F.card:=by rw [←he,Finset.card_image_of_injective _ σ.injective]
  have hsum:T.card+F.card=σ.support.card:=Finset.card_filter_add_card_filter_not (s:=σ.support) (fun i=>color i=true)
  omega
lemma shift_prod_phase (E:X→X→Prop) (hirr:∀ i,¬E i i)
    (z:X→X→ℂ) (σ:Perm X) (c:ℂ):
    (∏ i,(1+c•weighted E z:Matrix X X ℂ) (σ i) i)=
      if good E σ then c^σ.support.card*monomial z σ else 0:=by
  classical
  have diag (i:X):(1+c•weighted E z:Matrix X X ℂ) i i=1:=by simp [weighted,hirr i]
  have off (i j:X) (hne:i≠j):
      (1+c•weighted E z:Matrix X X ℂ) i j=if E i j then c*z i j else 0:=by
    simp [weighted,hne,Matrix.smul_apply,smul_eq_mul]
  by_cases hg:good E σ
  · rw [if_pos hg]
    rw [←Finset.prod_subset (Finset.subset_univ σ.support) (f:=fun i=>(1+c•weighted E z:Matrix X X ℂ) (σ i) i)]
    · unfold monomial
      rw [←Finset.prod_const,←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have hne:=Perm.mem_support.mp hi
      rw [off _ _ hne,if_pos (hg i hne)]
    · intro i _ hi
      rw [Perm.notMem_support.mp hi,diag]
  · rw [if_neg hg]
    unfold good at hg
    push Not at hg
    obtain ⟨i,hne,hno⟩:=hg
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [off _ _ hne,if_neg hno]
lemma signed_phase (σ:Perm X) (h:σ.support.card%2=0) (t:ℝ) (z:ℂ):
    (((↑(Perm.sign σ):ℤ):ℂ)*((t:ℂ)*Complex.I)^σ.support.card*z).re=
      csign σ*t^σ.support.card*z.re:=by
  have he:σ.support.card=2*(σ.support.card/2):=by omega
  have HI:Complex.I^σ.support.card=(-1:ℂ)^(σ.support.card/2):=by
    conv_lhs=>rw [he]
    rw [pow_mul,Complex.I_sq]
  rw [mul_pow,HI]
  have hc:((↑(Perm.sign σ):ℤ):ℂ)*(t:ℂ)^σ.support.card*(-1:ℂ)^(σ.support.card/2)=
      ((csign σ*t^σ.support.card:ℝ):ℂ):=by
    unfold csign
    push_cast
    ring
  rw [←mul_assoc (((↑(Perm.sign σ):ℤ):ℂ)) ((t:ℂ)^σ.support.card) ((-1:ℂ)^(σ.support.card/2)),hc,Complex.re_ofReal_mul]
theorem det_re_difference (E:X→X→Prop) (hirr:∀ i,¬E i i)
    (color:X→Bool) (flip:∀ i j,E i j→color i≠color j)
    (z:X→X→ℂ) (t:ℝ):
    ((1+((t:ℂ)*Complex.I)•adj E).det).re-
      ((1+((t:ℂ)*Complex.I)•weighted E z).det).re=
    ∑ σ:Perm X,if good E σ then csign σ*t^σ.support.card*loss (monomial z σ) else 0:=by
  classical
  have he:adj E=weighted E (fun _ _=>1):=rfl
  rw [he,Matrix.det_apply',Matrix.det_apply',Complex.re_sum,Complex.re_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [shift_prod_phase E hirr _ _,shift_prod_phase E hirr _ _]
  split_ifs with hs
  · have heven:=even_support_of_flip E color flip σ hs
    have hm:monomial (fun _ _=>1) σ=1:=by simp [monomial]
    rw [hm,mul_one]
    have h1:=signed_phase σ heven t 1
    rw [mul_one,Complex.one_re,mul_one] at h1
    rw [h1,←mul_assoc,signed_phase σ heven t]
    unfold loss
    ring
  · simp
theorem coefficient_implies_energy (E:X→X→Prop) (hirr:∀ i,¬E i i)
    (color:X→Bool) (flip:∀ i j,E i j→color i≠color j)
    (z:X→X→ℂ) (hA:(adj E).IsHermitian) (hM:(weighted E z).IsHermitian)
    (hcoef:∀ k:ℕ,0≤∑ σ∈Finset.univ.filter (fun σ:Perm X=>good E σ∧σ.support.card=k),
        csign σ*loss (monomial z σ)):
    HuckelMatrixEnergy59.energy (weighted E z)≤ HuckelMatrixEnergy59.energy (adj E):=by
  classical
  apply HuckelMatrixEnergy59.energy_le_of_det_shift _ _ hM hA
  intro t ht
  have hzA (i j:X) (h:color i=color j):adj E i j=0:=if_neg (fun he=>flip i j he h)
  have hzM (i j:X) (h:color i=color j):weighted E z i j=0:=if_neg (fun he=>flip i j he h)
  rw [bipartite_det_norm_eq_re _ hM color hzM,bipartite_det_norm_eq_re _ hA color hzA]
  apply sub_nonneg.mp
  rw [det_re_difference E hirr color flip,←Finset.sum_filter]
  let S:=Finset.univ.filter (good E)
  change 0≤∑ σ∈S,csign σ*t^σ.support.card*loss (monomial z σ)
  have hm:∀ σ∈S,σ.support.card∈Finset.range (Fintype.card X+1):=by
    intro σ _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))
  rw [←Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_nonneg
  intro k hk
  have he: S.filter (fun σ=>σ.support.card=k)=
      Finset.univ.filter (fun σ:Perm X=>good E σ∧σ.support.card=k):=by
    ext σ;simp [S,and_assoc]
  rw [he]
  calc 0≤ t^k*(∑ σ∈Finset.univ.filter (fun σ:Perm X=>good E σ∧σ.support.card=k),
        csign σ*loss (monomial z σ)):=mul_nonneg (pow_nonneg ht.le _) (hcoef k)
    _ = _:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2.2]
      ring
end HuckelFourier61
end

noncomputable section
open scoped BigOperators
open Matrix Equiv HuckelCycleDet59 HuckelFourier61 HuckelThreeHex60
namespace HuckelGramLoss73
variable {X:Type*} [Fintype X] [DecidableEq X]
local instance (p:Prop):Decidable p:=Classical.propDecidable p
def gram (E:X→X→Prop) (d:X→ℝ) (z:X→X→ℂ):Matrix X X ℂ:=
  fun i j=>if i=j then (d i:ℂ) else if E i j then z i j else 0
def fixedWeight (d:X→ℝ) (σ:Perm X) (y:ℝ):ℝ:=∏ i∈σ.supportᶜ, (1+y*d i)
def pSign (σ:Perm X):ℝ:=((↑(Perm.sign σ):ℤ):ℝ)
theorem gram_prod (E:X→X→Prop) (d:X→ℝ) (z:X→X→ℂ) (σ:Perm X) (y:ℝ):
    (∏ i,(1+(y:ℂ)•gram E d z:Matrix X X ℂ) (σ i) i)=
    if good E σ then ((y^σ.support.card*fixedWeight d σ y:ℝ):ℂ)*monomial z σ else 0:=by
  classical
  have diag (i:X):(1+(y:ℂ)•gram E d z:Matrix X X ℂ) i i=((1+y*d i:ℝ):ℂ):=by simp [gram,Matrix.smul_apply,smul_eq_mul]
  have off (i j:X) (hne:i≠j):(1+(y:ℂ)•gram E d z:Matrix X X ℂ) i j=if E i j then (y:ℂ)*z i j else 0:=by
    simp [gram,hne,Matrix.smul_apply,smul_eq_mul]
  by_cases hg:good E σ
  · rw [if_pos hg,←Finset.prod_mul_prod_compl σ.support]
    have h1:(∏ i∈σ.support,(1+(y:ℂ)•gram E d z:Matrix X X ℂ) (σ i) i)=(y:ℂ)^σ.support.card*monomial z σ:=by
      unfold monomial
      rw [←Finset.prod_const,←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have hn:=Perm.mem_support.mp hi
      rw [off _ _ hn,if_pos (hg i hn)]
    have h2:(∏ i∈σ.supportᶜ,(1+(y:ℂ)•gram E d z:Matrix X X ℂ) (σ i) i)=(fixedWeight d σ y:ℂ):=by
      unfold fixedWeight
      push_cast
      apply Finset.prod_congr rfl
      intro i hi
      rw [Perm.notMem_support.mp (Finset.mem_compl.mp hi),diag]
      push_cast
      rfl
    rw [h1,h2]
    push_cast
    ring
  · rw [if_neg hg]
    unfold good at hg
    push Not at hg
    obtain ⟨i,hn,he⟩:=hg
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [off _ _ hn,if_neg he]
theorem gram_det_difference (E:X→X→Prop) (d:X→ℝ) (z:X→X→ℂ) (y:ℝ):
    ((1+(y:ℂ)•gram E d (fun _ _=>1)).det).re-((1+(y:ℂ)•gram E d z).det).re=
    ∑ σ:Perm X,if good E σ then pSign σ*y^σ.support.card*fixedWeight d σ y*loss (monomial z σ) else 0:=by
  classical
  rw [Matrix.det_apply',Matrix.det_apply',Complex.re_sum,Complex.re_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [gram_prod E d _ σ,gram_prod E d _ σ]
  split_ifs with hg
  · have hm:monomial (fun _ _=>1) σ=1:=by simp [monomial]
    rw [hm,mul_one,←mul_assoc]
    have hcast:((↑(Perm.sign σ):ℤ):ℂ)*((y^σ.support.card*fixedWeight d σ y:ℝ):ℂ)=((pSign σ*(y^σ.support.card*fixedWeight d σ y):ℝ):ℂ):=by
      unfold pSign
      push_cast
      ring
    rw [hcast,Complex.ofReal_re,Complex.re_ofReal_mul]
    unfold loss
    ring
  · simp
def fixedCoeff (d:X→ℝ) (σ:Perm X) (k:ℕ):ℝ:=
  ∑ T∈((σ.supportᶜ).powerset).filter (fun T=>σ.support.card+T.card=k),∏ i∈T,d i
lemma fixedWeight_eval (d:X→ℝ) (σ:Perm X) (y:ℝ):
    y^σ.support.card*fixedWeight d σ y=∑ k∈Finset.range (Fintype.card X+1),y^k*fixedCoeff d σ k:=by
  classical
  unfold fixedWeight fixedCoeff
  rw [Finset.prod_one_add,Finset.mul_sum]
  have hT:∀ T∈(σ.supportᶜ).powerset,σ.support.card+T.card∈Finset.range (Fintype.card X+1):=by
    intro T hT
    have he: T.card≤σ.supportᶜ.card:=Finset.card_le_card (Finset.mem_powerset.mp hT)
    have hs:σ.supportᶜ.card+σ.support.card=Fintype.card X:=by
      simpa [Finset.compl_eq_univ_sdiff] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ σ.support)
    exact Finset.mem_range.mpr (by omega)
  conv_lhs=>rw [←Finset.sum_fiberwise_of_maps_to hT]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.prod_mul_distrib,Finset.prod_const,←mul_assoc,←pow_add,(Finset.mem_filter.mp hT).2]
def lossCoeff (E:X→X→Prop) (d:X→ℝ) (z:X→X→ℂ) (k:ℕ):ℝ:=
  ∑ σ∈Finset.univ.filter (good E),pSign σ*fixedCoeff d σ k*loss (monomial z σ)
theorem gram_coeff_implies_det (E:X→X→Prop) (d:X→ℝ) (z:X→X→ℂ)
    (y:ℝ) (hy:0≤ y) (hc:∀ k,0≤ lossCoeff E d z k):
    ((1+(y:ℂ)•gram E d z).det).re≤((1+(y:ℂ)•gram E d (fun _ _=>1)).det).re:=by
  classical
  apply sub_nonneg.mp
  rw [gram_det_difference,←Finset.sum_filter]
  let S:=Finset.univ.filter (good E)
  calc 0≤∑ k∈Finset.range (Fintype.card X+1),y^k*lossCoeff E d z k:=
    Finset.sum_nonneg (fun k _=>mul_nonneg (pow_nonneg hy _) (hc k))
    _=∑ σ∈S,pSign σ*y^σ.support.card*fixedWeight d σ y*loss (monomial z σ):=by
      unfold lossCoeff
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [mul_assoc (pSign σ) (y^σ.support.card),fixedWeight_eval]
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring
lemma fixedCoeff_above (d:X→ℝ) (σ:Perm X) (k:ℕ) (hk:Fintype.card X<k):fixedCoeff d σ k=0:=by
  unfold fixedCoeff
  apply Finset.sum_eq_zero
  intro T hT
  have h1:T.card≤σ.supportᶜ.card:=Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
  have h2:σ.supportᶜ.card+σ.support.card=Fintype.card X:=by
    simpa [Finset.compl_eq_univ_sdiff] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ σ.support)
  have h3:σ.support.card+T.card=k:=(Finset.mem_filter.mp hT).2
  omega
lemma lossCoeff_above (E:X→X→Prop) (d:X→ℝ) (z:X→X→ℂ) (k:ℕ) (hk:Fintype.card X<k):lossCoeff E d z k=0:=by
  unfold lossCoeff
  simp [fixedCoeff_above d _ k hk]
end HuckelGramLoss73
end

noncomputable section
open scoped BigOperators
namespace HuckelAssignmentEnum68
variable {A:Type*} [DecidableEq A]
abbrev Row (A:Type*):=A×List A
def changeCost (u v:A):ℕ:=if u=v then 0 else 1
def enumeration : List (Row A)→Finset A→ℕ→List (List A)
  | [],_,need=>if need=0 then [[]] else []
  | (i,opts)::rows,used,need=>
    if need>rows.length+1 then []
    else (opts.filter (fun x=>decide (x∉used))).flatMap (fun x=>
      (enumeration rows (insert x used) (need-changeCost i x)).map (List.cons x))
def moved : List (Row A)→List A→ℕ
  | (i,_)::rows,x::xs=>changeCost i x + moved rows xs
  | _,_=>0
def valid : List (Row A)→Finset A→List A→Prop
  | [],_,xs=>xs=[]
  | (i,opts)::rows,used,[]=>False
  | (i,opts)::rows,used,x::xs=>x∈opts∧x∉used∧valid rows (insert x used) xs
lemma valid_length (rows:List (Row A)) (used:Finset A) (xs:List A) (h:valid rows used xs):xs.length=rows.length:=by
  induction rows generalizing used xs with
  | nil=>simp [valid] at h;subst xs;rfl
  | cons row rows ih=>
    cases row with
    | mk i opts=>
      cases xs with
      | nil=>simp [valid] at h
      | cons x xs=>
        simp only [valid] at h
        simp [ih _ _ h.2.2]
lemma moved_le_length (rows:List (Row A)) (xs:List A):moved rows xs≤ rows.length:=by
  induction rows generalizing xs with
  | nil=>simp [moved]
  | cons p rows ih=>
    rcases p with ⟨i,opts⟩
    cases xs with
    | nil=>simp [moved]
    | cons x xs=>
      have h:=ih xs
      have h1:changeCost i x≤1:=by unfold changeCost;split_ifs <;> omega
      simp only [moved,List.length_cons];omega
theorem mem_enum (rows:List (Row A)) (used:Finset A) (need:ℕ) (xs:List A):
    xs∈enumeration rows used need↔valid rows used xs∧need≤ moved rows xs:=by
  induction rows generalizing used need xs with
  | nil=>
    cases xs <;> by_cases h:need=0 <;> simp [enumeration,valid,moved,h]
  | cons p rows ih=>
    rcases p with ⟨i,opts⟩
    by_cases h:need>rows.length+1
    · have hh:=moved_le_length ((i,opts)::rows) xs
      simp only [List.length_cons] at hh
      simp [enumeration,h,show ¬need≤ moved ((i,opts)::rows) xs by omega]
    · rw [enumeration,if_neg h]
      cases xs with
      | nil=>simp [valid]
      | cons x xs=>
        simp only [List.mem_flatMap,List.mem_filter,decide_eq_true_eq,List.mem_map,valid,moved]
        constructor
        · rintro ⟨y,⟨hy,hused⟩,ys,hys,he⟩
          obtain ⟨rfl,rfl⟩:=List.cons.inj he
          obtain ⟨hv,hneed⟩:=(ih _ _ _).mp hys
          exact ⟨⟨hy,hused,hv⟩,by omega⟩
        · rintro ⟨⟨hx,hused,hv⟩,hneed⟩
          exact ⟨x,⟨hx,hused⟩,xs,(ih _ _ _).mpr ⟨hv,by omega⟩,rfl⟩
lemma valid_disjoint (rows:List (Row A)) (used:Finset A) (xs:List A)
    (h:valid rows used xs):∀ x∈xs,x∉used:=by
  induction rows generalizing used xs with
  | nil=>simp [valid] at h;subst xs;simp
  | cons p rows ih=>
    rcases p with ⟨i,opts⟩
    cases xs with
    | nil=>simp
    | cons x xs=>
      simp only [valid] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact h.2.1
      · intro hu
        exact ih _ _ h.2.2 y hy (Finset.mem_insert_of_mem hu)
lemma valid_nodup (rows:List (Row A)) (used:Finset A) (xs:List A) (h:valid rows used xs):xs.Nodup:=by
  induction rows generalizing used xs with
  | nil=>simp [valid] at h;subst xs;simp
  | cons p rows ih=>
    rcases p with ⟨i,opts⟩
    cases xs with
    | nil=>simp
    | cons x xs=>
      simp only [valid] at h
      rw [List.nodup_cons]
      exact ⟨fun hx=>valid_disjoint rows _ _ h.2.2 x hx (Finset.mem_insert_self _ _),ih _ _ h.2.2⟩
theorem enum_nodup (rows:List (Row A)) (used:Finset A) (need:ℕ)
    (hn:∀ p∈rows,p.2.Nodup):(enumeration rows used need).Nodup:=by
  induction rows generalizing used need with
  | nil=>by_cases h:need=0 <;> simp [enumeration,h]
  | cons p rows ih=>
    rcases p with ⟨i,opts⟩
    by_cases h:need>rows.length+1
    · simp [enumeration,h]
    · rw [enumeration,if_neg h]
      apply List.nodup_flatMap.mpr
      refine ⟨?_,?_⟩
      · intro x hx
        exact (ih _ _ (fun q hq=>hn _ (by simp [hq]))).map (fun a b h=>(List.cons.inj h).2)
      · have hnod:(opts.filter (fun x=>decide (x∉used))).Nodup:=(hn (i,opts) (by simp)).filter _
        exact hnod.imp (fun {x y} hne l hlx hly=>by
          obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hlx
          obtain ⟨b,hb,he⟩:=List.mem_map.mp hly
          exact hne (List.cons.inj he).1.symm)
end HuckelAssignmentEnum68
end

noncomputable section
open Equiv HuckelAssignmentEnum68 HuckelCycleDet59 HuckelFourier61
open scoped BigOperators
local instance (p:Prop):Decidable p:=Classical.propDecidable p
namespace HuckelAssignmentPerm68
def rows (n:ℕ) (opts:Fin n→List (Fin n)):List (Row (Fin n)):=
  List.ofFn (fun i:Fin n=>(i,opts i))
def seq {n:ℕ} (σ:Perm (Fin n)):List (Fin n):=List.ofFn σ
def permitted {n:ℕ} (opts:Fin n→List (Fin n)) (σ:Perm (Fin n)):Prop:=∀ i,σ i∈opts i
lemma seq_inj {n:ℕ}:Function.Injective (seq (n:=n)):=by
  intro f g h
  apply Perm.ext
  intro i
  exact congrFun (List.ofFn_injective h) i
lemma seq_nd {n:ℕ} (σ:Perm (Fin n)):(seq σ).Nodup:=by
  exact List.nodup_ofFn.mpr σ.injective
lemma valid_get {A:Type*} [DecidableEq A] (rs:List (Row A)) (used:Finset A) (xs:List A)
    (h:valid rs used xs):
    ∀ i (hr:i<rs.length) (hx:i<xs.length),xs[i]∈rs[i].2:=by
  induction rs generalizing used xs with
  | nil=>simp
  | cons row rs ih=>
    rcases row with ⟨a,opts⟩
    cases xs with
    | nil=>simp [valid] at h
    | cons x xs=>
      simp only [valid] at h
      intro i hr hx
      cases i with
      | zero=>exact h.1
      | succ i=>exact ih _ _ h.2.2 i (by simpa using hr) (by simpa using hx)
lemma valid_of_index {A:Type*} [DecidableEq A] (rs:List (Row A)) (used:Finset A) (xs:List A)
    (hl:xs.length=rs.length) (hn:xs.Nodup)
    (hd:∀ x∈xs,x∉used)
    (hc:∀ i (hr:i<rs.length) (hx:i<xs.length),xs[i]∈rs[i].2):valid rs used xs:=by
  induction rs generalizing used xs with
  | nil=>simp at hl;subst xs;rfl
  | cons row rs ih=>
    rcases row with ⟨a,opts⟩
    cases xs with
    | nil=>simp at hl
    | cons x xs=>
      have he:=hc 0 (by simp) (by simp)
      rw [List.nodup_cons] at hn
      refine ⟨he,hd x (by simp),ih _ _ (by simpa using hl) hn.2 ?_ ?_⟩
      · intro y hy
        simp only [Finset.mem_insert,not_or]
        exact ⟨fun h=>hn.1 (h ▸ hy),hd y (by simp [hy])⟩
      · intro i hr hx
        exact hc (i+1) (by simpa using hr) (by simpa using hx)
lemma moved_sum {A:Type*} [DecidableEq A] (rs:List (Row A)) (xs:List A) (hl:xs.length=rs.length):
    moved rs xs=∑ i:Fin rs.length,changeCost rs[i.val].1 (xs[i.val]'(hl.symm ▸ i.isLt)):=by
  induction rs generalizing xs with
  | nil=>simp [moved]
  | cons row rs ih=>
    rcases row with ⟨a,opts⟩
    cases xs with
    | nil=>simp at hl
    | cons x xs=>
      have hlen:xs.length=rs.length:=by simpa using hl
      rw [moved,ih xs hlen]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      rfl
lemma moved_seq {n:ℕ} (opts:Fin n→List (Fin n)) (σ:Perm (Fin n)):
    moved (rows n opts) (seq σ)=σ.support.card:=by
  have hl:(seq σ).length=(rows n opts).length:=by simp [rows,seq]
  rw [moved_sum _ _ hl]
  have hh:(rows n opts).length=n:=by simp [rows]
  rw [show σ.support.card=∑ i:Fin n,changeCost i (σ i) by
    rw [Perm.support]
    calc
      _ = ∑ _i ∈ (Finset.univ.filter (fun i:Fin n=>σ i≠i)),(1:ℕ) := by simp
      _ = _ := ?_
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    unfold changeCost
    by_cases h:σ i=i <;> simp [h,Ne.symm]]
  apply Fintype.sum_equiv (finCongr hh)
  intro i
  simp [rows,seq,finCongr,changeCost]
  rfl
lemma valid_seq {n:ℕ} (opts:Fin n→List (Fin n)) (σ:Perm (Fin n)):
    valid (rows n opts) ∅ (seq σ)↔permitted opts σ:=by
  constructor
  · intro h i
    have hh:=valid_get _ _ _ h i.val (by simp [rows]) (by simp [seq])
    simpa [rows,seq] using hh
  · intro h
    apply valid_of_index _ _ _ (by simp [seq,rows]) (seq_nd σ) (by simp)
    intro i hr hx
    have hi:i<n:=by simpa [rows] using hr
    simpa [seq,rows] using h ⟨i,hi⟩
theorem mem_perm_enum {n:ℕ} (opts:Fin n→List (Fin n)) (σ:Perm (Fin n)) (need:ℕ):
    seq σ∈enumeration (rows n opts) ∅ need↔permitted opts σ∧need≤σ.support.card:=by
  rw [mem_enum,valid_seq,moved_seq]
lemma enum_perm_exists {n:ℕ} (opts:Fin n→List (Fin n)) (need:ℕ) (l:List (Fin n))
    (hl:l∈enumeration (rows n opts) ∅ need):∃ σ:Perm (Fin n),seq σ=l:=by
  obtain ⟨hv,hm⟩:=(mem_enum _ _ _ _).mp hl
  have hlen:l.length=n:=by simpa [rows] using valid_length _ _ _ hv
  have hn:l.Nodup:=valid_nodup _ _ _ hv
  let f:Fin n→Fin n:=fun i=>l.get (Fin.cast hlen.symm i)
  have hf:Function.Injective f:=fun i j h=>Fin.ext (congrArg (fun x:Fin l.length=>x.val) (List.nodup_iff_injective_get.mp hn h))
  let σ:=Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  refine ⟨σ,?_⟩
  apply List.ext_getElem
  · simp [seq,hlen]
  · intro i h1 h2
    simp [seq,σ,f]
theorem enum_sum {n:ℕ} (opts:Fin n→List (Fin n)) (need:ℕ) {R:Type*} [AddCommMonoid R]
    (hn:∀ i,(opts i).Nodup) (f:List (Fin n)→R):
    ∑ σ∈Finset.univ.filter (fun σ:Perm (Fin n)=>permitted opts σ∧need≤σ.support.card),f (seq σ)=
      ((enumeration (rows n opts) ∅ need).map f).sum:=by
  classical
  have hnd:=enum_nodup (rows n opts) ∅ need (by
    intro p hp
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
    exact hn i)
  rw [←List.sum_toFinset _ hnd]
  let S:Finset (Perm (Fin n)):=Finset.univ.filter (fun σ=>permitted opts σ∧need≤σ.support.card)
  have he:S.image seq=(enumeration (rows n opts) ∅ need).toFinset:=by
    ext l
    constructor
    · rintro hl
      obtain ⟨σ,hσ,rfl⟩:=Finset.mem_image.mp hl
      exact List.mem_toFinset.mpr ((mem_perm_enum opts σ need).mpr (Finset.mem_filter.mp hσ).2)
    · intro hl
      have hl':=List.mem_toFinset.mp hl
      obtain ⟨σ,hσ⟩:=enum_perm_exists opts need l hl'
      exact Finset.mem_image.mpr ⟨σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_perm_enum opts σ need).mp (hσ.symm ▸ hl')⟩,hσ⟩
  rw [←he,Finset.sum_image]
  intro a ha b hb h
  exact seq_inj h
end HuckelAssignmentPerm68
end

noncomputable section
open scoped BigOperators
open Equiv HuckelFourier61 HuckelCycleDet59
namespace HuckelEdgePhase68
variable {n:ℕ}
local instance (p:Prop):Decidable p:=Classical.propDecidable p
def edgeSet (E:Fin n→Fin n→Prop):Finset (Fin n×Fin n):=
  (Finset.univ:Finset (Fin n×Fin n)).filter (fun e=>e.1<e.2∧E e.1 e.2)
def exponent (p:Perm (Fin n)) (e:Fin n×Fin n):ℤ:=
  (if p e.2=e.1 then 1 else 0)-(if p e.1=e.2 then 1 else 0)
def angle (θ:Fin n→Fin n→ℝ) (p:Perm (Fin n)):ℝ:=∑ i∈p.support,θ (p i) i
lemma monomial_angle (θ:Fin n→Fin n→ℝ) (p:Perm (Fin n)):
    monomial (fun i j=>Complex.exp (Complex.I*θ i j)) p=Complex.exp (Complex.I*angle θ p):=by
  unfold monomial angle
  rw [←Complex.exp_sum,Complex.ofReal_sum,Finset.mul_sum]
lemma split_lt_gt (θ:Fin n→Fin n→ℝ) (p:Perm (Fin n)):
    angle θ p=(∑ i∈p.support.filter (fun i=>p i < i),θ (p i) i)+(∑ i∈p.support.filter (fun i=>i < p i),θ (p i) i):=by
  unfold angle
  rw [←Finset.sum_union]
  · congr 1
    ext i
    simp only [Finset.mem_union,Finset.mem_filter]
    exact ⟨fun h=> (lt_or_gt_of_ne (Perm.mem_support.mp h)).elim (fun hx=>Or.inl ⟨h,hx⟩) (fun hx=>Or.inr ⟨h,hx⟩),fun h=>h.elim And.left And.left⟩
  · apply Finset.disjoint_left.mpr
    intro i h1 h2
    exact (lt_asymm (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
lemma edge_down (E:Fin n→Fin n→Prop) (p:Perm (Fin n)) (hg:good E p) (θ:Fin n→Fin n→ℝ):
    (∑ i∈p.support.filter (fun i=>p i < i),θ (p i) i)=
      ∑ e∈(edgeSet E).filter (fun e=>p e.2=e.1),θ e.1 e.2:=by
  apply Finset.sum_bij (fun i hi=>(p i,i))
  · intro i hi
    obtain ⟨ha,hb⟩:=Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,hg _ (Perm.mem_support.mp ha)⟩,rfl⟩
  · intro i hi j hj he
    exact congrArg Prod.snd he
  · rintro ⟨u,v⟩ he
    obtain ⟨ha,hb⟩:=Finset.mem_filter.mp he
    obtain ⟨_,hlt,hE⟩:=Finset.mem_filter.mp ha
    refine ⟨v,Finset.mem_filter.mpr ⟨Perm.mem_support.mpr (by rw [hb];exact ne_of_lt hlt),by simpa [hb] using hlt⟩,?_⟩
    exact Prod.ext hb rfl
  · intro i hi;rfl
lemma edge_up (E:Fin n→Fin n→Prop) (symm:∀ u v,E u v→E v u) (p:Perm (Fin n)) (hg:good E p)
    (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v):
    (∑ i∈p.support.filter (fun i=>i < p i),θ (p i) i)=
      ∑ e∈(edgeSet E).filter (fun e=>p e.1=e.2),-θ e.1 e.2:=by
  apply Finset.sum_bij (fun i hi=>(i,p i))
  · intro i hi
    obtain ⟨ha,hb⟩:=Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,symm _ _ (hg _ (Perm.mem_support.mp ha))⟩,rfl⟩
  · intro i hi j hj he
    exact congrArg Prod.fst he
  · rintro ⟨u,v⟩ he
    obtain ⟨ha,hb⟩:=Finset.mem_filter.mp he
    obtain ⟨_,hlt,hE⟩:=Finset.mem_filter.mp ha
    refine ⟨u,Finset.mem_filter.mpr ⟨Perm.mem_support.mpr (by rw [hb];exact ne_of_gt hlt),by simpa [hb] using hlt⟩,?_⟩
    exact Prod.ext rfl hb
  · intro i hi;exact hs _ _
theorem angle_edges (E:Fin n→Fin n→Prop) (symm:∀ u v,E u v→E v u) (p:Perm (Fin n)) (hg:good E p)
    (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v):
    angle θ p=∑ e∈edgeSet E,(exponent p e:ℝ)*θ e.1 e.2:=by
  rw [split_lt_gt,edge_down E p hg,edge_up E symm p hg θ hs,Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  unfold exponent
  split_ifs <;> norm_num <;> ring
def vecPhase (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:List ℤ):ℂ:=
  Complex.exp (Complex.I*((es.zip w).map (fun e=>(e.2:ℝ)*θ e.1.1 e.1.2)).sum)
theorem monomial_vec (E:Fin n→Fin n→Prop) (symm:∀ u v,E u v→E v u) (p:Perm (Fin n)) (hg:good E p)
    (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v)
    (es:List (Fin n×Fin n)) (he:es.toFinset=edgeSet E) (hn:es.Nodup):
    monomial (fun i j=>Complex.exp (Complex.I*θ i j)) p=vecPhase θ es (es.map (exponent p)):=by
  rw [monomial_angle,angle_edges E symm p hg θ hs,←he,vecPhase]
  have hzip:∀ l:List (Fin n×Fin n),l.zip (l.map (exponent p))=l.map (fun e=>(e,exponent p e)):=by
    intro l;induction l with
    | nil=>rfl
    | cons a l ih=>simp [ih]
  rw [hzip,List.map_map]
  have hsum:(∑ e∈es.toFinset,(exponent p e:ℝ)*θ e.1 e.2)= (es.map (fun e=>(exponent p e:ℝ)*θ e.1 e.2)).sum:=List.sum_toFinset _ hn
  rw [hsum]
  rfl
lemma vecPhase_unit (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:List ℤ):‖vecPhase θ es w‖=1:=by
  simp [vecPhase,Complex.norm_exp,Complex.mul_re]
end HuckelEdgePhase68
end

noncomputable section
open scoped BigOperators
open HuckelThreeHex60 HuckelFluxCertificate61
namespace HuckelCoefficientTable68
variable {W:Type*} [DecidableEq W]
abbrev Table (W:Type*):=List (W×ℤ)
def eval (f:W→ℝ) (l:Table W):ℝ:=(l.map (fun p=>(p.2:ℝ)*f p.1)).sum
def add (w:W) (c:ℤ):Table W→Table W
  | []=>[(w,c)]
  | (v,d)::l=>if w=v then (v,d+c)::l else (v,d)::add w c l
def aggregate (l:Table W):Table W:=l.foldl (fun t p=>add p.1 p.2 t) []
lemma eval_add (f:W→ℝ) (w:W) (c:ℤ) (l:Table W):
    eval f (add w c l)=eval f l+(c:ℝ)*f w:=by
  induction l with
  | nil=>simp [eval,add]
  | cons p l ih=>
    rcases p with ⟨v,d⟩
    by_cases he:w=v
    · subst w
      simp [eval,add]
      ring
    · simp only [add,he,if_false]
      change (d:ℝ)*f v+eval f (add w c l)=(d:ℝ)*f v+eval f l+(c:ℝ)*f w
      rw [ih];ring
lemma eval_fold (f:W→ℝ) (xs t:Table W):
    eval f (xs.foldl (fun t p=>add p.1 p.2 t) t)=eval f t+eval f xs:=by
  induction xs generalizing t with
  | nil=>simp [eval]
  | cons p xs ih=>
    rw [List.foldl_cons,ih,eval_add]
    change eval f t+(p.2:ℝ)*f p.1+eval f xs=eval f t+((p.2:ℝ)*f p.1+eval f xs)
    ring
theorem eval_aggregate (f:W→ℝ) (xs:Table W):eval f (aggregate xs)=eval f xs:=by
  rw [aggregate,eval_fold];simp [eval]
def nonzero (l:Table W):Table W:=l.filter (fun p=>p.2≠0)
lemma eval_nonzero (f:W→ℝ) (l:Table W):eval f (nonzero l)=eval f l:=by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    rcases p with ⟨w,c⟩
    by_cases h:c=0
    · subst c
      simpa [nonzero,eval] using ih
    · have he:nonzero ((w,c)::l)=(w,c)::nonzero l:=by simp [nonzero,h]
      rw [he]
      change (c:ℝ)*f w+eval f (nonzero l)=(c:ℝ)*f w+eval f l
      rw [ih]
abbrev Allocation (W:Type*):=W×W×W×ℕ
def allocRows (a:Allocation W):Table W:=
  [(a.1,-(a.2.2.2:ℤ)),(a.2.1,2*(a.2.2.2:ℤ)),(a.2.2.1,2*(a.2.2.2:ℤ))]
def certificateRows (as:List (Allocation W)) (res:Table W):Table W:=as.flatMap allocRows++res
lemma eval_append (f:W→ℝ) (l r:Table W):eval f (l++r)=eval f l+eval f r:=by simp [eval]
lemma budget_nonneg (z:W→ℂ) (hz:∀ w,‖z w‖=1) (a:Allocation W)
    (he:z a.1=z a.2.1*z a.2.2.1):
    0≤ eval (fun w=>loss (z w)) (allocRows a):=by
  have H:=loss_prod (Finset.univ:Finset (Fin 2)) (![z a.2.1,z a.2.2.1]:Fin 2→ℂ)
    (by intro i _;fin_cases i <;> simp [hz])
  have hh:loss (z a.2.1*z a.2.2.1)≤2*(loss (z a.2.1)+loss (z a.2.2.1)):=by
    simpa [Fin.prod_univ_succ,Fin.sum_univ_succ] using H
  rw [←he] at hh
  have hp:0≤(a.2.2.2:ℝ):=by positivity
  have hm:=mul_nonneg hp (show 0≤2*(loss (z a.2.1)+loss (z a.2.2.1))-loss (z a.1) by linarith)
  simp [eval,allocRows]
  linarith only [hm]
lemma residual_nonneg (z:W→ℂ) (hz:∀ w,‖z w‖=1) (l:Table W) (h:∀ p∈l,0≤ p.2):
    0≤ eval (fun w=>loss (z w)) l:=by
  induction l with
  | nil=>simp [eval]
  | cons p l ih=>
    change 0≤(p.2:ℝ)*loss (z p.1)+eval (fun w=>loss (z w)) l
    exact add_nonneg (mul_nonneg (by exact_mod_cast h p (by simp)) (loss_nonneg _ (hz _))) (ih (fun q hq=>h q (by simp [hq])))
theorem certificate_nonneg (z:W→ℂ) (hz:∀ w,‖z w‖=1) (as:List (Allocation W)) (res:Table W)
    (halloc:∀ a∈as,z a.1=z a.2.1*z a.2.2.1) (hres:∀ p∈res,0≤ p.2):
    0≤ eval (fun w=>loss (z w)) (certificateRows as res):=by
  unfold certificateRows
  rw [eval_append]
  apply add_nonneg _ (residual_nonneg z hz res hres)
  induction as with
  | nil=>simp [eval]
  | cons a as ih=>
    rw [List.flatMap_cons,eval_append]
    exact add_nonneg (budget_nonneg z hz a (halloc a (by simp))) (ih (fun b hb=>halloc b (by simp [hb])))
theorem cert_of_equal (z:W→ℂ) (hz:∀ w,‖z w‖=1) (xs:Table W) (as:List (Allocation W)) (res:Table W)
    (he:nonzero (aggregate xs)=nonzero (aggregate (certificateRows as res)))
    (halloc:∀ a∈as,z a.1=z a.2.1*z a.2.2.1) (hres:∀ p∈res,0≤ p.2):
    0≤ eval (fun w=>loss (z w)) xs:=by
  have hh:=congrArg (eval (fun w=>loss (z w))) he
  rw [eval_nonzero,eval_nonzero,eval_aggregate,eval_aggregate] at hh
  rw [hh]
  exact certificate_nonneg z hz as res halloc hres
end HuckelCoefficientTable68
end

noncomputable section
open HuckelEdgePhase68 HuckelCoefficientTable68 HuckelThreeHex60
namespace HuckelVectorCertificate68
variable {n:ℕ}
def vecAngle (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:List ℤ):ℝ:=
  ((es.zip w).map (fun e=>(e.2:ℝ)*θ e.1.1 e.1.2)).sum
lemma angle_add (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (u v:List ℤ)
    (hu:u.length=es.length) (hv:v.length=es.length):
    vecAngle θ es (List.zipWith (·+·) u v)=vecAngle θ es u+vecAngle θ es v:=by
  induction es generalizing u v with
  | nil=>simp [vecAngle]
  | cons e es ih=>
    cases u with
    | nil=>simp at hu
    | cons a u=>
      cases v with
      | nil=>simp at hv
      | cons b v=>
        have H:=ih u v (by simpa using hu) (by simpa using hv)
        change ((a+b:ℤ):ℝ)*θ e.1 e.2+vecAngle θ es (List.zipWith (·+·) u v)=
          ((a:ℝ)*θ e.1 e.2+vecAngle θ es u)+((b:ℝ)*θ e.1 e.2+vecAngle θ es v)
        rw [H];push_cast;ring
lemma angle_neg (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (u:List ℤ):
    vecAngle θ es (u.map Neg.neg) = -vecAngle θ es u:=by
  induction es generalizing u with
  | nil=>simp [vecAngle]
  | cons e es ih=>
    cases u with
    | nil=>simp [vecAngle]
    | cons a u=>
      change ((-a:ℤ):ℝ)*θ e.1 e.2+vecAngle θ es (u.map Neg.neg)=
        -((a:ℝ)*θ e.1 e.2+vecAngle θ es u)
      rw [ih];push_cast;ring
theorem phase_add (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (u v:List ℤ)
    (hu:u.length=es.length) (hv:v.length=es.length):
    vecPhase θ es (List.zipWith (·+·) u v)=vecPhase θ es u*vecPhase θ es v:=by
  change Complex.exp (Complex.I*vecAngle θ es (List.zipWith (·+·) u v))=
    Complex.exp (Complex.I*vecAngle θ es u)*Complex.exp (Complex.I*vecAngle θ es v)
  rw [angle_add θ es u v hu hv,Complex.ofReal_add,mul_add,Complex.exp_add]
theorem loss_neg (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (u:List ℤ):
    loss (vecPhase θ es (u.map Neg.neg))=loss (vecPhase θ es u):=by
  change 1-(Complex.exp (Complex.I*vecAngle θ es (u.map Neg.neg))).re=
    1-(Complex.exp (Complex.I*vecAngle θ es u)).re
  rw [angle_neg,Complex.ofReal_neg,mul_neg]
  simp [Complex.exp_re,Complex.mul_re,Complex.mul_im,Real.cos_neg]
end HuckelVectorCertificate68
end

noncomputable section
open scoped BigOperators
open Equiv HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelEdgePhase68 HuckelCoefficientTable68 HuckelVectorCertificate68 HuckelCycleDet59 HuckelFourier61 HuckelThreeHex60
namespace HuckelAssignmentTable68
variable {n:ℕ}
def readAt (xs:List (Fin n)) (i:Fin n):Fin n:=xs[i.val]?.getD i
@[simp] lemma readAt_seq (σ:Perm (Fin n)) (i:Fin n):readAt (seq σ) i=σ i:=by
  unfold readAt seq
  rw [List.getElem?_eq_getElem (by simp)]
  simp
def intsign (xs:List (Fin n)):ℤ:=
  ∏ j:Fin n,∏ i∈Finset.Iio j,if readAt xs i<readAt xs j then 1 else -1
lemma intsign_seq (σ:Perm (Fin n)):intsign (seq σ)=(↑(Perm.sign σ):ℤ):=by
  rw [Perm.sign_eq_prod_prod_Iio]
  simp only [Units.coe_prod,intsign,readAt_seq]
  apply Finset.prod_congr rfl
  intro j hj
  apply Finset.prod_congr rfl
  intro i hi
  split_ifs <;> rfl
def intcoeff (opts:Fin n→List (Fin n)) (xs:List (Fin n)):ℤ:=
  intsign xs*(-1)^(moved (rows n opts) xs/2)
lemma intcoeff_seq (opts:Fin n→List (Fin n)) (σ:Perm (Fin n)):
    (intcoeff opts (seq σ):ℝ)=csign σ:=by
  rw [intcoeff,intsign_seq,moved_seq]
  push_cast
  rfl
def exponents (es:List (Fin n×Fin n)) (xs:List (Fin n)):List ℤ:=
  es.map (fun e=>(if readAt xs e.2=e.1 then 1 else 0)-(if readAt xs e.1=e.2 then 1 else 0))
lemma exponents_seq (es:List (Fin n×Fin n)) (σ:Perm (Fin n)):
    exponents es (seq σ)=es.map (exponent σ):=by
  simp [exponents,exponent]
def canon (w:List ℤ):List ℤ:=if w < w.map Neg.neg then w else w.map Neg.neg
lemma canon_loss (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:List ℤ):
    loss (vecPhase θ es (canon w))=loss (vecPhase θ es w):=by
  unfold canon
  split_ifs
  · rfl
  · exact loss_neg θ es w
def assignments (opts:Fin n→List (Fin n)) (k:ℕ):List (List (Fin n)):=
  (enumeration (rows n opts) ∅ k).filter (fun xs=>moved (rows n opts) xs=k)
def coeffRows (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):Table (List ℤ):=
  (assignments opts k).map (fun xs=>(canon (exponents es xs),intcoeff opts xs))
local instance (p:Prop):Decidable p:=Classical.propDecidable p
lemma map_filter_sum {A:Type*} (p:A→Bool) (f:A→ℝ) (l:List A):
    ((l.filter p).map f).sum=(l.map (fun a=>if p a then f a else 0)).sum:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases h:p a <;> simp [h,ih]
lemma sum_assignments (opts:Fin n→List (Fin n)) (hn:∀ i,(opts i).Nodup) (k:ℕ) (f:List (Fin n)→ℝ):
    ∑ σ∈Finset.univ.filter (fun σ:Perm (Fin n)=>permitted opts σ∧σ.support.card=k),f (seq σ)=
      (((assignments opts k).map f).sum):=by
  rw [assignments,map_filter_sum]
  simp only [decide_eq_true_eq]
  rw [←enum_sum opts k hn (fun xs=>if moved (rows n opts) xs=k then f xs else 0)]
  simp only [moved_seq,←Finset.sum_filter]
  congr 1
  ext σ
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,e⟩;exact ⟨⟨h,by omega⟩,e⟩
  · rintro ⟨⟨h,_⟩,e⟩;exact ⟨h,e⟩
theorem coefficient_eval (E:Fin n→Fin n→Prop) (symm:∀ u v,E u v→E v u)
    (opts:Fin n→List (Fin n)) (hopts:∀ i j,j∈opts i↔j=i∨E j i)
    (hn:∀ i,(opts i).Nodup) (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v)
    (es:List (Fin n×Fin n)) (he:es.toFinset=edgeSet E) (hnd:es.Nodup) (k:ℕ):
    ∑ σ∈Finset.univ.filter (fun σ:Perm (Fin n)=>good E σ∧σ.support.card=k),
        csign σ*loss (monomial (fun i j=>Complex.exp (Complex.I*θ i j)) σ)=
      eval (fun w=>loss (vecPhase θ es w)) (coeffRows opts es k):=by
  classical
  have hperm (σ:Perm (Fin n)):good E σ↔permitted opts σ:=by
    unfold good permitted
    simp only [hopts]
    exact ⟨fun h i=>(eq_or_ne (σ i) i).elim Or.inl (fun hne=>Or.inr (h i hne)),fun h i hne=>(h i).resolve_left hne⟩
  have hsum:=sum_assignments opts hn k (fun xs=>(intcoeff opts xs:ℝ)*loss (vecPhase θ es (canon (exponents es xs))))
  unfold coeffRows eval
  rw [List.map_map]
  change _ = ((assignments opts k).map (fun xs=>(intcoeff opts xs:ℝ)*loss (vecPhase θ es (canon (exponents es xs))))).sum
  rw [←hsum]
  apply Finset.sum_congr
  · ext σ;simp [hperm]
  · intro σ hσ
    have hg:good E σ:=(hperm σ).mpr (Finset.mem_filter.mp hσ).2.1
    rw [intcoeff_seq,canon_loss,exponents_seq,monomial_vec E symm σ hg θ hs es he hnd]
end HuckelAssignmentTable68
end

section
open scoped BigOperators
open Equiv HuckelGramLoss73 HuckelAssignmentTable68 HuckelAssignmentPerm68
namespace HuckelGramFixed73
variable {A:Type*} [DecidableEq A]
def eSym : List ℕ→ℕ→ℕ
  | _,0=>1
  | [],_+1=>0
  | x::xs,k+1=>eSym xs (k+1)+x*eSym xs k
lemma eSym_list (d:A→ℕ) (l:List A) (hl:l.Nodup) (k:ℕ):
    eSym (l.map d) k=∑ T∈l.toFinset.powersetCard k,∏ a∈T,d a:=by
  induction l generalizing k with
  | nil=>
    cases k with
    | zero=>simp [eSym]
    | succ k=>
      have h:Finset.powersetCard (k+1) (∅:Finset A)=∅:=Finset.powersetCard_eq_empty.mpr (by simp)
      simp [eSym,h]
  | cons a l ih=>
    rw [List.nodup_cons] at hl
    cases k with
    | zero=>simp [eSym]
    | succ k=>
      have ha:a∉l.toFinset:=by simpa using hl.1
      rw [List.map_cons,eSym,List.toFinset_cons,Finset.powersetCard_succ_insert ha]
      have hdis:Disjoint (l.toFinset.powersetCard (k+1)) ((l.toFinset.powersetCard k).image (insert a)):=by
        apply Finset.disjoint_left.mpr
        intro T hT hI
        obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hI
        exact ha ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self _ _))
      have hinj:Set.InjOn (insert a) (↑(l.toFinset.powersetCard k):Set (Finset A)):=by
        intro U hU V hV he
        have hUa:a∉U:=fun h=>ha ((Finset.mem_powersetCard.mp hU).1 h)
        have hVa:a∉V:=fun h=>ha ((Finset.mem_powersetCard.mp hV).1 h)
        have H:=congrArg (fun T:Finset A=>T.erase a) he
        simpa [Finset.erase_insert,hUa,hVa] using H
      rw [Finset.sum_union hdis,Finset.sum_image hinj,ih hl.2,ih hl.2,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.prod_insert]
      exact fun h=>ha ((Finset.mem_powersetCard.mp hT).1 h)
variable {n:ℕ}
def fixedList (xs:List (Fin n)):List (Fin n):=(List.finRange n).filter (fun i=>readAt xs i=i)
lemma fixedList_nodup (xs:List (Fin n)):(fixedList xs).Nodup:=by
  unfold fixedList
  exact (List.nodup_finRange n).filter _
lemma fixedList_seq (σ:Perm (Fin n)):(fixedList (seq σ)).toFinset=σ.supportᶜ:=by
  ext i
  simp [fixedList,readAt_seq,Perm.notMem_support]
def listFixedCoeff (d:Fin n→ℕ) (xs:List (Fin n)) (m k:ℕ):ℕ:=
  if m≤ k then eSym ((fixedList xs).map d) (k-m) else 0
lemma listFixedCoeff_eq (d:Fin n→ℕ) (σ:Perm (Fin n)) (k:ℕ):
    (listFixedCoeff d (seq σ) σ.support.card k:ℝ)=fixedCoeff (fun i=>(d i:ℝ)) σ k:=by
  classical
  unfold listFixedCoeff fixedCoeff
  by_cases h:σ.support.card≤ k
  · rw [if_pos h,eSym_list d (fixedList (seq σ)) (fixedList_nodup _) _,fixedList_seq]
    push_cast
    congr 1
    ext T
    simp only [Finset.mem_powersetCard,Finset.mem_filter,Finset.mem_powerset]
    constructor <;> rintro ⟨hs,he⟩ <;> exact ⟨hs,by omega⟩
  · rw [if_neg h]
    push_cast
    symm
    apply Finset.sum_eq_zero
    intro T hT
    exact False.elim (h (by have:σ.support.card+T.card=k:=(Finset.mem_filter.mp hT).2;omega))
end HuckelGramFixed73
end

section
open HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68
namespace HuckelFastEnum69
variable {A:Type*} [DecidableEq A]
def covers (rs:List (Row A)) (req:List A):Bool:=
  req.all (fun x=>decide (x∈rs.flatMap Prod.snd))
def fastEnum : List (Row A)→List A→List A→ℕ→List (List A)
  | [],_,req,k=>if k=0∧req=[] then [[]] else []
  | (i,opts)::rs,used,req,k=>
    if k>rs.length+1 ∨ covers ((i,opts)::rs) req=false then []
    else (opts.filter (fun x=>decide (x∉used))).flatMap (fun x=>
      (fastEnum rs (x::used) (req.filter (·≠x)) (k-changeCost i x)).map (List.cons x))
lemma valid_flat (rs:List (Row A)) (used:Finset A) (xs:List A)
    (hv:valid rs used xs):∀ x∈xs,x∈rs.flatMap Prod.snd:=by
  induction rs generalizing used xs with
  | nil=>simp [valid] at hv;subst xs;simp
  | cons p rs ih=>
    rcases p with ⟨i,o⟩
    cases xs with
    | nil=>simp
    | cons x xs=>
      simp only [valid] at hv
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · simp [hv.1]
      · simp [ih _ _ hv.2.2 _ hy]
lemma covers_of_valid (rs:List (Row A)) (used:Finset A) (xs req:List A)
    (h:valid rs used xs) (hr:∀ x∈req,x∈xs):covers rs req=true:=by
  unfold covers
  apply List.all_eq_true.mpr
  intro x hx
  exact decide_eq_true (valid_flat rs used xs h x (hr x hx))
lemma covered_cons (x:A) (xs req:List A):
    (∀ y∈req,y∈x::xs)↔∀ y∈req.filter (·≠x),y∈xs:=by
  constructor
  · intro h y hy
    obtain ⟨hy,hne⟩:=List.mem_filter.mp hy
    exact (List.mem_cons.mp (h y hy)).resolve_left (of_decide_eq_true hne)
  · intro h y hy
    by_cases he:y=x
    · simp [he]
    · exact List.mem_cons_of_mem _ (h y (List.mem_filter.mpr ⟨hy,decide_eq_true he⟩))
theorem mem_fast (rs:List (Row A)) (used req:List A) (k:ℕ) (xs:List A):
    xs∈fastEnum rs used req k↔valid rs used.toFinset xs∧k≤ moved rs xs∧(∀ x∈req,x∈xs):=by
  induction rs generalizing used req k xs with
  | nil=>
    cases xs with
    | nil=>simp [fastEnum,valid,moved,List.eq_nil_iff_forall_not_mem]
    | cons x xs=>by_cases h:k=0∧req=[] <;> simp [fastEnum,valid,h]
  | cons p rs ih=>
    rcases p with ⟨i,o⟩
    by_cases hp:k>rs.length+1 ∨ covers ((i,o)::rs) req=false
    · rw [fastEnum,if_pos hp]
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨hv,hk,hr⟩
      rcases hp with he|he
      · have :=moved_le_length ((i,o)::rs) xs
        simp only [List.length_cons] at this
        omega
      · have :=covers_of_valid _ _ _ _ hv hr
        simp_all
    · rw [fastEnum,if_neg hp]
      cases xs with
      | nil=>simp [valid]
      | cons x xs=>
        simp only [List.mem_flatMap,List.mem_filter,decide_eq_true_eq,List.mem_map,valid,moved,List.mem_toFinset]
        constructor
        · rintro ⟨y,⟨hy,hused⟩,ys,hys,he⟩
          obtain ⟨rfl,rfl⟩:=List.cons.inj he
          obtain ⟨hv,hk,hr⟩:=(ih _ _ _ _).mp hys
          rw [List.toFinset_cons] at hv
          exact ⟨⟨hy,hused,hv⟩,by omega,(covered_cons _ _ _).mpr hr⟩
        · rintro ⟨⟨hx,hused,hv⟩,hk,hr⟩
          exact ⟨x,⟨hx,hused⟩,xs,(ih _ _ _ _).mpr ⟨by simpa only [List.toFinset_cons] using hv,by omega,(covered_cons _ _ _).mp hr⟩,rfl⟩
theorem fast_nodup (rs:List (Row A)) (used req:List A) (k:ℕ)
    (hn:∀ p∈rs,p.2.Nodup):(fastEnum rs used req k).Nodup:=by
  induction rs generalizing used req k with
  | nil=>by_cases h:k=0∧req=[] <;> simp [fastEnum,h]
  | cons p rs ih=>
    rcases p with ⟨i,o⟩
    by_cases h:k>rs.length+1 ∨ covers ((i,o)::rs) req=false
    · simp [fastEnum,h]
    · rw [fastEnum,if_neg h]
      apply List.nodup_flatMap.mpr
      refine ⟨?_,?_⟩
      · intro x hx
        exact (ih _ _ _ (fun q hq=>hn _ (by simp [hq]))).map (fun a b h=>(List.cons.inj h).2)
      · have hnod:(o.filter (fun x=>decide (x∉used))).Nodup:=(hn (i,o) (by simp)).filter _
        exact hnod.imp (fun {x y} hne l hlx hly=>by
          obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hlx
          obtain ⟨b,hb,he⟩:=List.mem_map.mp hly
          exact hne (List.cons.inj he).1.symm)
def fastAssignments {n:ℕ} (opts:Fin n→List (Fin n)) (k:ℕ):List (List (Fin n)):=
  (fastEnum (rows n opts) [] (List.finRange n) k).filter (fun xs=>moved (rows n opts) xs=k)
lemma valid_all {n:ℕ} (opts:Fin n→List (Fin n)) (xs:List (Fin n))
    (hv:valid (rows n opts) ∅ xs):∀ x:Fin n,x∈xs:=by
  have hlen:=valid_length _ _ _ hv
  have hnd:=valid_nodup _ _ _ hv
  have hcard:xs.toFinset.card=n:=by rw [List.toFinset_card_of_nodup hnd,hlen];simp [rows]
  have he:xs.toFinset=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hcard.ge)
  intro x
  exact List.mem_toFinset.mp (he.symm ▸ Finset.mem_univ x)
theorem assignments_perm {n:ℕ} (opts:Fin n→List (Fin n)) (k:ℕ) (hn:∀ i,(opts i).Nodup):
    List.Perm (fastAssignments opts k) (assignments opts k):=by
  have hr:∀ p∈rows n opts,p.2.Nodup:=by
    intro p hp
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
    exact hn i
  unfold fastAssignments assignments
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact (fast_nodup _ _ _ _ hr).filter _
  · exact (enum_nodup _ _ _ hr).filter _
  ext xs
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_fast,mem_enum,List.toFinset_nil]
  constructor
  · rintro ⟨⟨h,hk,_⟩,he⟩;exact ⟨⟨h,hk⟩,he⟩
  · rintro ⟨⟨h,hk⟩,he⟩;exact ⟨⟨h,hk,fun x hx=>valid_all opts xs h x⟩,he⟩
end HuckelFastEnum69
end

section
open scoped BigOperators
open HuckelAssignmentTable68 HuckelAssignmentPerm68 HuckelAssignmentEnum68
namespace HuckelFastSign69
variable {A:Type*} [LT A] [DecidableLT A]
def listSign : List A→ℤ
  | []=>1
  | x::xs=>(xs.map (fun y=>if x<y then 1 else -1)).prod*listSign xs
variable {B:Type*} [LinearOrder B]
lemma sign_ordered (l:List B) (h:l.Pairwise (·<·)) (f:B→A):
    listSign (l.map f)=∏ j∈l.toFinset,∏ i∈l.toFinset.filter (·<j),if f i<f j then 1 else -1:=by
  induction l with
  | nil=>simp [listSign]
  | cons x xs ih=>
    rw [List.pairwise_cons] at h
    have hn:x∉xs:=fun hx=>lt_irrefl _ (h.1 _ hx)
    have hnd:xs.Nodup:=h.2.imp (fun h=>ne_of_lt h)
    rw [List.map_cons,listSign,ih h.2,List.toFinset_cons,Finset.prod_insert (by simpa)]
    have h0:(insert x xs.toFinset).filter (·<x)=∅:=by
      ext y
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.notMem_empty,iff_false,not_and]
      rintro (rfl|hy)
      · exact lt_irrefl _
      · exact not_lt_of_ge (le_of_lt (h.1 y (List.mem_toFinset.mp hy)))
    rw [h0,Finset.prod_empty,one_mul]
    have he (j:B) (hj:j∈xs.toFinset):
        (insert x xs.toFinset).filter (·<j)=insert x (xs.toFinset.filter (·<j)):=by
      rw [Finset.filter_insert,if_pos (h.1 j (List.mem_toFinset.mp hj))]
    have hp (j:B) (hj:j∈xs.toFinset):
        (∏ i∈(insert x xs.toFinset).filter (·<j),if f i<f j then 1 else -1)=
        (if f x<f j then (1:ℤ) else -1)*(∏ i∈xs.toFinset.filter (·<j),if f i<f j then 1 else -1):=by
      rw [he j hj,Finset.prod_insert]
      exact fun hx=>hn (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
    rw [List.map_map,←List.prod_toFinset _ hnd,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    exact (hp j hj).symm
lemma listSign_eq_intsign {n:ℕ} (xs:List (Fin n)) (hl:xs.length=n):
    listSign xs=intsign xs:=by
  have hmap:(List.finRange n).map (readAt xs)=xs:=by
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp [readAt,List.getElem?_eq_getElem h2]
  have hp:(List.finRange n).Pairwise (·<·):=by
    exact List.pairwise_lt_finRange n
  calc
    listSign xs=listSign ((List.finRange n).map (readAt xs)):=congrArg listSign hmap.symm
    _ = _:=by
      rw [sign_ordered _ hp]
      have he (j:Fin n):(Finset.univ:Finset (Fin n)).filter (·<j)=Finset.Iio j:=by ext i;simp
      simp only [List.toFinset_finRange,he,intsign]
end HuckelFastSign69
end

noncomputable section
open HuckelCoefficientTable68 HuckelAssignmentTable68 HuckelVectorCertificate68 HuckelEdgePhase68 HuckelThreeHex60
namespace HuckelAssignmentCert68
variable {n:ℕ}
def canonicalRows (l:Table (List ℤ)):Table (List ℤ):=
  l.map (fun p=>(canon p.1,p.2))
def negateRows (l:Table (List ℤ)):Table (List ℤ):=
  l.map (fun p=>(p.1,-p.2))
lemma eval_canonical (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (l:Table (List ℤ)):
    eval (fun w=>loss (vecPhase θ es w)) (canonicalRows l)=eval (fun w=>loss (vecPhase θ es w)) l:=by
  simp [canonicalRows,eval,List.map_map,Function.comp_def,canon_loss]
lemma eval_negate (f:List ℤ→ℝ) (l:Table (List ℤ)):
    eval f (negateRows l)= -eval f l:=by
  induction l with
  | nil=>simp [eval,negateRows]
  | cons p l ih=>
    change ((-p.2:ℤ):ℝ)*f p.1+eval f (negateRows l)= -((p.2:ℝ)*f p.1+eval f l)
    rw [ih];push_cast;ring
def residual (xs:Table (List ℤ)) (as:List (Allocation (List ℤ))):Table (List ℤ):=
  aggregate (xs++negateRows (canonicalRows (certificateRows as [])))
def validAlloc (m:ℕ) (a:Allocation (List ℤ)):Prop:=
  a.2.1.length=m∧a.2.2.1.length=m∧a.1=List.zipWith (·+·) a.2.1 a.2.2.1
instance decValidAlloc (m:ℕ) (a:Allocation (List ℤ)):Decidable (validAlloc m a):=by
  unfold validAlloc
  infer_instance
theorem verified_coeff (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (xs:Table (List ℤ))
    (as:List (Allocation (List ℤ))) (hA:∀ a∈as,validAlloc es.length a)
    (hR:∀ p∈residual xs as,0≤ p.2):
    0≤ eval (fun w=>loss (vecPhase θ es w)) xs:=by
  let z:=vecPhase θ es
  have hu:∀ w,‖z w‖=1:=vecPhase_unit θ es
  have h:=certificate_nonneg z hu as [] (by
    intro a ha
    obtain ⟨h1,h2,h3⟩:=hA a ha
    rw [h3]
    exact phase_add θ es a.2.1 a.2.2.1 h1 h2) (by simp)
  have hr:=residual_nonneg z hu (residual xs as) hR
  change 0≤ eval (fun w=>loss (vecPhase θ es w)) (residual xs as) at hr
  rw [residual,eval_aggregate,eval_append,eval_negate,eval_canonical] at hr
  change 0≤ eval (fun w=>loss (vecPhase θ es w)) (certificateRows as []) at h
  linarith
end HuckelAssignmentCert68
end

noncomputable section
open HuckelFastEnum69 HuckelFastSign69 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelThreeHex60
namespace HuckelFastCert69
variable {n:ℕ}
def fastRows (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):Table (List ℤ):=
  (fastAssignments opts k).map (fun xs=>(canon (exponents es xs),listSign xs*(-1)^(k/2)))
lemma fastRows_perm (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ)
    (hn:∀ i,(opts i).Nodup):List.Perm (fastRows opts es k) (coeffRows opts es k):=by
  unfold fastRows coeffRows
  have he:(fastAssignments opts k).map (fun xs=>(canon (exponents es xs),listSign xs*(-1)^(k/2)))=
      (fastAssignments opts k).map (fun xs=>(canon (exponents es xs),intcoeff opts xs)):=by
    apply List.map_congr_left
    intro xs hx
    unfold fastAssignments at hx
    obtain ⟨hx,hm⟩:=List.mem_filter.mp hx
    obtain ⟨hv,_,_⟩:=(mem_fast _ _ _ _ _).mp hx
    have hl:xs.length=n:=by simpa [rows] using valid_length _ _ _ hv
    have hk:moved (rows n opts) xs=k:=of_decide_eq_true hm
    rw [listSign_eq_intsign xs hl,intcoeff,hk]
  rw [he]
  exact (assignments_perm opts k hn).map _
theorem eval_fast (f:List ℤ→ℝ) (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ)
    (hn:∀ i,(opts i).Nodup):eval f (fastRows opts es k)=eval f (coeffRows opts es k):=by
  unfold eval
  exact ((fastRows_perm opts es k hn).map _).sum_eq
theorem verified_fast_coeff (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (opts:Fin n→List (Fin n)) (k:ℕ)
    (hn:∀ i,(opts i).Nodup) (as:List (Allocation (List ℤ)))
    (hA:∀ a∈as,validAlloc es.length a) (hR:∀ p∈residual (fastRows opts es k) as,0≤ p.2):
    0≤ eval (fun w=>loss (vecPhase θ es w)) (coeffRows opts es k):=by
  rw [←eval_fast _ _ _ _ hn]
  exact verified_coeff θ es _ as hA hR
end HuckelFastCert69
end

noncomputable section
open HuckelFastEnum69 HuckelFastSign69 HuckelFastCert69 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelThreeHex60
namespace HuckelBitEnum70
variable {n:ℕ}
def mask : List (Fin n)→ℕ
  | []=>0
  | x::xs=>(2^x.val) ||| mask xs
lemma mask_bit (xs:List (Fin n)) (j:ℕ):
    (mask xs).testBit j=xs.any (fun x=>decide (x.val=j)):=by
  induction xs with
  | nil=>simp [mask]
  | cons x xs ih=>simp [mask,Nat.testBit_two_pow,ih]
lemma mask_mem (xs:List (Fin n)) (x:Fin n):
    (mask xs).testBit x.val=decide (x∈xs):=by
  rw [mask_bit]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨y,hy,h⟩
    exact (Fin.ext h : y=x) ▸ hy
  · intro hx;exact ⟨x,hx,rfl⟩
lemma mask_zero (xs:List (Fin n)):mask xs=0↔xs=[]:=by
  cases xs with
  | nil=>simp [mask]
  | cons x xs=>
    constructor
    · intro h
      have hb:=congrArg (fun a:ℕ=>a.testBit x.val) h
      rw [mask_mem] at hb
      simp at hb
    · simp
lemma mask_subset (xs ys:List (Fin n)):
    mask xs &&& mask ys=mask xs ↔ ∀ x∈xs,x∈ys:=by
  constructor
  · intro h x hx
    have hb:=congrArg (fun a:ℕ=>a.testBit x.val) h
    simp [Nat.testBit_and,mask_mem,hx] at hb
    exact hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hb:(mask xs).testBit j
    · simp
    · have ha:xs.any (fun x=>decide (x.val=j))=true:=by rwa [←mask_bit]
      obtain ⟨x,hx,hj⟩:=List.any_eq_true.mp ha
      have hby:ys.any (fun x=>decide (x.val=j))=true:=List.any_eq_true.mpr ⟨x,h x hx,hj⟩
      rw [←mask_bit] at hby
      simp [hby]
lemma covers_mask (rs:List (Row (Fin n))) (req:List (Fin n)):
    covers rs req=true ↔ mask req &&& mask (rs.flatMap Prod.snd)=mask req:=by
  simp [covers,List.all_eq_true,mask_subset]
def clear (m:ℕ) (x:Fin n):ℕ:=m ^^^ (m &&& 2^x.val)
lemma mask_clear (xs:List (Fin n)) (x:Fin n):
    clear (mask xs) x=mask (xs.filter (·≠x)):=by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [clear,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow,mask_bit,mask_bit]
  by_cases hx:x.val=j
  · simp only [hx,decide_true,Bool.and_true,Bool.xor_self ]
    symm
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨y,hy,hyj⟩:=List.any_eq_true.mp h
    obtain ⟨_,hne⟩:=List.mem_filter.mp hy
    exact (of_decide_eq_true hne) (Fin.ext ((of_decide_eq_true hyj).trans hx.symm))
  · simp only [hx,decide_false,Bool.and_false,Bool.xor_false]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      obtain ⟨y,hy,hyj⟩:=List.any_eq_true.mp h
      have hne:y≠x:=fun e=>hx ((congrArg Fin.val e).symm.trans (of_decide_eq_true hyj))
      exact List.any_eq_true.mpr ⟨y,List.mem_filter.mpr ⟨hy,decide_eq_true hne⟩,hyj⟩
    · intro h
      obtain ⟨y,hy,hyj⟩:=List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨y,(List.mem_filter.mp hy).1,hyj⟩
def decorate : List (Row (Fin n))→List (Row (Fin n)×ℕ)
  | []=>[]
  | r::rs=>(r,mask ((r::rs).flatMap Prod.snd))::decorate rs
@[simp] lemma decorate_len (rs:List (Row (Fin n))):(decorate rs).length=rs.length:=by
  induction rs <;> simp [decorate, *]
def bitEnum : List (Row (Fin n)×ℕ)→ℕ→ℕ→ℕ→List (List (Fin n))
  | [],_,req,k=>if k=0∧req=0 then [[]] else []
  | ((i,o),suffix)::rs,used,req,k=>
    if k>rs.length+1 ∨ req &&& suffix≠req then []
    else (o.filter (fun x=>!(used.testBit x.val))).flatMap (fun x=>
      (bitEnum rs (2^x.val ||| used) (clear req x) (k-changeCost i x)).map (List.cons x))
theorem bitEnum_eq (rs:List (Row (Fin n))) (used req:List (Fin n)) (k:ℕ):
    bitEnum (decorate rs) (mask used) (mask req) k=fastEnum rs used req k:=by
  induction rs generalizing used req k with
  | nil=>simp [decorate,bitEnum,fastEnum,mask_zero]
  | cons r rs ih=>
    rcases r with ⟨i,o⟩
    have hc:(mask req &&& mask (((i,o)::rs).flatMap Prod.snd)≠mask req) ↔ covers ((i,o)::rs) req=false:=by
      have hh:=covers_mask ((i,o)::rs) req
      cases hb:covers ((i,o)::rs) req <;> simp_all
    simp only [decorate,bitEnum,fastEnum,decorate_len,hc,mask_mem,decide_not]
    congr 1
    congr 1
    funext x
    rw [mask_clear,←mask,ih]
    simp only [decide_not]
def bitAssignments (opts:Fin n→List (Fin n)) (k:ℕ):List (List (Fin n)):=
  (bitEnum (decorate (rows n opts)) 0 (mask (List.finRange n)) k).filter (fun xs=>moved (rows n opts) xs=k)
theorem bitAssignments_eq (opts:Fin n→List (Fin n)) (k:ℕ):bitAssignments opts k=fastAssignments opts k:=by
  unfold bitAssignments fastAssignments
  rw [show (0:ℕ)=mask ([]:List (Fin n)) by rfl,bitEnum_eq]
def bitRows (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):Table (List ℤ):=
  (bitAssignments opts k).map (fun xs=>(canon (exponents es xs),listSign xs*(-1)^(k/2)))
theorem bitRows_eq (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):
    bitRows opts es k=fastRows opts es k:=by unfold bitRows fastRows;rw [bitAssignments_eq]
theorem verified_bit_coeff (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (opts:Fin n→List (Fin n)) (k:ℕ)
    (hn:∀ i,(opts i).Nodup) (as:List (Allocation (List ℤ)))
    (hA:∀ a∈as,validAlloc es.length a) (hR:∀ p∈residual (bitRows opts es k) as,0≤ p.2):
    0≤ eval (fun w=>loss (vecPhase θ es w)) (coeffRows opts es k):=by
  rw [bitRows_eq] at hR
  exact verified_fast_coeff θ es opts k hn as hA hR
end HuckelBitEnum70
end

section
open HuckelFastSign69
namespace HuckelIncrementalSign72
variable {A:Type*} [LT A] [DecidableLT A]
def crossSign (xs ys:List A):ℤ:=(xs.map (fun x=>(ys.map (fun y=>if x<y then (1:ℤ) else -1)).prod)).prod
lemma cross_cons (x:A) (xs ys:List A):
    crossSign (x::xs) ys=(ys.map (fun y=>if x<y then (1:ℤ) else -1)).prod*crossSign xs ys:=by
  rfl
lemma listSign_append (xs ys:List A):listSign (xs++ys)=listSign xs*listSign ys*crossSign xs ys:=by
  induction xs with
  | nil=>simp [listSign,crossSign]
  | cons x xs ih=>
    simp only [List.cons_append,listSign,List.map_append,List.prod_append,ih,cross_cons]
    ring
lemma cross_single (xs:List A) (y:A):
    crossSign xs [y]=(xs.map (fun x=>if x<y then (1:ℤ) else -1)).prod:=by
  unfold crossSign
  congr 1
  apply List.map_congr_left
  intro x hx
  simp
lemma append_single_sign (xs:List A) (y:A):
    listSign (xs++[y])=listSign xs*(xs.map (fun x=>if x<y then (1:ℤ) else -1)).prod:=by
  rw [listSign_append,cross_single]
  simp [listSign]
end HuckelIncrementalSign72
end

section
open HuckelBitEnum70 HuckelFastEnum69 HuckelAssignmentEnum68 HuckelFastSign69 HuckelIncrementalSign72
namespace HuckelWeightedEnum72
variable {n:ℕ}
def rowWeight (w:Fin n→Fin n→ℤ) : List (Row (Fin n))→List (Fin n)→ℤ
  | (i,_)::rs,x::xs=>w i x+rowWeight w rs xs
  | _,_=>0
def weightedEnum (w:Fin n→Fin n→ℤ) : List (Row (Fin n)×ℕ)→ℕ→ℕ→ℕ→List (Fin n)→ℕ→ℤ→ℤ→List (ℕ×ℤ×ℤ)
  | [],_,req,k,_,m,v,s=>if k=0∧req=0 then [(m,v,s)] else []
  | ((i,o),suffix)::rs,used,req,k,pre,m,v,s=>
    if k>rs.length+1∨req &&& suffix≠req then []
    else (o.filter (fun x=>!(used.testBit x.val))).flatMap (fun x=>
      weightedEnum w rs (2^x.val ||| used) (clear req x) (k-changeCost i x) (pre++[x])
        (m+changeCost i x) (v+w i x) (s*(pre.map (fun y=>if y<x then (1:ℤ) else -1)).prod))
lemma weightedEnum_eq (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ))
    (used req k:ℕ) (pre:List (Fin n)) (m:ℕ) (v:ℤ):
    weightedEnum w rs used req k pre m v (listSign pre)=
      (bitEnum rs used req k).map (fun xs=>(m+moved (rs.map Prod.fst) xs,v+rowWeight w (rs.map Prod.fst) xs,listSign (pre++xs))):=by
  induction rs generalizing used req k pre m v with
  | nil=>by_cases h:k=0∧req=0 <;> simp [weightedEnum,bitEnum,h,moved,rowWeight]
  | cons r rs ih=>
    rcases r with ⟨⟨i,o⟩,suffix⟩
    by_cases h:k>rs.length+1∨req &&& suffix≠req
    · simp [weightedEnum,bitEnum,h]
    · simp only [weightedEnum,bitEnum,h,if_false,List.map_flatMap]
      congr 1
      funext x
      rw [←append_single_sign,ih,List.map_map]
      apply List.map_congr_left
      intro xs hx
      simp [moved,rowWeight,List.append_assoc,add_assoc,Function.comp_def]
end HuckelWeightedEnum72
end

section
open HuckelGramFixed73 HuckelWeightedEnum72 HuckelIncrementalSign72 HuckelBitEnum70 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelFastSign69
namespace HuckelGramEnum74
variable {n:ℕ}
def diagWeights (d:Fin n→ℕ) (rs:List (Row (Fin n))) (xs:List (Fin n)):List ℕ:=
  (rs.zip xs).filterMap (fun p=>if p.1.1=p.2 then some (d p.1.1) else none)
def gramEnum (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ):List (Row (Fin n)×ℕ)→ℕ→ℕ→
    List (Fin n)→ℕ→ℤ→ℤ→List ℕ→List (ℕ×ℤ×ℤ×List ℕ)
  | [],_,req,_,m,v,s,ds=>if req=0 then [(m,v,s,ds)] else []
  | ((i,o),suffix)::rs,used,req,pre,m,v,s,ds=>
    if req &&& suffix≠req then []
    else (o.filter (fun x=>!(used.testBit x.val))).flatMap (fun x=>
      gramEnum d w rs (2^x.val ||| used) (clear req x) (pre++[x])
        (m+changeCost i x) (v+w i x) (s*(pre.map (fun y=>if y<x then (1:ℤ) else -1)).prod)
        (ds++if i=x then [d i] else []))
theorem gramEnum_eq (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ))
    (used req:ℕ) (pre:List (Fin n)) (m:ℕ) (v:ℤ) (ds:List ℕ):
    gramEnum d w rs used req pre m v (listSign pre) ds=
      (bitEnum rs used req 0).map (fun xs=>(m+moved (rs.map Prod.fst) xs,v+rowWeight w (rs.map Prod.fst) xs,listSign (pre++xs),ds++diagWeights d (rs.map Prod.fst) xs)):=by
  induction rs generalizing used req pre m v ds with
  | nil=>by_cases h:req=0 <;> simp [gramEnum,bitEnum,h,moved,rowWeight,diagWeights]
  | cons q rs ih=>
    rcases q with ⟨⟨i,o⟩,suffix⟩
    by_cases h:req &&& suffix≠req
    · simp [gramEnum,bitEnum,h]
    · simp only [gramEnum,bitEnum,h,if_false,List.map_flatMap,zero_tsub,Nat.not_lt_zero,false_or]
      congr 1
      funext x
      rw [←append_single_sign,ih,List.map_map]
      apply List.map_congr_left
      intro xs hx
      by_cases he:i=x <;> simp [moved,rowWeight,diagWeights,he,List.append_assoc,add_assoc,Function.comp_def]
end HuckelGramEnum74
end

noncomputable section
open scoped BigOperators
open Equiv HuckelGramLoss73 HuckelGramFixed73 HuckelFastSign69 HuckelAssignmentTable68 HuckelAssignmentPerm68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelVectorCertificate68 HuckelThreeHex60 HuckelFourier61 HuckelCycleDet59
namespace HuckelGramVector73
variable {n r:ℕ}
local instance (p:Prop):Decidable p:=Classical.propDecidable p
def sumVec (m:ℕ):List (List ℤ)→List ℤ
  | []=>List.replicate m 0
  | x::xs=>List.zipWith (·+·) x (sumVec m xs)
lemma sumVec_length (m:ℕ) (xs:List (List ℤ)) (h:∀ x∈xs,x.length=m):(sumVec m xs).length=m:=by
  induction xs with
  | nil=>simp [sumVec]
  | cons x xs ih=>simp [sumVec,h x (by simp),ih (fun z hz=>h z (by simp [hz]))]
lemma zeroAngle (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)):
    vecAngle θ es (List.replicate es.length 0)=0:=by
  induction es with
  | nil=>simp [vecAngle]
  | cons e es ih=>
    simp only [List.length_cons,List.replicate_succ,vecAngle,List.zip_cons_cons,List.map_cons,List.sum_cons,Int.cast_zero,zero_mul,zero_add]
    exact ih
lemma phase_sumVec (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (xs:List (List ℤ))
    (h:∀ x∈xs,x.length=es.length):vecPhase θ es (sumVec es.length xs)=(xs.map (vecPhase θ es)).prod:=by
  induction xs with
  | nil=>change Complex.exp (Complex.I*vecAngle θ es (List.replicate es.length 0))=1;simp [zeroAngle]
  | cons x xs ih=>
    rw [sumVec,phase_add θ es _ _ (h x (by simp)) (sumVec_length _ _ (fun a ha=>h a (by simp [ha]))),ih (fun a ha=>h a (by simp [ha]))]
    rfl
def rowVector (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (xs:List (Fin r)):List ℤ:=
  sumVec es.length ((List.finRange r).map (fun i=>w i (readAt xs i)))
lemma rowVector_phase (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (z:Fin r→Fin r→ℂ)
    (hz:∀ i j,z j i=vecPhase θ es (w i j)) (hdiag:∀ i,z i i=1) (σ:Perm (Fin r)):
    vecPhase θ es (rowVector es w (seq σ))=monomial z σ:=by
  unfold rowVector monomial
  rw [phase_sumVec θ es _ (by intro v hv;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hv;exact hw _ _)]
  simp only [List.map_map,Function.comp_def,readAt_seq,←hz]
  rw [←List.prod_toFinset _ (List.nodup_finRange r),List.toFinset_finRange]
  symm
  apply Finset.prod_subset (Finset.subset_univ σ.support)
  intro i _ hi
  rw [Perm.notMem_support.mp hi,hdiag]
def rowsFor (opts:Fin r→List (Fin r)) (d:Fin r→ℕ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k m:ℕ):Table (List ℤ):=
  (assignments opts m).map (fun xs=>(canon (rowVector es w xs),intsign xs*(listFixedCoeff d xs m k:ℤ)))
def gramRows (opts:Fin r→List (Fin r)) (d:Fin r→ℕ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k:ℕ):Table (List ℤ):=
  (List.range (r+1)).flatMap (rowsFor opts d es w k)
lemma eval_rowsFor (A:Fin r→Fin r→Prop) (opts:Fin r→List (Fin r))
    (hopts:∀ i j,j∈opts i↔j=i∨A j i) (hn:∀ i,(opts i).Nodup)
    (d:Fin r→ℕ) (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (z:Fin r→Fin r→ℂ)
    (hz:∀ i j,z j i=vecPhase θ es (w i j)) (hdiag:∀ i,z i i=1) (k m:ℕ):
    eval (fun v=>loss (vecPhase θ es v)) (rowsFor opts d es w k m)=
    ∑ σ∈Finset.univ.filter (fun σ:Perm (Fin r)=>good A σ∧σ.support.card=m),
      pSign σ*fixedCoeff (fun i=>(d i:ℝ)) σ k*loss (monomial z σ):=by
  classical
  have hperm (σ:Perm (Fin r)):good A σ↔permitted opts σ:=by
    unfold good permitted
    simp only [hopts]
    exact ⟨fun h i=>(eq_or_ne (σ i) i).elim Or.inl (fun hne=>Or.inr (h i hne)),fun h i hne=>(h i).resolve_left hne⟩
  unfold rowsFor eval
  rw [List.map_map,←sum_assignments opts hn m]
  apply Finset.sum_congr
  · ext σ;simp [hperm]
  · intro σ hσ
    have hm:σ.support.card=m:=(Finset.mem_filter.mp hσ).2.2
    simp only [Function.comp_def]
    rw [←hm,intsign_seq]
    push_cast
    rw [listFixedCoeff_eq,canon_loss,rowVector_phase θ es w hw z hz hdiag σ]
    unfold pSign
    push_cast
    ring
lemma eval_flatRange (f:List ℤ→ℝ) (g:ℕ→Table (List ℤ)) (m:ℕ):
    eval f ((List.range m).flatMap g)=∑ k∈Finset.range m,eval f (g k):=by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [List.range_succ,List.flatMap_append,eval_append,ih,Finset.sum_range_succ];simp [eval]
theorem eval_gramRows (A:Fin r→Fin r→Prop) (opts:Fin r→List (Fin r))
    (hopts:∀ i j,j∈opts i↔j=i∨A j i) (hn:∀ i,(opts i).Nodup)
    (d:Fin r→ℕ) (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (z:Fin r→Fin r→ℂ)
    (hz:∀ i j,z j i=vecPhase θ es (w i j)) (hdiag:∀ i,z i i=1) (k:ℕ):
    eval (fun v=>loss (vecPhase θ es v)) (gramRows opts d es w k)=lossCoeff A (fun i=>(d i:ℝ)) z k:=by
  classical
  rw [gramRows,eval_flatRange]
  simp_rw [eval_rowsFor A opts hopts hn d θ es w hw z hz hdiag]
  unfold lossCoeff
  let S:=Finset.univ.filter (good A)
  have hm:∀ σ∈S,σ.support.card∈Finset.range (r+1):=by
    intro σ _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ σ.support))
  rw [←Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  ext σ
  simp [S,and_assoc]
end HuckelGramVector73
end

noncomputable section
open scoped BigOperators
open Equiv HuckelGramLoss73 HuckelGramFixed73 HuckelGramVector73 HuckelFastSign69 HuckelFastEnum69 HuckelBitEnum70 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelThreeHex60 HuckelFourier61 HuckelCycleDet59
namespace HuckelGramAllRows73
variable {n r:ℕ}
def allAssignments (opts:Fin r→List (Fin r)):List (List (Fin r)):=fastEnum (rows r opts) [] (List.finRange r) 0
lemma allAssignments_perm (opts:Fin r→List (Fin r)) (hn:∀ i,(opts i).Nodup):
    List.Perm (allAssignments opts) (enumeration (rows r opts) ∅ 0):=by
  have hr:∀ p∈rows r opts,p.2.Nodup:=by
    intro p hp
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
    exact hn i
  unfold allAssignments
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact fast_nodup _ _ _ _ hr
  · exact enum_nodup _ _ _ hr
  ext xs
  simp only [List.mem_toFinset,mem_fast,mem_enum,List.toFinset_nil]
  constructor
  · rintro ⟨h,hk,_⟩;exact ⟨h,hk⟩
  · rintro ⟨h,hk⟩;exact ⟨h,hk,fun x hx=>valid_all opts xs h x⟩
def allRows (opts:Fin r→List (Fin r)) (d:Fin r→ℕ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k:ℕ):Table (List ℤ):=
  (allAssignments opts).map (fun xs=>(canon (rowVector es w xs),listSign xs*(listFixedCoeff d xs (moved (rows r opts) xs) k:ℤ)))
lemma allRows_intsign (opts:Fin r→List (Fin r)) (d:Fin r→ℕ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k:ℕ):
    allRows opts d es w k=(allAssignments opts).map (fun xs=>(canon (rowVector es w xs),intsign xs*(listFixedCoeff d xs (moved (rows r opts) xs) k:ℤ))):=by
  unfold allRows
  apply List.map_congr_left
  intro xs hx
  obtain ⟨hv,_,_⟩:=(mem_fast _ _ _ _ _).mp hx
  have hl:xs.length=r:=by simpa [rows] using valid_length _ _ _ hv
  rw [listSign_eq_intsign _ hl]
theorem eval_allRows (A:Fin r→Fin r→Prop) (opts:Fin r→List (Fin r))
    (hopts:∀ i j,j∈opts i↔j=i∨A j i) (hn:∀ i,(opts i).Nodup)
    (d:Fin r→ℕ) (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (z:Fin r→Fin r→ℂ)
    (hz:∀ i j,z j i=vecPhase θ es (w i j)) (hdiag:∀ i,z i i=1) (k:ℕ):
    eval (fun v=>loss (vecPhase θ es v)) (allRows opts d es w k)=lossCoeff A (fun i=>(d i:ℝ)) z k:=by
  classical
  have hperm (σ:Perm (Fin r)):good A σ↔permitted opts σ:=by
    unfold good permitted
    simp only [hopts]
    exact ⟨fun h i=>(eq_or_ne (σ i) i).elim Or.inl (fun hne=>Or.inr (h i hne)),fun h i hne=>(h i).resolve_left hne⟩
  rw [allRows_intsign]
  unfold eval
  have hP:=((allAssignments_perm opts hn).map fun xs=>(canon (rowVector es w xs),intsign xs*(listFixedCoeff d xs (moved (rows r opts) xs) k:ℤ))).map
    (fun p:List ℤ×ℤ=>(p.2:ℝ)*loss (vecPhase θ es p.1))
  rw [hP.sum_eq,List.map_map,←enum_sum opts 0 hn]
  unfold lossCoeff
  apply Finset.sum_congr
  · ext σ;simp [hperm]
  · intro σ hσ
    simp only [Function.comp_def]
    rw [intsign_seq,moved_seq]
    push_cast
    rw [listFixedCoeff_eq,canon_loss,rowVector_phase θ es w hw z hz hdiag σ]
    unfold pSign
    push_cast
    ring
theorem verified_gramRows (A:Fin r→Fin r→Prop) (opts:Fin r→List (Fin r))
    (hopts:∀ i j,j∈opts i↔j=i∨A j i) (hn:∀ i,(opts i).Nodup)
    (d:Fin r→ℕ) (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (z:Fin r→Fin r→ℂ)
    (hz:∀ i j,z j i=vecPhase θ es (w i j)) (hdiag:∀ i,z i i=1) (k:ℕ)
    (as:List (Allocation (List ℤ))) (hA:∀ a∈as,validAlloc es.length a)
    (hR:∀ p∈residual (aggregate (allRows opts d es w k)) as,0≤ p.2):
    0≤ lossCoeff A (fun i=>(d i:ℝ)) z k:=by
  rw [←eval_allRows A opts hopts hn d θ es w hw z hz hdiag k,←eval_aggregate]
  exact verified_coeff θ es _ as hA hR
end HuckelGramAllRows73
end

noncomputable section
open HuckelBitEnum70 HuckelFastEnum69 HuckelFastSign69 HuckelFastCert69 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelThreeHex60
namespace HuckelPackedRows70
def pack : List ℤ→ℕ
  | []=>0
  | x::xs=>(x+1).toNat+3*pack xs
def unpack : ℕ→ℕ→List ℤ
  | 0,_=>[]
  | m+1,b=>(Int.ofNat (b%3)-1)::unpack m (b/3)
lemma unpack_pack (xs:List ℤ) (h:∀ x∈xs,-1≤ x∧x≤1):unpack xs.length (pack xs)=xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:((x+1).toNat:ℤ)=x+1:=Int.toNat_of_nonneg (by omega)
    have hlt:(x+1).toNat<3:=by omega
    have hmod:((x+1).toNat+3*pack xs)%3=(x+1).toNat:=by omega
    have hdiv:((x+1).toNat+3*pack xs)/3=pack xs:=by omega
    simp only [List.length_cons,pack,unpack,hmod,hdiv]
    rw [ih (fun z hz=>h z (by simp [hz]))]
    congr 1
    change ((x+1).toNat:ℤ)-1=x
    rw [ht]
    ring
variable {n:ℕ}
lemma exponent_bound (es:List (Fin n×Fin n)) (xs:List (Fin n)) :
    ∀ x∈exponents es xs,-1≤ x∧x≤1:=by
  intro x hx
  unfold exponents at hx
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp hx
  split_ifs <;> omega
lemma canon_bound (xs:List ℤ) (h:∀ x∈xs,-1≤ x∧x≤1):
    ∀ x∈canon xs,-1≤ x∧x≤1:=by
  unfold canon
  split_ifs
  · exact h
  · intro x hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    have :=h y hy
    omega
lemma canon_len (xs:List ℤ):(canon xs).length=xs.length:=by
  unfold canon
  split_ifs <;> simp
lemma bitRows_valid (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ)
    (p:List ℤ×ℤ) (hp:p∈bitRows opts es k):p.1.length=es.length∧∀ x∈p.1,-1≤ x∧x≤1:=by
  unfold bitRows at hp
  obtain ⟨xs,hxs,rfl⟩:=List.mem_map.mp hp
  exact ⟨by simp [canon_len,exponents],canon_bound _ (exponent_bound es xs)⟩
def packedRows (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):Table ℕ:=
  (bitRows opts es k).map (fun p=>(pack p.1,p.2))
def decodedRows (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):Table (List ℤ):=
  (aggregate (packedRows opts es k)).map (fun p=>(unpack es.length p.1,p.2))
theorem eval_decoded (f:List ℤ→ℝ) (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):
    eval f (decodedRows opts es k)=eval f (bitRows opts es k):=by
  have h1:eval f (decodedRows opts es k)=eval (fun b=>f (unpack es.length b)) (aggregate (packedRows opts es k)):=by
    simp [decodedRows,eval,List.map_map,Function.comp_def]
  rw [h1,eval_aggregate]
  unfold packedRows eval
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hv:=bitRows_valid opts es k p hp
  have hu:unpack es.length (pack p.1)=p.1:=by rw [←hv.1,unpack_pack _ hv.2]
  simp [Function.comp_def,hu]
theorem verified_packed (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (opts:Fin n→List (Fin n)) (k:ℕ)
    (hn:∀ i,(opts i).Nodup) (as:List (Allocation (List ℤ)))
    (hA:∀ a∈as,validAlloc es.length a) (hR:∀ p∈residual (decodedRows opts es k) as,0≤ p.2):
    0≤ eval (fun w=>loss (vecPhase θ es w)) (coeffRows opts es k):=by
  rw [←eval_fast _ _ _ _ hn,←bitRows_eq,←eval_decoded]
  exact verified_coeff θ es _ as hA hR
end HuckelPackedRows70
end

section
open scoped BigOperators
open HuckelWeightedEnum72 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelPackedRows70
namespace HuckelEdgeWeight72
variable {n:ℕ}
def signedPack : List ℤ→ℤ
  | []=>0
  | x::xs=>x+3*signedPack xs
def edgeWeight : List (Fin n×Fin n)→Fin n→Fin n→ℤ
  | [],_,_=>0
  | (u,v)::es,i,j=>(if i=v∧j=u then 1 else 0)-(if i=u∧j=v then 1 else 0)+3*edgeWeight es i j
lemma rowWeight_sum (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n))) (xs:List (Fin n)) (hl:xs.length=rs.length):
    rowWeight w rs xs=∑ i:Fin rs.length,w rs[i.val].1 (xs[i.val]'(hl.symm ▸ i.isLt)):=by
  induction rs generalizing xs with
  | nil=>simp [rowWeight]
  | cons row rs ih=>
    rcases row with ⟨a,opts⟩
    cases xs with
    | nil=>simp at hl
    | cons x xs=>
      have hlen:xs.length=rs.length:=by simpa using hl
      rw [rowWeight,ih xs hlen]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      rfl
lemma rowWeight_fin (w:Fin n→Fin n→ℤ) (opts:Fin n→List (Fin n)) (xs:List (Fin n)) (hl:xs.length=n):
    rowWeight w (rows n opts) xs=∑ i:Fin n,w i (readAt xs i):=by
  have hlen:xs.length=(rows n opts).length:=by simp [rows,hl]
  rw [rowWeight_sum _ _ _ hlen]
  have hh:(rows n opts).length=n:=by simp [rows]
  apply Fintype.sum_equiv (finCongr hh)
  intro i
  have hi:i.val<xs.length:=hlen.symm ▸ i.isLt
  simp [rows,finCongr,readAt]
  change w (Fin.cast hh i) xs[i.val] = w (Fin.cast hh i) (xs[i.val]?.getD (Fin.cast hh i))
  simp [List.getElem?_eq_getElem hi]
lemma signedPack_exponents (es:List (Fin n×Fin n)) (xs:List (Fin n)):
    signedPack (exponents es xs)=∑ i:Fin n,edgeWeight es i (readAt xs i):=by
  induction es with
  | nil=>simp [exponents,signedPack,edgeWeight]
  | cons e es ih=>
    rcases e with ⟨u,v⟩
    change (if readAt xs v=u then 1 else 0)-(if readAt xs u=v then 1 else 0)+3*signedPack (exponents es xs)=_
    rw [ih]
    simp only [edgeWeight,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
    simp only [ite_and]
    simp
lemma weight_exponents (es:List (Fin n×Fin n)) (opts:Fin n→List (Fin n)) (xs:List (Fin n)) (hl:xs.length=n):
    rowWeight (edgeWeight es) (rows n opts) xs=signedPack (exponents es xs):=by
  rw [rowWeight_fin _ _ _ hl, signedPack_exponents]
def offset : ℕ→ℕ
  | 0=>0
  | m+1=>1+3*offset m
lemma signed_offset_pack (xs:List ℤ) (h:∀ x∈xs,-1≤ x∧x≤1):
    (pack xs:ℤ)=signedPack xs+(offset xs.length:ℤ):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:((x+1).toNat:ℤ)=x+1:=Int.toNat_of_nonneg (by omega)
    simp only [pack,signedPack,List.length_cons,offset,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    push_cast
    rw [ht,ih (fun z hz=>h z (by simp [hz]))]
    ring
lemma signedPack_neg (xs:List ℤ):signedPack (xs.map Neg.neg)= -signedPack xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,signedPack,ih];ring
lemma unpack_signed (xs:List ℤ) (h:∀ x∈xs,-1≤ x∧x≤1):
    unpack xs.length (offset xs.length+(signedPack xs).natAbs)=
      (if 0 ≤ signedPack xs then xs else xs.map Neg.neg):=by
  by_cases he:0 ≤ signedPack xs
  · rw [if_pos he]
    have hh:=signed_offset_pack xs h
    have hc:((signedPack xs).natAbs:ℤ)=signedPack xs:=Int.natAbs_of_nonneg he
    have hp:offset xs.length+(signedPack xs).natAbs=pack xs:=by omega
    rw [hp]
    exact unpack_pack xs h
  · rw [if_neg he]
    have hn:∀ x∈xs.map Neg.neg,-1≤ x∧x≤1:=by
      intro x hx
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
      have :=h a ha
      omega
    have hh:=signed_offset_pack (xs.map Neg.neg) hn
    rw [signedPack_neg,List.length_map] at hh
    have hc:((signedPack xs).natAbs:ℤ)= -signedPack xs:=Int.ofNat_natAbs_of_nonpos (by omega)
    have hp:offset xs.length+(signedPack xs).natAbs=pack (xs.map Neg.neg):=by omega
    rw [hp]
    simpa using unpack_pack (xs.map Neg.neg) hn
end HuckelEdgeWeight72
end

noncomputable section
open HuckelEdgeWeight72 HuckelWeightedEnum72 HuckelIncrementalSign72 HuckelBitEnum70 HuckelPackedRows70 HuckelFastEnum69 HuckelFastSign69 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelThreeHex60 HuckelFastCert69
namespace HuckelDirectRows72
variable {n:ℕ}
def directRows (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):Table ℕ:=
  aggregate (((weightedEnum (edgeWeight es) (decorate (rows n opts)) 0 (mask (List.finRange n)) k [] 0 0 1).filter (fun p=>p.1=k)).map
    (fun p=>(p.2.1.natAbs,p.2.2*(-1)^(k/2))))
def directDecoded (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):Table (List ℤ):=
  (directRows opts es k).map (fun p=>(canon (unpack es.length (offset es.length+p.1)),p.2))
lemma decorate_rows (rs:List (Row (Fin n))):(decorate rs).map Prod.fst=rs:=by
  induction rs <;> simp [decorate, *]
lemma full_length (opts:Fin n→List (Fin n)) (k:ℕ) (xs:List (Fin n))
    (hx:xs∈bitAssignments opts k):xs.length=n:=by
  rw [bitAssignments_eq,fastAssignments] at hx
  have h:valid (rows n opts) ∅ xs:=((mem_fast _ _ _ _ _).mp (List.mem_filter.mp hx).1).1
  simpa [rows] using valid_length _ _ _ h
lemma directRows_eq (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):
    directRows opts es k=aggregate ((bitAssignments opts k).map (fun xs=>((signedPack (exponents es xs)).natAbs,listSign xs*(-1)^(k/2)))):=by
  unfold directRows
  rw [show (1:ℤ)=listSign ([]:List (Fin n)) by rfl,weightedEnum_eq,decorate_rows]
  simp only [zero_add,List.nil_append,List.filter_map,List.map_map]
  congr 1
  change ((bitAssignments opts k).map (fun xs=>((rowWeight (edgeWeight es) (rows n opts) xs).natAbs,listSign xs*(-1)^(k/2))))=_
  apply List.map_congr_left
  intro xs hx
  rw [weight_exponents _ _ _ (full_length _ _ _ hx)]
  rfl
lemma eval_direct (θ:Fin n→Fin n→ℝ) (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):
    eval (fun w=>loss (vecPhase θ es w)) (directDecoded opts es k)=eval (fun w=>loss (vecPhase θ es w)) (bitRows opts es k):=by
  have h:eval (fun w=>loss (vecPhase θ es w)) (directDecoded opts es k)=
    eval (fun p=>loss (vecPhase θ es (unpack es.length (offset es.length+p)))) (directRows opts es k):=by
    simp [directDecoded,eval,List.map_map,Function.comp_def,canon_loss]
  rw [h,directRows_eq,eval_aggregate]
  unfold bitRows eval
  rw [List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro xs hx
  simp only [Function.comp_apply]
  have hv:∀ x∈exponents es xs,-1≤ x∧x≤1:=exponent_bound es xs
  have hl:(exponents es xs).length=es.length:=by simp [exponents]
  rw [←hl,unpack_signed _ hv,canon_loss]
  split_ifs <;> simp [HuckelVectorCertificate68.loss_neg]
theorem verified_direct (θ:Fin n→Fin n→ℝ) (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ)
    (hn:∀ i,(opts i).Nodup) (as:List (Allocation (List ℤ))) (hA:∀ a∈as,validAlloc es.length a)
    (hR:∀ p∈residual (directDecoded opts es k) as,0≤ p.2):
    0≤ eval (fun w=>loss (vecPhase θ es w)) (coeffRows opts es k):=by
  rw [←eval_fast _ _ _ _ hn,←bitRows_eq,←eval_direct]
  exact verified_coeff θ es _ as hA hR
end HuckelDirectRows72
end

noncomputable section
open scoped BigOperators
open HuckelGramEnum74 HuckelGramAllRows73 HuckelGramVector73 HuckelGramFixed73 HuckelGramLoss73 HuckelFastEnum69 HuckelBitEnum70 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelThreeHex60 HuckelFastSign69 HuckelWeightedEnum72
namespace HuckelGramPacked74
variable {n r:ℕ}
lemma signedPack_sumVec (rad m:ℕ) (xs:List (List ℤ)) (h:∀ x∈xs,x.length=m):
    HuckelWidePack74.signedPack rad (sumVec m xs)=(xs.map (HuckelWidePack74.signedPack rad)).sum:=by
  induction xs with
  | nil=>simp [sumVec,HuckelWidePack74.signedPack_zero]
  | cons x xs ih=>
    rw [sumVec,HuckelWidePack74.signedPack_add _ _ _ (by rw [h x (by simp),sumVec_length _ _ (fun y hy=>h y (by simp [hy]))]),ih (fun y hy=>h y (by simp [hy]))]
    rfl
lemma rowVector_code (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (opts:Fin r→List (Fin r)) (xs:List (Fin r)) (hl:xs.length=r):
    rowWeight (fun i j=>HuckelWidePack74.signedPack r (w i j)) (rows r opts) xs=
      HuckelWidePack74.signedPack r (rowVector es w xs):=by
  rw [HuckelEdgeWeight72.rowWeight_fin _ _ _ hl,rowVector,signedPack_sumVec _ _ _ (by
    intro v hv;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hv;exact hw _ _)]
  simp only [List.map_map,Function.comp_def]
  rw [←List.sum_toFinset _ (List.nodup_finRange r),List.toFinset_finRange]
lemma sumVec_bound (m:ℕ) (xs:List (List ℤ)) (hl:∀ x∈xs,x.length=m)
    (hb:∀ x∈xs,∀ z∈x,-1≤ z∧z≤1):∀ z∈sumVec m xs,-(xs.length:ℤ)≤ z∧z≤(xs.length:ℤ):=by
  induction xs with
  | nil=>
    intro z hz
    have hzero:z=0:=(List.mem_replicate.mp hz).2
    simp [hzero]
  | cons x xs ih=>
    intro z hz
    have hlen:=(hl x (by simp))
    have htail:=sumVec_length m xs (fun y hy=>hl y (by simp [hy]))
    have hmem:z∈List.zipWith (·+·) x (sumVec m xs):=hz
    obtain ⟨i,hi,hz'⟩:=List.mem_iff_getElem.mp hmem
    have h1:i<x.length:=by simpa [List.length_zipWith,hlen,htail] using hi
    have h2:i<(sumVec m xs).length:=by simpa [List.length_zipWith,hlen,htail] using hi
    have he:z=x[i]'h1+(sumVec m xs)[i]'h2:=by
      rw [←hz'];simp
    have hB:=hb x (by simp) x[i] (List.getElem_mem _)
    have hT:=ih (fun y hy=>hl y (by simp [hy])) (fun y hy=>hb y (by simp [hy])) (sumVec m xs)[i] (List.getElem_mem _)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    omega
lemma rowVector_bound (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (hb:∀ i j,∀ z∈w i j,-1≤ z∧z≤1) (xs:List (Fin r)):
    ∀ z∈rowVector es w xs,-(r:ℤ)≤ z∧z≤(r:ℤ):=by
  intro z hz
  have h:=sumVec_bound es.length ((List.finRange r).map (fun i=>w i (readAt xs i)))
    (by intro v hv;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hv;exact hw _ _)
    (by intro v hv;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hv;exact hb _ _) z hz
  simpa using h
lemma diagWeights_rows (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (xs:List (Fin r)) (hl:xs.length=r):
    diagWeights d (rows r opts) xs=(fixedList xs).map d:=by
  have hzip:(rows r opts).zip xs=(List.finRange r).map (fun i=>((i,opts i),readAt xs i)):=by
    apply List.ext_getElem
    · simp [rows,hl]
    · intro i h1 h2
      have hi:i<xs.length:=by simpa [rows,hl] using h1
      simp [rows,readAt,List.getElem?_eq_getElem hi]
  unfold diagWeights fixedList
  rw [hzip,List.filterMap_map]
  change List.filterMap (fun i=>if i=readAt xs i then some (d i) else none) (List.finRange r)=_
  induction List.finRange r with
  | nil=>rfl
  | cons i l ih=>
    by_cases h:i=readAt xs i
    · have h':readAt xs i=i:=h.symm
      have hdec:decide (readAt xs i=i)=true:=decide_eq_true h'
      simp [List.filterMap_cons,if_pos h,hdec,ih]
    · have h':readAt xs i≠i:=Ne.symm h
      have hdec:decide (readAt xs i=i)=false:=decide_eq_false h'
      simp [List.filterMap_cons,if_neg h,hdec,ih]
def raw (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ):List (ℕ×ℤ×ℤ×List ℕ):=
  gramEnum d (fun i j=>HuckelWidePack74.signedPack r (w i j)) (decorate (rows r opts)) 0 (mask (List.finRange r)) [] 0 0 1 []
def packRows (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k:ℕ):Table ℕ:=
  aggregate ((raw d opts es w).map (fun p=>(p.2.1.natAbs,p.2.2.1*((if p.1≤ k then eSym p.2.2.2 (k-p.1) else 0:ℕ):ℤ))))
def decoded (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k:ℕ):Table (List ℤ):=
  (packRows d opts es w k).map (fun p=>(canon (HuckelWidePack74.unpack r es.length (HuckelWidePack74.offset r es.length+p.1)),p.2))
lemma eval_packed (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (hb:∀ i j,∀ z∈w i j,-1≤ z∧z≤1)
    (θ:Fin n→Fin n→ℝ) (k:ℕ):eval (fun v=>loss (vecPhase θ es v)) (decoded d opts es w k)=
      eval (fun v=>loss (vecPhase θ es v)) (allRows opts d es w k):=by
  have he:eval (fun v=>loss (vecPhase θ es v)) (decoded d opts es w k)=
      eval (fun x=>loss (vecPhase θ es (HuckelWidePack74.unpack r es.length (HuckelWidePack74.offset r es.length+x)))) (packRows d opts es w k):=by
    simp [decoded,eval,List.map_map,Function.comp_def,canon_loss]
  rw [he,packRows,eval_aggregate,raw]
  have hbase:gramEnum d (fun i j=>HuckelWidePack74.signedPack r (w i j)) (decorate (rows r opts)) 0 (mask (List.finRange r)) [] 0 0 1 []=
    (allAssignments opts).map (fun xs=>(moved (rows r opts) xs,rowWeight (fun i j=>HuckelWidePack74.signedPack r (w i j)) (rows r opts) xs,listSign xs,diagWeights d (rows r opts) xs)):=by
    rw [show 0=mask ([]:List (Fin r)) by rfl]
    rw [show (1:ℤ)=listSign ([]:List (Fin r)) by rfl,gramEnum_eq,HuckelDirectRows72.decorate_rows,bitEnum_eq]
    simp [allAssignments,mask]
  rw [hbase];unfold allRows eval
  simp only [List.map_map,Function.comp_apply]
  congr 1
  apply List.map_congr_left
  intro xs hx
  simp only [Function.comp_apply]
  have hl:xs.length=r:=by
    obtain ⟨hv,_,_⟩:=(mem_fast _ _ _ _ _).mp hx
    simpa [rows] using valid_length _ _ _ hv
  rw [rowVector_code es w hw opts xs hl,diagWeights_rows d opts xs hl]
  have hlen:(rowVector es w xs).length=es.length:=sumVec_length _ _ (by intro v hv;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hv;exact hw _ _)
  rw [←hlen,HuckelWidePack74.unpack_signed _ _ (rowVector_bound es w hw hb xs),canon_loss]
  unfold listFixedCoeff
  split_ifs <;> simp [HuckelVectorCertificate68.loss_neg]
theorem verified_packedGram (A:Fin r→Fin r→Prop) (opts:Fin r→List (Fin r))
    (hopts:∀ i j,j∈opts i↔j=i∨A j i) (hn:∀ i,(opts i).Nodup)
    (d:Fin r→ℕ) (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (hb:∀ i j,∀ z∈w i j,-1≤ z∧z≤1) (z:Fin r→Fin r→ℂ)
    (hz:∀ i j,z j i=vecPhase θ es (w i j)) (hdiag:∀ i,z i i=1) (k:ℕ)
    (as:List (Allocation (List ℤ))) (hA:∀ a∈as,validAlloc es.length a)
    (hR:∀ p∈residual (decoded d opts es w k) as,0≤ p.2):
    0≤ lossCoeff A (fun i=>(d i:ℝ)) z k:=by
  rw [←eval_allRows A opts hopts hn d θ es w hw z hz hdiag k,←eval_packed d opts es w hw hb θ k]
  exact verified_coeff θ es _ as hA hR
end HuckelGramPacked74
end

noncomputable section
open HuckelGramPacked74 HuckelGramFixed73 HuckelAssignmentTable68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelThreeHex60
open HuckelGramPolyBase77 HuckelGramPolyAgg77
namespace HuckelGramPolyPacked77
variable {n r:ℕ}
lemma elemSym_eq (ds:List ℕ) (k:ℕ):elemSym ds k=eSym ds k:=by
  induction ds generalizing k with
  | nil=>cases k <;> rfl
  | cons x xs ih=>cases k with
    | zero=>rfl
    | succ k=>rw [elemSym,eSym,ih,ih]
lemma coefAt_rowPoly (m:ℕ) (sg:ℤ) (ds:List ℕ) (k:ℕ):
    coefAt (rowPoly m sg ds) k=sg*((if m≤ k then eSym ds (k-m) else 0:ℕ):ℤ):=by
  rw [HuckelGramPolyBase77.coefAt_rowPoly,elemSym_eq]
lemma addN_eq (j:ℕ) (v:ℤ) (t:NTable):addN j v t=add j v t:=by
  induction t with
  | nil=>rfl
  | cons p t ih=>
    rcases p with ⟨i,w⟩
    by_cases h:j=i <;> simp [addN,add,h,ih]
lemma aggN_eq (t:NTable):aggN t=aggregate t:=by
  have he:(fun (a:NTable) (p:ℕ×ℤ)=>addN p.1 p.2 a)=(fun a p=>add p.1 p.2 a):=by
    funext a p
    exact addN_eq p.1 p.2 a
  rw [aggN,aggregate,he]
def packedPoly (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ):PTable:=
  polyAgg ((raw d opts es w).map (fun p=>(p.2.1.natAbs,rowPoly p.1 p.2.2.1 p.2.2.2)))
lemma select_packedPoly (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k:ℕ):
    select k (packedPoly d opts es w)=packRows d opts es w k:=by
  rw [packedPoly,select_polyAgg,aggN_eq,packRows,select,List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [Function.comp_def,coefAt_rowPoly]
def decodePoly (es:List (Fin n×Fin n)) (rad:ℕ) (t:PTable) (k:ℕ):Table (List ℤ):=
  (select k t).map (fun p=>(canon (HuckelWidePack74.unpack rad es.length (HuckelWidePack74.offset rad es.length+p.1)),p.2))
lemma decodePoly_eq (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k:ℕ):
    decodePoly es r (packedPoly d opts es w) k=decoded d opts es w k:=by
  unfold decodePoly decoded
  rw [select_packedPoly]
end HuckelGramPolyPacked77
end

section
open HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPacked74
open HuckelGramEnum74 HuckelBitEnum70 HuckelAssignmentEnum68 HuckelAssignmentPerm68
namespace HuckelGramPolyFast78
variable {n r:ℕ}
def fast (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ):PTable:=
  polyAgg ((gramEnum d code rs 0 req [] 0 0 1 []).map (fun p=>(p.2.1.natAbs,rowPoly p.1 p.2.2.1 p.2.2.2)))
theorem packed_eq (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ)
    (hc:∀ i j,code i j=HuckelWidePack74.signedPack r (w i j))
    (hr:rs=decorate (rows r opts)) (hq:req=mask (List.finRange r)):
    packedPoly d opts es w=fast d code rs req:=by
  have hcode:code=(fun i j=>HuckelWidePack74.signedPack r (w i j)):=funext (fun i=>funext (hc i))
  rw [hcode,hr,hq]
  rfl
end HuckelGramPolyFast78
end

section
open HuckelGramEnum74 HuckelAssignmentEnum68 HuckelBitEnum70
namespace HuckelGramEnumBounds78
variable {n:ℕ}
lemma signAbs (pre:List (Fin n)) (x:Fin n):
    ((pre.map (fun y=>if y<x then (1:ℤ) else -1)).prod).natAbs=1:=by
  induction pre with
  | nil=>rfl
  | cons y ys ih=>
    simp only [List.map_cons,List.prod_cons,Int.natAbs_mul,ih,mul_one]
    split <;> decide
theorem shape (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ))
    (D:ℕ) (hd:∀ i,d i≤ D) (used req:ℕ) (pre:List (Fin n)) (m:ℕ) (v s:ℤ) (ds:List ℕ)
    (hs:s.natAbs=1) (hds:∀ x∈ds,x≤ D) (p:ℕ×ℤ×ℤ×List ℕ)
    (hp:p∈gramEnum d w rs used req pre m v s ds):
    p.1+p.2.2.2.length=m+ds.length+rs.length ∧ p.2.2.1.natAbs=1 ∧ ∀ x∈p.2.2.2,x≤ D:=by
  induction rs generalizing used req pre m v s ds with
  | nil=>
    by_cases h:req=0
    · simp [gramEnum,h] at hp
      subst p
      exact ⟨by simp,hs,hds⟩
    · simp [gramEnum,h] at hp
  | cons q rs ih=>
    rcases q with ⟨⟨i,o⟩,suffix⟩
    by_cases h:req &&& suffix≠req
    · simp [gramEnum,h] at hp
    · simp only [gramEnum,h,if_false,List.mem_flatMap] at hp
      obtain ⟨x,_,hx⟩:=hp
      have hs':(s*(pre.map (fun y=>if y<x then (1:ℤ) else -1)).prod).natAbs=1:=by
        rw [Int.natAbs_mul,hs,signAbs]
      have hds':∀ y∈ds++(if i=x then [d i] else []),y≤ D:=by
        intro y hy
        rcases List.mem_append.mp hy with hy|hy
        · exact hds y hy
        · by_cases he:i=x
          · subst x
            simp at hy
            subst y
            exact hd i
          · simp [he] at hy
      have hrec:=ih _ _ _ _ _ _ _ hs' hds' hx
      refine ⟨?_,hrec.2⟩
      rw [hrec.1]
      by_cases he:i=x <;> simp [changeCost,he] <;> omega
lemma flatMap_length_le {A B:Type*} (l:List A) (f:A→List B) (M:ℕ)
    (h:∀ x∈l,(f x).length≤ M):(l.flatMap f).length≤ l.length*M:=by
  induction l with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:=ih (fun y hy=>h y (by simp [hy]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    omega
theorem len (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ))
    (B:ℕ) (hB:∀ p∈rs,p.1.2.length≤ B)
    (used req:ℕ) (pre:List (Fin n)) (m:ℕ) (v s:ℤ) (ds:List ℕ):
    (gramEnum d w rs used req pre m v s ds).length≤ B^rs.length:=by
  induction rs generalizing used req pre m v s ds with
  | nil=>by_cases h:req=0 <;> simp [gramEnum,h]
  | cons q rs ih=>
    rcases q with ⟨⟨i,o⟩,suffix⟩
    by_cases h:req &&& suffix≠req
    · simp [gramEnum,h]
    · simp only [gramEnum,h,if_false,List.length_cons,pow_succ']
      apply le_trans (flatMap_length_le _ _ (B^rs.length) _)
      · exact Nat.mul_le_mul_right _ (le_trans (List.length_filter_le _ _) (hB ((i,o),suffix) (by simp)))
      · intro x _
        exact ih (fun p hp=>hB p (by simp [hp])) _ _ _ _ _ _ _
end HuckelGramEnumBounds78
end

section
open HuckelGramPolyBase77 HuckelGramPolyAgg77
namespace HuckelGramPolyScalarBase78
def enc (B:ℤ):Poly→ℤ
  | []=>0
  | x::xs=>x+B*enc B xs
lemma enc_addPad (B:ℤ) (p q:Poly):enc B (addPad p q)=enc B p+enc B q:=by
  induction p generalizing q with
  | nil=>simp [addPad,enc]
  | cons x xs ih=>
    cases q with
    | nil=>simp [addPad,enc]
    | cons y ys=>simp only [addPad,enc,ih];ring
lemma enc_scale (B c:ℤ) (p:Poly):enc B (p.map (c*·))=c*enc B p:=by
  induction p with
  | nil=>simp [enc]
  | cons x xs ih=>simp only [List.map_cons,enc,ih];ring
lemma enc_shift (B:ℤ) (m:ℕ) (p:Poly):enc B (List.replicate m 0++p)=B^m*enc B p:=by
  induction m with
  | zero=>simp
  | succ m ih=>simp only [List.replicate_succ,List.cons_append,enc,zero_add,ih,pow_succ];ring
def fixedEnc (B:ℤ):List ℕ→ℤ
  | []=>1
  | d::ds=>(1+B*(d:ℤ))*fixedEnc B ds
lemma enc_fixedPoly (B:ℤ) (ds:List ℕ):enc B (fixedPoly ds)=fixedEnc B ds:=by
  induction ds with
  | nil=>simp [enc,fixedPoly,fixedEnc]
  | cons d ds ih=>
    rw [fixedPoly,enc_addPad,enc,enc_scale,ih,fixedEnc]
    ring
lemma enc_rowPoly (B:ℤ) (m:ℕ) (sg:ℤ) (ds:List ℕ):
    enc B (rowPoly m sg ds)=B^m*sg*fixedEnc B ds:=by
  rw [rowPoly,enc_shift,enc_scale,enc_fixedPoly]
  ring
def encTable (B:ℤ) (t:PTable):NTable:=t.map (fun p=>(p.1,enc B p.2))
lemma encTable_addP (B:ℤ) (j:ℕ) (p:Poly) (t:PTable):
    encTable B (addP j p t)=addN j (enc B p) (encTable B t):=by
  induction t with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨i,q⟩
    by_cases h:j=i
    · simp [encTable,addP,addN,h,enc_addPad]
    · simp only [addP,h,if_false]
      change (i,enc B q)::encTable B (addP j p xs)=_
      rw [ih]
      simp [encTable,addN,h]
lemma encTable_fold (B:ℤ) (t acc:PTable):
    encTable B (t.foldl (fun a p=>addP p.1 p.2 a) acc)=
      (encTable B t).foldl (fun a p=>addN p.1 p.2 a) (encTable B acc):=by
  induction t generalizing acc with
  | nil=>rfl
  | cons p t ih=>
    rw [List.foldl_cons,ih,encTable_addP]
    rfl
lemma encTable_polyAgg (B:ℤ) (t:PTable):encTable B (polyAgg t)=aggN (encTable B t):=encTable_fold B t []
end HuckelGramPolyScalarBase78
end

section
open HuckelGramPolyBase77 HuckelGramPolyAgg77
namespace HuckelGramPolyBound78
def mass (p:Poly):ℕ:=(p.map Int.natAbs).sum
lemma mass_nil : mass []=0:=rfl
lemma mass_cons (x:ℤ) (xs:Poly):mass (x::xs)=x.natAbs+mass xs:=rfl
lemma abs_le_mass (x:ℤ) (p:Poly) (h:x∈p):x.natAbs≤ mass p:=by
  induction p with
  | nil=>simp at h
  | cons y ys ih=>
    rcases List.mem_cons.mp h with he|hm
    · subst y;rw [mass_cons];omega
    · rw [mass_cons];have hh:=ih hm;omega
lemma mass_addPad (p q:Poly):mass (addPad p q)≤ mass p+mass q:=by
  induction p generalizing q with
  | nil=>simp [addPad,mass]
  | cons x xs ih=>
    cases q with
    | nil=>simp [addPad,mass]
    | cons y ys=>
      simp only [addPad,mass_cons]
      have h:=Int.natAbs_add_le x y
      have hh:=ih ys
      omega
lemma mass_scale (c:ℤ) (p:Poly):mass (p.map (c*·))=c.natAbs*mass p:=by
  induction p with
  | nil=>simp [mass]
  | cons x xs ih=>simp only [List.map_cons,mass_cons,Int.natAbs_mul,ih,Nat.mul_add]
lemma mass_shift (m:ℕ) (p:Poly):mass (List.replicate m 0++p)=mass p:=by
  induction m with
  | zero=>simp
  | succ m ih=>simp [List.replicate_succ,mass_cons,ih]
def weightBound : List ℕ→ℕ
  | []=>1
  | x::xs=>(1+x)*weightBound xs
lemma mass_fixedPoly (ds:List ℕ):mass (fixedPoly ds)≤ weightBound ds:=by
  induction ds with
  | nil=>decide
  | cons d ds ih=>
    rw [fixedPoly]
    apply le_trans (mass_addPad _ _)
    rw [mass_cons,mass_scale,weightBound]
    simp only [Int.natAbs_zero,zero_add,Int.natAbs_natCast]
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ ih)
lemma mass_rowPoly (m:ℕ) (sg:ℤ) (ds:List ℕ):
    mass (rowPoly m sg ds)≤ sg.natAbs*weightBound ds:=by
  rw [rowPoly,mass_shift,mass_scale]
  exact Nat.mul_le_mul_left _ (mass_fixedPoly ds)
lemma weightBound_le (ds:List ℕ) (D:ℕ) (h:∀ x∈ds,x≤ D):weightBound ds≤(1+D)^ds.length:=by
  induction ds with
  | nil=>simp [weightBound]
  | cons x xs ih=>
    rw [weightBound,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (by have :=h x (by simp);omega) (ih (fun y hy=>h y (by simp [hy])))
def total (t:PTable):ℕ:=(t.map (fun p=>mass p.2)).sum
lemma total_addP (j:ℕ) (p:Poly) (t:PTable):total (addP j p t)≤ mass p+total t:=by
  induction t with
  | nil=>simp [addP,total]
  | cons x xs ih=>
    rcases x with ⟨i,q⟩
    by_cases h:j=i
    · simp only [addP,h,if_pos,total,List.map_cons,List.sum_cons]
      have hh:=mass_addPad q p
      omega
    · simp only [addP,h,if_false,total,List.map_cons,List.sum_cons] at *
      omega
lemma total_fold (t acc:PTable):total (t.foldl (fun a p=>addP p.1 p.2 a) acc)≤ total t+total acc:=by
  induction t generalizing acc with
  | nil=>simp [total]
  | cons p t ih=>
    rw [List.foldl_cons]
    have h:=ih (addP p.1 p.2 acc)
    have hh:=total_addP p.1 p.2 acc
    simp only [total,List.map_cons,List.sum_cons] at *
    omega
lemma total_polyAgg (t:PTable):total (polyAgg t)≤ total t:=by
  have h:=total_fold t []
  simpa [polyAgg,total] using h
lemma mass_le_total (p:ℕ×Poly) (t:PTable) (h:p∈t):mass p.2≤ total t:=by
  induction t with
  | nil=>simp at h
  | cons q qs ih=>
    rcases List.mem_cons.mp h with he|hm
    · subst q;simp [total]
    · have hh:=ih hm;simp only [total,List.map_cons,List.sum_cons] at *;omega
lemma total_le_of_each (t:PTable) (B:ℕ) (h:∀ p∈t,mass p.2≤ B):total t≤ t.length*B:=by
  induction t with
  | nil=>simp [total]
  | cons p t ih=>
    have hp:=h p (by simp)
    have ht:=ih (fun q hq=>h q (by simp [hq]))
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul] at *
    omega
lemma length_addPad (p q:Poly): (addPad p q).length=max p.length q.length:=by
  induction p generalizing q with
  | nil=>simp [addPad]
  | cons x xs ih=>cases q with
    | nil=>simp [addPad]
    | cons y ys=>simp only [addPad,List.length_cons,ih];omega
lemma length_fixedPoly (ds:List ℕ):(fixedPoly ds).length=ds.length+1:=by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>simp [fixedPoly,length_addPad,ih]
lemma length_rowPoly (m:ℕ) (sg:ℤ) (ds:List ℕ):(rowPoly m sg ds).length=m+ds.length+1:=by
  simp [rowPoly,length_fixedPoly,Nat.add_assoc]
def allLen (n:ℕ) (t:PTable):Prop:=∀ p∈t,p.2.length=n
lemma allLen_addP (n j:ℕ) (p:Poly) (t:PTable) (hp:p.length=n) (ht:allLen n t):
    allLen n (addP j p t):=by
  induction t with
  | nil=>simp [allLen,addP,hp]
  | cons x xs ih=>
    rcases x with ⟨i,q⟩
    have hq:=ht (i,q) (by simp)
    have hxs:allLen n xs:=fun a ha=>ht a (by simp [ha])
    by_cases h:j=i
    · intro a ha
      simp only [addP,h,if_pos,List.mem_cons] at ha
      rcases ha with rfl|ha
      · simp [length_addPad,hp,hq]
      · exact hxs a ha
    · intro a ha
      simp only [addP,h,if_false,List.mem_cons] at ha
      rcases ha with rfl|ha
      · exact hq
      · exact ih hxs a ha
lemma allLen_fold (n:ℕ) (t acc:PTable) (ht:allLen n t) (ha:allLen n acc):
    allLen n (t.foldl (fun a p=>addP p.1 p.2 a) acc):=by
  induction t generalizing acc with
  | nil=>exact ha
  | cons p t ih=>
    rw [List.foldl_cons]
    exact ih _ (fun q hq=>ht q (by simp [hq])) (allLen_addP n p.1 p.2 acc (ht p (by simp)) ha)
lemma allLen_polyAgg (n:ℕ) (t:PTable) (ht:allLen n t):allLen n (polyAgg t):=
  allLen_fold n t [] ht (by simp [allLen])
end HuckelGramPolyBound78
end

section
open HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyScalarBase78 HuckelGramPolyBound78
open HuckelGramPolyFast78 HuckelGramEnum74 HuckelAssignmentEnum68
namespace HuckelGramPolyScalar78
variable {r:ℕ}
lemma enc_eq (rad:ℕ) (p:Poly):enc (HuckelWidePack74.base rad:ℤ) p=HuckelWidePack74.signedPack rad p:=by
  induction p with
  | nil=>rfl
  | cons x xs ih=>simp [enc,HuckelWidePack74.signedPack,ih]
def bounded (rad:ℕ) (t:PTable):Prop:=∀ p∈t,∀ x∈p.2,-(rad:ℤ)≤ x∧x≤(rad:ℤ)
lemma enc_inj (rad:ℕ) (p q:Poly) (hl:p.length=q.length)
    (hp:∀ x∈p,-(rad:ℤ)≤ x∧x≤(rad:ℤ)) (hq:∀ x∈q,-(rad:ℤ)≤ x∧x≤(rad:ℤ))
    (he:enc (HuckelWidePack74.base rad:ℤ) p=enc (HuckelWidePack74.base rad:ℤ) q):p=q:=by
  rw [enc_eq,enc_eq] at he
  have h1:=HuckelWidePack74.signed_offset_pack rad p hp
  have h2:=HuckelWidePack74.signed_offset_pack rad q hq
  rw [hl,he] at h1
  have hh:HuckelWidePack74.pack rad p=HuckelWidePack74.pack rad q:=by omega
  rw [←HuckelWidePack74.unpack_pack rad p hp,hl,hh,HuckelWidePack74.unpack_pack rad q hq]
lemma table_inj (rad N:ℕ) (a b:PTable) (ha:allLen N a) (hb:allLen N b)
    (hba:bounded rad a) (hbb:bounded rad b)
    (he:encTable (HuckelWidePack74.base rad:ℤ) a=encTable (HuckelWidePack74.base rad:ℤ) b):a=b:=by
  induction a generalizing b with
  | nil=>cases b <;> simp_all [encTable]
  | cons p a ih=>
    cases b with
    | nil=>simp [encTable] at he
    | cons q b=>
      have hpa:=ha p (by simp)
      have hqb:=hb q (by simp)
      have hpba:=hba p (by simp)
      have hqbb:=hbb q (by simp)
      simp only [encTable,List.map_cons,List.cons.injEq,Prod.mk.injEq] at he
      have hs:p.2=q.2:=enc_inj rad p.2 q.2 (hpa.trans hqb.symm) hpba hqbb he.1.2
      have hk:p=q:=Prod.ext he.1.1 hs
      have ht:a=b:=ih b (fun x hx=>ha x (by simp [hx])) (fun x hx=>hb x (by simp [hx]))
        (fun x hx=>hba x (by simp [hx])) (fun x hx=>hbb x (by simp [hx])) he.2
      rw [hk,ht]
def rawPre (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ):List (ℕ×ℤ×ℤ×List ℕ):=
  gramEnum d code rs 0 req [] 0 0 1 []
def rowsPre (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ):PTable:=
  (rawPre d code rs req).map (fun p=>(p.2.1.natAbs,rowPoly p.1 p.2.2.1 p.2.2.2))
def scalarFast (B:ℤ) (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ):NTable:=
  aggN ((rawPre d code rs req).map (fun p=>(p.2.1.natAbs,B^p.1*p.2.2.1*fixedEnc B p.2.2.2)))
lemma enc_fast (B:ℤ) (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ):
    encTable B (fast d code rs req)=scalarFast B d code rs req:=by
  rw [fast,encTable_polyAgg,scalarFast,encTable,List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [enc_rowPoly]
lemma pre_len (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ)
    (D:ℕ) (hd:∀ i,d i≤ D) (hr:rs.length=r):allLen (r+1) (rowsPre d code rs req):=by
  intro p hp
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
  have h:=HuckelGramEnumBounds78.shape d code rs D hd 0 req [] 0 0 1 [] (by decide) (by simp) q hq
  rw [length_rowPoly]
  simp at h
  omega
lemma pre_mass (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ)
    (B D:ℕ) (hd:∀ i,d i≤ D) (hr:rs.length=r) (hb:∀ p∈rs,p.1.2.length≤ B):
    total (rowsPre d code rs req)≤ B^r*(1+D)^r:=by
  have hlen:(rowsPre d code rs req).length≤ B^r:=by
    unfold rowsPre rawPre
    rw [List.length_map]
    have hh:=HuckelGramEnumBounds78.len d code rs B hb 0 req [] 0 0 1 []
    simpa only [hr] using hh
  apply le_trans (total_le_of_each _ ((1+D)^r) _)
  · exact Nat.mul_le_mul_right _ hlen
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
    have h:=HuckelGramEnumBounds78.shape d code rs D hd 0 req [] 0 0 1 [] (by decide) (by simp) q hq
    have hds:q.2.2.2.length≤ r:=by simp at h;omega
    apply le_trans (mass_rowPoly _ _ _)
    rw [h.2.1,one_mul]
    exact le_trans (weightBound_le _ _ h.2.2) (Nat.pow_le_pow_right (by omega) hds)
theorem certified (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ)
    (B D:ℕ) (hd:∀ i,d i≤ D) (hr:rs.length=r) (hb:∀ p∈rs,p.1.2.length≤ B)
    (expected:PTable) (heLen:allLen (r+1) expected)
    (heBound:bounded (B^r*(1+D)^r) expected)
    (he:scalarFast (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) d code rs req=
      encTable (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) expected):
    fast d code rs req=expected:=by
  have hfast:fast d code rs req=polyAgg (rowsPre d code rs req):=rfl
  have haLen:allLen (r+1) (fast d code rs req):=by
    rw [hfast]
    exact allLen_polyAgg _ _ (pre_len d code rs req D hd hr)
  have haBound:bounded (B^r*(1+D)^r) (fast d code rs req):=by
    rw [hfast]
    intro p hp x hx
    have h1:=abs_le_mass x p.2 hx
    have h2:=mass_le_total p _ hp
    have h3:=total_polyAgg (rowsPre d code rs req)
    have h4:=pre_mass d code rs req B D hd hr hb
    omega
  have haEnc:encTable (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) (fast d code rs req)=
      encTable (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) expected:=by
    rw [enc_fast]
    exact he
  exact table_inj (B^r*(1+D)^r) (r+1) _ _ haLen heLen haBound heBound haEnc
end HuckelGramPolyScalar78
end

noncomputable section
open HuckelCoefficientTable68
namespace HuckelTableRel105
variable {K J:Type*} [DecidableEq K] [DecidableEq J]
def support (t:Table K) : List K:=t.map Prod.fst
def Related (a b:Table K):Prop:=
  (∀ f:K→ℝ,eval f a=eval f b)∧∀ k:K,k∈support a↔k∈support b
lemma rel_refl (t:Table K):Related t t:=⟨fun _=>rfl,fun _=>Iff.rfl⟩
lemma rel_symm {a b:Table K} (h:Related a b):Related b a:=⟨fun f=>(h.1 f).symm,fun k=>(h.2 k).symm⟩
lemma rel_trans {a b c:Table K} (h:Related a b) (h':Related b c):Related a c:=
  ⟨fun f=>(h.1 f).trans (h'.1 f),fun k=>(h.2 k).trans (h'.2 k)⟩
lemma rel_append {a a' b b':Table K} (ha:Related a a') (hb:Related b b'):Related (a++b) (a'++b'):=by
  refine ⟨?_,?_⟩
  · intro f;rw [eval_append,eval_append,ha.1,hb.1]
  · intro k
    have e (x y:Table K):support (x++y)=support x++support y:=by simp [support]
    rw [e,e,List.mem_append,List.mem_append,ha.2 k,hb.2 k]
def shiftScale (g:K→J) (c:ℤ) (t:Table K):Table J:=t.map (fun p=>(g p.1,c*p.2))
lemma eval_shiftScale (g:K→J) (c:ℤ) (t:Table K) (f:J→ℝ):
    eval f (shiftScale g c t)=(c:ℝ)*eval (f∘g) t:=by
  induction t with
  | nil=>simp [shiftScale,eval]
  | cons p t ih=>
    simp only [shiftScale,List.map_cons,eval,List.sum_cons,Int.cast_mul,Function.comp_apply] at *
    rw [ih]
    ring
lemma rel_shiftScale (g:K→J) (c:ℤ) {a b:Table K} (h:Related a b):Related (shiftScale g c a) (shiftScale g c b):=by
  refine ⟨?_,?_⟩
  · intro f;rw [eval_shiftScale,eval_shiftScale,h.1]
  · intro j
    have eq (t:Table K):j∈support (shiftScale g c t)↔∃ k∈support t,g k=j:=by
      simp [support,shiftScale,List.mem_map,List.map_map,Function.comp_def]
    rw [eq,eq]
    exact exists_congr (fun k=>and_congr_left (fun _=>h.2 k))
lemma support_add (k q:K) (v:ℤ) (t:Table K):
    q∈support (add k v t)↔q=k∨q∈support t:=by
  induction t with
  | nil=>simp [add,support]
  | cons p t ih=>
    obtain ⟨a,b⟩:=p
    by_cases h:k=a
    · subst k;simp [add,support]
    · simp only [add,h,if_false]
      change (q∈a::support (add k v t)) ↔ q=k∨q∈a::support t
      simp only [List.mem_cons,ih]
      tauto
lemma support_fold (xs t:Table K) (q:K):
    q∈support (xs.foldl (fun t p=>add p.1 p.2 t) t)↔q∈support xs∨q∈support t:=by
  induction xs generalizing t with
  | nil=>simp [support]
  | cons p xs ih=>
    rw [List.foldl_cons,ih,support_add]
    simp [support,or_assoc,or_left_comm]
theorem rel_aggregate (t:Table K):Related (aggregate t) t:=by
  refine ⟨fun f=>eval_aggregate f t,?_⟩
  intro k
  rw [aggregate,support_fold]
  simp [support]
lemma keys_nodup_add (k:K) (c:ℤ) (t:Table K) (h:(support t).Nodup):
    (support (add k c t)).Nodup:=by
  induction t with
  | nil=>simp [add,support]
  | cons p t ih=>
    obtain ⟨a,b⟩:=p
    have hh: a∉support t∧(support t).Nodup:=by simpa [support] using h
    by_cases he:k=a
    · subst k;simpa [add,support] using h
    · simp only [add,he,if_false]
      change (a::support (add k c t)).Nodup
      exact List.nodup_cons.mpr ⟨fun ha=> (support_add k a c t).mp ha |>.elim (fun hab=>he hab.symm) hh.1,ih hh.2⟩
lemma keys_nodup_fold (xs t:Table K) (h:(support t).Nodup):
    (support (xs.foldl (fun t p=>add p.1 p.2 t) t)).Nodup:=by
  induction xs generalizing t with
  | nil=>exact h
  | cons p xs ih=>exact ih _ (keys_nodup_add p.1 p.2 t h)
theorem keys_nodup_aggregate (t:Table K):(support (aggregate t)).Nodup:=keys_nodup_fold t [] (by simp [support])
lemma eval_indicator_zero (t:Table K) (k:K) (h:k∉support t):
    eval (fun x=>if x=k then 1 else 0) t=0:=by
  induction t with
  | nil=>simp [eval]
  | cons p t ih=>
    have hp:p.1≠k:=fun he=>h (by
      change k∈p.1::support t
      exact List.mem_cons.mpr (Or.inl he.symm))
    have ht:k∉support t:=fun hm=>h (by
      change k∈p.1::support t
      exact List.mem_cons_of_mem _ hm)
    change (p.2:ℝ)*(if p.1=k then 1 else 0)+eval (fun x=>if x=k then 1 else 0) t=0
    rw [if_neg hp,mul_zero,zero_add,ih ht]
lemma eval_indicator_single (t:Table K) (p:K×ℤ) (hp:p∈t) (hn:(support t).Nodup):
    eval (fun x=>if x=p.1 then 1 else 0) t=(p.2:ℝ):=by
  induction t with
  | nil=>simp at hp
  | cons q t ih=>
    have hh:q.1∉support t∧(support t).Nodup:=by simpa [support] using hn
    rcases List.mem_cons.mp hp with rfl|hp'
    · change (p.2:ℝ)*(if p.1=p.1 then 1 else 0)+eval (fun x=>if x=p.1 then 1 else 0) t=_
      rw [if_pos rfl,mul_one,eval_indicator_zero t p.1 hh.1,add_zero]
    · have hne:q.1≠p.1:=fun he=>hh.1 (he.symm ▸ List.mem_map.mpr ⟨p,hp',rfl⟩)
      change (q.2:ℝ)*(if q.1=p.1 then 1 else 0)+eval (fun x=>if x=p.1 then 1 else 0) t=_
      rw [if_neg hne,mul_zero,zero_add,ih hp' hh.2]
lemma row_nodup (t:Table K) (h:(support t).Nodup):t.Nodup:=by
  induction t with
  | nil=>simp
  | cons p t ih=>
    have hh:p.1∉support t∧(support t).Nodup:=by simpa [support] using h
    exact List.nodup_cons.mpr ⟨fun hp=>hh.1 (List.mem_map.mpr ⟨p,hp,rfl⟩),ih hh.2⟩
lemma rel_mem {a b:Table K} (h:Related a b) (ha:(support a).Nodup) (hb:(support b).Nodup)
    (p:K×ℤ) (hp:p∈a):p∈b:=by
  obtain ⟨q,hq,he⟩:=List.mem_map.mp ((h.2 p.1).mp (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have heq:=h.1 (fun x=>if x=p.1 then 1 else 0)
  rw [eval_indicator_single a p hp ha,←he,eval_indicator_single b q hq hb] at heq
  have hv:p.2=q.2:=by exact_mod_cast heq
  exact (Prod.ext he.symm hv) ▸ hq
theorem rel_perm {a b:Table K} (h:Related a b) (ha:(support a).Nodup) (hb:(support b).Nodup):a.Perm b:=
  (List.perm_ext_iff_of_nodup (row_nodup _ ha) (row_nodup _ hb)).mpr
    (fun p=>⟨rel_mem h ha hb p,rel_mem (rel_symm h) hb ha p⟩)
end HuckelTableRel105
end

section
open HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyAgg77 HuckelGramPolyPacked77
open HuckelGramEnum74 HuckelBitEnum70 HuckelAssignmentEnum68 HuckelCoefficientTable68 HuckelTableRel105
namespace HuckelGramScalarTree105
variable {n:ℕ}
def usedList (n used:ℕ):List (Fin n):=(List.finRange n).filter (fun x=>used.testBit x.val)
def usedSign (used:ℕ) (x:Fin n):ℤ:=((usedList n used).map (fun y=>if y<x then (1:ℤ) else -1)).prod
lemma usedList_perm (pre:List (Fin n)) (used:ℕ) (hn:pre.Nodup) (hm:mask pre=used):
    (usedList n used).Perm pre:=by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) hn).mpr
  intro x
  simp [usedList,←hm,mask_mem]
lemma usedSign_eq (pre:List (Fin n)) (used:ℕ) (x:Fin n) (hn:pre.Nodup) (hm:mask pre=used):
    usedSign used x=(pre.map (fun y=>if y<x then (1:ℤ) else -1)).prod:=
  ((usedList_perm pre used hn hm).map _).prod_eq
lemma mask_append_one (pre:List (Fin n)) (x:Fin n):
    mask (pre++[x])=2^x.val|||mask pre:=by
  induction pre with
  | nil=>simp [mask]
  | cons a pre ih=>
    change mask (a :: (pre++[x])) = _
    rw [mask,ih]
    rw [←Nat.lor_assoc,Nat.lor_comm (2^a.val) (2^x.val),Nat.lor_assoc]
    rfl
lemma fixedEnc_append (B:ℤ) (a b:List ℕ):fixedEnc B (a++b)=fixedEnc B a*fixedEnc B b:=by
  induction a with
  | nil=>simp [fixedEnc]
  | cons x a ih=>simp [fixedEnc,ih,mul_assoc]
def factor (B:ℤ) (d:Fin n→ℕ) (i x:Fin n) (used:ℕ):ℤ:=
  usedSign used x*(if i=x then 1+B*d i else B)
def tree (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ):List (Row (Fin n)×ℕ)→ℕ→ℕ→Table ℤ
  | [],_,req=>if req=0 then [(0,1)] else []
  | ((i,o),suffix)::rs,used,req=>
    if req&&&suffix≠req then [] else
    (o.filter (fun x=>!(used.testBit x.val))).flatMap fun x=>
      shiftScale (fun k=>w i x+k) (factor B d i x used) (tree B d w rs (2^x.val|||used) (clear req x))
def scalarProj (B:ℤ) (p:ℕ×ℤ×ℤ×List ℕ):ℤ×ℤ:=(p.2.1,B^p.1*p.2.2.1*fixedEnc B p.2.2.2)
theorem gram_scalar_tree (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ))
    (used req:ℕ) (pre:List (Fin n)) (m:ℕ) (v s:ℤ) (ds:List ℕ)
    (hn:pre.Nodup) (hm:mask pre=used):
    (gramEnum d w rs used req pre m v s ds).map (scalarProj B)=
      shiftScale (fun k=>v+k) (B^m*s*fixedEnc B ds) (tree B d w rs used req):=by
  induction rs generalizing used req pre m v s ds with
  | nil=>by_cases h:req=0 <;> simp [gramEnum,tree,h,scalarProj,shiftScale]
  | cons a rs ih=>
    rcases a with ⟨⟨i,o⟩,suffix⟩
    by_cases h:req&&&suffix≠req
    · simp [gramEnum,tree,h,shiftScale]
    · simp only [gramEnum,tree,h,if_false,shiftScale,List.map_flatMap]
      apply List.flatMap_congr
      intro x hx
      have hnot:x∉pre:=by
        have ht:used.testBit x.val=false:=by simpa using (List.mem_filter.mp hx).2
        rwa [←hm,mask_mem,decide_eq_false_iff_not] at ht
      have hnd:(pre++[x]).Nodup:=by
        simp [List.nodup_append,hn]
        intro a ha he
        exact hnot (he ▸ ha)
      have hmask:mask (pre++[x])=2^x.val|||used:=by rw [mask_append_one,hm]
      rw [ih _ _ _ _ _ _ _ hnd hmask]
      unfold shiftScale
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      rcases p with ⟨k,t⟩
      simp only [Function.comp_apply,Prod.mk.injEq]
      constructor
      · ring
      · rw [←usedSign_eq pre used x hn hm, pow_add, fixedEnc_append]
        by_cases hix:i=x
        · simp [factor,changeCost,hix,fixedEnc];ring
        · simp [factor,changeCost,hix,fixedEnc];ring
theorem scalarFast_of_tree (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ)) (req:ℕ):
    scalarFast B d w rs req=aggregate (shiftScale Int.natAbs 1 (tree B d w rs 0 req)):=by
  rw [scalarFast,HuckelGramPolyPacked77.aggN_eq]
  have h:=gram_scalar_tree B d w rs 0 req [] 0 0 1 [] (by simp) (by rfl)
  unfold rawPre at *
  simp [shiftScale,fixedEnc] at h
  change aggregate ((gramEnum d w rs 0 req [] 0 0 1 []).map (fun p=>(p.2.1.natAbs,B^p.1*p.2.2.1*fixedEnc B p.2.2.2)))=_
  have hd:=congrArg (fun t=>shiftScale Int.natAbs 1 t) h
  simp only [shiftScale,List.map_map,Function.comp_def,scalarProj,one_mul] at hd
  rw [hd]
  simp [shiftScale]
end HuckelGramScalarTree105
end

section
open HuckelGramScalarTree105 HuckelTableRel105 HuckelCoefficientTable68
open HuckelAssignmentEnum68 HuckelBitEnum70 HuckelGramPolyScalar78
namespace HuckelGramMemo105
abbrev Key:=ℕ×ℕ
abbrev STable:=Table ℤ
abbrev Layer:=List (Key×STable)
def lookup (k:Key):Layer→Option STable
  | []=>none
  | (j,t)::ss=>if k=j then some t else lookup k ss
lemma lookup_mem (k:Key) (ls:Layer) (t:STable) (h:lookup k ls=some t):(k,t)∈ls:=by
  induction ls with
  | nil=>simp [lookup] at h
  | cons a ss ih=>
    obtain ⟨j,p⟩:=a
    by_cases he:k=j
    · subst j
      have hp:p=t:=by simpa [lookup] using h
      simp [hp]
    · exact List.mem_cons_of_mem _ (ih (by simpa [lookup,he] using h))
def build (f:Key→Option STable):List Key→Option Layer
  | []=>some []
  | k::ks=>do
    let a←f k
    let as←build f ks
    pure ((k,a)::as)
lemma build_mem (f:Key→Option STable) (ks:List Key) (ls:Layer) (h:build f ks=some ls):
    ∀ k t,(k,t)∈ls→f k=some t:=by
  induction ks generalizing ls with
  | nil=>simp [build] at h;subst ls;simp
  | cons k ks ih=>
    cases hk:f k with
    | none=>simp [build,hk] at h
    | some a=>
      cases hr:build f ks with
      | none=>simp [build,hk,hr] at h
      | some as=>
        have he:ls=(k,a)::as:=by simpa [build,hk,hr] using h.symm
        subst ls
        intro j t ht
        rcases List.mem_cons.mp ht with he|ht
        · cases he
          exact hk
        · exact ih as hr j t ht
def joinOpt {A:Type} (f:A→Option STable):List A→Option STable
  | []=>some []
  | x::xs=>do
    let a←f x
    let as←joinOpt f xs
    pure (a++as)
lemma join_related {A:Type} (f:A→Option STable) (g:A→STable) (xs:List A) (t:STable)
    (h:joinOpt f xs=some t)
    (hs:∀ x∈xs,∀ a,f x=some a→Related a (g x)):
    Related t (xs.flatMap g):=by
  induction xs generalizing t with
  | nil=>simp [joinOpt] at h;subst t;exact rel_refl _
  | cons x xs ih=>
    cases hx:f x with
    | none=>simp [joinOpt,hx] at h
    | some a=>
      cases hr:joinOpt f xs with
      | none=>simp [joinOpt,hx,hr] at h
      | some as=>
        have he:t=a++as:=by simpa [joinOpt,hx,hr] using h.symm
        subst t
        exact rel_append (hs x (by simp) a hx) (ih as hr (fun y hy b hb=>hs y (by simp [hy]) b hb))
variable {n:ℕ}
def calcRow (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (row:Row (Fin n)×ℕ)
    (old:Layer) (k:Key):Option STable:=
  let ((i,o),suffix):=row
  let (used,req):=k
  if req&&&suffix≠req then some [] else do
    let raw←joinOpt (fun x=> (lookup (2^x.val|||used,clear req x) old).map
      (shiftScale (fun y=>w i x+y) (factor B d i x used))) (o.filter (fun x=>!(used.testBit x.val)))
    pure (aggregate raw)
theorem calc_sound (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (row:Row (Fin n)×ℕ) (rs:List (Row (Fin n)×ℕ))
    (old:Layer) (used req:ℕ) (t:STable)
    (hOld:∀ u v a,lookup (u,v) old=some a→Related a (tree B d w rs u v))
    (h:calcRow B d w row old (used,req)=some t):
    Related t (tree B d w (row::rs) used req):=by
  obtain ⟨⟨i,o⟩,suffix⟩:=row
  by_cases hc:req&&&suffix≠req
  · simp [calcRow,hc] at h
    subst t
    simpa [tree,hc] using (rel_refl ([]:STable))
  · let f:Fin n→Option STable:=fun x=>(lookup (2^x.val|||used,clear req x) old).map
        (shiftScale (fun y=>w i x+y) (factor B d i x used))
    let g:Fin n→STable:=fun x=>shiftScale (fun y=>w i x+y) (factor B d i x used)
        (tree B d w rs (2^x.val|||used) (clear req x))
    let xs:=o.filter (fun x=>!(used.testBit x.val))
    have hh:(joinOpt f xs).map aggregate=some t:=by
      simp only [calcRow,if_neg hc] at h
      change (joinOpt f xs).bind (fun raw=>some (aggregate raw))=some t at h
      cases hj:joinOpt f xs <;> simpa [hj] using h
    cases he:joinOpt f xs with
    | none=>simp [he] at hh
    | some raw=>
      have ht:t=aggregate raw:=by simpa [he] using hh.symm
      subst t
      rw [tree,if_neg hc]
      apply rel_trans (rel_aggregate raw)
      apply join_related f g xs raw he
      intro x hx a ha
      unfold f at ha
      cases hl:lookup (2^x.val|||used,clear req x) old with
      | none=>simp [hl] at ha
      | some z=>
        have hz:a=shiftScale (fun y=>w i x+y) (factor B d i x used) z:=by simpa [hl] using ha.symm
        subst a
        exact rel_shiftScale _ _ (hOld _ _ z hl)
def baseTable (k:Key):Option STable:=some (if k.2=0 then [(0,1)] else [])
def layers (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ):
    List (Row (Fin n)×ℕ)→List (List Key)→Option Layer
  | [],[ks]=>build baseTable ks
  | r::rs,ks::rest=>do
    let old←layers B d w rs rest
    build (calcRow B d w r old) ks
  | _,_=>none
theorem layer_sound (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ))
    (plan:List (List Key)) (L:Layer) (h:layers B d w rs plan=some L):
    ∀ u v a,lookup (u,v) L=some a→Related a (tree B d w rs u v):=by
  induction rs generalizing plan L with
  | nil=>
    cases plan with
    | nil=>simp [layers] at h
    | cons ks rest=>
      cases rest with
      | cons k rest=>simp [layers] at h
      | nil=>
        intro u v a ha
        have hh:=build_mem baseTable ks L h (u,v) a (lookup_mem _ _ _ ha)
        have he:a=(if v=0 then [(0,1)] else []) := by simpa [baseTable] using hh.symm
        subst a
        simpa [tree] using rel_refl (if v=0 then ([(0,1)]:STable) else [])
  | cons r rs ih=>
    cases plan with
    | nil=>simp [layers] at h
    | cons ks rest=>
      cases he:layers B d w rs rest with
      | none=>simp [layers,he] at h
      | some old=>
        have hl:build (calcRow B d w r old) ks=some L:=by simpa [layers,he] using h
        intro u v a ha
        exact calc_sound B d w r rs old u v a (ih rest old he)
          (build_mem _ _ _ hl (u,v) a (lookup_mem _ _ _ ha))
def compute (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ)) (req:ℕ) (plan:List (List Key)):Option (Table ℕ):=do
  let L←layers B d w rs plan
  let a←lookup (0,req) L
  pure (aggregate (shiftScale Int.natAbs 1 a))
theorem compute_perm (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ)) (req:ℕ)
    (plan:List (List Key)) (t:Table ℕ) (h:compute B d w rs req plan=some t):
    (scalarFast B d w rs req).Perm t:=by
  cases hl:layers B d w rs plan with
  | none=>simp [compute,hl] at h
  | some L=>
    cases ha:lookup (0,req) L with
    | none=>simp [compute,hl,ha] at h
    | some a=>
      have he:t=aggregate (shiftScale Int.natAbs 1 a):=by simpa [compute,hl,ha] using h.symm
      subst t
      rw [scalarFast_of_tree]
      apply rel_perm _ (keys_nodup_aggregate _) (keys_nodup_aggregate _)
      apply rel_trans (rel_aggregate _)
      apply rel_trans _ (rel_symm (rel_aggregate _))
      exact rel_shiftScale _ _ (rel_symm (layer_sound B d w rs plan L hl 0 req a ha))
end HuckelGramMemo105
end

section
open HuckelGramMemo105 HuckelTableRel105 HuckelGramScalarTree105 HuckelCoefficientTable68
open HuckelAssignmentEnum68 HuckelBitEnum70 HuckelGramPolyScalar78
namespace HuckelGramMemoTrie106
inductive Index where
  | empty
  | leaf (k:Key) (t:STable)
  | node (l r:Index)
def good (L:Layer):Index→Prop
  | .empty=>True
  | .leaf k t=>(k,t)∈L
  | .node l r=>good L l ∧ good L r
def ins : ℕ→ℕ→Key→STable→Index→Index
  | 0,_,k,t,_=>.leaf k t
  | d+1,j,k,t,old=>
    let (l,r):=match old with
      | .node l r=>(l,r)
      | _=>(.empty,.empty)
    if j%2=0 then .node (ins d (j/2) k t l) r else .node l (ins d (j/2) k t r)
theorem good_ins (L:Layer) (d j:ℕ) (k:Key) (t:STable) (old:Index)
    (h:good L old) (hm:(k,t)∈L):good L (ins d j k t old):=by
  induction d generalizing j old with
  | zero=>exact hm
  | succ d ih=>
    cases old with
    | empty=>
      simp only [ins]
      split <;> exact (by constructor <;> first | exact ih _ _ trivial | trivial)
    | leaf k' t'=>
      simp only [ins]
      split <;> exact (by constructor <;> first | exact ih _ _ trivial | trivial)
    | node l r=>
      simp only [ins]
      split
      · exact ⟨ih _ _ h.1,h.2⟩
      · exact ⟨h.1,ih _ _ h.2⟩
def make (d:ℕ) (L:Layer):Index:=L.foldl (fun idx p=>ins d p.1.1 p.1 p.2 idx) .empty
lemma good_fold (L ls:Layer) (d:ℕ) (idx:Index) (h:good L idx)
    (hs:∀ p∈ls,p∈L):good L (ls.foldl (fun idx p=>ins d p.1.1 p.1 p.2 idx) idx):=by
  induction ls generalizing idx with
  | nil=>exact h
  | cons p ps ih=>
    apply ih
    · exact good_ins _ _ _ _ _ _ h (hs p (by simp))
    · intro q hq;exact hs q (by simp [hq])
lemma make_good (d:ℕ) (L:Layer):good L (make d L):=
  good_fold L L d .empty trivial (fun _ h=>h)
def get (k:Key):ℕ→Index→Option STable
  | _,.empty=>none
  | _,.leaf j t=>if k=j then some t else none
  | j,.node l r=>if j%2=0 then get k (j/2) l else get k (j/2) r
lemma get_mem (L:Layer) (k:Key) (j:ℕ) (idx:Index) (a:STable)
    (hg:good L idx) (h:get k j idx=some a):(k,a)∈L:=by
  induction idx generalizing j with
  | empty=>simp [get] at h
  | leaf k' t=>
    by_cases hk:k=k'
    · subst k';have ht:t=a:=by simpa [get] using h
      simpa [good,ht] using hg
    · simp [get,hk] at h
  | node l r ihl ihr=>
    by_cases hj:j%2=0
    · exact ihl _ hg.1 (by simpa [get,hj] using h)
    · exact ihr _ hg.2 (by simpa [get,hj] using h)
variable {n:ℕ}
def calcRow (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (row:Row (Fin n)×ℕ)
    (old:Index) (k:Key):Option STable:=
  let ((i,o),suffix):=row
  let (used,req):=k
  if req&&&suffix≠req then some [] else do
    let raw←joinOpt (fun x=> (get (2^x.val|||used,clear req x) (2^x.val|||used) old).map
      (shiftScale (fun y=>w i x+y) (factor B d i x used))) (o.filter (fun x=>!(used.testBit x.val)))
    pure (aggregate raw)
theorem calc_sound (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (row:Row (Fin n)×ℕ) (rs:List (Row (Fin n)×ℕ))
    (old:Index) (used req:ℕ) (t:STable)
    (hOld:∀ u v a,get (u,v) u old=some a→Related a (tree B d w rs u v))
    (h:calcRow B d w row old (used,req)=some t):
    Related t (tree B d w (row::rs) used req):=by
  obtain ⟨⟨i,o⟩,suffix⟩:=row
  by_cases hc:req&&&suffix≠req
  · simp [calcRow,hc] at h
    subst t
    simpa [tree,hc] using (rel_refl ([]:STable))
  · let f:Fin n→Option STable:=fun x=>(get (2^x.val|||used,clear req x) (2^x.val|||used) old).map
        (shiftScale (fun y=>w i x+y) (factor B d i x used))
    let g:Fin n→STable:=fun x=>shiftScale (fun y=>w i x+y) (factor B d i x used)
        (tree B d w rs (2^x.val|||used) (clear req x))
    let xs:=o.filter (fun x=>!(used.testBit x.val))
    have hh:(joinOpt f xs).map aggregate=some t:=by
      simp only [calcRow,if_neg hc] at h
      change (joinOpt f xs).bind (fun raw=>some (aggregate raw))=some t at h
      cases hj:joinOpt f xs <;> simpa [hj] using h
    cases he:joinOpt f xs with
    | none=>simp [he] at hh
    | some raw=>
      have ht:t=aggregate raw:=by simpa [he] using hh.symm
      subst t
      rw [tree,if_neg hc]
      apply rel_trans (rel_aggregate raw)
      apply join_related f g xs raw he
      intro x hx a ha
      unfold f at ha
      cases hl:get (2^x.val|||used,clear req x) (2^x.val|||used) old with
      | none=>simp [hl] at ha
      | some z=>
        have hz:a=shiftScale (fun y=>w i x+y) (factor B d i x used) z:=by simpa [hl] using ha.symm
        subst a
        exact rel_shiftScale _ _ (hOld _ _ z hl)
def baseTable (k:Key):Option STable:=some (if k.2=0 then [(0,1)] else [])
def layers (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ):
    List (Row (Fin n)×ℕ)→List (List Key)→Option Layer
  | [],[ks]=>build baseTable ks
  | r::rs,ks::rest=>do
    let old←layers B d w rs rest
    build (calcRow B d w r (make n old)) ks
  | _,_=>none
theorem layer_sound (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ))
    (plan:List (List Key)) (L:Layer) (h:layers B d w rs plan=some L):
    ∀ u v a,((u,v),a)∈L→Related a (tree B d w rs u v):=by
  induction rs generalizing plan L with
  | nil=>
    cases plan with
    | nil=>simp [layers] at h
    | cons ks rest=>
      cases rest with
      | cons k rest=>simp [layers] at h
      | nil=>
        intro u v a ha
        have hh:=build_mem baseTable ks L h (u,v) a ha
        have he:a=(if v=0 then [(0,1)] else []) := by simpa [baseTable] using hh.symm
        subst a
        simpa [tree] using rel_refl (if v=0 then ([(0,1)]:STable) else [])
  | cons r rs ih=>
    cases plan with
    | nil=>simp [layers] at h
    | cons ks rest=>
      cases he:layers B d w rs rest with
      | none=>simp [layers,he] at h
      | some old=>
        have hl:build (calcRow B d w r (make n old)) ks=some L:=by simpa [layers,he] using h
        intro u v a ha
        exact calc_sound B d w r rs (make n old) u v a
          (fun u v z hz=>(ih rest old he _ _ _ ) (get_mem old (u,v) u _ z (make_good n old) hz))
          (build_mem _ _ _ hl (u,v) a ha)
def compute (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ)) (req:ℕ) (plan:List (List Key)):Option (Table ℕ):=do
  let L←layers B d w rs plan
  let a←lookup (0,req) L
  pure (aggregate (shiftScale Int.natAbs 1 a))
theorem compute_perm (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ)) (req:ℕ)
    (plan:List (List Key)) (t:Table ℕ) (h:compute B d w rs req plan=some t):
    (scalarFast B d w rs req).Perm t:=by
  cases hl:layers B d w rs plan with
  | none=>simp [compute,hl] at h
  | some L=>
    cases ha:lookup (0,req) L with
    | none=>simp [compute,hl,ha] at h
    | some a=>
      have he:t=aggregate (shiftScale Int.natAbs 1 a):=by simpa [compute,hl,ha] using h.symm
      subst t
      rw [scalarFast_of_tree]
      apply rel_perm _ (keys_nodup_aggregate _) (keys_nodup_aggregate _)
      apply rel_trans (rel_aggregate _)
      apply rel_trans _ (rel_symm (rel_aggregate _))
      exact rel_shiftScale _ _ (rel_symm (layer_sound B d w rs plan L hl 0 req a (lookup_mem _ _ _ ha)))
end HuckelGramMemoTrie106
end

noncomputable section
open scoped BigOperators ComplexOrder
open Matrix HuckelGramLoss73 HuckelBipartiteDet61 HuckelMatrixEnergy59
namespace HuckelGramBridge73
variable {L R:Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
local instance (p:Prop):Decidable p:=Classical.propDecidable p
def B (E:L→R→Prop) (θ:L→R→ℝ):Matrix L R ℂ:=fun i j=>if E i j then Complex.exp (Complex.I*θ i j) else 0
def degree (E:L→R→Prop) (i:R):ℝ:=((Finset.univ.filter (fun a:L=>E a i)).card:ℝ)
def z (A:R→R→Prop) (via:R→R→L) (θ:L→R→ℝ) (i j:R):ℂ:=if A i j then Complex.exp (Complex.I*(θ (via i j) j-θ (via i j) i)) else 1
lemma unit_pair (x y:ℝ):star (Complex.exp (Complex.I*x))*Complex.exp (Complex.I*y)=Complex.exp (Complex.I*(y-x)):=by
  rw [Complex.star_def,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,←Complex.exp_add]
  congr 1
  push_cast
  ring
theorem gram_eq (E:L→R→Prop) (A:R→R→Prop) (via:R→R→L)
    (hcommon:∀ i j:R,i≠j→∀ a:L,(E a i∧E a j)↔A i j∧a=via i j)
    (θ:L→R→ℝ): (B E θ)ᴴ*B E θ=HuckelGramLoss73.gram A (degree E) (z A via θ):=by
  classical
  ext i j
  by_cases hij:i=j
  · subst j
    simp only [HuckelGramLoss73.gram,if_pos rfl,Matrix.mul_apply,Matrix.conjTranspose_apply,B]
    have hd:(degree E i:ℂ)=∑ a:L,if E a i then 1 else 0:=by
      rw [←Finset.sum_filter]
      simp [degree]
    rw [hd]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases h:E a i
    · simp only [if_pos h]
      change star (Complex.exp (Complex.I*(θ a i:ℂ)))*Complex.exp (Complex.I*(θ a i:ℂ))=1
      rw [unit_pair]
      simp
    · simp [h]
  · simp only [HuckelGramLoss73.gram,if_neg hij,Matrix.mul_apply,Matrix.conjTranspose_apply,B]
    by_cases hA:A i j
    · rw [if_pos hA,Finset.sum_eq_single (via i j)]
      · have he: E (via i j) i∧E (via i j) j:=(hcommon i j hij _).mpr ⟨hA,rfl⟩
        simp only [if_pos he.1,if_pos he.2,z,if_pos hA]
        exact unit_pair _ _
      · intro a ha hne
        have hn:¬(E a i∧E a j):=fun he=>hne ((hcommon i j hij a).mp he).2
        by_cases hi:E a i
        · have hj:¬E a j:=fun hj=>hn ⟨hi,hj⟩
          simp [hi,hj]
        · simp [hi]
      · simp
    · rw [if_neg hA]
      apply Finset.sum_eq_zero
      intro a ha
      have hn:¬(E a i∧E a j):=fun he=>hA ((hcommon i j hij a).mp he).1
      by_cases hi:E a i
      · have hj:¬E a j:=fun hj=>hn ⟨hi,hj⟩
        simp [hi,hj]
      · simp [hi]
def full (W:Matrix L R ℂ):Matrix (L⊕R) (L⊕R) ℂ:=Matrix.fromBlocks 0 W Wᴴ 0
lemma full_herm (W:Matrix L R ℂ):(full W).IsHermitian:=by
  unfold full Matrix.IsHermitian
  rw [Matrix.fromBlocks_conjTranspose]
  simp
lemma full_norm_eq (W:Matrix L R ℂ) (t:ℝ):
    ‖(1+((t:ℂ)*Complex.I)•full W).det‖=((1+((t:ℂ)*Complex.I)•full W).det).re:=by
  unfold full
  have h:=block_det_pos W t
  have hr:=Complex.pos_iff.mp h
  have he:((1+((t:ℂ)*Complex.I)•Matrix.fromBlocks 0 W Wᴴ 0).det)=((((1+((t:ℂ)*Complex.I)•Matrix.fromBlocks 0 W Wᴴ 0).det).re):ℂ):=by
    apply Complex.ext <;> simp [hr.2]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
  simp
theorem energy_of_gram_loss (E:L→R→Prop) (A:R→R→Prop) (via:R→R→L)
    (hcommon:∀ i j:R,i≠j→∀ a:L,(E a i∧E a j)↔A i j∧a=via i j) (θ:L→R→ℝ)
    (hc:∀ k,0≤ lossCoeff A (degree E) (z A via θ) k):
    energy (full (B E θ))≤ energy (full (B E fun _ _=>0)):=by
  apply energy_le_of_det_shift _ _ (full_herm _) (full_herm _)
  intro t ht
  rw [full_norm_eq,full_norm_eq]
  unfold full
  rw [block_det_shift,block_det_shift,gram_eq E A via hcommon,gram_eq E A via hcommon]
  have hz:z A via (fun _ _=>0)=fun _ _=>1:=by funext i j;simp [z]
  rw [hz,←Complex.ofReal_pow]
  exact gram_coeff_implies_det A (degree E) (z A via θ) (t^2) (sq_nonneg _) hc
end HuckelGramBridge73
end

noncomputable section
open scoped BigOperators
open HuckelEdgePhase68 HuckelVectorCertificate68 HuckelGramBridge73
namespace HuckelGramPath73
variable {n a b:ℕ}
def singleVec (es:List (Fin n×Fin n)) (u v:Fin n):List ℤ:=
  es.map (fun e=>if e=(u,v) then 1 else if e=(v,u) then -1 else 0)
lemma singleVec_len (es:List (Fin n×Fin n)) (u v:Fin n):(singleVec es u v).length=es.length:=by simp [singleVec]
lemma singleVec_phase (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v) (es:List (Fin n×Fin n))
    (hn:es.Nodup) (ho:∀ e∈es,e.1<e.2) (u v:Fin n) (he:(u,v)∈es∨(v,u)∈es):
    vecPhase θ es (singleVec es u v)=Complex.exp (Complex.I*θ u v):=by
  unfold vecPhase singleVec
  let w:Fin n×Fin n→ℤ:=fun e=>if e=(u,v) then 1 else if e=(v,u) then -1 else 0
  change Complex.exp (Complex.I*(((es.zip (es.map w)).map (fun e=>(e.2:ℝ)*θ e.1.1 e.1.2)).sum:ℝ))=_
  have hzip:∀ l:List (Fin n×Fin n),l.zip (l.map w)=l.map (fun e=>(e,w e)):=by
    intro l;induction l <;> simp [*]
  rw [hzip,List.map_map,←List.sum_toFinset _ hn]
  congr 2
  rcases he with hf|hr
  · have huv:u<v:=ho _ hf
    have hrev:(v,u)∉es:=fun h=>lt_asymm huv (ho _ h)
    rw [Finset.sum_eq_single_of_mem (u,v) (List.mem_toFinset.mpr hf)]
    · simp [w,Function.comp_def]
    · intro e hm hne
      have hne':e≠(v,u):=fun h=>hrev (h ▸ List.mem_toFinset.mp hm)
      simp [w,Function.comp_def,hne,hne']
  · have hvu:v<u:=ho _ hr
    have hfor:(u,v)∉es:=fun h=>lt_asymm hvu (ho _ h)
    rw [Finset.sum_eq_single_of_mem (v,u) (List.mem_toFinset.mpr hr)]
    · have hn':(v,u)≠(u,v):=fun h=>ne_of_lt hvu (congrArg Prod.fst h)
      simp [w,Function.comp_def,hn',hs u v]
    · intro e hm hne
      have hne':e≠(u,v):=fun h=>hfor (h ▸ List.mem_toFinset.mp hm)
      simp [w,Function.comp_def,hne,hne']
def pathVec (es:List (Fin n×Fin n)) (l:Fin a→Fin n) (r:Fin b→Fin n)
    (A:Fin b→Fin b→Prop) [DecidableRel A] (via:Fin b→Fin b→Fin a) (i j:Fin b):List ℤ:=
  if A j i then List.zipWith (·+·) (singleVec es (l (via j i)) (r i)) (singleVec es (r j) (l (via j i)))
  else List.replicate es.length 0
lemma pathVec_len (es:List (Fin n×Fin n)) (l:Fin a→Fin n) (r:Fin b→Fin n)
    (A:Fin b→Fin b→Prop) [DecidableRel A] (via:Fin b→Fin b→Fin a) (i j:Fin b):
    (pathVec es l r A via i j).length=es.length:=by
  unfold pathVec
  split <;> simp [singleVec]
lemma pathVec_phase (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v) (es:List (Fin n×Fin n))
    (hn:es.Nodup) (ho:∀ e∈es,e.1<e.2) (l:Fin a→Fin n) (r:Fin b→Fin n)
    (A:Fin b→Fin b→Prop) [DecidableRel A] (via:Fin b→Fin b→Fin a)
    (hvia:∀ i j,A j i→(((l (via j i),r i)∈es∨(r i,l (via j i))∈es)∧((r j,l (via j i))∈es∨(l (via j i),r j)∈es)))
    (i j:Fin b):
    z A via (fun x y=>θ (l x) (r y)) j i=vecPhase θ es (pathVec es l r A via i j):=by
  unfold z pathVec
  split_ifs with h
  · obtain ⟨h1,h2⟩:=hvia i j h
    rw [phase_add θ es _ _ (singleVec_len _ _ _) (singleVec_len _ _ _),singleVec_phase θ hs es hn ho _ _ h1,singleVec_phase θ hs es hn ho _ _ h2,←Complex.exp_add]
    congr 1
    rw [hs (l (via j i)) (r j)]
    push_cast
    ring
  · change 1=Complex.exp (Complex.I*vecAngle θ es (List.replicate es.length 0))
    simp [HuckelGramVector73.zeroAngle]
lemma diag_z (θ:Fin n→Fin n→ℝ) (l:Fin a→Fin n) (r:Fin b→Fin n)
    (A:Fin b→Fin b→Prop) (via:Fin b→Fin b→Fin a) (i:Fin b):
    z A via (fun x y=>θ (l x) (r y)) i i=1:=by
  unfold z
  split <;> simp
end HuckelGramPath73
end

noncomputable section
open scoped BigOperators
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open HuckelGramPath73 HuckelEdgePhase68 HuckelVectorCertificate68 HuckelGramBridge73
namespace HuckelGramGauge77
variable {n a b:ℕ}
abbrev V:=ℤ×ℤ×Bool
def Potential (θ:Fin n→Fin n→ℝ) (paths:Fin n→List (Fin n×Fin n)) (i:Fin n):ℝ:=
  ((paths i).map (fun e=>θ e.1 e.2)).sum
def gauge (θ:Fin n→Fin n→ℝ) (paths:Fin n→List (Fin n×Fin n)) (i j:Fin n):ℝ:=
  θ i j+Potential θ paths i-Potential θ paths j
def treeEdge (paths:Fin n→List (Fin n×Fin n)) (u v:Fin n):Prop:=
  paths v=paths u++[(u,v)]∨paths u=paths v++[(v,u)]
instance (paths:Fin n→List (Fin n×Fin n)) (u v:Fin n):Decidable (treeEdge paths u v):=by unfold treeEdge;infer_instance
lemma gauge_skew (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v)
    (paths:Fin n→List (Fin n×Fin n)):∀ u v,gauge θ paths v u= -gauge θ paths u v:=by
  intro u v
  unfold gauge
  rw [hs u v]
  ring
lemma gauge_tree_zero (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v)
    (paths:Fin n→List (Fin n×Fin n)) (u v:Fin n) (h:treeEdge paths u v):
    gauge θ paths u v=0:=by
  rcases h with h|h
  · unfold gauge Potential
    rw [h,List.map_append,List.sum_append]
    simp <;> ring
  · unfold gauge Potential
    rw [h,List.map_append,List.sum_append]
    simp [hs u v]
def ambientPotential (sites:Fin n→V) (paths:Fin n→List (Fin n×Fin n)) (θ:V→V→ℝ) (v:V):ℝ:=
  ∑ i:Fin n,if sites i=v then Potential (fun x y=>θ (sites x) (sites y)) paths i else 0
lemma ambient_at (sites:Fin n→V) (hs:Function.Injective sites) (paths:Fin n→List (Fin n×Fin n))
    (θ:V→V→ℝ) (i:Fin n):ambientPotential sites paths θ (sites i)=
      Potential (fun x y=>θ (sites x) (sites y)) paths i:=by
  classical
  simp [ambientPotential,hs.eq_iff]
def ambientGauge (sites:Fin n→V) (paths:Fin n→List (Fin n×Fin n)) (θ:V→V→ℝ) (u v:V):ℝ:=
  θ u v + ambientPotential sites paths θ u - ambientPotential sites paths θ v
lemma ambient_gauge_sites (sites:Fin n→V) (hs:Function.Injective sites) (paths:Fin n→List (Fin n×Fin n))
    (θ:V→V→ℝ) (i j:Fin n):ambientGauge sites paths θ (sites i) (sites j)=
      gauge (fun x y=>θ (sites x) (sites y)) paths i j:=by
  simp [ambientGauge,gauge,ambient_at sites hs]
lemma ambient_gauge_skew (sites:Fin n→V) (paths:Fin n→List (Fin n×Fin n)) (θ:V→V→ℝ)
    (hs:∀ u v,θ v u= -θ u v):∀ u v,ambientGauge sites paths θ v u= -ambientGauge sites paths θ u v:=by
  intro u v
  unfold ambientGauge
  rw [hs u v]
  ring
lemma ambient_energy (H:Finset (ℤ×ℤ)) (sites:Fin n→V) (paths:Fin n→List (Fin n×Fin n)) (θ:V→V→ℝ):
    traceAbs (hamiltonian H (ambientGauge sites paths θ))=traceAbs (hamiltonian H θ):=
  traceAbs_gauge H θ (ambientPotential sites paths θ)
lemma singleVec_absent (es:List (Fin n×Fin n)) (u v:Fin n) (hf:(u,v)∉es) (hr:(v,u)∉es):
    singleVec es u v=List.replicate es.length 0:=by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    have he1:e≠(u,v):=fun h=>hf (by simp [h])
    have he2:e≠(v,u):=fun h=>hr (by simp [h])
    have ht1:(u,v)∉es:=fun h=>hf (by simp [h])
    have ht2:(v,u)∉es:=fun h=>hr (by simp [h])
    have hi:=ih ht1 ht2
    unfold singleVec at hi
    simp [singleVec,he1,he2,List.replicate_succ,hi]
lemma singleVec_phase_zero (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v) (es:List (Fin n×Fin n))
    (hn:es.Nodup) (ho:∀ e∈es,e.1<e.2) (u v:Fin n)
    (he:(u,v)∈es∨(v,u)∈es∨θ u v=0):
    vecPhase θ es (singleVec es u v)=Complex.exp (Complex.I*θ u v):=by
  by_cases hf:(u,v)∈es
  · exact singleVec_phase θ hs es hn ho u v (Or.inl hf)
  · by_cases hr:(v,u)∈es
    · exact singleVec_phase θ hs es hn ho u v (Or.inr hr)
    · have hz:θ u v=0:=(he.resolve_left hf).resolve_left hr
      rw [singleVec_absent es u v hf hr]
      change Complex.exp (Complex.I*vecAngle θ es (List.replicate es.length 0))=_
      simp [HuckelGramVector73.zeroAngle,hz]
lemma pathVec_phase_zero (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v)
    (es:List (Fin n×Fin n)) (hn:es.Nodup) (ho:∀ e∈es,e.1<e.2) (l:Fin a→Fin n) (r:Fin b→Fin n)
    (A:Fin b→Fin b→Prop) [DecidableRel A] (via:Fin b→Fin b→Fin a)
    (hvia:∀ i j,A j i→(((l (via j i),r i)∈es∨(r i,l (via j i))∈es∨θ (l (via j i)) (r i)=0)∧
      ((r j,l (via j i))∈es∨(l (via j i),r j)∈es∨θ (r j) (l (via j i))=0)))
    (i j:Fin b):z A via (fun x y=>θ (l x) (r y)) j i=vecPhase θ es (pathVec es l r A via i j):=by
  unfold z pathVec
  split_ifs with h
  · obtain ⟨h1,h2⟩:=hvia i j h
    rw [phase_add θ es _ _ (singleVec_len _ _ _) (singleVec_len _ _ _),
      singleVec_phase_zero θ hs es hn ho _ _ h1,singleVec_phase_zero θ hs es hn ho _ _ h2,←Complex.exp_add]
    congr 1
    rw [hs (l (via j i)) (r j)]
    push_cast
    ring
  · change 1=Complex.exp (Complex.I*vecAngle θ es (List.replicate es.length 0))
    simp [HuckelGramVector73.zeroAngle]
end HuckelGramGauge77
end

noncomputable section
open HuckelGramAllRows73 HuckelAssignmentTable68 HuckelGramLoss73
open HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyAgg77 HuckelGramPolyBound78
open HuckelGramPolyFast78 HuckelGramEnum74 HuckelAssignmentEnum68 HuckelGramPolyPacked77 HuckelGramPolyBase77
open HuckelGramPacked74 HuckelGramFixed73 HuckelCoefficientTable68 HuckelAssignmentCert68 HuckelEdgePhase68 HuckelThreeHex60
namespace HuckelGramMemoCert105
variable {r n:ℕ}
def decodeEnc (rad len:ℕ) (t:NTable):PTable:=
  t.map (fun p=>(p.1,HuckelWidePack74.unpack rad len ((p.2+(HuckelWidePack74.offset rad len:ℤ)).toNat)))
lemma decode_enc (rad len:ℕ) (t:PTable) (hl:allLen len t) (hb:bounded rad t):
    decodeEnc rad len (encTable (HuckelWidePack74.base rad:ℤ) t)=t:=by
  unfold decodeEnc encTable
  rw [List.map_map]
  have hh:∀ p∈t,((fun q:ℕ×ℤ=> (q.1,HuckelWidePack74.unpack rad len ((q.2+(HuckelWidePack74.offset rad len:ℤ)).toNat))) ∘
      (fun p:ℕ×Poly=>(p.1,enc (HuckelWidePack74.base rad:ℤ) p.2))) p=p:=by
    intro p hp
    simp only [Function.comp_apply,Prod.mk.eta]
    congr 1
    have hlen:=hl p hp
    rw [←hlen,enc_eq,←HuckelWidePack74.signed_offset_pack rad p.2 (hb p hp),Int.toNat_natCast]
    exact HuckelWidePack74.unpack_pack rad p.2 (hb p hp)
  exact (List.map_congr_left hh).trans (List.map_id t)
theorem table_perm (rad len:ℕ) (a b:PTable) (ha:allLen len a) (hb:allLen len b)
    (hba:bounded rad a) (hbb:bounded rad b)
    (he:(encTable (HuckelWidePack74.base rad:ℤ) a).Perm (encTable (HuckelWidePack74.base rad:ℤ) b)):a.Perm b:=by
  have hp:=he.map (fun p:ℕ×ℤ=>(p.1,HuckelWidePack74.unpack rad len ((p.2+(HuckelWidePack74.offset rad len:ℤ)).toNat)))
  change (decodeEnc rad len (encTable (HuckelWidePack74.base rad:ℤ) a)).Perm (decodeEnc rad len (encTable (HuckelWidePack74.base rad:ℤ) b)) at hp
  rwa [decode_enc rad len a ha hba,decode_enc rad len b hb hbb] at hp
theorem certified_perm (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ)
    (B D:ℕ) (hd:∀ i,d i≤ D) (hr:rs.length=r) (hb:∀ p∈rs,p.1.2.length≤ B)
    (expected:PTable) (heLen:allLen (r+1) expected)
    (heBound:bounded (B^r*(1+D)^r) expected)
    (he:(scalarFast (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) d code rs req).Perm
      (encTable (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) expected)):
    (fast d code rs req).Perm expected:=by
  have hfast:fast d code rs req=polyAgg (rowsPre d code rs req):=rfl
  have haLen:allLen (r+1) (fast d code rs req):=by
    rw [hfast]
    exact allLen_polyAgg _ _ (pre_len d code rs req D hd hr)
  have haBound:bounded (B^r*(1+D)^r) (fast d code rs req):=by
    rw [hfast]
    intro p hp x hx
    have h1:=abs_le_mass x p.2 hx
    have h2:=mass_le_total p _ hp
    have h3:=total_polyAgg (rowsPre d code rs req)
    have h4:=pre_mass d code rs req B D hd hr hb
    omega
  have haEnc:(encTable (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) (fast d code rs req)).Perm
      (encTable (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) expected):=by
    rw [enc_fast]
    exact he
  exact table_perm (B^r*(1+D)^r) (r+1) _ _ haLen heLen haBound heBound haEnc
theorem verified_expectedGram (A:Fin r→Fin r→Prop) (opts:Fin r→List (Fin r))
    (hopts:∀ i j,j∈opts i↔j=i∨A j i) (hn:∀ i,(opts i).Nodup)
    (d:Fin r→ℕ) (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (hb:∀ i j,∀ z∈w i j,-1≤ z∧z≤1) (z:Fin r→Fin r→ℂ)
    (hz:∀ i j,z j i=vecPhase θ es (w i j)) (hdiag:∀ i,z i i=1) (k:ℕ)
    (expected:PTable) (hTab:(packedPoly d opts es w).Perm expected)
    (as:List (Allocation (List ℤ))) (hA:∀ a∈as,validAlloc es.length a)
    (hR:∀ p∈residual (decodePoly es r expected k) as,0≤ p.2):
    0≤ HuckelGramLoss73.lossCoeff A (fun i=>(d i:ℝ)) z k:=by
  rw [←eval_allRows A opts hopts hn d θ es w hw z hz hdiag k,←eval_packed d opts es w hw hb θ k]
  have hperm:(decoded d opts es w k).Perm (decodePoly es r expected k):=by
    rw [←decodePoly_eq]
    exact ((hTab.map (fun p=> (p.1,coefAt p.2 k))).map (fun p=>(HuckelAssignmentTable68.canon (HuckelWidePack74.unpack r es.length (HuckelWidePack74.offset r es.length+p.1)),p.2)))
  have heval:eval (fun w=>loss (vecPhase θ es w)) (decoded d opts es w k)=eval (fun w=>loss (vecPhase θ es w)) (decodePoly es r expected k):=
    (hperm.map _).sum_eq
  rw [heval]
  exact verified_coeff θ es _ as hA hR
end HuckelGramMemoCert105
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators
open Matrix HuckelGramBridge73 HuckelMatrixEnergy59
namespace HuckelGramGroundBridge73
abbrev V:=ℤ×ℤ×Bool
abbrev Cell:=ℤ×ℤ
variable {a b:ℕ}
def vertexEquiv (H:Finset Cell) (f:Fin a⊕Fin b→V) (hi:Function.Injective f)
    (hs:Finset.univ.image f=verts H):(Fin a⊕Fin b)≃verts H:=
  Equiv.ofBijective (fun i=>⟨f i,by rw [←hs];exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun i j h=>hi (congrArg Subtype.val h),fun v=>by
      have hm:v.val∈Finset.univ.image f:=by rw [hs];exact v.property
      obtain ⟨i,_,he⟩:=Finset.mem_image.mp hm
      exact ⟨i,Subtype.ext he⟩⟩
lemma star_exp (x:ℝ):star (Complex.exp (Complex.I*x))=Complex.exp (Complex.I*(-x:ℝ)):=by
  rw [Complex.star_def,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  push_cast
  ring
theorem block_eq (H:Finset Cell) (l:Fin a→V) (r:Fin b→V)
    (hsites:Finset.univ.image (Sum.elim l r)=verts H)
    (hinj:Function.Injective (Sum.elim l r))
    (E:Fin a→Fin b→Prop)
    (hLL:∀ i j,¬IsEdge H (l i) (l j)) (hRR:∀ i j,¬IsEdge H (r i) (r j))
    (hLR:∀ i j,IsEdge H (l i) (r j)↔E i j)
    (hRL:∀ i j,IsEdge H (r j) (l i)↔E i j)
    (θ:V→V→ℝ) (hs:∀ u v,θ v u= -θ u v):
    (hamiltonian H θ).submatrix (vertexEquiv H (Sum.elim l r) hinj hsites) (vertexEquiv H (Sum.elim l r) hinj hsites)=
      full (B E (fun i j=>θ (l i) (r j))):=by
  classical
  ext i j
  cases i with
  | inl i=>cases j with
    | inl j=>
      change (if IsEdge H (l i) (l j) then Complex.exp (Complex.I*(θ (l i) (l j):ℂ)) else 0)=0
      rw [if_neg (hLL i j)]
    | inr j=>
      change (if IsEdge H (l i) (r j) then Complex.exp (Complex.I*(θ (l i) (r j):ℂ)) else 0)=
        (if E i j then Complex.exp (Complex.I*(θ (l i) (r j):ℂ)) else 0)
      rw [hLR]
  | inr i=>cases j with
    | inl j=>
      change (if IsEdge H (r i) (l j) then Complex.exp (Complex.I*(θ (r i) (l j):ℂ)) else 0)=
        star (if E j i then Complex.exp (Complex.I*(θ (l j) (r i):ℂ)) else 0)
      rw [hRL]
      by_cases h:E j i
      · rw [if_pos h,if_pos h,star_exp,hs (l j) (r i)]
      · simp [h]
    | inr j=>
      change (if IsEdge H (r i) (r j) then Complex.exp (Complex.I*(θ (r i) (r j):ℂ)) else 0)=0
      rw [if_neg (hRR i j)]
theorem energy_eq_block (H:Finset Cell) (l:Fin a→V) (r:Fin b→V)
    (hsites:Finset.univ.image (Sum.elim l r)=verts H) (hinj:Function.Injective (Sum.elim l r))
    (E:Fin a→Fin b→Prop) (hLL:∀ i j,¬IsEdge H (l i) (l j)) (hRR:∀ i j,¬IsEdge H (r i) (r j))
    (hLR:∀ i j,IsEdge H (l i) (r j)↔E i j) (hRL:∀ i j,IsEdge H (r j) (l i)↔E i j)
    (θ:V→V→ℝ) (hs:∀ u v,θ v u= -θ u v):
    traceAbs (hamiltonian H θ)=energy (full (B E (fun i j=>θ (l i) (r j)))):=by
  classical
  let e:=vertexEquiv H (Sum.elim l r) hinj hsites
  have he:=block_eq H l r hsites hinj E hLL hRR hLR hRL θ hs
  change (hamiltonian H θ).submatrix e e=_ at he
  rw [←he]
  unfold traceAbs energy
  have h:=Matrix.charpoly_reindex e.symm (hamiltonian H θ)
  change ((hamiltonian H θ).submatrix e e).charpoly=(hamiltonian H θ).charpoly at h
  rw [h]
end HuckelGramGroundBridge73
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace HuckelGramMemoTrieSix106P02
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)}
def sites:Fin 23→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),((-1),2,false),((-1),2,true),((-1),3,false),((-1),3,true),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(0,3,true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(1,1,true)]
def lidx:Fin 12→Fin 23:=![2,4,6,8,10,12,14,16,17,19,21,22]
def ridx:Fin 11→Fin 23:=![0,1,3,5,7,9,11,13,15,18,20]
def lsite (i:Fin 12):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 11):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 11)):=[[0,1],[1,2],[2,3],[3,4],[0,5],[1,5,6],[2,6,7],[3,7,8],[4,8],[5,9],[6,9,10],[7,10]]
def E (i:Fin 12) (j:Fin 11):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 12) (j:Fin 11):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 11)):=[[0,1,5],[0,1,2,5,6],[1,2,3,6,7],[2,3,4,7,8],[3,4,8],[0,1,5,6,9],[1,2,5,6,7,9,10],[2,3,6,7,8,10],[3,4,7,8],[5,6,9,10],[6,7,9,10]]
def opts (i:Fin 11):List (Fin 11):=go[i.val]?.getD []
def A (i j:Fin 11):Prop:=i≠j∧j∈opts i
instance (i j:Fin 11):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 12)):=[[0,0,0,0,0,4,0,0,0,0,0],[0,0,1,0,0,5,5,0,0,0,0],[0,1,0,2,0,0,6,6,0,0,0],[0,0,2,0,3,0,0,7,7,0,0],[0,0,0,3,0,0,0,0,8,0,0],[4,5,0,0,0,0,5,0,0,9,0],[0,5,6,0,0,5,0,6,0,10,10],[0,0,6,7,0,0,6,0,7,0,11],[0,0,0,7,8,0,0,7,0,0,0],[0,0,0,0,0,9,10,0,0,0,10],[0,0,0,0,0,0,10,11,0,10,0]]
def via (i j:Fin 11):Fin 12:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 11):ℕ:=([2,3,3,3,2,3,3,3,2,2,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 23×Fin 23):=[(9,12),(11,14),(13,16),(15,17),(18,21),(20,22)]
def pathList:List (List (Fin 23×Fin 23)) := [[],[(0,2),(2,1)],[(0,2)],[(0,2),(2,1),(1,4),(4,3)],[(0,2),(2,1),(1,4)],[(0,2),(2,1),(1,4),(4,3),(3,6),(6,5)],[(0,2),(2,1),(1,4),(4,3),(3,6)],[(0,2),(2,1),(1,4),(4,3),(3,6),(6,5),(5,8),(8,7)],[(0,2),(2,1),(1,4),(4,3),(3,6),(6,5),(5,8)],[(0,10),(10,9)],[(0,10)],[(0,2),(2,1),(1,12),(12,11)],[(0,2),(2,1),(1,12)],[(0,2),(2,1),(1,4),(4,3),(3,14),(14,13)],[(0,2),(2,1),(1,4),(4,3),(3,14)],[(0,2),(2,1),(1,4),(4,3),(3,6),(6,5),(5,16),(16,15)],[(0,2),(2,1),(1,4),(4,3),(3,6),(6,5),(5,16)],[(0,2),(2,1),(1,4),(4,3),(3,6),(6,5),(5,8),(8,7),(7,17)],[(0,10),(10,9),(9,19),(19,18)],[(0,10),(10,9),(9,19)],[(0,2),(2,1),(1,12),(12,11),(11,21),(21,20)],[(0,2),(2,1),(1,12),(12,11),(11,21)],[(0,2),(2,1),(1,4),(4,3),(3,14),(14,13),(13,22)]]
def paths (i:Fin 23):List (Fin 23×Fin 23):=pathList[i.val]?.getD []
def w (i j:Fin 11):List ℤ:=pathVec es lidx ridx A via i j
local instance (u v:ℤ×ℤ×Bool):Decidable (IsEdge H u v):=by unfold IsEdge;infer_instance
set_option maxHeartbeats 0 in
theorem hinj:Function.Injective (Sum.elim lsite rsite):=by decide +kernel
set_option maxHeartbeats 0 in
theorem hsites:Finset.univ.image (Sum.elim lsite rsite)=verts H:=by decide +kernel
theorem hLL:∀ i j,¬IsEdge H (lsite i) (lsite j):=by decide +kernel
theorem hRR:∀ i j,¬IsEdge H (rsite i) (rsite j):=by decide +kernel
theorem hLR:∀ i j,IsEdge H (lsite i) (rsite j)↔E i j:=by decide +kernel
theorem hRL:∀ i j,IsEdge H (rsite j) (lsite i)↔E i j:=by decide +kernel
theorem hcommon:∀ i j,i≠j→∀ x,(E x i∧E x j)↔A i j∧x=via i j:=by decide +kernel
theorem hopts:∀ i j,j∈opts i↔j=i∨A j i:=by decide +kernel
theorem hn:∀ i,(opts i).Nodup:=by decide +kernel
theorem hes:es.Nodup:=by decide +kernel
theorem ho:∀ e∈es,e.1<e.2:=by decide +kernel
theorem hsiteInj:Function.Injective sites:=by decide +kernel
theorem hvia:∀ i j,A j i→(((lidx (via j i),ridx i)∈es∨(ridx i,lidx (via j i))∈es∨treeEdge paths (lidx (via j i)) (ridx i))∧((ridx j,lidx (via j i))∈es∨(lidx (via j i),ridx j)∈es∨treeEdge paths (ridx j) (lidx (via j i)))):=by decide +kernel
theorem hvec:∀ i j,∀ x∈w i j,-1≤ x∧x≤1:=by decide +kernel
lemma deg_count:∀ i:Fin 11,(Finset.univ.filter (fun x:Fin 12=>E x i)).card=d i:=by decide +kernel
lemma deg_eq:degree E=fun i=>(d i:ℝ):=by funext i;unfold degree;rw [Finset.filter_congr_decidable _ _ _,deg_count]
def alloc:List (List (Allocation (List ℤ))):=[[],[],[],[],[],[],[([0,0,(-1),0,0,(-1)],[0,1,0,0,0,(-1)],[0,(-1),(-1),0,0,0],2),([1,0,0,0,(-1),(-1)],[0,1,0,0,0,(-1)],[1,(-1),0,0,(-1),0],2),([0,(-1),0,0,(-1),0],[1,0,0,0,(-1),0],[(-1),(-1),0,0,0,0],2)],[([0,0,(-1),0,0,(-1)],[0,1,0,0,0,(-1)],[0,(-1),(-1),0,0,0],16),([1,0,0,0,(-1),(-1)],[0,1,0,0,0,(-1)],[1,(-1),0,0,(-1),0],18),([0,(-1),0,0,(-1),0],[1,0,0,0,(-1),0],[(-1),(-1),0,0,0,0],20)],[([0,0,(-1),(-1),0,(-1)],[0,1,0,0,0,(-1)],[0,(-1),(-1),(-1),0,0],2),([0,0,(-1),0,0,(-1)],[0,1,0,0,0,(-1)],[0,(-1),(-1),0,0,0],44),([1,0,0,0,(-1),(-1)],[1,0,0,0,(-1),0],[0,0,0,0,0,(-1)],54),([0,(-1),(-1),0,(-1),0],[1,0,(-1),0,(-1),0],[(-1),(-1),0,0,0,0],2),([(-1),0,(-1),0,0,(-1)],[0,1,(-1),0,0,(-1)],[(-1),(-1),0,0,0,0],2),([0,0,(-1),0,(-1),(-1)],[1,0,(-1),0,(-1),(-1)],[(-1),0,0,0,0,0],2),([0,(-1),0,0,(-1),0],[1,0,0,0,(-1),0],[(-1),(-1),0,0,0,0],66)],[([0,0,(-1),(-1),0,(-1)],[0,1,0,0,0,(-1)],[0,(-1),(-1),(-1),0,0],10),([0,0,(-1),0,0,(-1)],[0,1,0,0,0,(-1)],[0,(-1),(-1),0,0,0],48),([1,0,0,0,(-1),(-1)],[1,1,0,0,(-1),(-1)],[0,(-1),0,0,0,0],62),([1,0,0,1,(-1),(-1)],[1,0,0,0,(-1),0],[0,0,0,1,0,(-1)],2),([1,0,0,(-1),(-1),(-1)],[1,1,0,(-1),(-1),(-1)],[0,(-1),0,0,0,0],2),([0,(-1),(-1),0,(-1),0],[0,(-1),(-1),0,0,0],[0,0,0,0,(-1),0],8),([(-1),0,(-1),0,0,(-1)],[0,1,(-1),0,0,(-1)],[(-1),(-1),0,0,0,0],8),([0,0,(-1),0,(-1),(-1)],[1,0,(-1),0,(-1),(-1)],[(-1),0,0,0,0,0],10),([0,(-1),0,0,(-1),0],[0,(-1),0,0,0,0],[0,0,0,0,(-1),0],84),([0,(-1),0,1,(-1),0],[1,0,0,0,(-1),0],[(-1),(-1),0,1,0,0],2),([0,(-1),0,(-1),(-1),0],[1,0,0,0,(-1),0],[(-1),(-1),0,(-1),0,0],2)],[([0,0,(-1),(-1),0,(-1)],[0,1,(-1),(-1),0,(-1)],[0,(-1),0,0,0,0],12),([0,0,(-1),0,0,(-1)],[0,1,0,0,0,(-1)],[0,(-1),(-1),0,0,0],18),([1,0,0,0,(-1),(-1)],[1,1,0,0,(-1),(-1)],[0,(-1),0,0,0,0],20),([1,0,0,1,(-1),(-1)],[1,0,0,0,(-1),0],[0,0,0,1,0,(-1)],4),([1,0,0,(-1),(-1),(-1)],[1,1,0,(-1),(-1),(-1)],[0,(-1),0,0,0,0],4),([0,(-1),(-1),(-1),(-1),0],[1,(-1),(-1),(-1),(-1),0],[(-1),0,0,0,0,0],2),([(-1),0,(-1),(-1),0,(-1)],[0,1,0,0,0,(-1)],[(-1),(-1),(-1),(-1),0,0],2),([0,0,(-1),(-1),(-1),(-1)],[1,0,(-1),(-1),(-1),(-1)],[(-1),0,0,0,0,0],2),([0,(-1),(-1),0,(-1),0],[1,(-1),(-1),0,(-1),0],[(-1),0,0,0,0,0],8),([(-1),0,(-1),0,0,(-1)],[0,0,(-1),0,0,0],[(-1),0,0,0,0,(-1)],8),([0,0,(-1),0,(-1),(-1)],[0,0,(-1),0,0,0],[0,0,0,0,(-1),(-1)],14),([0,(-1),0,0,(-1),0],[0,(-1),0,0,0,0],[0,0,0,0,(-1),0],34),([0,(-1),0,1,(-1),0],[1,0,0,0,(-1),0],[(-1),(-1),0,1,0,0],4),([0,(-1),0,(-1),(-1),0],[0,(-1),0,0,0,0],[0,0,0,(-1),(-1),0],4)],[([0,0,(-1),(-1),0,(-1)],[0,0,(-1),0,0,0],[0,0,0,(-1),0,(-1)],1),([0,0,(-1),(-1),0,(-1)],[0,1,(-1),0,0,(-1)],[0,(-1),0,(-1),0,0],1),([0,0,(-1),0,0,(-1)],[0,1,(-1),0,0,(-1)],[0,(-1),0,0,0,0],2),([0,(-1),(-1),(-1),(-1),0],[1,(-1),(-1),0,(-1),0],[(-1),0,0,(-1),0,0],2),([(-1),0,(-1),(-1),0,(-1)],[0,(-1),0,0,0,0],[(-1),1,(-1),(-1),0,(-1)],1),([(-1),0,(-1),(-1),0,(-1)],[0,(-1),(-1),0,0,0],[(-1),1,0,(-1),0,(-1)],1),([0,0,(-1),(-1),(-1),(-1)],[1,0,(-1),(-1),(-1),0],[(-1),0,0,0,0,(-1)],3),([0,0,(-1),(-1),(-1),(-1)],[0,(-1),0,0,0,0],[0,1,(-1),(-1),(-1),(-1)],1),([0,(-1),(-1),0,(-1),0],[0,(-1),(-1),0,0,0],[0,0,0,0,(-1),0],2),([(-1),0,(-1),0,0,(-1)],[0,(-1),(-1),0,0,0],[(-1),1,0,0,0,(-1)],1),([(-1),0,(-1),0,0,(-1)],[0,0,0,0,0,(-1)],[(-1),0,(-1),0,0,0],1),([0,0,(-1),0,(-1),(-1)],[1,1,0,0,(-1),(-1)],[(-1),(-1),(-1),0,0,0],2),([0,0,(-1),0,(-1),(-1)],[1,0,(-1),0,(-1),(-1)],[(-1),0,0,0,0,0],2),([0,(-1),0,0,(-1),0],[0,(-1),0,0,0,0],[0,0,0,0,(-1),0],2)]]
def as (k:ℕ):List (Allocation (List ℤ)):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 12):∀ a∈as k.val,validAlloc es.length a:=by fin_cases k <;> decide +kernel
def expectedTable : PTable := [(0,[1,28,335,2245,9281,24569,41857,44960,29007,10281,1693,87]),(6436320,[0,0,0,2,36,262,992,2096,2464,1516,424,40]),(6716160,[0,0,0,0,0,2,26,128,298,332,156,22]),(279840,[0,0,0,2,36,260,972,2020,2326,1394,376,30]),(12167,[0,0,0,2,40,320,1318,2992,3712,2336,624,46]),(6448487,[0,0,0,0,0,0,2,22,84,134,84,14]),(6424153,[0,0,0,0,0,0,2,22,84,134,84,14]),(6728327,[0,0,0,0,0,0,0,0,2,12,20,8]),(292007,[0,0,0,0,0,0,2,20,70,102,56,8]),(267673,[0,0,0,0,0,0,2,20,70,102,56,8]),(6703993,[0,0,0,0,0,0,0,0,2,12,20,8]),(12696,[0,0,0,0,0,2,28,144,338,366,166,22]),(6449016,[0,0,0,0,0,0,0,2,18,50,46,10]),(6728856,[0,0,0,0,0,0,0,0,0,2,8,6]),(292536,[0,0,0,0,0,0,0,0,2,10,14,6]),(267144,[0,0,0,0,0,0,0,0,2,10,14,6]),(529,[0,0,0,2,34,230,798,1524,1602,886,232,22]),(6436849,[0,0,0,0,0,2,24,106,214,198,76,10]),(6716689,[0,0,0,0,0,0,0,2,14,32,26,6]),(280369,[0,0,0,0,0,0,2,16,46,58,32,6]),(279311,[0,0,0,0,0,0,2,16,46,58,32,6]),(12719,[0,0,0,0,0,0,0,2,16,42,40,10]),(6449039,[0,0,0,0,0,0,0,0,(-2),(-10),(-12),(-2)]),(6728879,[0,0,0,0,0,0,0,0,0,2,6,4]),(292559,[0,0,0,0,0,0,0,0,0,2,6,4]),(552,[0,0,0,0,0,2,22,92,182,172,70,10]),(6436872,[0,0,0,0,0,0,(-2),(-16),(-44),(-48),(-18),(-2)]),(6716712,[0,0,0,0,0,0,0,2,12,24,18,4]),(280392,[0,0,0,0,0,0,0,2,12,24,18,4]),(23,[0,0,0,2,34,234,840,1686,1880,1086,276,20]),(6716183,[0,0,0,0,0,0,(-2),(-18),(-54),(-62),(-20),0]),(279863,[0,0,0,0,0,2,24,106,216,202,70,4]),(12190,[0,0,0,0,0,0,2,18,56,70,30,2]),(6728350,[0,0,0,0,0,0,0,0,0,(-2),(-4),0]),(292030,[0,0,0,0,0,0,0,0,2,8,8,0]),(12144,[0,0,0,0,0,0,2,18,56,70,30,2]),(267696,[0,0,0,0,0,0,0,0,2,8,8,0]),(6704016,[0,0,0,0,0,0,0,0,0,(-2),(-4),0]),(6436343,[0,0,0,0,0,2,24,108,226,220,86,10]),(6448510,[0,0,0,0,0,0,0,0,2,10,12,2]),(6424176,[0,0,0,0,0,0,0,0,2,10,12,2]),(12720,[0,0,0,0,0,0,0,0,0,2,8,6]),(6449040,[0,0,0,0,0,0,0,0,0,0,(-2),(-2)]),(6728880,[0,0,0,0,0,0,0,0,0,0,(-2),(-4)]),(292560,[0,0,0,0,0,0,0,0,0,0,(-2),(-2)]),(553,[0,0,0,0,0,0,0,2,14,32,26,6]),(6436873,[0,0,0,0,0,0,0,0,(-2),(-8),(-8),(-2)]),(6716713,[0,0,0,0,0,0,0,0,(-2),(-10),(-14),(-4)]),(280393,[0,0,0,0,0,0,0,0,(-2),(-8),(-8),(-2)]),(24,[0,0,0,0,0,2,26,126,284,300,130,16]),(6716184,[0,0,0,0,0,0,0,2,16,40,36,10]),(279864,[0,0,0,0,0,0,(-2),(-20),(-66),(-84),(-34),(-2)]),(12191,[0,0,0,0,0,0,0,0,2,10,12,2]),(6728351,[0,0,0,0,0,0,0,0,0,0,2,2]),(292031,[0,0,0,0,0,0,0,0,0,(-2),(-4),0]),(12143,[0,0,0,0,0,0,0,0,2,10,12,2]),(267697,[0,0,0,0,0,0,0,0,0,(-2),(-4),0]),(6704017,[0,0,0,0,0,0,0,0,0,0,2,2]),(6436344,[0,0,0,0,0,0,0,2,16,40,36,10]),(6448511,[0,0,0,0,0,0,0,0,0,0,2,2]),(6424177,[0,0,0,0,0,0,0,0,0,0,2,2]),(1,[0,0,0,2,38,288,1120,2394,2800,1686,454,38]),(6436321,[0,0,0,0,0,0,2,20,70,106,68,14]),(6436319,[0,0,0,0,0,0,2,20,70,106,68,14]),(12168,[0,0,0,0,0,0,2,22,82,122,66,8]),(6448488,[0,0,0,0,0,0,0,0,0,2,6,4]),(6424152,[0,0,0,0,0,0,0,0,0,2,6,4]),(12166,[0,0,0,0,0,0,2,22,82,122,66,8]),(6424154,[0,0,0,0,0,0,0,0,0,2,6,4]),(6448486,[0,0,0,0,0,0,0,0,0,2,6,4]),(12697,[0,0,0,0,0,0,0,0,2,10,10,2]),(6449017,[0,0,0,0,0,0,0,0,0,0,2,2]),(530,[0,0,0,0,0,0,2,16,42,42,16,2]),(6436850,[0,0,0,0,0,0,0,0,2,8,8,2]),(12695,[0,0,0,0,0,0,0,0,2,10,10,2]),(6449015,[0,0,0,0,0,0,0,0,0,0,2,2]),(528,[0,0,0,0,0,0,2,16,42,42,16,2]),(6436848,[0,0,0,0,0,0,0,0,2,8,8,2]),(6716161,[0,0,0,0,0,0,0,2,18,52,54,14]),(279841,[0,0,0,0,0,2,28,144,338,362,152,18]),(6728328,[0,0,0,0,0,0,0,0,0,0,2,4]),(292008,[0,0,0,0,0,0,0,0,2,12,18,4]),(267674,[0,0,0,0,0,0,0,0,2,12,18,4]),(6703994,[0,0,0,0,0,0,0,0,0,0,2,4]),(6728857,[0,0,0,0,0,0,0,0,0,0,0,2]),(292537,[0,0,0,0,0,0,0,0,0,0,2,2]),(6716690,[0,0,0,0,0,0,0,0,0,2,6,2]),(280370,[0,0,0,0,0,0,0,0,2,8,8,2]),(267145,[0,0,0,0,0,0,0,0,0,0,2,2]),(279312,[0,0,0,0,0,0,0,0,2,8,8,2])]
def codeData:List (List ℤ):=[[0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,23,0,0,0,0],[0,0,0,0,0,0,0,529,0,0,0],[0,0,0,0,0,0,0,0,12167,0,0],[0,(-1),0,0,0,0,(-1),0,0,0,0],[0,0,(-23),0,0,1,0,(-23),0,279841,0],[0,0,0,(-529),0,0,23,0,(-529),0,6436343],[0,0,0,0,(-12167),0,0,529,0,0,0],[0,0,0,0,0,0,(-279841),0,0,0,(-279841)],[0,0,0,0,0,0,0,(-6436343),0,279841,0]]
def code (i j:Fin 11):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 11)×ℕ):=[((0,[0,1,5]),2047),((1,[0,1,2,5,6]),2047),((2,[1,2,3,6,7]),2047),((3,[2,3,4,7,8]),2047),((4,[3,4,8]),2047),((5,[0,1,5,6,9]),2047),((6,[1,2,5,6,7,9,10]),2046),((7,[2,3,6,7,8,10]),2044),((8,[3,4,7,8]),2040),((9,[5,6,9,10]),1760),((10,[6,7,9,10]),1728)]
theorem hcode:∀ i j,code i j=HuckelWidePack74.signedPack 11 (w i j):=by decide +kernel
theorem hrows:preRows=HuckelBitEnum70.decorate (HuckelAssignmentPerm68.rows 11 opts):=by decide +kernel
theorem hreq:(2047:ℕ)=HuckelBitEnum70.mask (List.finRange 11):=by decide +kernel
def rad:ℕ:=7^11*(1+3)^11
theorem hDegBound:∀ i,d i≤3:=by decide +kernel
theorem hRowsLen:preRows.length=11:=by decide +kernel
theorem hOptsBound:∀ p∈preRows,p.1.2.length≤7:=by decide +kernel
theorem hExpectedLen:allLen 12 expectedTable:=by unfold allLen; decide +kernel
theorem hExpectedBound:bounded rad expectedTable:=by unfold bounded; decide +kernel
def plan:List (List HuckelGramMemo105.Key):=[[(0,2047)],[(1,2046),(2,2045),(32,2015)],[(3,2044),(5,2042),(6,2041),(33,2014),(34,2013),(36,2011),(65,1982),(66,1981),(96,1951)],[(7,2040),(11,2036),(13,2034),(14,2033),(35,2012),(37,2010),(38,2009),(41,2006),(42,2005),(44,2003),(67,1980),(69,1978),(70,1977),(73,1974),(74,1973),(97,1950),(98,1949),(100,1947),(104,1943),(131,1916),(133,1914),(134,1913),(161,1886),(162,1885),(164,1883),(193,1854),(194,1853),(224,1823)],[(15,2032),(23,2024),(27,2020),(29,2018),(30,2017),(39,2008),(43,2004),(45,2002),(46,2001),(51,1996),(53,1994),(54,1993),(57,1990),(58,1989),(60,1987),(71,1976),(75,1972),(77,1970),(78,1969),(83,1964),(85,1962),(86,1961),(89,1958),(90,1957),(101,1946),(102,1945),(105,1942),(106,1941),(108,1939),(113,1934),(114,1933),(116,1931),(120,1927),(135,1912),(139,1908),(141,1906),(142,1905),(147,1900),(149,1898),(150,1897),(163,1884),(165,1882),(166,1881),(169,1878),(170,1877),(172,1875),(177,1870),(178,1869),(180,1867),(195,1852),(197,1850),(198,1849),(201,1846),(202,1845),(209,1838),(210,1837),(225,1822),(226,1821),(228,1819),(232,1815),(240,1807),(263,1784),(267,1780),(269,1778),(270,1777),(291,1756),(293,1754),(294,1753),(297,1750),(298,1749),(300,1747),(323,1724),(325,1722),(326,1721),(329,1718),(330,1717),(353,1694),(354,1693),(356,1691),(360,1687),(387,1660),(389,1658),(390,1657),(417,1630),(418,1629),(420,1627),(449,1598),(450,1597),(480,1567)],[(31,2016),(47,2000),(55,1992),(59,1988),(61,1986),(62,1985),(79,1968),(87,1960),(91,1956),(93,1954),(94,1953),(109,1938),(110,1937),(117,1930),(118,1929),(121,1926),(122,1925),(124,1923),(143,1904),(151,1896),(155,1892),(157,1890),(158,1889),(171,1876),(173,1874),(174,1873),(179,1868),(181,1866),(182,1865),(185,1862),(186,1861),(188,1859),(203,1844),(205,1842),(206,1841),(211,1836),(213,1834),(214,1833),(217,1830),(218,1829),(233,1814),(234,1813),(236,1811),(241,1806),(242,1805),(244,1803),(248,1799),(271,1776),(279,1768),(283,1764),(285,1762),(286,1761),(295,1752),(299,1748),(301,1746),(302,1745),(307,1740),(309,1738),(310,1737),(313,1734),(314,1733),(316,1731),(327,1720),(331,1716),(333,1714),(334,1713),(339,1708),(341,1706),(342,1705),(345,1702),(346,1701),(357,1690),(358,1689),(361,1686),(362,1685),(364,1683),(369,1678),(370,1677),(372,1675),(376,1671),(391,1656),(395,1652),(397,1650),(398,1649),(403,1644),(405,1642),(406,1641),(419,1628),(421,1626),(422,1625),(425,1622),(426,1621),(428,1619),(433,1614),(434,1613),(436,1611),(451,1596),(453,1594),(454,1593),(457,1590),(458,1589),(465,1582),(466,1581),(481,1566),(482,1565),(484,1563),(488,1559),(496,1551)],[(63,1984),(95,1952),(111,1936),(119,1928),(123,1924),(125,1922),(126,1921),(159,1888),(175,1872),(183,1864),(187,1860),(189,1858),(190,1857),(207,1840),(215,1832),(219,1828),(221,1826),(222,1825),(235,1812),(237,1810),(238,1809),(243,1804),(245,1802),(246,1801),(249,1798),(250,1797),(252,1795),(287,1760),(303,1744),(311,1736),(315,1732),(317,1730),(318,1729),(335,1712),(343,1704),(347,1700),(349,1698),(350,1697),(359,1688),(363,1684),(365,1682),(366,1681),(371,1676),(373,1674),(374,1673),(377,1670),(378,1669),(380,1667),(399,1648),(407,1640),(423,1624),(427,1620),(429,1618),(430,1617),(435,1612),(437,1610),(438,1609),(455,1592),(459,1588),(461,1586),(462,1585),(467,1580),(469,1578),(470,1577),(483,1564),(485,1562),(486,1561),(489,1558),(490,1557),(492,1555),(497,1550),(498,1549),(500,1547),(543,1504),(559,1488),(567,1480),(571,1476),(573,1474),(574,1473),(591,1456),(599,1448),(603,1444),(605,1442),(606,1441),(621,1426),(622,1425),(629,1418),(630,1417),(633,1414),(634,1413),(636,1411),(655,1392),(663,1384),(667,1380),(669,1378),(670,1377),(683,1364),(685,1362),(686,1361),(691,1356),(693,1354),(694,1353),(697,1350),(698,1349),(700,1347),(715,1332),(717,1330),(718,1329),(723,1324),(725,1322),(726,1321),(729,1318),(730,1317),(745,1302),(746,1301),(748,1299),(753,1294),(754,1293),(756,1291),(760,1287),(783,1264),(791,1256),(795,1252),(797,1250),(798,1249),(807,1240),(811,1236),(813,1234),(814,1233),(819,1228),(821,1226),(822,1225),(825,1222),(826,1221),(828,1219),(839,1208),(843,1204),(845,1202),(846,1201),(851,1196),(853,1194),(854,1193),(857,1190),(858,1189),(869,1178),(870,1177),(873,1174),(874,1173),(876,1171),(881,1166),(882,1165),(884,1163),(888,1159),(903,1144),(907,1140),(909,1138),(910,1137),(915,1132),(917,1130),(918,1129),(931,1116),(933,1114),(934,1113),(937,1110),(938,1109),(940,1107),(945,1102),(946,1101),(948,1099),(963,1084),(965,1082),(966,1081),(969,1078),(970,1077),(977,1070),(978,1069),(993,1054),(994,1053),(996,1051),(1000,1047),(1008,1039)],[(127,1920),(191,1856),(223,1824),(239,1808),(247,1800),(251,1796),(253,1794),(319,1728),(351,1696),(367,1680),(375,1672),(379,1668),(381,1666),(415,1632),(431,1616),(439,1608),(443,1604),(445,1602),(463,1584),(471,1576),(475,1572),(477,1570),(487,1560),(491,1556),(493,1554),(499,1548),(501,1546),(505,1542),(575,1472),(607,1440),(623,1424),(631,1416),(635,1412),(637,1410),(671,1376),(687,1360),(695,1352),(699,1348),(701,1346),(719,1328),(727,1320),(731,1316),(733,1314),(747,1300),(749,1298),(755,1292),(757,1290),(761,1286),(799,1248),(815,1232),(823,1224),(827,1220),(829,1218),(847,1200),(855,1192),(859,1188),(861,1186),(871,1176),(875,1172),(877,1170),(883,1164),(885,1162),(889,1158),(911,1136),(919,1128),(923,1124),(925,1122),(935,1112),(939,1108),(941,1106),(947,1100),(949,1098),(953,1094),(967,1080),(971,1076),(973,1074),(979,1068),(981,1066),(985,1062),(995,1052),(997,1050),(1001,1046),(1009,1038),(1087,960),(1119,928),(1135,912),(1143,904),(1147,900),(1149,898),(1183,864),(1199,848),(1207,840),(1211,836),(1213,834),(1231,816),(1239,808),(1243,804),(1245,802),(1259,788),(1261,786),(1267,780),(1269,778),(1273,774),(1311,736),(1327,720),(1335,712),(1339,708),(1341,706),(1359,688),(1367,680),(1371,676),(1373,674),(1383,664),(1387,660),(1389,658),(1395,652),(1397,650),(1401,646),(1423,624),(1431,616),(1447,600),(1451,596),(1453,594),(1459,588),(1461,586),(1479,568),(1483,564),(1485,562),(1491,556),(1493,554),(1507,540),(1509,538),(1513,534),(1521,526),(1567,480),(1583,464),(1591,456),(1595,452),(1597,450),(1615,432),(1623,424),(1627,420),(1629,418),(1645,402),(1653,394),(1657,390),(1679,368),(1687,360),(1691,356),(1693,354),(1707,340),(1709,338),(1715,332),(1717,330),(1721,326),(1739,308),(1741,306),(1747,300),(1749,298),(1753,294),(1769,278),(1777,270),(1807,240),(1815,232),(1819,228),(1821,226),(1831,216),(1835,212),(1837,210),(1843,204),(1845,202),(1849,198),(1863,184),(1867,180),(1869,178),(1875,172),(1877,170),(1881,166),(1893,154),(1897,150),(1905,142),(1927,120),(1931,116),(1933,114),(1939,108),(1941,106),(1955,92),(1957,90),(1961,86),(1969,78),(1987,60),(1989,58),(1993,54),(2001,46),(2017,30)],[(255,1792),(383,1664),(447,1600),(479,1568),(495,1552),(503,1544),(507,1540),(639,1408),(703,1344),(735,1312),(751,1296),(759,1288),(763,1284),(831,1216),(863,1184),(879,1168),(887,1160),(891,1156),(927,1120),(943,1104),(951,1096),(955,1092),(975,1072),(983,1064),(987,1060),(999,1048),(1003,1044),(1011,1036),(1151,896),(1215,832),(1247,800),(1263,784),(1271,776),(1275,772),(1343,704),(1375,672),(1391,656),(1399,648),(1403,644),(1439,608),(1455,592),(1463,584),(1467,580),(1487,560),(1495,552),(1499,548),(1511,536),(1515,532),(1523,524),(1599,448),(1631,416),(1647,400),(1655,392),(1659,388),(1695,352),(1711,336),(1719,328),(1723,324),(1743,304),(1751,296),(1755,292),(1771,276),(1779,268),(1823,224),(1839,208),(1847,200),(1851,196),(1871,176),(1879,168),(1883,164),(1895,152),(1899,148),(1907,140),(1935,112),(1943,104),(1947,100),(1959,88),(1963,84),(1971,76),(1991,56),(1995,52),(2003,44),(2019,28)],[(511,1536),(767,1280),(895,1152),(959,1088),(991,1056),(1007,1040),(1015,1032),(1279,768),(1407,640),(1471,576),(1503,544),(1519,528),(1527,520),(1663,384),(1727,320),(1759,288),(1775,272),(1783,264),(1855,192),(1887,160),(1903,144),(1911,136),(1951,96),(1967,80),(1975,72),(1999,48),(2007,40),(2023,24)],[(1023,1024),(1535,512),(1919,128),(1983,64),(2015,32)],[(2047,0)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hCompute:HuckelGramMemoTrie106.compute (HuckelWidePack74.base rad:ℤ) d code preRows 2047 plan=
    some (encTable (HuckelWidePack74.base rad:ℤ) expectedTable):=by decide +kernel
theorem hFast:(fast d code preRows 2047).Perm expectedTable:=by
  exact HuckelGramMemoCert105.certified_perm d code preRows 2047 7 3 hDegBound hRowsLen hOptsBound expectedTable hExpectedLen hExpectedBound
    (HuckelGramMemoTrie106.compute_perm _ _ _ _ _ _ _ hCompute)
theorem hTab:(packedPoly d opts es w).Perm expectedTable:=by
  rw [packed_eq d opts es w code preRows 2047 hcode hrows hreq]
  exact hFast
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hRcheck (k:Fin 12):(residual (decodePoly es 11 expectedTable k.val) (as k.val)).all (fun p=>decide (0≤ p.2))=true:=by fin_cases k <;> decide +kernel
theorem energy (θ:ℤ×ℤ×Bool→ℤ×ℤ×Bool→ℝ) (hs:∀ u v,θ v u= -θ u v):traceAbs (hamiltonian H θ)≤ traceAbs (hamiltonian H fun _ _=>0):=by
  let θg:=ambientGauge sites paths θ
  have hsg:∀ u v,θg v u= -θg u v:=ambient_gauge_skew sites paths θ hs
  let θ':Fin 23→Fin 23→ℝ:=fun i j=>θg (sites i) (sites j)
  have hs':∀ i j,θ' j i= -θ' i j:=fun i j=>hsg _ _
  have hz (u v:Fin 23) (h:treeEdge paths u v):θ' u v=0:=by
    change ambientGauge sites paths θ (sites u) (sites v)=0
    rw [ambient_gauge_sites sites hsiteInj paths θ]
    exact gauge_tree_zero _ (fun i j=>hs _ _) paths u v h
  have conv (u v:Fin 23) (h:(u,v)∈es∨(v,u)∈es∨treeEdge paths u v):
      (u,v)∈es∨(v,u)∈es∨θ' u v=0:=by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hz u v h))
  rw [←ambient_energy H sites paths θ]
  change traceAbs (hamiltonian H θg)≤_
  rw [energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL θg hsg,energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL _ (by simp)]
  apply energy_of_gram_loss E A via hcommon
  intro k
  rw [deg_eq]
  by_cases hk:k≤11
  · exact HuckelGramMemoCert105.verified_expectedGram A opts hopts hn d θ' es w (pathVec_len es lidx ridx A via) hvec _
      (pathVec_phase_zero θ' hs' es hes ho lidx ridx A via (fun i j h=>⟨conv _ _ (hvia i j h).1,conv _ _ (hvia i j h).2⟩)) (diag_z θ' lidx ridx A via) k
      expectedTable hTab (as k) (hA ⟨k,by omega⟩) (fun p hp=>of_decide_eq_true (List.all_eq_true.mp (hRcheck ⟨k,by omega⟩) p hp))
  · rw [lossCoeff_above _ _ _ _ (by simpa using Nat.lt_of_not_ge hk)]
end HuckelGramMemoTrieSix106P02
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace HuckelGramMemoTrieSix106P12
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(0,2),(1,0),(1,1),(2,1)}
def sites:Fin 23→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),((-1),2,false),((-1),2,true),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(1,1,false),(1,1,true),(2,0,false),(2,0,true),(2,1,true)]
def lidx:Fin 12→Fin 23:=![2,4,6,8,10,12,13,15,17,19,21,22]
def ridx:Fin 11→Fin 23:=![0,1,3,5,7,9,11,14,16,18,20]
def lsite (i:Fin 12):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 11):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 11)):=[[0,1],[1,2],[2,3],[0,4],[1,4,5],[2,5,6],[3,6],[4,7],[5,7,8],[6,8,9],[8,10],[9,10]]
def E (i:Fin 12) (j:Fin 11):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 12) (j:Fin 11):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 11)):=[[0,1,4],[0,1,2,4,5],[1,2,3,5,6],[2,3,6],[0,1,4,5,7],[1,2,4,5,6,7,8],[2,3,5,6,8,9],[4,5,7,8],[5,6,7,8,9,10],[6,8,9,10],[8,9,10]]
def opts (i:Fin 11):List (Fin 11):=go[i.val]?.getD []
def A (i j:Fin 11):Prop:=i≠j∧j∈opts i
instance (i j:Fin 11):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 12)):=[[0,0,0,0,3,0,0,0,0,0,0],[0,0,1,0,4,4,0,0,0,0,0],[0,1,0,2,0,5,5,0,0,0,0],[0,0,2,0,0,0,6,0,0,0,0],[3,4,0,0,0,4,0,7,0,0,0],[0,4,5,0,4,0,5,8,8,0,0],[0,0,5,6,0,5,0,0,9,9,0],[0,0,0,0,7,8,0,0,8,0,0],[0,0,0,0,0,8,9,8,0,9,10],[0,0,0,0,0,0,9,0,9,0,11],[0,0,0,0,0,0,0,0,10,11,0]]
def via (i j:Fin 11):Fin 12:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 11):ℕ:=([2,3,3,2,3,3,3,2,3,2,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 23×Fin 23):=[(7,10),(9,12),(11,13),(14,17),(16,19),(20,22)]
def pathList:List (List (Fin 23×Fin 23)) := [[],[(0,2),(2,1)],[(0,2)],[(0,2),(2,1),(1,4),(4,3)],[(0,2),(2,1),(1,4)],[(0,2),(2,1),(1,4),(4,3),(3,6),(6,5)],[(0,2),(2,1),(1,4),(4,3),(3,6)],[(0,8),(8,7)],[(0,8)],[(0,2),(2,1),(1,10),(10,9)],[(0,2),(2,1),(1,10)],[(0,2),(2,1),(1,4),(4,3),(3,12),(12,11)],[(0,2),(2,1),(1,4),(4,3),(3,12)],[(0,2),(2,1),(1,4),(4,3),(3,6),(6,5),(5,13)],[(0,8),(8,7),(7,15),(15,14)],[(0,8),(8,7),(7,15)],[(0,2),(2,1),(1,10),(10,9),(9,17),(17,16)],[(0,2),(2,1),(1,10),(10,9),(9,17)],[(0,2),(2,1),(1,4),(4,3),(3,12),(12,11),(11,19),(19,18)],[(0,2),(2,1),(1,4),(4,3),(3,12),(12,11),(11,19)],[(0,2),(2,1),(1,10),(10,9),(9,17),(17,16),(16,21),(21,20)],[(0,2),(2,1),(1,10),(10,9),(9,17),(17,16),(16,21)],[(0,2),(2,1),(1,4),(4,3),(3,12),(12,11),(11,19),(19,18),(18,22)]]
def paths (i:Fin 23):List (Fin 23×Fin 23):=pathList[i.val]?.getD []
def w (i j:Fin 11):List ℤ:=pathVec es lidx ridx A via i j
local instance (u v:ℤ×ℤ×Bool):Decidable (IsEdge H u v):=by unfold IsEdge;infer_instance
set_option maxHeartbeats 0 in
theorem hinj:Function.Injective (Sum.elim lsite rsite):=by decide +kernel
set_option maxHeartbeats 0 in
theorem hsites:Finset.univ.image (Sum.elim lsite rsite)=verts H:=by decide +kernel
theorem hLL:∀ i j,¬IsEdge H (lsite i) (lsite j):=by decide +kernel
theorem hRR:∀ i j,¬IsEdge H (rsite i) (rsite j):=by decide +kernel
theorem hLR:∀ i j,IsEdge H (lsite i) (rsite j)↔E i j:=by decide +kernel
theorem hRL:∀ i j,IsEdge H (rsite j) (lsite i)↔E i j:=by decide +kernel
theorem hcommon:∀ i j,i≠j→∀ x,(E x i∧E x j)↔A i j∧x=via i j:=by decide +kernel
theorem hopts:∀ i j,j∈opts i↔j=i∨A j i:=by decide +kernel
theorem hn:∀ i,(opts i).Nodup:=by decide +kernel
theorem hes:es.Nodup:=by decide +kernel
theorem ho:∀ e∈es,e.1<e.2:=by decide +kernel
theorem hsiteInj:Function.Injective sites:=by decide +kernel
theorem hvia:∀ i j,A j i→(((lidx (via j i),ridx i)∈es∨(ridx i,lidx (via j i))∈es∨treeEdge paths (lidx (via j i)) (ridx i))∧((ridx j,lidx (via j i))∈es∨(lidx (via j i),ridx j)∈es∨treeEdge paths (ridx j) (lidx (via j i)))):=by decide +kernel
theorem hvec:∀ i j,∀ x∈w i j,-1≤ x∧x≤1:=by decide +kernel
lemma deg_count:∀ i:Fin 11,(Finset.univ.filter (fun x:Fin 12=>E x i)).card=d i:=by decide +kernel
lemma deg_eq:degree E=fun i=>(d i:ℝ):=by funext i;unfold degree;rw [Finset.filter_congr_decidable _ _ _,deg_count]
def alloc:List (List (Allocation (List ℤ))):=[[],[],[],[],[],[],[([0,0,(-1),0,(-1),0],[0,1,0,0,(-1),0],[0,(-1),(-1),0,0,0],2),([1,0,0,(-1),(-1),0],[0,1,0,0,(-1),0],[1,(-1),0,(-1),0,0],2),([0,(-1),0,(-1),0,0],[1,0,0,(-1),0,0],[(-1),(-1),0,0,0,0],2)],[([0,0,(-1),0,(-1),0],[0,1,0,0,(-1),0],[0,(-1),(-1),0,0,0],16),([1,0,0,(-1),(-1),0],[0,1,0,0,(-1),0],[1,(-1),0,(-1),0,0],14),([0,(-1),0,(-1),0,0],[1,0,0,(-1),0,0],[(-1),(-1),0,0,0,0],20)],[([0,0,(-1),0,(-1),0],[0,1,0,0,(-1),0],[0,(-1),(-1),0,0,0],44),([0,0,(-1),0,0,(-1)],[0,1,0,0,0,(-1)],[0,(-1),(-1),0,0,0],2),([1,0,0,(-1),(-1),0],[0,1,0,0,(-1),0],[1,(-1),0,(-1),0,0],34),([1,0,0,(-1),0,(-1)],[0,1,0,0,0,(-1)],[1,(-1),0,(-1),0,0],2),([0,(-1),(-1),(-1),0,0],[1,0,(-1),(-1),0,0],[(-1),(-1),0,0,0,0],2),([(-1),0,(-1),0,(-1),0],[0,1,(-1),0,(-1),0],[(-1),(-1),0,0,0,0],2),([0,0,(-1),(-1),(-1),0],[1,0,(-1),(-1),(-1),0],[(-1),0,0,0,0,0],2),([0,(-1),0,(-1),0,0],[1,(-1),0,(-1),0,0],[(-1),0,0,0,0,0],68)],[([0,0,(-1),0,(-1),0],[0,1,0,0,(-1),0],[0,(-1),(-1),0,0,0],48),([0,0,(-1),0,0,(-1)],[0,1,0,0,0,(-1)],[0,(-1),(-1),0,0,0],10),([1,0,0,(-1),(-1),0],[1,1,0,(-1),(-1),0],[0,(-1),0,0,0,0],32),([1,0,0,(-1),0,(-1)],[1,1,0,(-1),0,(-1)],[0,(-1),0,0,0,0],8),([0,(-1),(-1),(-1),0,0],[1,(-1),(-1),(-1),0,0],[(-1),0,0,0,0,0],12),([(-1),0,(-1),0,(-1),0],[0,(-1),(-1),0,0,0],[(-1),1,0,0,(-1),0],8),([0,0,(-1),(-1),(-1),0],[1,0,(-1),(-1),(-1),0],[(-1),0,0,0,0,0],10),([0,(-1),0,(-1),0,0],[1,0,0,(-1),0,0],[(-1),(-1),0,0,0,0],92),([0,(-1),0,(-1),(-1),1],[1,(-1),0,(-1),(-1),1],[(-1),0,0,0,0,0],2),([0,(-1),0,(-1),1,(-1)],[1,0,0,(-1),0,0],[(-1),(-1),0,0,1,(-1)],2)],[([0,0,(-1),0,(-1),0],[0,1,0,0,(-1),0],[0,(-1),(-1),0,0,0],18),([0,0,(-1),0,0,(-1)],[0,1,0,0,0,(-1)],[0,(-1),(-1),0,0,0],12),([1,0,0,(-1),(-1),0],[1,1,0,(-1),(-1),0],[0,(-1),0,0,0,0],8),([1,0,0,(-1),0,(-1)],[1,1,0,(-1),0,(-1)],[0,(-1),0,0,0,0],8),([0,(-1),(-1),(-1),0,0],[0,(-1),(-1),0,0,0],[0,0,0,(-1),0,0],18),([(-1),0,(-1),0,(-1),0],[0,1,(-1),0,(-1),0],[(-1),(-1),0,0,0,0],8),([0,0,(-1),(-1),(-1),0],[1,1,0,(-1),(-1),0],[(-1),(-1),(-1),0,0,0],14),([(-1),0,(-1),0,0,(-1)],[0,(-1),(-1),0,0,0],[(-1),1,0,0,0,(-1)],2),([0,0,(-1),(-1),0,(-1)],[1,0,(-1),(-1),0,(-1)],[(-1),0,0,0,0,0],2),([0,(-1),0,(-1),0,0],[0,(-1),0,0,0,0],[0,0,0,(-1),0,0],42),([0,(-1),0,(-1),(-1),1],[1,(-1),0,(-1),(-1),1],[(-1),0,0,0,0,0],6),([0,(-1),0,(-1),1,(-1)],[0,(-1),0,0,0,0],[0,0,0,(-1),1,(-1)],6)],[([0,0,(-1),0,(-1),0],[0,1,0,0,(-1),0],[0,(-1),(-1),0,0,0],2),([0,0,(-1),0,0,(-1)],[0,0,(-1),0,0,0],[0,0,0,0,0,(-1)],2),([0,(-1),(-1),(-1),0,0],[0,(-1),(-1),0,0,0],[0,0,0,(-1),0,0],4),([0,(-1),(-1),(-1),(-1),1],[1,(-1),(-1),(-1),(-1),1],[(-1),0,0,0,0,0],2),([0,(-1),(-1),(-1),1,(-1)],[1,(-1),(-1),(-1),1,(-1)],[(-1),0,0,0,0,0],2),([(-1),0,(-1),0,(-1),0],[0,1,(-1),0,(-1),0],[(-1),(-1),0,0,0,0],2),([0,0,(-1),(-1),(-1),0],[1,1,0,(-1),(-1),0],[(-1),(-1),(-1),0,0,0],4),([(-1),0,(-1),0,0,(-1)],[0,0,(-1),0,0,0],[(-1),0,0,0,0,(-1)],2),([0,0,(-1),(-1),0,(-1)],[0,0,(-1),0,0,0],[0,0,0,(-1),0,(-1)],2),([0,0,(-1),(-1),0,(-1)],[1,0,(-1),(-1),0,(-1)],[(-1),0,0,0,0,0],2),([0,(-1),0,(-1),0,0],[0,(-1),0,0,0,0],[0,0,0,(-1),0,0],4),([0,(-1),0,(-1),(-1),1],[1,0,0,(-1),0,0],[(-1),(-1),0,0,(-1),1],2),([0,(-1),0,(-1),1,(-1)],[1,(-1),0,(-1),1,(-1)],[(-1),0,0,0,0,0],2)]]
def as (k:ℕ):List (Allocation (List ℤ)):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 12):∀ a∈as k.val,validAlloc es.length a:=by fin_cases k <;> decide +kernel
def expectedTable : PTable := [(0,[1,28,335,2246,9298,24684,42253,45700,29751,10662,1784,96]),(6156502,[0,0,0,2,40,322,1346,3138,4062,2726,808,72]),(279818,[0,0,0,2,32,206,688,1280,1326,728,190,18]),(6436320,[0,0,0,0,0,2,26,126,284,302,136,18]),(291984,[0,0,0,0,0,2,22,92,182,172,70,10]),(6448486,[0,0,0,0,0,0,0,2,16,42,40,10]),(12166,[0,0,0,2,36,262,994,2110,2494,1534,420,36]),(6168668,[0,0,0,0,0,0,2,22,86,144,96,18]),(6144336,[0,0,0,0,0,0,2,22,86,144,96,18]),(529,[0,0,0,2,38,290,1144,2500,3008,1862,510,46]),(6157031,[0,0,0,0,0,0,2,24,100,174,116,20]),(6155973,[0,0,0,0,0,0,2,24,100,174,116,20]),(280347,[0,0,0,0,0,2,24,106,214,198,76,10]),(6436849,[0,0,0,0,0,0,0,2,18,50,46,10]),(292513,[0,0,0,0,0,0,0,2,14,32,26,6]),(6449015,[0,0,0,0,0,0,0,0,0,2,8,6]),(12695,[0,0,0,0,0,0,2,20,72,112,70,12]),(6169197,[0,0,0,0,0,0,0,0,0,2,8,6]),(6143807,[0,0,0,0,0,0,0,0,0,2,8,6]),(11637,[0,0,0,0,0,0,2,20,72,112,70,12]),(6144865,[0,0,0,0,0,0,0,0,0,2,8,6]),(6168139,[0,0,0,0,0,0,0,0,0,2,8,6]),(552,[0,0,0,0,0,2,26,128,298,332,156,22]),(6157054,[0,0,0,0,0,0,0,0,2,12,20,8]),(6155950,[0,0,0,0,0,0,0,0,2,12,20,8]),(280370,[0,0,0,0,0,0,(-2),(-16),(-44),(-48),(-18),(-2)]),(6436872,[0,0,0,0,0,0,0,0,(-2),(-10),(-12),(-2)]),(292536,[0,0,0,0,0,0,0,2,12,24,18,4]),(6449038,[0,0,0,0,0,0,0,0,0,2,6,4]),(12718,[0,0,0,0,0,0,0,2,16,42,40,8]),(6169220,[0,0,0,0,0,0,0,0,0,0,2,4]),(6143784,[0,0,0,0,0,0,0,0,0,0,2,4]),(23,[0,0,0,2,34,234,842,1702,1926,1144,308,26]),(6156525,[0,0,0,0,0,0,2,18,58,80,44,8]),(6156479,[0,0,0,0,0,0,2,18,58,80,44,8]),(292007,[0,0,0,0,0,0,(-2),(-14),(-34),(-32),(-8),0]),(6448509,[0,0,0,0,0,0,0,0,(-2),(-8),(-8),0]),(12189,[0,0,0,0,0,2,24,108,228,226,88,8]),(6168691,[0,0,0,0,0,0,0,0,2,10,14,4]),(6144313,[0,0,0,0,0,0,0,0,2,10,14,4]),(279841,[0,0,0,0,0,2,20,76,136,114,38,4]),(6436343,[0,0,0,0,0,0,0,2,14,32,26,4]),(553,[0,0,0,0,0,0,0,2,18,52,54,14]),(6157055,[0,0,0,0,0,0,0,0,0,0,2,4]),(6155949,[0,0,0,0,0,0,0,0,0,0,2,4]),(280371,[0,0,0,0,0,0,0,0,(-2),(-8),(-8),(-2)]),(6436873,[0,0,0,0,0,0,0,0,0,0,(-2),(-2)]),(292537,[0,0,0,0,0,0,0,0,(-2),(-10),(-14),(-4)]),(6449039,[0,0,0,0,0,0,0,0,0,0,(-2),(-4)]),(12719,[0,0,0,0,0,0,0,0,(-2),(-12),(-18),(-4)]),(6169221,[0,0,0,0,0,0,0,0,0,0,0,(-2)]),(6143783,[0,0,0,0,0,0,0,0,0,0,0,(-2)]),(24,[0,0,0,0,0,2,26,126,286,308,138,18]),(6156526,[0,0,0,0,0,0,0,0,2,10,14,4]),(6156478,[0,0,0,0,0,0,0,0,2,10,14,4]),(292008,[0,0,0,0,0,0,0,2,12,24,18,4]),(6448510,[0,0,0,0,0,0,0,0,0,2,6,4]),(12190,[0,0,0,0,0,0,(-2),(-20),(-68),(-92),(-42),(-4)]),(6168692,[0,0,0,0,0,0,0,0,0,(-2),(-6),(-2)]),(6144312,[0,0,0,0,0,0,0,0,0,(-2),(-6),(-2)]),(279842,[0,0,0,0,0,0,0,2,12,24,18,4]),(6436344,[0,0,0,0,0,0,0,0,0,2,6,4]),(1,[0,0,0,2,38,288,1122,2412,2852,1744,478,40]),(6156503,[0,0,0,0,0,0,2,22,84,134,82,14]),(6156501,[0,0,0,0,0,0,2,22,84,134,82,14]),(279819,[0,0,0,0,0,0,2,16,46,58,32,6]),(6436321,[0,0,0,0,0,0,0,0,2,10,14,6]),(279817,[0,0,0,0,0,0,2,16,46,58,32,6]),(6436319,[0,0,0,0,0,0,0,0,2,10,14,6]),(530,[0,0,0,0,0,0,2,20,66,84,36,4]),(6157032,[0,0,0,0,0,0,0,0,0,2,6,2]),(6155972,[0,0,0,0,0,0,0,0,0,2,6,2]),(280348,[0,0,0,0,0,0,0,0,2,8,8,2]),(6436850,[0,0,0,0,0,0,0,0,0,0,2,2]),(528,[0,0,0,0,0,0,2,20,66,84,36,4]),(6155974,[0,0,0,0,0,0,0,0,0,2,6,2]),(6157030,[0,0,0,0,0,0,0,0,0,2,6,2]),(280346,[0,0,0,0,0,0,0,0,2,8,8,2]),(6436848,[0,0,0,0,0,0,0,0,0,0,2,2]),(291985,[0,0,0,0,0,0,0,2,14,32,26,6]),(6448487,[0,0,0,0,0,0,0,0,0,2,8,6]),(12167,[0,0,0,0,0,2,28,146,352,392,172,20]),(6168669,[0,0,0,0,0,0,0,0,2,14,26,10]),(6144335,[0,0,0,0,0,0,0,0,2,14,26,10]),(292514,[0,0,0,0,0,0,0,0,0,2,6,2]),(6449016,[0,0,0,0,0,0,0,0,0,0,0,2]),(12696,[0,0,0,0,0,0,0,0,2,12,18,4]),(6169198,[0,0,0,0,0,0,0,0,0,0,0,2]),(6143806,[0,0,0,0,0,0,0,0,0,0,0,2]),(11638,[0,0,0,0,0,0,0,0,2,12,18,4]),(6168140,[0,0,0,0,0,0,0,0,0,0,0,2]),(6144864,[0,0,0,0,0,0,0,0,0,0,0,2])]
def codeData:List (List ℤ):=[[0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,23,0,0,0,0,0],[0,0,0,0,0,0,529,0,0,0,0],[0,(-1),0,0,0,(-1),0,0,0,0,0],[0,0,(-23),0,1,0,(-23),12167,0,0,0],[0,0,0,(-529),0,23,0,0,279841,0,0],[0,0,0,0,0,(-12167),0,0,(-12167),0,0],[0,0,0,0,0,0,(-279841),12167,0,(-279841),0],[0,0,0,0,0,0,0,0,279841,0,6436343],[0,0,0,0,0,0,0,0,0,(-6436343),0]]
def code (i j:Fin 11):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 11)×ℕ):=[((0,[0,1,4]),2047),((1,[0,1,2,4,5]),2047),((2,[1,2,3,5,6]),2047),((3,[2,3,6]),2047),((4,[0,1,4,5,7]),2047),((5,[1,2,4,5,6,7,8]),2046),((6,[2,3,5,6,8,9]),2044),((7,[4,5,7,8]),2032),((8,[5,6,7,8,9,10]),2016),((9,[6,8,9,10]),1856),((10,[8,9,10]),1792)]
theorem hcode:∀ i j,code i j=HuckelWidePack74.signedPack 11 (w i j):=by decide +kernel
theorem hrows:preRows=HuckelBitEnum70.decorate (HuckelAssignmentPerm68.rows 11 opts):=by decide +kernel
theorem hreq:(2047:ℕ)=HuckelBitEnum70.mask (List.finRange 11):=by decide +kernel
def rad:ℕ:=7^11*(1+3)^11
theorem hDegBound:∀ i,d i≤3:=by decide +kernel
theorem hRowsLen:preRows.length=11:=by decide +kernel
theorem hOptsBound:∀ p∈preRows,p.1.2.length≤7:=by decide +kernel
theorem hExpectedLen:allLen 12 expectedTable:=by unfold allLen; decide +kernel
theorem hExpectedBound:bounded rad expectedTable:=by unfold bounded; decide +kernel
def plan:List (List HuckelGramMemo105.Key):=[[(0,2047)],[(1,2046),(2,2045),(16,2031)],[(3,2044),(5,2042),(6,2041),(17,2030),(18,2029),(20,2027),(33,2014),(34,2013),(48,1999)],[(7,2040),(11,2036),(13,2034),(14,2033),(19,2028),(21,2026),(22,2025),(25,2022),(26,2021),(28,2019),(35,2012),(37,2010),(38,2009),(41,2006),(42,2005),(49,1998),(50,1997),(52,1995),(56,1991),(67,1980),(69,1978),(70,1977),(81,1966),(82,1965),(84,1963),(97,1950),(98,1949),(112,1935)],[(15,2032),(23,2024),(27,2020),(29,2018),(30,2017),(39,2008),(43,2004),(45,2002),(46,2001),(53,1994),(54,1993),(57,1990),(58,1989),(60,1987),(71,1976),(75,1972),(77,1970),(78,1969),(83,1964),(85,1962),(86,1961),(89,1958),(90,1957),(92,1955),(99,1948),(101,1946),(102,1945),(105,1942),(106,1941),(113,1934),(114,1933),(116,1931),(120,1927)],[(31,2016),(47,2000),(55,1992),(59,1988),(61,1986),(62,1985),(79,1968),(87,1960),(91,1956),(93,1954),(94,1953),(103,1944),(107,1940),(109,1938),(110,1937),(115,1932),(117,1930),(118,1929),(121,1926),(122,1925),(124,1923),(143,1904),(151,1896),(155,1892),(157,1890),(158,1889),(167,1880),(171,1876),(173,1874),(174,1873),(181,1866),(182,1865),(185,1862),(186,1861),(188,1859),(199,1848),(203,1844),(205,1842),(206,1841),(211,1836),(213,1834),(214,1833),(217,1830),(218,1829),(220,1827),(227,1820),(229,1818),(230,1817),(233,1814),(234,1813),(241,1806),(242,1805),(244,1803),(248,1799)],[(63,1984),(95,1952),(111,1936),(119,1928),(123,1924),(125,1922),(159,1888),(175,1872),(183,1864),(187,1860),(189,1858),(207,1840),(215,1832),(219,1828),(221,1826),(231,1816),(235,1812),(237,1810),(243,1804),(245,1802),(249,1798),(287,1760),(303,1744),(311,1736),(315,1732),(317,1730),(335,1712),(343,1704),(347,1700),(349,1698),(359,1688),(363,1684),(365,1682),(371,1676),(373,1674),(377,1670),(399,1648),(407,1640),(411,1636),(413,1634),(423,1624),(427,1620),(429,1618),(437,1610),(441,1606),(455,1592),(459,1588),(461,1586),(467,1580),(469,1578),(473,1574),(483,1564),(485,1562),(489,1558),(497,1550)],[(127,1920),(191,1856),(223,1824),(239,1808),(247,1800),(251,1796),(319,1728),(351,1696),(367,1680),(375,1672),(379,1668),(415,1632),(431,1616),(439,1608),(443,1604),(463,1584),(471,1576),(475,1572),(487,1560),(491,1556),(499,1548),(575,1472),(607,1440),(623,1424),(631,1416),(635,1412),(671,1376),(687,1360),(695,1352),(699,1348),(719,1328),(727,1320),(731,1316),(743,1304),(747,1300),(755,1292),(799,1248),(815,1232),(823,1224),(827,1220),(847,1200),(855,1192),(859,1188),(871,1176),(875,1172),(883,1164),(911,1136),(919,1128),(923,1124),(935,1112),(939,1108),(967,1080),(971,1076),(979,1068),(995,1052)],[(255,1792),(383,1664),(447,1600),(479,1568),(495,1552),(639,1408),(703,1344),(735,1312),(751,1296),(831,1216),(863,1184),(879,1168),(927,1120),(943,1104),(975,1072)],[(511,1536),(767,1280),(895,1152),(959,1088),(991,1056),(1279,768),(1407,640),(1471,576),(1503,544),(1663,384),(1727,320),(1759,288),(1855,192),(1887,160),(1951,96)],[(1023,1024),(1535,512),(1791,256),(1983,64)],[(2047,0)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hCompute:HuckelGramMemoTrie106.compute (HuckelWidePack74.base rad:ℤ) d code preRows 2047 plan=
    some (encTable (HuckelWidePack74.base rad:ℤ) expectedTable):=by decide +kernel
theorem hFast:(fast d code preRows 2047).Perm expectedTable:=by
  exact HuckelGramMemoCert105.certified_perm d code preRows 2047 7 3 hDegBound hRowsLen hOptsBound expectedTable hExpectedLen hExpectedBound
    (HuckelGramMemoTrie106.compute_perm _ _ _ _ _ _ _ hCompute)
theorem hTab:(packedPoly d opts es w).Perm expectedTable:=by
  rw [packed_eq d opts es w code preRows 2047 hcode hrows hreq]
  exact hFast
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hRcheck (k:Fin 12):(residual (decodePoly es 11 expectedTable k.val) (as k.val)).all (fun p=>decide (0≤ p.2))=true:=by fin_cases k <;> decide +kernel
theorem energy (θ:ℤ×ℤ×Bool→ℤ×ℤ×Bool→ℝ) (hs:∀ u v,θ v u= -θ u v):traceAbs (hamiltonian H θ)≤ traceAbs (hamiltonian H fun _ _=>0):=by
  let θg:=ambientGauge sites paths θ
  have hsg:∀ u v,θg v u= -θg u v:=ambient_gauge_skew sites paths θ hs
  let θ':Fin 23→Fin 23→ℝ:=fun i j=>θg (sites i) (sites j)
  have hs':∀ i j,θ' j i= -θ' i j:=fun i j=>hsg _ _
  have hz (u v:Fin 23) (h:treeEdge paths u v):θ' u v=0:=by
    change ambientGauge sites paths θ (sites u) (sites v)=0
    rw [ambient_gauge_sites sites hsiteInj paths θ]
    exact gauge_tree_zero _ (fun i j=>hs _ _) paths u v h
  have conv (u v:Fin 23) (h:(u,v)∈es∨(v,u)∈es∨treeEdge paths u v):
      (u,v)∈es∨(v,u)∈es∨θ' u v=0:=by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hz u v h))
  rw [←ambient_energy H sites paths θ]
  change traceAbs (hamiltonian H θg)≤_
  rw [energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL θg hsg,energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL _ (by simp)]
  apply energy_of_gram_loss E A via hcommon
  intro k
  rw [deg_eq]
  by_cases hk:k≤11
  · exact HuckelGramMemoCert105.verified_expectedGram A opts hopts hn d θ' es w (pathVec_len es lidx ridx A via) hvec _
      (pathVec_phase_zero θ' hs' es hes ho lidx ridx A via (fun i j h=>⟨conv _ _ (hvia i j h).1,conv _ _ (hvia i j h).2⟩)) (diag_z θ' lidx ridx A via) k
      expectedTable hTab (as k) (hA ⟨k,by omega⟩) (fun p hp=>of_decide_eq_true (List.all_eq_true.mp (hRcheck ⟨k,by omega⟩) p hp))
  · rw [lossCoeff_above _ _ _ _ (by simpa using Nat.lt_of_not_ge hk)]
end HuckelGramMemoTrieSix106P12
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace HuckelGramMemoTrieSix106P19
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(0,2),(1,1),(1,2),(2,1)}
def sites:Fin 23→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),((-1),2,false),((-1),2,true),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,0,false),(1,0,true),(1,1,false),(1,1,true),(1,2,true),(2,0,false),(2,0,true),(2,1,true)]
def lidx:Fin 12→Fin 23:=![2,4,6,8,10,12,14,16,18,19,21,22]
def ridx:Fin 11→Fin 23:=![0,1,3,5,7,9,11,13,15,17,20]
def lsite (i:Fin 12):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 11):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 11)):=[[0,1],[1,2],[2,3],[0,4],[1,4,5],[2,5,6],[3,6,7],[5,8],[6,8,9],[7,9],[8,10],[9,10]]
def E (i:Fin 12) (j:Fin 11):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 12) (j:Fin 11):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 11)):=[[0,1,4],[0,1,2,4,5],[1,2,3,5,6],[2,3,6,7],[0,1,4,5],[1,2,4,5,6,8],[2,3,5,6,7,8,9],[3,6,7,9],[5,6,8,9,10],[6,7,8,9,10],[8,9,10]]
def opts (i:Fin 11):List (Fin 11):=go[i.val]?.getD []
def A (i j:Fin 11):Prop:=i≠j∧j∈opts i
instance (i j:Fin 11):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 12)):=[[0,0,0,0,3,0,0,0,0,0,0],[0,0,1,0,4,4,0,0,0,0,0],[0,1,0,2,0,5,5,0,0,0,0],[0,0,2,0,0,0,6,6,0,0,0],[3,4,0,0,0,4,0,0,0,0,0],[0,4,5,0,4,0,5,0,7,0,0],[0,0,5,6,0,5,0,6,8,8,0],[0,0,0,6,0,0,6,0,0,9,0],[0,0,0,0,0,7,8,0,0,8,10],[0,0,0,0,0,0,8,9,8,0,11],[0,0,0,0,0,0,0,0,10,11,0]]
def via (i j:Fin 11):Fin 12:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 11):ℕ:=([2,3,3,2,2,3,3,2,3,3,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 23×Fin 23):=[(7,10),(9,12),(11,14),(15,18),(17,19),(20,22)]
def pathList:List (List (Fin 23×Fin 23)) := [[],[(0,2),(2,1)],[(0,2)],[(0,2),(2,1),(1,4),(4,3)],[(0,2),(2,1),(1,4)],[(0,2),(2,1),(1,4),(4,3),(3,6),(6,5)],[(0,2),(2,1),(1,4),(4,3),(3,6)],[(0,8),(8,7)],[(0,8)],[(0,2),(2,1),(1,10),(10,9)],[(0,2),(2,1),(1,10)],[(0,2),(2,1),(1,4),(4,3),(3,12),(12,11)],[(0,2),(2,1),(1,4),(4,3),(3,12)],[(0,2),(2,1),(1,4),(4,3),(3,6),(6,5),(5,14),(14,13)],[(0,2),(2,1),(1,4),(4,3),(3,6),(6,5),(5,14)],[(0,2),(2,1),(1,10),(10,9),(9,16),(16,15)],[(0,2),(2,1),(1,10),(10,9),(9,16)],[(0,2),(2,1),(1,4),(4,3),(3,12),(12,11),(11,18),(18,17)],[(0,2),(2,1),(1,4),(4,3),(3,12),(12,11),(11,18)],[(0,2),(2,1),(1,4),(4,3),(3,6),(6,5),(5,14),(14,13),(13,19)],[(0,2),(2,1),(1,10),(10,9),(9,16),(16,15),(15,21),(21,20)],[(0,2),(2,1),(1,10),(10,9),(9,16),(16,15),(15,21)],[(0,2),(2,1),(1,4),(4,3),(3,12),(12,11),(11,18),(18,17),(17,22)]]
def paths (i:Fin 23):List (Fin 23×Fin 23):=pathList[i.val]?.getD []
def w (i j:Fin 11):List ℤ:=pathVec es lidx ridx A via i j
local instance (u v:ℤ×ℤ×Bool):Decidable (IsEdge H u v):=by unfold IsEdge;infer_instance
set_option maxHeartbeats 0 in
theorem hinj:Function.Injective (Sum.elim lsite rsite):=by decide +kernel
set_option maxHeartbeats 0 in
theorem hsites:Finset.univ.image (Sum.elim lsite rsite)=verts H:=by decide +kernel
theorem hLL:∀ i j,¬IsEdge H (lsite i) (lsite j):=by decide +kernel
theorem hRR:∀ i j,¬IsEdge H (rsite i) (rsite j):=by decide +kernel
theorem hLR:∀ i j,IsEdge H (lsite i) (rsite j)↔E i j:=by decide +kernel
theorem hRL:∀ i j,IsEdge H (rsite j) (lsite i)↔E i j:=by decide +kernel
theorem hcommon:∀ i j,i≠j→∀ x,(E x i∧E x j)↔A i j∧x=via i j:=by decide +kernel
theorem hopts:∀ i j,j∈opts i↔j=i∨A j i:=by decide +kernel
theorem hn:∀ i,(opts i).Nodup:=by decide +kernel
theorem hes:es.Nodup:=by decide +kernel
theorem ho:∀ e∈es,e.1<e.2:=by decide +kernel
theorem hsiteInj:Function.Injective sites:=by decide +kernel
theorem hvia:∀ i j,A j i→(((lidx (via j i),ridx i)∈es∨(ridx i,lidx (via j i))∈es∨treeEdge paths (lidx (via j i)) (ridx i))∧((ridx j,lidx (via j i))∈es∨(lidx (via j i),ridx j)∈es∨treeEdge paths (ridx j) (lidx (via j i)))):=by decide +kernel
theorem hvec:∀ i j,∀ x∈w i j,-1≤ x∧x≤1:=by decide +kernel
lemma deg_count:∀ i:Fin 11,(Finset.univ.filter (fun x:Fin 12=>E x i)).card=d i:=by decide +kernel
lemma deg_eq:degree E=fun i=>(d i:ℝ):=by funext i;unfold degree;rw [Finset.filter_congr_decidable _ _ _,deg_count]
def alloc:List (List (Allocation (List ℤ))):=[[],[],[],[],[],[],[([0,1,1,0,(-1),(-1)],[0,0,1,0,(-1),0],[0,1,0,0,0,(-1)],2),([0,1,0,(-1),(-1),0],[0,1,0,(-1),0,0],[0,0,0,0,(-1),0],2),([0,0,(-1),(-1),0,0],[0,1,0,(-1),0,0],[0,(-1),(-1),0,0,0],2)],[([0,1,1,0,(-1),(-1)],[0,0,1,0,(-1),0],[0,1,0,0,0,(-1)],20),([0,1,0,(-1),(-1),0],[0,1,0,(-1),0,0],[0,0,0,0,(-1),0],18),([0,0,(-1),(-1),0,0],[0,1,0,(-1),0,0],[0,(-1),(-1),0,0,0],16)],[([0,1,1,0,(-1),(-1)],[0,0,1,0,(-1),0],[0,1,0,0,0,(-1)],68),([0,1,0,(-1),(-1),0],[0,0,1,0,(-1),0],[0,1,(-1),(-1),0,0],54),([0,0,(-1),(-1),0,0],[0,1,0,(-1),0,0],[0,(-1),(-1),0,0,0],44),([0,0,(-1),0,0,(-1)],[0,1,0,0,0,(-1)],[0,(-1),(-1),0,0,0],2),([0,0,0,0,(-1),(-1)],[0,0,0,1,0,(-1)],[0,0,0,(-1),(-1),0],2),([0,0,1,0,(-1),(-1)],[0,0,1,1,(-1),(-1)],[0,0,0,(-1),0,0],2),([(-1),0,(-1),(-1),0,0],[0,1,0,(-1),0,0],[(-1),(-1),(-1),0,0,0],2)],[([0,1,1,0,(-1),(-1)],[0,0,1,0,(-1),0],[0,1,0,0,0,(-1)],92),([0,1,0,(-1),(-1),0],[0,1,0,(-1),0,0],[0,0,0,0,(-1),0],62),([0,0,(-1),(-1),0,0],[0,1,0,(-1),0,0],[0,(-1),(-1),0,0,0],48),([0,0,(-1),0,0,(-1)],[0,1,0,0,0,(-1)],[0,(-1),(-1),0,0,0],8),([0,0,0,0,(-1),(-1)],[0,0,0,1,0,(-1)],[0,0,0,(-1),(-1),0],10),([0,0,1,0,(-1),(-1)],[0,0,1,1,(-1),(-1)],[0,0,0,(-1),0,0],8),([(-1),0,(-1),(-1),0,0],[0,1,0,(-1),0,0],[(-1),(-1),(-1),0,0,0],10),([(-1),(-1),(-1),0,1,1],[0,0,(-1),0,1,0],[(-1),(-1),0,0,0,1],2),([(-1),1,1,0,(-1),(-1)],[0,0,1,0,(-1),0],[(-1),1,0,0,0,(-1)],2),([(-1),(-1),0,1,1,0],[0,0,(-1),0,1,0],[(-1),(-1),1,1,0,0],2),([(-1),1,0,(-1),(-1),0],[0,1,0,(-1),0,0],[(-1),0,0,0,(-1),0],2)],[([0,1,1,0,(-1),(-1)],[0,0,1,1,(-1),(-1)],[0,1,0,(-1),0,0],42),([0,0,(-1),(-1),0,0],[0,1,(-1),(-1),0,0],[0,(-1),0,0,0,0],18),([0,0,(-1),0,0,(-1)],[0,1,(-1),0,0,(-1)],[0,(-1),0,0,0,0],8),([0,0,0,0,(-1),(-1)],[0,1,0,0,(-1),(-1)],[0,(-1),0,0,0,0],14),([0,0,1,0,(-1),(-1)],[0,0,0,1,0,(-1)],[0,0,1,(-1),(-1),0],8),([0,1,0,(-1),(-1),0],[0,1,0,(-1),0,0],[0,0,0,0,(-1),0],20),([(-1),0,(-1),(-1),0,0],[0,0,(-1),0,0,0],[(-1),0,0,(-1),0,0],12),([(-1),0,(-1),0,0,(-1)],[0,0,(-1),1,0,(-1)],[(-1),0,0,(-1),0,0],2),([(-1),0,0,0,(-1),(-1)],[0,0,0,1,0,(-1)],[(-1),0,0,(-1),(-1),0],2),([(-1),0,1,0,(-1),(-1)],[0,0,1,1,(-1),(-1)],[(-1),0,0,(-1),0,0],2),([(-1),(-1),(-1),0,1,1],[0,0,(-1),0,1,0],[(-1),(-1),0,0,0,1],6),([(-1),1,1,0,(-1),(-1)],[0,0,1,1,(-1),(-1)],[(-1),1,0,(-1),0,0],6),([(-1),(-1),0,1,1,0],[0,0,(-1),0,1,0],[(-1),(-1),1,1,0,0],4),([(-1),1,0,(-1),(-1),0],[0,0,0,0,(-1),0],[(-1),1,0,(-1),0,0],4)],[([0,1,1,0,(-1),(-1)],[0,1,0,0,0,(-1)],[0,0,1,0,(-1),0],4),([0,0,(-1),(-1),0,0],[0,1,0,(-1),0,0],[0,(-1),(-1),0,0,0],2),([0,0,(-1),0,0,(-1)],[0,1,(-1),0,0,(-1)],[0,(-1),0,0,0,0],2),([0,0,0,0,(-1),(-1)],[0,1,0,0,(-1),(-1)],[0,(-1),0,0,0,0],1),([0,0,0,0,(-1),(-1)],[0,1,(-1),(-1),0,0],[0,(-1),1,1,(-1),(-1)],1),([0,0,0,0,(-1),(-1)],[0,0,0,1,0,(-1)],[0,0,0,(-1),(-1),0],2),([0,0,1,0,(-1),(-1)],[0,0,1,1,(-1),(-1)],[0,0,0,(-1),0,0],2),([(-1),0,(-1),(-1),0,0],[0,0,0,(-1),0,0],[(-1),0,(-1),0,0,0],2),([(-1),0,(-1),0,0,(-1)],[0,0,(-1),1,0,(-1)],[(-1),0,0,(-1),0,0],1),([(-1),0,(-1),0,0,(-1)],[0,1,0,(-1),0,0],[(-1),(-1),(-1),1,0,(-1)],1),([(-1),0,0,0,(-1),(-1)],[0,1,0,0,(-1),(-1)],[(-1),(-1),0,0,0,0],1),([(-1),0,0,0,(-1),(-1)],[0,0,0,0,(-1),0],[(-1),0,0,0,0,(-1)],3),([(-1),0,1,0,(-1),(-1)],[0,1,1,(-1),(-1),0],[(-1),(-1),0,1,0,(-1)],1),([(-1),0,1,0,(-1),(-1)],[0,0,1,(-1),(-1),0],[(-1),0,0,1,0,(-1)],1),([(-1),(-1),(-1),0,1,1],[0,0,0,(-1),0,1],[(-1),(-1),(-1),1,1,0],2),([(-1),1,1,0,(-1),(-1)],[0,1,0,(-1),0,0],[(-1),0,1,1,(-1),(-1)],2)]]
def as (k:ℕ):List (Allocation (List ℤ)):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 12):∀ a∈as k.val,validAlloc es.length a:=by fin_cases k <;> decide +kernel
def expectedTable : PTable := [(0,[1,28,335,2245,9281,24570,41869,45014,29119,10388,1736,93]),(6424176,[0,0,0,2,38,288,1120,2396,2814,1718,480,44]),(279312,[0,0,0,2,36,260,972,2020,2328,1402,384,32]),(6703488,[0,0,0,0,0,2,28,144,338,364,158,20]),(291456,[0,0,0,0,0,2,24,108,228,226,88,8]),(6715632,[0,0,0,0,0,0,(-2),(-20),(-68),(-92),(-42),(-4)]),(12144,[0,0,0,2,34,236,862,1778,2062,1258,346,30]),(6436320,[0,0,0,0,0,2,26,128,298,332,156,22]),(529,[0,0,0,2,36,260,968,1990,2250,1318,348,30]),(6424705,[0,0,0,0,0,0,2,20,68,98,60,12]),(6423647,[0,0,0,0,0,0,2,20,68,98,60,12]),(291985,[0,0,0,0,0,0,(-2),(-18),(-54),(-62),(-20),0]),(6716161,[0,0,0,0,0,0,0,2,16,40,36,10]),(12673,[0,0,0,0,0,2,24,108,226,220,86,10]),(6436849,[0,0,0,0,0,0,0,2,16,40,36,10]),(279841,[0,0,0,0,0,2,26,126,284,300,130,16]),(6704017,[0,0,0,0,0,0,0,2,18,50,48,12]),(552,[0,0,0,0,0,2,24,106,214,198,76,10]),(6424728,[0,0,0,0,0,0,0,0,2,8,8,2]),(6423624,[0,0,0,0,0,0,0,0,2,8,8,2]),(292008,[0,0,0,0,0,0,0,2,12,24,18,4]),(6716184,[0,0,0,0,0,0,0,0,(-2),(-10),(-14),(-4)]),(12696,[0,0,0,0,0,0,(-2),(-16),(-44),(-48),(-18),(-2)]),(6436872,[0,0,0,0,0,0,0,0,(-2),(-8),(-8),(-2)]),(279864,[0,0,0,0,0,0,0,2,14,32,26,6]),(6704040,[0,0,0,0,0,0,0,0,0,2,6,2]),(23,[0,0,0,2,34,230,798,1524,1602,886,232,22]),(6424199,[0,0,0,0,0,0,2,16,42,42,16,2]),(6424153,[0,0,0,0,0,0,2,16,42,42,16,2]),(279335,[0,0,0,0,0,0,2,16,46,58,32,6]),(6703511,[0,0,0,0,0,0,0,0,2,8,8,2]),(279289,[0,0,0,0,0,0,2,16,46,58,32,6]),(6703465,[0,0,0,0,0,0,0,0,2,8,8,2]),(291479,[0,0,0,0,0,0,0,2,12,24,18,4]),(6715655,[0,0,0,0,0,0,0,0,(-2),(-8),(-8),(-2)]),(12167,[0,0,0,0,0,2,22,92,182,172,70,10]),(6436343,[0,0,0,0,0,0,0,2,14,32,26,6]),(553,[0,0,0,0,0,0,0,2,18,50,46,10]),(6424729,[0,0,0,0,0,0,0,0,0,0,2,2]),(6423623,[0,0,0,0,0,0,0,0,0,0,2,2]),(292009,[0,0,0,0,0,0,0,0,0,2,6,4]),(6716185,[0,0,0,0,0,0,0,0,0,0,(-2),(-4)]),(12697,[0,0,0,0,0,0,0,0,(-2),(-10),(-12),(-2)]),(6436873,[0,0,0,0,0,0,0,0,0,0,(-2),(-2)]),(279865,[0,0,0,0,0,0,0,0,0,2,8,6]),(6704041,[0,0,0,0,0,0,0,0,0,0,0,2]),(24,[0,0,0,0,0,2,28,144,338,366,166,22]),(6424200,[0,0,0,0,0,0,0,0,2,10,10,2]),(6424152,[0,0,0,0,0,0,0,0,2,10,10,2]),(279336,[0,0,0,0,0,0,0,0,2,10,14,6]),(6703512,[0,0,0,0,0,0,0,0,0,0,2,2]),(279288,[0,0,0,0,0,0,0,0,2,10,14,6]),(6703464,[0,0,0,0,0,0,0,0,0,0,2,2]),(291480,[0,0,0,0,0,0,0,0,0,2,6,4]),(6715656,[0,0,0,0,0,0,0,0,0,0,(-2),(-2)]),(12168,[0,0,0,0,0,0,0,2,16,42,40,10]),(6436344,[0,0,0,0,0,0,0,0,0,2,8,6]),(1,[0,0,0,2,40,320,1318,2994,3730,2388,674,58]),(6424177,[0,0,0,0,0,0,2,22,82,124,74,14]),(6424175,[0,0,0,0,0,0,2,22,82,124,74,14]),(279313,[0,0,0,0,0,0,2,20,70,102,58,10]),(6703489,[0,0,0,0,0,0,0,0,2,12,18,6]),(279311,[0,0,0,0,0,0,2,20,70,102,58,10]),(6703487,[0,0,0,0,0,0,0,0,2,12,18,6]),(291457,[0,0,0,0,0,0,0,0,2,10,14,4]),(6715633,[0,0,0,0,0,0,0,0,0,(-2),(-6),(-2)]),(12145,[0,0,0,0,0,0,2,20,72,112,70,12]),(6436321,[0,0,0,0,0,0,0,0,2,12,20,8]),(291455,[0,0,0,0,0,0,0,0,2,10,14,4]),(6715631,[0,0,0,0,0,0,0,0,0,(-2),(-6),(-2)]),(12143,[0,0,0,0,0,0,2,20,72,112,70,12]),(6436319,[0,0,0,0,0,0,0,0,2,12,20,8]),(530,[0,0,0,0,0,0,2,20,66,84,38,4]),(6424706,[0,0,0,0,0,0,0,0,0,2,4,2]),(6423646,[0,0,0,0,0,0,0,0,0,2,4,2]),(291986,[0,0,0,0,0,0,0,0,0,(-2),(-4),0]),(6716162,[0,0,0,0,0,0,0,0,0,0,2,2]),(12674,[0,0,0,0,0,0,0,0,2,10,12,2]),(6436850,[0,0,0,0,0,0,0,0,0,0,2,2]),(279842,[0,0,0,0,0,0,0,0,2,10,12,2]),(6704018,[0,0,0,0,0,0,0,0,0,0,2,2]),(528,[0,0,0,0,0,0,2,20,66,84,38,4]),(6423648,[0,0,0,0,0,0,0,0,0,2,4,2]),(6424704,[0,0,0,0,0,0,0,0,0,2,4,2]),(279840,[0,0,0,0,0,0,0,0,2,10,12,2]),(6704016,[0,0,0,0,0,0,0,0,0,0,2,2]),(291984,[0,0,0,0,0,0,0,0,0,(-2),(-4),0]),(6716160,[0,0,0,0,0,0,0,0,0,0,2,2]),(12672,[0,0,0,0,0,0,0,0,2,10,12,2]),(6436848,[0,0,0,0,0,0,0,0,0,0,2,2])]
def codeData:List (List ℤ):=[[0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,23,0,0,0,0,0],[0,0,0,0,0,0,529,0,0,0,0],[0,(-1),0,0,0,(-1),0,0,0,0,0],[0,0,(-23),0,1,0,(-23),0,0,0,0],[0,0,0,(-529),0,23,0,(-529),12167,0,0],[0,0,0,0,0,0,529,0,0,279841,0],[0,0,0,0,0,0,(-12167),0,0,(-12167),0],[0,0,0,0,0,0,0,(-279841),12167,0,6436343],[0,0,0,0,0,0,0,0,0,(-6436343),0]]
def code (i j:Fin 11):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 11)×ℕ):=[((0,[0,1,4]),2047),((1,[0,1,2,4,5]),2047),((2,[1,2,3,5,6]),2047),((3,[2,3,6,7]),2047),((4,[0,1,4,5]),2047),((5,[1,2,4,5,6,8]),2046),((6,[2,3,5,6,7,8,9]),2028),((7,[3,6,7,9]),2024),((8,[5,6,8,9,10]),2016),((9,[6,7,8,9,10]),1984),((10,[8,9,10]),1792)]
theorem hcode:∀ i j,code i j=HuckelWidePack74.signedPack 11 (w i j):=by decide +kernel
theorem hrows:preRows=HuckelBitEnum70.decorate (HuckelAssignmentPerm68.rows 11 opts):=by decide +kernel
theorem hreq:(2047:ℕ)=HuckelBitEnum70.mask (List.finRange 11):=by decide +kernel
def rad:ℕ:=7^11*(1+3)^11
theorem hDegBound:∀ i,d i≤3:=by decide +kernel
theorem hRowsLen:preRows.length=11:=by decide +kernel
theorem hOptsBound:∀ p∈preRows,p.1.2.length≤7:=by decide +kernel
theorem hExpectedLen:allLen 12 expectedTable:=by unfold allLen; decide +kernel
theorem hExpectedBound:bounded rad expectedTable:=by unfold bounded; decide +kernel
def plan:List (List HuckelGramMemo105.Key):=[[(0,2047)],[(1,2046),(2,2045),(16,2031)],[(3,2044),(5,2042),(6,2041),(17,2030),(18,2029),(20,2027),(33,2014),(34,2013),(48,1999)],[(7,2040),(11,2036),(13,2034),(14,2033),(19,2028),(21,2026),(22,2025),(25,2022),(26,2021),(28,2019),(35,2012),(37,2010),(38,2009),(41,2006),(42,2005),(49,1998),(50,1997),(52,1995),(56,1991),(67,1980),(69,1978),(70,1977),(81,1966),(82,1965),(84,1963),(97,1950),(98,1949),(112,1935)],[(15,2032),(23,2024),(27,2020),(29,2018),(30,2017),(39,2008),(43,2004),(45,2002),(46,2001),(53,1994),(54,1993),(57,1990),(58,1989),(60,1987),(71,1976),(75,1972),(77,1970),(78,1969),(83,1964),(85,1962),(86,1961),(89,1958),(90,1957),(92,1955),(99,1948),(101,1946),(102,1945),(105,1942),(106,1941),(113,1934),(114,1933),(116,1931),(120,1927),(135,1912),(139,1908),(141,1906),(142,1905),(147,1900),(149,1898),(150,1897),(153,1894),(154,1893),(156,1891),(163,1884),(165,1882),(166,1881),(169,1878),(170,1877),(177,1870),(178,1869),(180,1867),(184,1863),(195,1852),(197,1850),(198,1849),(209,1838),(210,1837),(212,1835),(225,1822),(226,1821),(240,1807)],[(31,2016),(47,2000),(55,1992),(59,1988),(61,1986),(62,1985),(79,1968),(87,1960),(91,1956),(93,1954),(94,1953),(103,1944),(107,1940),(109,1938),(110,1937),(115,1932),(117,1930),(118,1929),(121,1926),(122,1925),(124,1923),(143,1904),(151,1896),(155,1892),(157,1890),(158,1889),(167,1880),(171,1876),(173,1874),(174,1873),(179,1868),(181,1866),(182,1865),(185,1862),(186,1861),(188,1859),(199,1848),(211,1836),(213,1834),(214,1833),(227,1820),(229,1818),(230,1817),(241,1806),(242,1805),(244,1803)],[(63,1984),(95,1952),(111,1936),(119,1928),(123,1924),(125,1922),(159,1888),(175,1872),(183,1864),(187,1860),(189,1858),(207,1840),(215,1832),(219,1828),(221,1826),(231,1816),(235,1812),(237,1810),(243,1804),(245,1802),(249,1798),(287,1760),(303,1744),(311,1736),(315,1732),(317,1730),(335,1712),(343,1704),(347,1700),(349,1698),(359,1688),(363,1684),(365,1682),(371,1676),(373,1674),(377,1670),(399,1648),(407,1640),(411,1636),(413,1634),(423,1624),(427,1620),(429,1618),(435,1612),(437,1610),(441,1606),(455,1592),(467,1580),(469,1578),(483,1564),(485,1562),(497,1550)],[(127,1920),(191,1856),(223,1824),(247,1800),(251,1796),(319,1728),(351,1696),(375,1672),(379,1668),(415,1632),(439,1608),(443,1604),(471,1576),(475,1572),(499,1548),(575,1472),(607,1440),(631,1416),(635,1412),(671,1376),(695,1352),(699,1348),(727,1320),(731,1316),(755,1292),(799,1248),(823,1224),(827,1220),(855,1192),(859,1188),(883,1164),(919,1128),(923,1124),(947,1100),(979,1068)],[(255,1792),(383,1664),(447,1600),(479,1568),(503,1544),(639,1408),(703,1344),(735,1312),(759,1288),(831,1216),(863,1184),(887,1160),(927,1120),(951,1096),(983,1064)],[(511,1536),(767,1280),(895,1152),(959,1088),(991,1056),(1279,768),(1407,640),(1471,576),(1503,544),(1663,384),(1727,320),(1759,288),(1855,192),(1887,160),(1951,96)],[(1023,1024),(1535,512),(1791,256),(1919,128),(1983,64)],[(2047,0)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hCompute:HuckelGramMemoTrie106.compute (HuckelWidePack74.base rad:ℤ) d code preRows 2047 plan=
    some (encTable (HuckelWidePack74.base rad:ℤ) expectedTable):=by decide +kernel
theorem hFast:(fast d code preRows 2047).Perm expectedTable:=by
  exact HuckelGramMemoCert105.certified_perm d code preRows 2047 7 3 hDegBound hRowsLen hOptsBound expectedTable hExpectedLen hExpectedBound
    (HuckelGramMemoTrie106.compute_perm _ _ _ _ _ _ _ hCompute)
theorem hTab:(packedPoly d opts es w).Perm expectedTable:=by
  rw [packed_eq d opts es w code preRows 2047 hcode hrows hreq]
  exact hFast
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hRcheck (k:Fin 12):(residual (decodePoly es 11 expectedTable k.val) (as k.val)).all (fun p=>decide (0≤ p.2))=true:=by fin_cases k <;> decide +kernel
theorem energy (θ:ℤ×ℤ×Bool→ℤ×ℤ×Bool→ℝ) (hs:∀ u v,θ v u= -θ u v):traceAbs (hamiltonian H θ)≤ traceAbs (hamiltonian H fun _ _=>0):=by
  let θg:=ambientGauge sites paths θ
  have hsg:∀ u v,θg v u= -θg u v:=ambient_gauge_skew sites paths θ hs
  let θ':Fin 23→Fin 23→ℝ:=fun i j=>θg (sites i) (sites j)
  have hs':∀ i j,θ' j i= -θ' i j:=fun i j=>hsg _ _
  have hz (u v:Fin 23) (h:treeEdge paths u v):θ' u v=0:=by
    change ambientGauge sites paths θ (sites u) (sites v)=0
    rw [ambient_gauge_sites sites hsiteInj paths θ]
    exact gauge_tree_zero _ (fun i j=>hs _ _) paths u v h
  have conv (u v:Fin 23) (h:(u,v)∈es∨(v,u)∈es∨treeEdge paths u v):
      (u,v)∈es∨(v,u)∈es∨θ' u v=0:=by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hz u v h))
  rw [←ambient_energy H sites paths θ]
  change traceAbs (hamiltonian H θg)≤_
  rw [energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL θg hsg,energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL _ (by simp)]
  apply energy_of_gram_loss E A via hcommon
  intro k
  rw [deg_eq]
  by_cases hk:k≤11
  · exact HuckelGramMemoCert105.verified_expectedGram A opts hopts hn d θ' es w (pathVec_len es lidx ridx A via) hvec _
      (pathVec_phase_zero θ' hs' es hes ho lidx ridx A via (fun i j h=>⟨conv _ _ (hvia i j h).1,conv _ _ (hvia i j h).2⟩)) (diag_z θ' lidx ridx A via) k
      expectedTable hTab (as k) (hA ⟨k,by omega⟩) (fun p hp=>of_decide_eq_true (List.all_eq_true.mp (hRcheck ⟨k,by omega⟩) p hp))
  · rw [lossCoeff_above _ _ _ _ (by simpa using Nat.lt_of_not_ge hk)]
end HuckelGramMemoTrieSix106P19
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace HuckelGramMemoTrieSix106P28
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(1,0),(1,1),(1,2),(2,1)}
def sites:Fin 23→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(1,1,false),(1,1,true),(1,2,true),(2,0,false),(2,0,true),(2,1,true)]
def lidx:Fin 12→Fin 23:=![2,4,6,8,10,12,14,16,18,19,21,22]
def ridx:Fin 11→Fin 23:=![0,1,3,5,7,9,11,13,15,17,20]
def lsite (i:Fin 12):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 11):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 11)):=[[0,1],[1,2],[0,3],[1,3,4],[2,4,5],[5,6],[3,7],[4,7,8],[5,8,9],[6,9],[8,10],[9,10]]
def E (i:Fin 12) (j:Fin 11):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 12) (j:Fin 11):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 11)):=[[0,1,3],[0,1,2,3,4],[1,2,4,5],[0,1,3,4,7],[1,2,3,4,5,7,8],[2,4,5,6,8,9],[5,6,9],[3,4,7,8],[4,5,7,8,9,10],[5,6,8,9,10],[8,9,10]]
def opts (i:Fin 11):List (Fin 11):=go[i.val]?.getD []
def A (i j:Fin 11):Prop:=i≠j∧j∈opts i
instance (i j:Fin 11):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 12)):=[[0,0,0,2,0,0,0,0,0,0,0],[0,0,1,3,3,0,0,0,0,0,0],[0,1,0,0,4,4,0,0,0,0,0],[2,3,0,0,3,0,0,6,0,0,0],[0,3,4,3,0,4,0,7,7,0,0],[0,0,4,0,4,0,5,0,8,8,0],[0,0,0,0,0,5,0,0,0,9,0],[0,0,0,6,7,0,0,0,7,0,0],[0,0,0,0,7,8,0,7,0,8,10],[0,0,0,0,0,8,9,0,8,0,11],[0,0,0,0,0,0,0,0,10,11,0]]
def via (i j:Fin 11):Fin 12:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 11):ℕ:=([2,3,2,3,3,3,2,2,3,3,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 23×Fin 23):=[(5,8),(7,10),(13,16),(15,18),(17,19),(20,22)]
def pathList:List (List (Fin 23×Fin 23)) := [[],[(0,2),(2,1)],[(0,2)],[(0,2),(2,1),(1,4),(4,3)],[(0,2),(2,1),(1,4)],[(0,6),(6,5)],[(0,6)],[(0,2),(2,1),(1,8),(8,7)],[(0,2),(2,1),(1,8)],[(0,2),(2,1),(1,4),(4,3),(3,10),(10,9)],[(0,2),(2,1),(1,4),(4,3),(3,10)],[(0,2),(2,1),(1,4),(4,3),(3,10),(10,9),(9,12),(12,11)],[(0,2),(2,1),(1,4),(4,3),(3,10),(10,9),(9,12)],[(0,6),(6,5),(5,14),(14,13)],[(0,6),(6,5),(5,14)],[(0,2),(2,1),(1,8),(8,7),(7,16),(16,15)],[(0,2),(2,1),(1,8),(8,7),(7,16)],[(0,2),(2,1),(1,4),(4,3),(3,10),(10,9),(9,18),(18,17)],[(0,2),(2,1),(1,4),(4,3),(3,10),(10,9),(9,18)],[(0,2),(2,1),(1,4),(4,3),(3,10),(10,9),(9,12),(12,11),(11,19)],[(0,2),(2,1),(1,8),(8,7),(7,16),(16,15),(15,21),(21,20)],[(0,2),(2,1),(1,8),(8,7),(7,16),(16,15),(15,21)],[(0,2),(2,1),(1,4),(4,3),(3,10),(10,9),(9,18),(18,17),(17,22)]]
def paths (i:Fin 23):List (Fin 23×Fin 23):=pathList[i.val]?.getD []
def w (i j:Fin 11):List ℤ:=pathVec es lidx ridx A via i j
local instance (u v:ℤ×ℤ×Bool):Decidable (IsEdge H u v):=by unfold IsEdge;infer_instance
set_option maxHeartbeats 0 in
theorem hinj:Function.Injective (Sum.elim lsite rsite):=by decide +kernel
set_option maxHeartbeats 0 in
theorem hsites:Finset.univ.image (Sum.elim lsite rsite)=verts H:=by decide +kernel
theorem hLL:∀ i j,¬IsEdge H (lsite i) (lsite j):=by decide +kernel
theorem hRR:∀ i j,¬IsEdge H (rsite i) (rsite j):=by decide +kernel
theorem hLR:∀ i j,IsEdge H (lsite i) (rsite j)↔E i j:=by decide +kernel
theorem hRL:∀ i j,IsEdge H (rsite j) (lsite i)↔E i j:=by decide +kernel
theorem hcommon:∀ i j,i≠j→∀ x,(E x i∧E x j)↔A i j∧x=via i j:=by decide +kernel
theorem hopts:∀ i j,j∈opts i↔j=i∨A j i:=by decide +kernel
theorem hn:∀ i,(opts i).Nodup:=by decide +kernel
theorem hes:es.Nodup:=by decide +kernel
theorem ho:∀ e∈es,e.1<e.2:=by decide +kernel
theorem hsiteInj:Function.Injective sites:=by decide +kernel
theorem hvia:∀ i j,A j i→(((lidx (via j i),ridx i)∈es∨(ridx i,lidx (via j i))∈es∨treeEdge paths (lidx (via j i)) (ridx i))∧((ridx j,lidx (via j i))∈es∨(lidx (via j i),ridx j)∈es∨treeEdge paths (ridx j) (lidx (via j i)))):=by decide +kernel
theorem hvec:∀ i j,∀ x∈w i j,-1≤ x∧x≤1:=by decide +kernel
lemma deg_count:∀ i:Fin 11,(Finset.univ.filter (fun x:Fin 12=>E x i)).card=d i:=by decide +kernel
lemma deg_eq:degree E=fun i=>(d i:ℝ):=by funext i;unfold degree;rw [Finset.filter_congr_decidable _ _ _,deg_count]
def alloc:List (List (Allocation (List ℤ))):=[[],[],[],[],[],[],[([0,1,0,0,(-1),(-1)],[0,0,0,1,0,(-1)],[0,1,0,(-1),(-1),0],2),([1,0,(-1),(-1),0,0],[1,0,(-1),0,0,0],[0,0,0,(-1),0,0],2),([0,(-1),(-1),0,0,0],[1,0,(-1),0,0,0],[(-1),(-1),0,0,0,0],2)],[([0,1,0,0,(-1),(-1)],[0,0,0,1,0,(-1)],[0,1,0,(-1),(-1),0],20),([1,0,(-1),(-1),0,0],[1,0,(-1),0,0,0],[0,0,0,(-1),0,0],16),([0,(-1),(-1),0,0,0],[1,0,(-1),0,0,0],[(-1),(-1),0,0,0,0],22)],[([0,1,0,0,(-1),(-1)],[0,0,0,1,0,(-1)],[0,1,0,(-1),(-1),0],66),([1,1,(-1),0,(-1),(-1)],[0,0,0,1,(-1),(-1)],[1,1,(-1),(-1),0,0],2),([1,0,(-1),(-1),(-1),0],[0,1,0,(-1),(-1),0],[1,(-1),(-1),0,0,0],2),([0,0,0,0,(-1),(-1)],[0,0,0,1,(-1),(-1)],[0,0,0,(-1),0,0],2),([1,0,(-1),(-1),0,0],[0,1,0,(-1),0,0],[1,(-1),(-1),0,0,0],44),([1,0,(-1),0,0,(-1)],[0,1,0,0,0,(-1)],[1,(-1),(-1),0,0,0],2),([0,(-1),(-1),0,0,0],[1,0,(-1),0,0,0],[(-1),(-1),0,0,0,0],82)],[([0,1,0,0,(-1),(-1)],[0,0,0,1,(-1),(-1)],[0,1,0,(-1),0,0],84),([1,1,(-1),0,(-1),(-1)],[0,0,0,1,(-1),(-1)],[1,1,(-1),(-1),0,0],10),([1,0,(-1),(-1),(-1),0],[1,1,(-1),(-1),0,0],[0,(-1),0,0,(-1),0],8),([0,0,0,0,(-1),(-1)],[0,0,0,1,(-1),(-1)],[0,0,0,(-1),0,0],10),([1,0,(-1),(-1),0,0],[1,1,(-1),(-1),0,0],[0,(-1),0,0,0,0],48),([1,0,(-1),0,0,(-1)],[1,0,(-1),1,0,(-1)],[0,0,0,(-1),0,0],8),([0,(-1),(-1),0,0,0],[1,0,(-1),0,0,0],[(-1),(-1),0,0,0,0],122),([0,(-1),(-1),(-1),0,1],[1,(-1),(-1),(-1),0,1],[(-1),0,0,0,0,0],2),([0,(-1),(-1),1,0,(-1)],[1,0,(-1),0,0,0],[(-1),(-1),0,1,0,(-1)],2),([0,(-1),(-1),0,1,0],[1,(-1),(-1),0,1,0],[(-1),0,0,0,0,0],2),([0,(-1),(-1),0,(-1),0],[1,0,(-1),0,0,0],[(-1),(-1),0,0,(-1),0],2),([(-1),(-1),0,0,1,1],[0,0,0,(-1),0,1],[(-1),(-1),0,1,1,0],2),([(-1),1,0,0,(-1),(-1)],[0,0,0,1,0,(-1)],[(-1),1,0,(-1),(-1),0],2)],[([0,1,0,0,(-1),(-1)],[0,0,0,1,(-1),(-1)],[0,1,0,(-1),0,0],38),([1,1,(-1),0,(-1),(-1)],[0,1,0,0,0,(-1)],[1,0,(-1),0,(-1),0],12),([0,0,0,0,(-1),(-1)],[0,1,0,0,0,(-1)],[0,(-1),0,0,(-1),0],12),([1,0,(-1),(-1),(-1),0],[0,1,0,(-1),(-1),0],[1,(-1),(-1),0,0,0],8),([1,0,(-1),(-1),0,0],[0,1,0,(-1),0,0],[1,(-1),(-1),0,0,0],16),([1,0,(-1),0,0,(-1)],[0,1,0,0,0,(-1)],[1,(-1),(-1),0,0,0],8),([0,(-1),(-1),0,0,0],[0,(-1),0,0,0,0],[0,0,(-1),0,0,0],62),([0,(-1),(-1),(-1),0,1],[1,(-1),(-1),(-1),0,1],[(-1),0,0,0,0,0],6),([0,(-1),(-1),1,0,(-1)],[1,0,(-1),1,0,(-1)],[(-1),(-1),0,0,0,0],6),([0,(-1),(-1),0,1,0],[1,(-1),(-1),0,1,0],[(-1),0,0,0,0,0],6),([0,(-1),(-1),0,(-1),0],[0,(-1),0,0,(-1),0],[0,0,(-1),0,0,0],6),([(-1),0,0,0,(-1),(-1)],[0,0,0,1,(-1),(-1)],[(-1),0,0,(-1),0,0],2),([0,0,(-1),0,(-1),(-1)],[1,0,(-1),0,(-1),(-1)],[(-1),0,0,0,0,0],2),([(-1),(-1),0,0,1,1],[0,0,0,(-1),0,1],[(-1),(-1),0,1,1,0],4),([(-1),1,0,0,(-1),(-1)],[0,0,0,1,(-1),(-1)],[(-1),1,0,(-1),0,0],4),([0,1,(-1),0,(-1),(-1)],[0,0,0,1,0,(-1)],[0,1,(-1),(-1),(-1),0],2)],[([0,1,0,0,(-1),(-1)],[0,0,0,1,(-1),(-1)],[0,1,0,(-1),0,0],4),([0,0,0,0,(-1),(-1)],[0,0,0,0,(-1),0],[0,0,0,0,0,(-1)],2),([1,1,(-1),0,(-1),(-1)],[0,0,0,1,0,(-1)],[1,1,(-1),(-1),(-1),0],2),([0,(-1),(-1),0,0,0],[1,0,(-1),0,0,0],[(-1),(-1),0,0,0,0],6),([0,(-1),(-1),(-1),0,1],[1,(-1),(-1),(-1),0,1],[(-1),0,0,0,0,0],2),([0,(-1),(-1),1,0,(-1)],[1,0,(-1),1,0,(-1)],[(-1),(-1),0,0,0,0],2),([0,(-1),(-1),0,1,0],[1,0,(-1),0,0,0],[(-1),(-1),0,0,1,0],2),([0,(-1),(-1),0,(-1),0],[0,(-1),0,0,(-1),0],[0,0,(-1),0,0,0],2),([0,(-1),(-1),(-1),1,1],[1,(-1),(-1),(-1),1,1],[(-1),0,0,0,0,0],2),([0,(-1),(-1),1,(-1),(-1)],[1,(-1),(-1),1,(-1),(-1)],[(-1),0,0,0,0,0],2),([(-1),0,0,0,(-1),(-1)],[0,0,0,1,(-1),(-1)],[(-1),0,0,(-1),0,0],2),([0,0,(-1),0,(-1),(-1)],[0,0,0,1,0,(-1)],[0,0,(-1),(-1),(-1),0],2),([(-1),(-1),0,0,1,1],[0,0,0,(-1),0,1],[(-1),(-1),0,1,1,0],2),([(-1),1,0,0,(-1),(-1)],[0,0,0,1,(-1),(-1)],[(-1),1,0,(-1),0,0],2),([0,1,(-1),0,(-1),(-1)],[0,0,0,1,(-1),(-1)],[0,1,(-1),(-1),0,0],2)]]
def as (k:ℕ):List (Allocation (List ℤ)):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 12):∀ a∈as k.val,validAlloc es.length a:=by fin_cases k <;> decide +kernel
def expectedTable : PTable := [(0,[1,28,335,2246,9299,24698,42331,45914,30047,10856,1835,102]),(6424176,[0,0,0,2,38,290,1148,2534,3110,1990,572,52]),(279841,[0,0,0,2,38,290,1148,2534,3110,1990,572,52]),(6704017,[0,0,0,0,0,2,30,168,440,546,282,40]),(291985,[0,0,0,0,0,2,24,106,216,206,80,8]),(6716161,[0,0,0,0,0,0,(-2),(-20),(-66),(-84),(-38),(-4)]),(12144,[0,0,0,2,32,206,688,1282,1336,740,192,16]),(6436320,[0,0,0,0,0,2,24,106,216,206,80,8]),(292513,[0,0,0,0,0,0,0,2,14,32,26,4]),(6716689,[0,0,0,0,0,0,0,0,(-2),(-10),(-12),(-2)]),(12672,[0,0,0,0,0,2,22,92,182,172,68,8]),(6436848,[0,0,0,0,0,0,0,2,14,32,26,4]),(528,[0,0,0,2,36,262,996,2126,2540,1590,446,38]),(6424704,[0,0,0,0,0,0,2,20,72,112,70,12]),(6423648,[0,0,0,0,0,0,2,20,72,112,70,12]),(280369,[0,0,0,0,0,0,2,18,58,80,44,8]),(6704545,[0,0,0,0,0,0,0,0,2,12,20,8]),(279313,[0,0,0,0,0,0,2,18,58,80,44,8]),(6703489,[0,0,0,0,0,0,0,0,2,12,20,8]),(23,[0,0,0,2,36,262,996,2126,2540,1590,446,38]),(6424199,[0,0,0,0,0,0,2,18,58,80,44,8]),(6424153,[0,0,0,0,0,0,2,18,58,80,44,8]),(279864,[0,0,0,0,0,0,2,20,72,112,70,12]),(6704040,[0,0,0,0,0,0,0,0,2,12,20,8]),(279818,[0,0,0,0,0,0,2,20,72,112,70,12]),(6703994,[0,0,0,0,0,0,0,0,2,12,20,8]),(292536,[0,0,0,0,0,0,0,0,(-2),(-8),(-8),0]),(6716712,[0,0,0,0,0,0,0,0,0,2,4,0]),(12695,[0,0,0,0,0,0,(-2),(-16),(-44),(-48),(-16),0]),(6436871,[0,0,0,0,0,0,0,0,(-2),(-8),(-8),0]),(551,[0,0,0,0,0,2,26,126,286,306,130,12]),(6424727,[0,0,0,0,0,0,0,0,2,10,14,4]),(6423625,[0,0,0,0,0,0,0,0,2,10,14,4]),(280392,[0,0,0,0,0,0,0,0,2,10,14,4]),(6704568,[0,0,0,0,0,0,0,0,0,0,2,4]),(279290,[0,0,0,0,0,0,0,0,2,10,14,4]),(6703466,[0,0,0,0,0,0,0,0,0,0,2,4]),(292008,[0,0,0,0,0,0,0,2,14,32,26,4]),(6716184,[0,0,0,0,0,0,0,0,(-2),(-10),(-12),(-2)]),(12167,[0,0,0,0,0,2,22,92,182,172,68,8]),(6436343,[0,0,0,0,0,0,0,2,14,32,26,4]),(24,[0,0,0,0,0,2,28,146,356,412,198,26]),(6424200,[0,0,0,0,0,0,0,0,2,10,14,4]),(6424152,[0,0,0,0,0,0,0,0,2,10,14,4]),(279865,[0,0,0,0,0,0,0,0,2,12,20,8]),(6704041,[0,0,0,0,0,0,0,0,0,0,2,4]),(279817,[0,0,0,0,0,0,0,0,2,12,20,8]),(6703993,[0,0,0,0,0,0,0,0,0,0,2,4]),(292537,[0,0,0,0,0,0,0,0,0,2,6,4]),(6716713,[0,0,0,0,0,0,0,0,0,0,(-2),(-2)]),(12696,[0,0,0,0,0,0,0,2,14,32,28,8]),(6436872,[0,0,0,0,0,0,0,0,0,2,6,4]),(552,[0,0,0,0,0,0,(-2),(-22),(-82),(-122),(-62),(-6)]),(6424728,[0,0,0,0,0,0,0,0,0,(-2),(-6),(-2)]),(6423624,[0,0,0,0,0,0,0,0,0,(-2),(-6),(-2)]),(280393,[0,0,0,0,0,0,0,0,0,(-2),(-6),(-2)]),(6704569,[0,0,0,0,0,0,0,0,0,0,0,(-2)]),(279289,[0,0,0,0,0,0,0,0,0,(-2),(-6),(-2)]),(6703465,[0,0,0,0,0,0,0,0,0,0,0,(-2)]),(292009,[0,0,0,0,0,0,0,0,0,2,6,4]),(6716185,[0,0,0,0,0,0,0,0,0,0,(-2),(-2)]),(12168,[0,0,0,0,0,0,0,2,14,32,28,8]),(6436344,[0,0,0,0,0,0,0,0,0,2,6,4]),(1,[0,0,0,2,38,288,1124,2432,2924,1852,544,52]),(6424177,[0,0,0,0,0,0,2,20,70,104,62,12]),(6424175,[0,0,0,0,0,0,2,20,70,104,62,12]),(279842,[0,0,0,0,0,0,2,20,70,104,62,12]),(6704018,[0,0,0,0,0,0,0,0,2,12,20,8]),(279840,[0,0,0,0,0,0,2,20,70,104,62,12]),(6704016,[0,0,0,0,0,0,0,0,2,12,20,8]),(291986,[0,0,0,0,0,0,0,0,2,8,10,4]),(6716162,[0,0,0,0,0,0,0,0,0,(-2),(-4),(-2)]),(12145,[0,0,0,0,0,0,2,16,46,60,36,8]),(6436321,[0,0,0,0,0,0,0,0,2,8,10,4]),(291984,[0,0,0,0,0,0,0,0,2,8,10,4]),(6716160,[0,0,0,0,0,0,0,0,0,(-2),(-4),(-2)]),(12143,[0,0,0,0,0,0,2,16,46,60,36,8]),(6436319,[0,0,0,0,0,0,0,0,2,8,10,4]),(292514,[0,0,0,0,0,0,0,0,0,2,6,4]),(6716690,[0,0,0,0,0,0,0,0,0,0,(-2),(-2)]),(12673,[0,0,0,0,0,0,0,2,14,32,28,8]),(6436849,[0,0,0,0,0,0,0,0,0,2,6,4]),(529,[0,0,0,0,0,2,28,146,356,412,198,26]),(6424705,[0,0,0,0,0,0,0,0,2,12,20,8]),(6423647,[0,0,0,0,0,0,0,0,2,12,20,8]),(280370,[0,0,0,0,0,0,0,0,2,10,14,4]),(6704546,[0,0,0,0,0,0,0,0,0,0,2,4]),(279312,[0,0,0,0,0,0,0,0,2,10,14,4]),(6703488,[0,0,0,0,0,0,0,0,0,0,2,4])]
def codeData:List (List ℤ):=[[0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,23,0,0,0,0,0,0],[0,(-1),0,0,(-1),0,0,0,0,0,0],[0,0,(-23),1,0,(-23),0,529,0,0,0],[0,0,0,0,23,0,0,0,12167,0,0],[0,0,0,0,0,0,0,0,0,279841,0],[0,0,0,0,(-529),0,0,0,(-529),0,0],[0,0,0,0,0,(-12167),0,529,0,(-12167),0],[0,0,0,0,0,0,(-279841),0,12167,0,6436343],[0,0,0,0,0,0,0,0,0,(-6436343),0]]
def code (i j:Fin 11):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 11)×ℕ):=[((0,[0,1,3]),2047),((1,[0,1,2,3,4]),2047),((2,[1,2,4,5]),2047),((3,[0,1,3,4,7]),2047),((4,[1,2,3,4,5,7,8]),2046),((5,[2,4,5,6,8,9]),2044),((6,[5,6,9]),2040),((7,[3,4,7,8]),2040),((8,[4,5,7,8,9,10]),2032),((9,[5,6,8,9,10]),1888),((10,[8,9,10]),1792)]
theorem hcode:∀ i j,code i j=HuckelWidePack74.signedPack 11 (w i j):=by decide +kernel
theorem hrows:preRows=HuckelBitEnum70.decorate (HuckelAssignmentPerm68.rows 11 opts):=by decide +kernel
theorem hreq:(2047:ℕ)=HuckelBitEnum70.mask (List.finRange 11):=by decide +kernel
def rad:ℕ:=7^11*(1+3)^11
theorem hDegBound:∀ i,d i≤3:=by decide +kernel
theorem hRowsLen:preRows.length=11:=by decide +kernel
theorem hOptsBound:∀ p∈preRows,p.1.2.length≤7:=by decide +kernel
theorem hExpectedLen:allLen 12 expectedTable:=by unfold allLen; decide +kernel
theorem hExpectedBound:bounded rad expectedTable:=by unfold bounded; decide +kernel
def plan:List (List HuckelGramMemo105.Key):=[[(0,2047)],[(1,2046),(2,2045),(8,2039)],[(3,2044),(5,2042),(6,2041),(9,2038),(10,2037),(12,2035),(17,2030),(18,2029),(24,2023)],[(7,2040),(11,2036),(13,2034),(14,2033),(19,2028),(21,2026),(22,2025),(25,2022),(26,2021),(28,2019),(35,2012),(37,2010),(38,2009),(41,2006),(42,2005),(44,2003),(49,1998),(50,1997),(56,1991)],[(15,2032),(23,2024),(27,2020),(29,2018),(30,2017),(39,2008),(43,2004),(45,2002),(46,2001),(51,1996),(53,1994),(54,1993),(57,1990),(58,1989),(60,1987),(135,1912),(139,1908),(141,1906),(142,1905),(147,1900),(149,1898),(150,1897),(153,1894),(154,1893),(156,1891),(163,1884),(165,1882),(166,1881),(169,1878),(170,1877),(172,1875),(177,1870),(178,1869),(184,1863)],[(31,2016),(47,2000),(55,1992),(59,1988),(61,1986),(143,1904),(151,1896),(155,1892),(157,1890),(167,1880),(171,1876),(173,1874),(179,1868),(181,1866),(185,1862),(271,1776),(279,1768),(283,1764),(285,1762),(295,1752),(299,1748),(301,1746),(307,1740),(309,1738),(313,1734),(391,1656),(395,1652),(397,1650),(403,1644),(405,1642),(409,1638),(419,1628),(421,1626),(425,1622),(433,1614)],[(63,1984),(95,1952),(111,1936),(119,1928),(123,1924),(159,1888),(175,1872),(183,1864),(187,1860),(207,1840),(215,1832),(219,1828),(231,1816),(235,1812),(243,1804),(287,1760),(303,1744),(311,1736),(315,1732),(335,1712),(343,1704),(347,1700),(359,1688),(363,1684),(371,1676),(399,1648),(407,1640),(411,1636),(423,1624),(427,1620),(435,1612),(455,1592),(459,1588),(467,1580),(483,1564),(543,1504),(559,1488),(567,1480),(571,1476),(655,1392),(663,1384),(667,1380),(679,1368),(683,1364),(691,1356),(783,1264),(791,1256),(795,1252),(807,1240),(811,1236),(819,1228),(903,1144),(907,1140),(915,1132),(931,1116)],[(127,1920),(191,1856),(223,1824),(239,1808),(247,1800),(319,1728),(351,1696),(367,1680),(375,1672),(431,1616),(439,1608),(463,1584),(471,1576),(487,1560),(575,1472),(607,1440),(623,1424),(631,1416),(671,1376),(687,1360),(695,1352),(719,1328),(727,1320),(743,1304),(799,1248),(815,1232),(823,1224),(847,1200),(855,1192),(871,1176),(911,1136),(919,1128),(935,1112),(967,1080)],[(255,1792),(383,1664),(447,1600),(479,1568),(495,1552),(503,1544),(639,1408),(703,1344),(735,1312),(751,1296),(759,1288),(831,1216),(863,1184),(879,1168),(887,1160),(927,1120),(943,1104),(951,1096),(975,1072),(983,1064),(999,1048)],[(511,1536),(767,1280),(895,1152),(959,1088),(991,1056),(1007,1040),(1279,768),(1407,640),(1471,576),(1503,544),(1519,528),(1663,384),(1727,320),(1759,288),(1775,272),(1855,192),(1887,160),(1903,144),(1951,96),(1967,80),(1999,48)],[(1023,1024),(1535,512),(1791,256),(1983,64),(2015,32)],[(2047,0)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hCompute:HuckelGramMemoTrie106.compute (HuckelWidePack74.base rad:ℤ) d code preRows 2047 plan=
    some (encTable (HuckelWidePack74.base rad:ℤ) expectedTable):=by decide +kernel
theorem hFast:(fast d code preRows 2047).Perm expectedTable:=by
  exact HuckelGramMemoCert105.certified_perm d code preRows 2047 7 3 hDegBound hRowsLen hOptsBound expectedTable hExpectedLen hExpectedBound
    (HuckelGramMemoTrie106.compute_perm _ _ _ _ _ _ _ hCompute)
theorem hTab:(packedPoly d opts es w).Perm expectedTable:=by
  rw [packed_eq d opts es w code preRows 2047 hcode hrows hreq]
  exact hFast
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hRcheck (k:Fin 12):(residual (decodePoly es 11 expectedTable k.val) (as k.val)).all (fun p=>decide (0≤ p.2))=true:=by fin_cases k <;> decide +kernel
theorem energy (θ:ℤ×ℤ×Bool→ℤ×ℤ×Bool→ℝ) (hs:∀ u v,θ v u= -θ u v):traceAbs (hamiltonian H θ)≤ traceAbs (hamiltonian H fun _ _=>0):=by
  let θg:=ambientGauge sites paths θ
  have hsg:∀ u v,θg v u= -θg u v:=ambient_gauge_skew sites paths θ hs
  let θ':Fin 23→Fin 23→ℝ:=fun i j=>θg (sites i) (sites j)
  have hs':∀ i j,θ' j i= -θ' i j:=fun i j=>hsg _ _
  have hz (u v:Fin 23) (h:treeEdge paths u v):θ' u v=0:=by
    change ambientGauge sites paths θ (sites u) (sites v)=0
    rw [ambient_gauge_sites sites hsiteInj paths θ]
    exact gauge_tree_zero _ (fun i j=>hs _ _) paths u v h
  have conv (u v:Fin 23) (h:(u,v)∈es∨(v,u)∈es∨treeEdge paths u v):
      (u,v)∈es∨(v,u)∈es∨θ' u v=0:=by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hz u v h))
  rw [←ambient_energy H sites paths θ]
  change traceAbs (hamiltonian H θg)≤_
  rw [energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL θg hsg,energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL _ (by simp)]
  apply energy_of_gram_loss E A via hcommon
  intro k
  rw [deg_eq]
  by_cases hk:k≤11
  · exact HuckelGramMemoCert105.verified_expectedGram A opts hopts hn d θ' es w (pathVec_len es lidx ridx A via) hvec _
      (pathVec_phase_zero θ' hs' es hes ho lidx ridx A via (fun i j h=>⟨conv _ _ (hvia i j h).1,conv _ _ (hvia i j h).2⟩)) (diag_z θ' lidx ridx A via) k
      expectedTable hTab (as k) (hA ⟨k,by omega⟩) (fun p hp=>of_decide_eq_true (List.all_eq_true.mp (hRcheck ⟨k,by omega⟩) p hp))
  · rw [lossCoeff_above _ _ _ _ (by simpa using Nat.lt_of_not_ge hk)]
end HuckelGramMemoTrieSix106P28
end

section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelPureSixOtherClass105 HuckelPureSixOtherCount106
namespace HuckelPureSixOtherGroup106G2
theorem energy (H:Finset (ℤ×ℤ)) (hb:IsBenzenoid H) (h6:H.card=6) (hc:(verts H).card=23)
    (hm:∃ u v:(ℤ×ℤ×Bool),u≠v∧cellsOf u⊆H∧cellsOf v⊆H) (hno:¬siteAdjPair H)
    (θ:(ℤ×ℤ×Bool)→(ℤ×ℤ×Bool)→ℝ) (hs:∀ u v,θ v u= -θ u v):
    traceAbs (hamiltonian H θ)≤ traceAbs (hamiltonian H fun _ _=>0):=by
  obtain ⟨j,e,he,hj⟩:=other_canonical H hb h6 (subset_multi H hm) hno
  have hn:nV j=(verts H).card:=by rw [←he];exact card_iso e _
  have hh:nV j=23:=by rw [hn];exact hc
  have g:=class2 j hj hh
  have hz:ZeroFlux (HuckelPureSixClass105.shapes j):=by
    rcases g with g|g|g|g
    · subst j;exact HuckelGramMemoTrieSix106P02.energy
    · subst j;exact HuckelGramMemoTrieSix106P12.energy
    · subst j;exact HuckelGramMemoTrieSix106P19.energy
    · subst j;exact HuckelGramMemoTrieSix106P28.energy
  rw [←he]
  exact zeroFlux_map e _ hz θ hs
end HuckelPureSixOtherGroup106G2
end

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro H hb h6 hc hm hno θ hs hbd
  exact HuckelPureSixOtherGroup106G2.energy H hb h6 hc hm hno θ hs
