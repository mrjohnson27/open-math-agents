import OMAReductions.R_Transcendental_exp_add_pi_transcendental_R1_H1_R2

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/Transcendence, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
variable {m n K : Type*}
public def MatSmall [Norm K] (h : ℝ) (A : Matrix m n K) : Prop :=
  ∀ i j, ‖A i j‖ ≤ Real.exp h
public def LowRank [Fintype n] [Field K] (r : ℝ) (A : Matrix m n K) : Prop :=
  (A.rank : ℝ) ≤ r
public def Near [Fintype n] [NormedField K] (r h : ℝ) (A B : Matrix m n K) : Prop :=
  ∃ X, LowRank r X ∧ MatSmall h (A - B - X)
public structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1
namespace Coord
variable {p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]
@[simp] theorem _simp_0273_mat_inv_1.{_su0, _su1, _su2} : ∀ {m : Type _su0} {n : Type _su1} {K : Type _su2} [inst : Fintype.{_su0} m] [inst_1 : Fintype.{_su1} n] [inst_2 : Semiring.{_su2} K] (self : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su0, _su1, _su2} m n K) [inst_3 : DecidableEq.{_su0 + 1} m], Eq.{max (_su0 + 1) (_su2 + 1)} (HMul.hMul.{max (max _su0 _su1) _su2, max (max _su0 _su1) _su2, max _su0 _su2} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su0, _su1, _su2} self) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su0, _su1, _su2} self)) 1 := @_root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat_inv.{_su0, _su1, _su2}
@[simp] theorem _simp_0273_inv_mat_2.{_su0, _su1, _su2} : ∀ {m : Type _su0} {n : Type _su1} {K : Type _su2} [inst : Fintype.{_su0} m] [inst_1 : Fintype.{_su1} n] [inst_2 : Semiring.{_su2} K] (self : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su0, _su1, _su2} m n K) [inst_3 : DecidableEq.{_su1 + 1} n], Eq.{max (_su1 + 1) (_su2 + 1)} (HMul.hMul.{max (max _su0 _su1) _su2, max (max _su0 _su1) _su2, max _su1 _su2} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su0, _su1, _su2} self) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su0, _su1, _su2} self)) 1 := @_root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv_mat.{_su0, _su1, _su2}
public def symm (G : Coord m n K) : Coord n m K where
  mat := G.inv
  inv := G.mat
  mat_inv := G.inv_mat
  inv_mat := G.mat_inv
public def comp (G : Coord m n K) (H : Coord n p K) : Coord m p K where
  mat := G.mat * H.mat
  inv := H.inv * G.inv
  mat_inv := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H.mat, mat_inv, Matrix.one_mul, mat_inv]
  inv_mat := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.inv, inv_mat, Matrix.one_mul, inv_mat]
public def change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) : Matrix m p K :=
  G.mat * A * H.inv
public def Small [Norm K] (G : Coord m n K) (h : ℝ) : Prop :=
  MatSmall h G.mat ∧ MatSmall h G.inv
end Coord
variable {ι : Type*} [Fintype ι] {μ ν : ι → Type*} [CommMonoid K]
public def piKronecker (A : ∀ i, Matrix (μ i) (ν i) K) : Matrix (∀ i, μ i) (∀ i, ν i) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)
theorem piKronecker_apply (A : ∀ i, Matrix (μ i) (ν i) K)
    (x : ∀ i, μ i) (y : ∀ i, ν i) :
    piKronecker A x y = ∏ i, A i (x i) (y i) := rfl
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Galois ===
section
section
noncomputable section
open IntermediateField Filter
open scoped Topology
namespace OAI.NumberTheory.Transcendence
section Krull
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
theorem eventually_krull_apply_eq {x : E} (hx : IsAlgebraic F x)
    (g : Gal(E/F)) : ∀ᶠ h : Gal(E/F) in 𝓝 g, h x = g x := by
  let L := adjoin F {x}
  have : FiniteDimensional F L := adjoin.finiteDimensional hx.isIntegral
  have ht : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using
      (continuous_id'.const_mul g⁻¹).tendsto g
  filter_upwards [ht.eventually (L.fixingSubgroup_isOpen.mem_nhds (L.fixingSubgroup.one_mem))]
    with h hh
  have hfix : g.symm (h x) = x :=
    (L.mem_fixingSubgroup_iff _).mp hh x (mem_adjoin_simple_self F x)
  exact g.symm.injective (by rw [hfix, g.symm_apply_apply])
theorem tendsto_krull_iff {X : Type*} {l : Filter X}
    {f : X → Gal(E/F)} {g : Gal(E/F)} :
    Tendsto f l (𝓝 g) ↔
    ∀ x : E, IsAlgebraic F x → ∀ᶠ i in l, f i x = g x := by
  refine ⟨fun h _ hx => h.eventually (eventually_krull_apply_eq hx g), fun h => ?_⟩
  suffices ht : Tendsto (fun i => g⁻¹ * f i) l (𝓝 1) by
    simpa using ht.const_mul g
  intro s hs
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff F E s).mp hs
  let b := Module.finBasis F L
  have hb : ∀ᶠ i in l, ∀ j, f i (b j) = g (b j) := by
    refine eventually_all.mpr fun j => h _ ?_
    exact (Algebra.IsAlgebraic.isAlgebraic (b j)).algHom L.val
  change ∀ᶠ i in l, g⁻¹ * f i ∈ s
  filter_upwards [hb] with i hi
  apply hs
  refine (L.mem_fixingSubgroup_iff _).mpr fun x hx => ?_
  have hfg : ((f i).toAlgHom.comp L.val).toLinearMap = (g.toAlgHom.comp L.val).toLinearMap :=
    b.ext hi
  have hx' : f i x = g x := DFunLike.congr_fun hfg ⟨x, hx⟩
  change g.symm (f i x) = x
  rw [hx', g.symm_apply_apply]
theorem continuous_krull_iff {X : Type*} [TopologicalSpace X]
    {f : X → Gal(E/F)} :
    Continuous f ↔
    ∀ x : E, IsAlgebraic F x → ∀ i, ∀ᶠ j in 𝓝 i, f j x = f i x := by
  rw [continuous_iff_continuousAt]
  simp only [ContinuousAt, tendsto_krull_iff]
  exact ⟨fun h x hx i => h i x hx, fun h i x hx => h x hx i⟩
end Krull
public abbrev GQ := Gal(qbar/ℚ)
public def galRes : Gal(ℂ/ℚ) →* GQ :=
  AlgEquiv.restrictNormalHom qbar
@[simp]
theorem coe_galRes (g : Gal(ℂ/ℚ)) (x : qbar) : (galRes g x : ℂ) = g x :=
  AlgEquiv.restrictNormalHom_apply _ _ _
theorem continuous_galRes : Continuous galRes := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (show IsAlgebraic ℚ (x : ℂ) from hx.algHom qbar.val) g]
    with h hh
  apply Subtype.ext
  rwa [coe_galRes, coe_galRes]
variable (K : IntermediateField ℚ ℂ)
public def qPart : IntermediateField ℚ qbar := K.comap qbar.val
@[simp]
theorem mem_qPart {x : qbar} : x ∈ qPart K ↔ (x : ℂ) ∈ K := Iff.rfl
public def GK : Subgroup GQ := (qPart K).fixingSubgroup
theorem mem_GK {g : GQ} : g ∈ GK K ↔ ∀ x : qbar, (x : ℂ) ∈ K → g x = x :=
  (qPart K).mem_fixingSubgroup_iff _
theorem GK_antitone : Antitone GK := by
  intro S T h g hg
  exact (mem_GK S).mpr fun x hx => (mem_GK T).mp hg x (h hx)
theorem isClosed_GK : IsClosed (GK K : Set GQ) :=
  InfiniteGalois.fixingSubgroup_isClosed (qPart K)
public instance compactSpace_GK : CompactSpace (GK K) :=
  isCompact_iff_compactSpace.mp (isClosed_GK K).isCompact
@[simp]
theorem fixedField_GK : fixedField (GK K) = qPart K :=
  InfiniteGalois.fixedField_fixingSubgroup _
theorem forall_GK_apply_eq_iff {x : qbar} :
    (∀ g ∈ GK K, g x = x) ↔ (x : ℂ) ∈ K := by
  rw [← mem_qPart, ← fixedField_GK]
  exact (mem_fixedField_iff ..).symm
@[simp]
theorem qPart_map (L : IntermediateField ℚ qbar) : qPart (L.map qbar.val) = L :=
  IntermediateField.comap_map ..
@[simp]
theorem GK_map (L : IntermediateField ℚ qbar) : GK (L.map qbar.val) = L.fixingSubgroup := by
  rw [GK, qPart_map]
@[simp]
theorem qPart_bot : qPart ⊥ = ⊥ := by
  ext x
  simp only [mem_qPart, IntermediateField.mem_bot]
  exact ⟨fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩, fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩⟩
@[simp]
theorem GK_bot : GK ⊥ = ⊤ := by simp [GK]
@[simp]
theorem qPart_qbar : qPart qbar = ⊤ := by
  exact top_unique (fun x _ => x.prop)
@[simp]
theorem GK_qbar : GK qbar = ⊥ := by simp [GK]
section Instances
variable {L M : Type*} [Field L] [CharZero L] [Field M] [CharZero M]
  (S T : IntermediateField ℚ L) [NumberField S] [NumberField T]
public instance numberField_bot : NumberField (⊥ : IntermediateField ℚ L) :=
  NumberField.of_module_finite ℚ _
public instance numberField_sup : NumberField ↥(S ⊔ T) :=
  NumberField.of_module_finite ℚ _
public instance numberField_map (i : L →ₐ[ℚ] M) : NumberField (S.map i) :=
  NumberField.of_ringEquiv _ _ (S.equivMap i).toRingEquiv
end Instances
section Finite
variable [NumberField K]
theorem nf_le_qbar : K ≤ qbar := le_algebraicClosure ℚ ℂ K
public def inclQbar : K →ₐ[ℚ] qbar := inclusion (nf_le_qbar K)
@[simp]
theorem coe_inclQbar (x : K) : (inclQbar K x : ℂ) = x := rfl
theorem inclQbar_injective : Function.Injective (inclQbar K) := (inclQbar K).injective
public def equivQPart : K ≃ₐ[ℚ] qPart K where
  __ := (inclQbar K).codRestrict (qPart K).toSubalgebra (fun x => x.prop)
  invFun x := ⟨x.1.1, x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp]
theorem coe_equivQPart (x : K) : (equivQPart K x : qbar) = inclQbar K x := rfl
public instance numberField_qPart : NumberField (qPart K) :=
  NumberField.of_ringEquiv _ _ (equivQPart K).toRingEquiv
theorem isOpen_GK : IsOpen (GK K : Set GQ) := fixingSubgroup_isOpen _
theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm
public instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'
theorem normal_GK_iff : (GK K).Normal ↔ IsGalois ℚ K :=
  (InfiniteGalois.normal_iff_isGalois (qPart K)).trans (equivQPart K).transfer_galois.symm
public instance normal_GK [IsGalois ℚ K] : (GK K).Normal := (normal_GK_iff K).mpr inferInstance
theorem mem_GK_iff_incl {g : GQ} :
    g ∈ GK K ↔ ∀ x, g (inclQbar K x) = inclQbar K x := by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩
@[simp]
theorem apply_inclQbar (g : GK K) (x : K) : (g : GQ) (inclQbar K x) = inclQbar K x :=
  (mem_GK_iff_incl K).mp g.prop x
theorem galRes_mem_GK {g : Gal(ℂ/ℚ)} :
    galRes g ∈ GK K ↔ ∀ x ∈ K, g x = x := by
  simp_rw [mem_GK_iff_incl, Subtype.ext_iff, coe_galRes, coe_inclQbar]
  exact Subtype.forall
theorem comap_galRes_GK : (GK K).comap galRes = K.fixingSubgroup := by
  ext g
  rw [Subgroup.mem_comap, galRes_mem_GK, K.mem_fixingSubgroup_iff]
variable (L : IntermediateField ℚ ℂ) [NumberField L]
omit [NumberField K] in
theorem GK_le_iff : GK K ≤ GK L ↔ L ≤ K := by
  refine ⟨fun h x hx => ?_, fun h => GK_antitone h⟩
  exact (forall_GK_apply_eq_iff K (x := inclQbar L ⟨x, hx⟩)).mp fun _ hg =>
    (mem_GK_iff_incl L).mp (h hg) _
@[simp]
theorem map_qPart : (qPart K).map qbar.val = K := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
    fun hx => ⟨inclQbar K ⟨x, hx⟩, hx, rfl⟩⟩
theorem qPart_sup : qPart (K ⊔ L) = qPart K ⊔ qPart L := by
  have h : (qPart K ⊔ qPart L).map qbar.val = K ⊔ L :=
    (IntermediateField.map_sup (qPart K) (qPart L) qbar.val).trans
      (congrArg₂ (· ⊔ ·) (map_qPart K) (map_qPart L))
  exact (congrArg qPart h).symm.trans (qPart_map (qPart K ⊔ qPart L))
theorem GK_sup : GK (K ⊔ L) = GK K ⊓ GK L := by
  unfold GK
  rw [qPart_sup, IntermediateField.fixingSubgroup_sup]
end Finite
theorem exists_galois_GK_subset [NumberField K] {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧ K ≤ L ∧
      (GK L : Set GQ) ⊆ s := by
  obtain ⟨L, hL, hLn, hLs⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ qbar _).mp
    (inter_mem hs ((isOpen_GK K).mem_nhds (GK K).one_mem))
  haveI : FiniteDimensional ℚ L := hL
  haveI : Normal ℚ L := hLn
  haveI hnf : NumberField L := NumberField.of_module_finite ℚ _
  have hnf_map : NumberField (L.map qbar.val) :=
    NumberField.of_ringEquiv _ _ (L.equivMap qbar.val).toRingEquiv
  have hgal_map : IsGalois ℚ (L.map qbar.val) := by
    have : IsGalois ℚ L := { to_isSeparable := inferInstance, to_normal := hLn }
    exact @IsGalois.of_algEquiv ℚ _ _ _ _ _ _ _ this (L.equivMap qbar.val)
  have hex : (GK (L.map qbar.val) : Set GQ) ⊆ s ∩ (GK K : Set GQ) := by
    rw [GK_map]
    exact hLs
  exact ⟨L.map qbar.val, hnf_map, hgal_map,
    (GK_le_iff _ _).mp (hex.trans Set.inter_subset_right), hex.trans Set.inter_subset_left⟩
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  haveI : NumberField L := NumberField.of_module_finite ℚ _
  exact ⟨L.map qbar.val, NumberField.of_ringEquiv _ _ (L.equivMap qbar.val).toRingEquiv,
    (GK_map L).trans he⟩
theorem exists_galois_GK_subset' [NumberField K] {s : Set (GK K)} (hs : s ∈ 𝓝 1) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧
      ∃ h : K ≤ L, ∀ g : GK L, Subgroup.inclusion (GK_antitone h) g ∈ s := by
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨L, hL, hG, hK, hLt⟩ := exists_galois_GK_subset K ht
  exact ⟨L, hL, hG, hK, fun g => hts (hLt g.prop)⟩
section Restrict
variable [NumberField K] [Normal ℚ K]
public def restrictK : GQ →* Gal(K/ℚ) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom K
@[simp]
theorem inclQbar_restrictK (g : GQ) (x : K) :
    inclQbar K (restrictK K g x) = g (inclQbar K x) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormal_commutes g K x
@[simp]
theorem coe_restrictK (g : GQ) (x : K) :
    (restrictK K g x : ℂ) = g (inclQbar K x) :=
  congrArg Subtype.val (inclQbar_restrictK K g x)
theorem restrictK_surjective : Function.Surjective (restrictK K) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom_surjective _
@[simp]
theorem ker_restrictK : (restrictK K).ker = GK K := by
  ext g
  rw [MonoidHom.mem_ker, mem_GK_iff_incl, AlgEquiv.ext_iff]
  simp_rw [← inclQbar_restrictK, (inclQbar_injective K).eq_iff]
  rfl
theorem continuous_restrictK : Continuous (restrictK K) := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (hx.algHom (inclQbar K)) g] with h hh
  apply inclQbar_injective K
  rwa [inclQbar_restrictK, inclQbar_restrictK]
end Restrict
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.AGL ===
section
section
noncomputable section
open Matrix
namespace OAI.NumberTheory.Transcendence
public structure AGL (ι R : Type*) [DecidableEq ι] [Fintype ι] [CommRing R] where
  lin : GL ι R
  offset : ι → R
theorem _root_.OAI.NumberTheory.Transcendence.AGL.ext.{_su0, _su1} {ι : Type _su0} {R : Type _su1} [inst : DecidableEq.{_su0 + 1} ι] [inst_1 : Fintype.{_su0} ι] [inst_2 : CommRing.{_su1} R] {g h : OAI.NumberTheory.Transcendence.AGL.{_su0, _su1} ι R} : Eq.{max (_su0 + 1) (_su1 + 1)} (OAI.NumberTheory.Transcendence.AGL.lin.{_su0, _su1} g) (OAI.NumberTheory.Transcendence.AGL.lin.{_su0, _su1} h) → Eq.{max (_su0 + 1) (_su1 + 1)} (OAI.NumberTheory.Transcendence.AGL.offset.{_su0, _su1} g) (OAI.NumberTheory.Transcendence.AGL.offset.{_su0, _su1} h) → Eq.{max (_su0 + 1) (_su1 + 1)} g h := by cases g; cases h; intros; simp_all
namespace AGL
variable {ι R S T : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S] [CommRing T]
public def act (g : AGL ι R) (x : ι → R) : ι → R :=
  g.lin.val *ᵥ x + g.offset
public instance : Mul (AGL ι R) := ⟨fun g h => ⟨g.lin * h.lin, g.act h.offset⟩⟩
public instance : One (AGL ι R) := ⟨⟨1, 0⟩⟩
public instance : Inv (AGL ι R) := ⟨fun g => ⟨g.lin⁻¹, -(g.lin⁻¹.val *ᵥ g.offset)⟩⟩
section
variable (g h : AGL ι R)
@[simp] lemma lin_mul : (g * h).lin = g.lin * h.lin := rfl
@[simp] lemma lin_one : (1 : AGL ι R).lin = 1 := rfl
@[simp] lemma lin_inv : g⁻¹.lin = g.lin⁻¹ := rfl
@[simp] lemma offset_mul : (g * h).offset = g.act h.offset := rfl
@[simp] lemma offset_one : (1 : AGL ι R).offset = 0 := rfl
lemma offset_inv : g⁻¹.offset = -(g.lin⁻¹.val *ᵥ g.offset) := rfl
@[simp] lemma act_zero : g.act 0 = g.offset := by simp [act]
@[simp] lemma act_one (x : ι → R) : (1 : AGL ι R).act x = x := by simp [act]
lemma act_mul (x : ι → R) : (g * h).act x = g.act (h.act x) := by
  simp [act, mulVec_add, add_assoc]
end
public instance : Group (AGL ι R) where
  one_mul g := AGL.ext (by simp) (by simp)
  mul_one g := AGL.ext (by simp) (by simp)
  mul_assoc g h i := AGL.ext (by simp [mul_assoc]) (by simp [act_mul])
  inv_mul_cancel g := AGL.ext (by simp) (by simp [act, offset_inv])
lemma ext_act {g h : AGL ι R} (H : ∀ x, g.act x = h.act x) : g = h := by
  have hb : g.offset = h.offset := by simpa using H 0
  exact AGL.ext (Units.ext <| mulVec_injective <| funext fun x => by
    simpa [act, hb] using H x) hb
public def linear : GL ι R →* AGL ι R where
  toFun A := ⟨A, 0⟩
  map_one' := rfl
  map_mul' A B := AGL.ext rfl (by simp)
@[simp] lemma lin_linear (A : GL ι R) : (linear A).lin = A := rfl
@[simp] lemma offset_linear (A : GL ι R) : (linear A).offset = 0 := rfl
@[simp] lemma act_linear (A : GL ι R) (x) : (linear A).act x = A.val *ᵥ x := by simp [act]
public def shift (x : ι → R) : AGL ι R := ⟨1, x⟩
section
variable (x y : ι → R)
@[simp] lemma lin_shift : (shift x).lin = 1 := rfl
@[simp] lemma offset_shift : (shift x).offset = x := rfl
@[simp] lemma act_shift : (shift x).act y = y + x := by simp [act]
@[simp] lemma shift_zero : shift (0 : ι → R) = 1 := rfl
lemma shift_add : shift (x + y) = shift x * shift y :=
  AGL.ext (by simp) (by simp [add_comm])
lemma shift_neg : shift (-x) = (shift x)⁻¹ :=
  inv_eq_of_mul_eq_one_left (by simp [← shift_add]) |>.symm
lemma conj_shift (g : AGL ι R) (x : ι → R) :
    g * shift x * g⁻¹ = shift (g.lin.val *ᵥ x) := by
  rw [mul_inv_eq_iff_eq_mul]
  exact AGL.ext (by simp) (by simp [act, add_comm])
lemma decompose (g : AGL ι R) :
    shift g.offset * linear g.lin = g :=
  AGL.ext (by simp) (by simp)
end
public def map (f : R →+* S) : AGL ι R →* AGL ι S where
  toFun g := ⟨GeneralLinearGroup.map f g.lin, f ∘ g.offset⟩
  map_one' := AGL.ext (by simp) (by ext; simp)
  map_mul' g h := AGL.ext (by simp) (by
    funext i
    simp [act, RingHom.map_mulVec])
section
variable (f : R →+* S) (g : AGL ι R)
@[simp] lemma lin_map : (map f g).lin = GeneralLinearGroup.map f g.lin := rfl
@[simp] lemma offset_map : (map f g).offset = f ∘ g.offset := rfl
@[simp] lemma map_linear (A : GL ι R) :
    map f (linear A) = linear (GeneralLinearGroup.map f A) :=
  AGL.ext rfl (by ext; simp)
@[simp] lemma map_shift (x : ι → R) : map f (shift x) = shift (f ∘ x) :=
  AGL.ext (by simp) rfl
lemma map_act (x : ι → R) : f ∘ g.act x = (map f g).act (f ∘ x) := by
  exact congrArg offset (_root_.map_mul (map f) g (shift x))
@[simp] lemma map_id : map (RingHom.id R) g = g := rfl
lemma map_map (f : S →+* T) (h : R →+* S) (g : AGL ι R) :
    map f (map h g) = map (f.comp h) g := rfl
end
public inductive Coord (ι : Type*)
  | lin (i j : ι)
  | linInv (i j : ι)
  | offset (i : ι)
  | offsetInv (i : ι)
  deriving DecidableEq, Fintype
@[simp]
public def coord (g : AGL ι R) : Coord ι → R
  | .lin i j => g.lin.val i j
  | .linInv i j => g.lin⁻¹.val i j
  | .offset i => g.offset i
  | .offsetInv i => g⁻¹.offset i
lemma coord_injective : Function.Injective (coord (ι := ι) (R := R)) := by
  intro g h e
  exact AGL.ext (Units.ext <| Matrix.ext fun i j => congrFun e (.lin i j))
    (funext fun i => congrFun e (.offset i))
lemma coord_map (f : R →+* S) (g : AGL ι R) :
    (map f g).coord = f ∘ g.coord := by
  funext v
  cases v with
  | offsetInv => rw [coord, ← map_inv]; rfl
  | _ => rfl
public instance [Finite R] : Finite (AGL ι R) :=
  .of_injective coord coord_injective
public instance [Finite R] : Fintype (AGL ι R) := Fintype.ofFinite _
lemma card_le [Fintype R] :
    Fintype.card (AGL ι R) ≤ Fintype.card R ^ Fintype.card (Coord ι) := by
  simpa using Fintype.card_le_of_injective (coord (ι := ι) (R := R)) coord_injective
end AGL
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Torsion.ZHat ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
public instance zhatFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
public abbrev ZHat := ∀ p : Nat.Primes, ℤ_[p.val]
public abbrev QZ := AddCircle (1 : ℚ)
namespace ZHat
open Function Topology Filter
public def proj (p : Nat.Primes) : ZHat →+* ℤ_[p.val] :=
  Pi.evalRingHom _ _
@[simp] lemma proj_apply (p : Nat.Primes) (x : ZHat) : proj p x = x p := rfl
lemma continuous_proj (p : Nat.Primes) : Continuous (proj p) :=
  continuous_apply p
lemma surjective_proj (p : Nat.Primes) : Surjective (proj p) := by
  classical
  exact fun x => ⟨Pi.single p x, by simp⟩
lemma dvd_iff {x y : ZHat} : x ∣ y ↔ ∀ p, x p ∣ y p := by
  refine ⟨fun h p => map_dvd (proj p) h, fun h => ?_⟩
  choose z hz using h
  exact ⟨z, funext hz⟩
lemma prime_pow_dvd (p : Nat.Primes) (k : ℕ) {x : ZHat} :
    (p.val : ZHat) ^ k ∣ x ↔ (p.val : ℤ_[p.val]) ^ k ∣ x p := by
  simp only [dvd_iff, Pi.pow_apply, Pi.natCast_apply]
  refine ⟨fun h => h p, fun h q => ?_⟩
  rcases eq_or_ne q p with (rfl | hp)
  · exact h
  · have hunit : IsUnit (p.val : ℤ_[q.val]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.coprime_primes q.2 p.2]
      exact fun e => hp (Subtype.ext e)
    exact (hunit.pow k).dvd
public instance : CharZero ZHat := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  constructor
  intro m n h
  simpa using congrArg (proj p) h
lemma exists_mod (m : ℕ) (h : m ≠ 0) :
    ∃ f : ZHat →+* ZMod m, ∀ x, f x = 0 → (m : ZHat) ∣ x := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p k hp =>
    let q : Nat.Primes := ⟨p, hp⟩
    have : Fact p.Prime := ⟨hp⟩
    change ∃ f : ZHat →+* ZMod (q.val ^ k), _
    refine ⟨(PadicInt.toZModPow k).comp (proj q), fun x hx => ?_⟩
    rw [Nat.cast_pow, prime_pow_dvd q]
    rwa [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  | coprime a b ha hb hc ia ib =>
    obtain ⟨f, hf⟩ := ia (by omega)
    obtain ⟨g, hg⟩ := ib (by omega)
    let e := (ZMod.chineseRemainder hc).symm
    refine ⟨e.toRingHom.comp (f.prod g), fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (e.map_eq_zero_iff.mp hx)
    have hab : IsCoprime (a : ZHat) (b : ZHat) := by
      simpa using hc.isCoprime.map (Int.castRingHom ZHat)
    rw [Nat.cast_mul]
    exact hab.mul_dvd (hf x h₁) (hg x h₂)
public def mod (m : ℕ) [NeZero m] : ZHat →+* ZMod m :=
  (exists_mod m (NeZero.ne _)).choose
section Mod
variable (m : ℕ) [NeZero m]
lemma mod_eq_zero (x : ZHat) :
    mod m x = 0 ↔ (m : ZHat) ∣ x := by
  refine ⟨(exists_mod m (NeZero.ne _)).choose_spec _, ?_⟩
  rintro ⟨y, rfl⟩
  simp
lemma mod_eq (x y : ZHat) :
    mod m x = mod m y ↔ (m : ZHat) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, mod_eq_zero]
lemma dvd_sub_mod_val (x : ZHat) : (m : ZHat) ∣ x - (mod m x).val := by
  rw [← mod_eq]
  simp
lemma ker_mod : RingHom.ker (mod m) = Ideal.span {(m : ZHat)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, mod_eq_zero]
lemma surjective_mod : Surjective (mod m) :=
  ZMod.ringHom_surjective _
lemma eq_mod (f : ZHat →+* ZMod m) : f = mod m := by
  ext x
  simpa [sub_eq_zero] using map_dvd f (dvd_sub_mod_val m x)
lemma continuous_mod : Continuous (mod m) := by
  refine continuous_iff_isClosed.mpr (fun s _ => ?_)
  rw [show mod m ⁻¹' s = ⋃ i ∈ s, {x | mod m x = i} by ext; simp]
  refine s.toFinite.isClosed_biUnion (fun i _ => ?_)
  obtain ⟨y, rfl⟩ := surjective_mod m i
  let f (z : ZHat) := (m : ZHat) * z + y
  rw [show {x | mod m x = mod m y} = Set.range f by
    ext x
    simp only [Set.mem_ofPred_eq, mod_eq, dvd_def, sub_eq_iff_eq_add, Set.mem_range, f]
    exact exists_congr fun _ => eq_comm]
  exact (isCompact_range (by unfold f; fun_prop)).isClosed
end Mod
lemma cast_mod {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (x : ZHat) :
    (mod n x).cast = mod m x := by
  exact DFunLike.congr_fun (eq_mod _ ((ZMod.castHom h (ZMod m)).comp (mod n))) _
lemma mod_eq_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) {x y : ZHat}
    (e : mod n x = mod n y) : mod m x = mod m y := by
  rw [← cast_mod h x, ← cast_mod h y, e]
lemma mod_prime_pow (p : Nat.Primes) (k : ℕ) (x : ZHat) :
    mod (p.val ^ k) x = PadicInt.toZModPow k (x p) :=
  DFunLike.congr_fun (eq_mod _ ((PadicInt.toZModPow k).comp (proj p))).symm _
lemma mod_prime (p : Nat.Primes) (x : ZHat) :
    mod p.val x = PadicInt.toZMod (x p) :=
  DFunLike.congr_fun (eq_mod _ (PadicInt.toZMod.comp (proj p))).symm _
lemma eq_of_mod {x y : ZHat} (h : ∀ m : ℕ, [NeZero m] → mod m x = mod m y) :
    x = y := by
  funext p
  refine PadicInt.ext_of_toZModPow.mp (fun k => ?_)
  rw [← mod_prime_pow, ← mod_prime_pow, h]
lemma exists_all_pnat {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : ℕ+ → Set X) (hc : ∀ m, IsClosed (s m)) (hne : ∀ m, (s m).Nonempty)
    (hd : ∀ (m n : ℕ+), m.val ∣ n.val → s n ⊆ s m) :
    ∃ x, ∀ m, x ∈ s m := by
  simp only [← Set.mem_iInter]
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s ?_ hne
    (fun m => (hc m).isCompact) hc
  intro m n
  exact ⟨m*n, hd _ _ (dvd_mul_right m.val n.val), hd _ _ (dvd_mul_left n.val m.val)⟩
lemma exists_of_compatible (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m) :
    ∃ x, ∀ m : ℕ+, mod m x = f m := by
  apply exists_all_pnat (fun m => {x | mod m x = f m}) (fun m =>
    isClosed_eq (continuous_mod _) continuous_const) (fun m => surjective_mod _ _)
  intro m n d x hx
  change mod m x = f m
  rw [← cast_mod d, show mod n x = f n from hx, h _ _ d]
public def lift (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m) : ZHat :=
  (exists_of_compatible f h).choose
@[simp]
lemma mod_lift (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m)
    (m : ℕ+) : mod m (lift f h) = f m :=
  (exists_of_compatible f h).choose_spec m
lemma hasBasis_mod (x : ZHat) :
    (𝓝 x).HasBasis (fun _ : ℕ+ => True) (fun m => {y | mod m y = mod m x}) := by
  constructor
  intro s
  simp only [true_and]
  constructor
  · intro hs
    obtain ⟨u, hus, hu, hx⟩ := mem_nhds_iff.mp hs
    by_contra! h
    let t (m : ℕ+) := {y | mod m y = mod m x} ∩ uᶜ
    have hc m : IsClosed (t m) :=
      (isClosed_eq (continuous_mod _) continuous_const).inter hu.isClosed_compl
    have hn m : (t m).Nonempty := by
      obtain ⟨y, h₁, h₂⟩ := Set.not_subset.mp (h m)
      exact ⟨y, h₁, fun hy => h₂ (hus hy)⟩
    obtain ⟨y, hy⟩ := exists_all_pnat t hc hn
      (fun _ _ d _ hz => ⟨mod_eq_of_dvd d hz.1, hz.2⟩)
    have he : y = x := eq_of_mod (fun m _ => (hy ⟨m, NeZero.pos _⟩).1)
    subst y
    exact (hy 1).2 hx
  · rintro ⟨m, hm⟩
    exact mem_of_superset ((continuous_mod (m:ℕ)).continuousAt
      (show {mod m x} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)) hm
lemma tendsto_iff {X : Type*} {l : Filter X} {f : X → ZHat} {x : ZHat} :
    Tendsto f l (𝓝 x) ↔ ∀ m : ℕ+, ∀ᶠ i in l, mod m (f i) = mod m x := by
  simp only [(hasBasis_mod x).tendsto_right_iff, true_implies, Set.mem_ofPred_eq]
lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ZHat} :
    Continuous f ↔ ∀ m : ℕ+, Continuous (mod m ∘ f) := by
  refine ⟨fun h m => (continuous_mod _).comp h, fun h => ?_⟩
  exact continuous_iff_continuousAt.mpr (fun x => tendsto_iff.mpr (fun m =>
    (h m).continuousAt (show {mod m (f x)} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)))
lemma denseRange_natCast : DenseRange (Nat.cast : ℕ → ZHat) := by
  intro x
  refine mem_closure_iff_nhds.mpr (fun t ht => ?_)
  obtain ⟨m, _, hm⟩ := (hasBasis_mod x).mem_iff.mp ht
  exact ⟨(mod m x).val, hm (by simp), (mod m x).val, rfl⟩
lemma denseRange_intCast : DenseRange (Int.cast : ℤ → ZHat) := by
  intro x
  refine closure_mono ?_ (denseRange_natCast x)
  rintro _ ⟨n, rfl⟩
  exact ⟨(n:ℤ), by simp⟩
end ZHat
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox
public structure Vertex (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] where
  P : GL ι ℂ
  gal : GK K →* GL ι ZHat
theorem _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.ext {K : IntermediateField.{0, 0} ℚ ℂ} {ι : Type} {inst : DecidableEq.{1} ι} {inst_1 : Fintype.{0} ι} {x y : OAI.NumberTheory.Transcendence.Drive.Vertex K ι} : Eq.{1} x.P y.P → Eq.{1} x.gal y.gal → Eq.{1} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.ext_iff {K : IntermediateField.{0, 0} ℚ ℂ} {ι : Type} {inst : DecidableEq.{1} ι} {inst_1 : Fintype.{0} ι} {x y : OAI.NumberTheory.Transcendence.Drive.Vertex K ι} : Eq.{1} x y ↔ Eq.{1} x.P y.P ∧ Eq.{1} x.gal y.gal := by cases x; cases y; simp
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
public def Vertex.galMod (V : Vertex K ι) (n : ℕ) [NeZero n] :
    GK K →* GL ι (ZMod n) :=
  (GeneralLinearGroup.map (ZHat.mod n)).comp V.gal
public def Vertex.dR (V : Vertex K ι) : AGL ι ℤ →* AGL ι ℂ :=
  (MulAut.conj (AGL.linear V.P)).toMonoidHom.comp (AGL.map (Int.castRingHom ℂ))
lemma Vertex.dR_shift (V : Vertex K ι) (x : ι → ℤ) :
    V.dR (AGL.shift x) = AGL.shift (V.P.val *ᵥ fun i => (x i : ℂ)) := by
  simp [Vertex.dR, AGL.conj_shift, Function.comp_def]
public structure Deck (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) where
  H : Type
  [decEq : DecidableEq H]
  [fin : Fintype H]
  [ne : Nonempty H]
  frame : H → AGL ι (ZMod n)
  gal : GK K →* Equiv.Perm H
  move : (ι → ℤ) → Equiv.Perm H
  threshold : ℕ
  tile : ℕ → H → AGL ι ℤ
public noncomputable instance _inst_2dcb_decEq_1 : {K : IntermediateField.{0, 0} ℚ ℂ} → {ι : Type} → [inst : DecidableEq.{1} ι] → [inst_1 : Fintype.{0} ι] → {n : ℕ} → (self : OAI.NumberTheory.Transcendence.Drive.Deck K ι n) → DecidableEq.{1} self.H := @_root_.OAI.NumberTheory.Transcendence.Drive.Deck.decEq
public noncomputable instance _inst_2dcb_fin_2 : {K : IntermediateField.{0, 0} ℚ ℂ} → {ι : Type} → [inst : DecidableEq.{1} ι] → [inst_1 : Fintype.{0} ι] → {n : ℕ} → (self : OAI.NumberTheory.Transcendence.Drive.Deck K ι n) → Fintype.{0} self.H := @_root_.OAI.NumberTheory.Transcendence.Drive.Deck.fin
public noncomputable instance _inst_2dcb_ne_3 : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {ι : Type} [inst : DecidableEq.{1} ι] [inst_1 : Fintype.{0} ι] {n : ℕ} (self : OAI.NumberTheory.Transcendence.Drive.Deck K ι n), Nonempty.{1} self.H := @_root_.OAI.NumberTheory.Transcendence.Drive.Deck.ne
variable {n : ℕ} {J : Type} [DecidableEq J] [Fintype J]
public structure SmallRep (d : ℕ) (ρ : AGL ι ℂ →* Matrix J J ℂ) : Prop where
  card : (Fintype.card J : ℝ) ≤ Real.exp d
  polynomial (i j : J) :
    ∃ p : MvPolynomial (AGL.Coord ι) ℤ, p.totalDegree ≤ d ∧
      (∑ e ∈ p.support, ‖p.coeff e‖) ≤ Real.exp d ∧
      ∀ g, MvPolynomial.aeval g.coord p = ρ g i j
public def Cube (ι : Type) (A : ℕ) :=
  {a : ι → ℤ // ∀ i, (a i).natAbs ≤ A}
public instance {A : ℕ} : Fintype (Cube ι A) := by
  let f : Cube ι A → ι → Set.Icc (-(A : ℤ)) (A : ℤ) :=
    fun a i => ⟨a.1 i, by have := a.2 i; constructor <;> omega⟩
  exact Fintype.ofInjective f fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
namespace Deck
variable (D : Deck K ι n)
public def center (B : ℕ) (h : D.H) : AGL ι (ZMod n) :=
  (AGL.map (Int.castRingHom _) (D.tile B h))⁻¹ * D.frame h
public structure Good [NeZero n] (V : Vertex K ι) (c A : ℕ) : Prop where
  card : Fintype.card D.H ≤ (n * A)^c
  small {B : ℕ} (hB : 2 ≤ B) (hBA : B ≤ A) (h : D.H) (i : AGL.Coord ι) :
    ((D.tile B h).coord i).natAbs ≤ B^c
  frame_gal (σ : GK K) (h : D.H) :
    D.frame (D.gal σ h) = AGL.linear (V.galMod n σ) * D.frame h
  frame_move (a : ι → ℤ) (h : D.H) :
    D.frame (D.move a h) = AGL.shift (fun i => (a i : ZMod n)) * D.frame h
  move_add (a b : ι → ℤ) : D.move (a + b) = D.move a * D.move b
public abbrev State (m : ℕ) (J : Type) := (D.H × Fin m) × J
variable {m : ℕ}
public def Invariant (M : Matrix (D.State m J) (D.State m J) qbar) : Prop :=
  ∀ (σ : GK K) h' b' j' h b j, (σ : GQ) (M ((h', b'), j') ((h, b), j)) =
    M ((D.gal σ h', b'), j') ((D.gal σ h, b), j)
variable (V : Vertex K ι) (ρ : AGL ι ℂ →* Matrix J J ℂ)
public def ideal (m : ℕ) (a : ι → ℤ) : Matrix (D.State m J) (D.State m J) ℂ :=
  of fun ((h', b'), j') ((h, b), j) =>
    if h' = D.move a h ∧ b' = b then ρ (V.dR (AGL.shift a)) j' j else 0
public def Localizes (B : ℕ) (M : Matrix (D.State m J) (D.State m J) ℂ) : Prop :=
  ∀ h' b' h b, ∃ z : ℂ, (z ≠ 0 → D.center B h' = D.center B h) ∧
    ∀ j' j,
      M ((h', b'), j') ((h, b), j) = z * ρ (V.dR (D.tile B h' * (D.tile B h)⁻¹)) j' j
end Deck
public structure Gate (V : Vertex K ι) (D : Deck K ι n) (ρ : AGL ι ℂ →* Matrix J J ℂ)
    (k c A d m : ℕ) where
  mat : Cube ι A → Matrix (D.State m J) (D.State m J) qbar
  invariant (a) : D.Invariant (mat a)
  height :
    Arith.affineHeight (fun t : Cube ι A × D.State m J × D.State m J =>
      mat t.1 t.2.1 t.2.2) ≤ c * m * Real.log ((n : ℝ) * d * A)
  ref (a) :
    MatSmall (-((k : ℝ) * m)) ((mat a).map qbar.val - D.ideal V ρ m a.1)
  loc (a : Cube ι A) {B : ℕ} :
    2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
    ∃ M, D.Localizes V ρ B M ∧
      Near ((Fintype.card (D.State m J) : ℝ) / B) (-((B : ℝ) * m)) ((mat a).map qbar.val) M
public structure Deck.Works (D : Deck K ι n) [NeZero n] (V : Vertex K ι) (Q : Prop)
    (k c A : ℕ) : Prop extends D.Good V c A where
  quant : Q → D.threshold = 0
  gate {J : Type} [DecidableEq J] [Fintype J] {d m : ℕ}
      {ρ : AGL ι ℂ →* Matrix J J ℂ} :
    2 ≤ d → (n * d * A)^c ≤ m → D.threshold ≤ m →
      SmallRep d ρ → Nonempty (Gate V D ρ k c A d m)
public def Vertex.HasDecks (V : Vertex K ι) (Q : Prop) (k c : ℕ) : Prop :=
  ∀ {n A : ℕ} [NeZero n], 2 ≤ n → 2 ≤ A →
    ∃ D : Deck K ι n, D.Works V Q k c A
public def Vertex.Ready (V : Vertex K ι) (Q : Prop) : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, 2 ≤ c ∧ V.HasDecks Q k c
variable {Q Q' : Prop}
lemma Vertex.HasDecks.mono {V : Vertex K ι} {k c : ℕ} (hv : V.HasDecks Q k c)
    (h : Q' → Q) : V.HasDecks Q' k c := by
  intro n A _ hn hA
  obtain ⟨D, hd⟩ := hv hn hA
  exact ⟨D, { hd with quant := hd.quant ∘ h }⟩
lemma Vertex.Ready.mono {V : Vertex K ι} (hv : V.Ready Q)
    (h : Q' → Q) : V.Ready Q' := by
  intro k
  obtain ⟨c, hc, hv'⟩ := hv k
  exact ⟨c, hc, hv'.mono h⟩
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Basic ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves
public abbrev U (S : Finset ℂ) : Set ℂ := (S : Set ℂ)ᶜ
@[simp] lemma mem_U {S : Finset ℂ} {z : ℂ} : z ∈ U S ↔ z ∉ S := Iff.rfl
lemma isOpen_U (S : Finset ℂ) : IsOpen (U S) := S.finite_toSet.isClosed.isOpen_compl
public abbrev πpath {X : Type*} [TopologicalSpace X] := (Path.Homotopic.Quotient (X := X))
end OAI.NumberTheory.Transcendence.Curves
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Analytic.Plots ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Set Topology Filter
open scoped ContDiff
public abbrev Cn (n : ℕ) := Fin n → ℂ
public inductive Reg where
| smooth
| hol
deriving DecidableEq
namespace Reg
public instance : PartialOrder Reg where
  le i j := i = smooth ∨ j = hol
  le_refl i := by cases i <;> simp
  le_trans i j k := by cases i <;> cases j <;> cases k <;> simp
  le_antisymm i j := by cases i <;> cases j <;> simp
@[simp] lemma smooth_le (k : Reg) : smooth ≤ k := .inl rfl
@[simp] lemma le_hol (k : Reg) : k ≤ hol := .inr rfl
@[simp] lemma not_hol_le_smooth : ¬ hol ≤ smooth := by rintro (h|h) <;> cases h
@[simp] lemma le_smooth {k : Reg} : k ≤ smooth ↔ k = smooth :=
  ⟨(·.antisymm (smooth_le k)), le_of_eq⟩
@[simp] lemma hol_le {k : Reg} : hol ≤ k ↔ k = hol :=
  ⟨(le_hol k).antisymm, fun h => le_of_eq h.symm⟩
end Reg
variable {k l : Reg}
public def SmoothNear {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y
namespace SmoothNear
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {f f' : E → F} {g : F → G} {x : E}
protected lemma contDiffAt (h : SmoothNear f x) : ContDiffAt ℝ ∞ f x :=
  mem_of_mem_nhds h
protected lemma eventually (h : SmoothNear f x) : ∀ᶠ y in 𝓝 x, SmoothNear f y :=
  eventually_eventually_nhds.mpr h
protected lemma continuousAt (h : SmoothNear f x) : ContinuousAt f x :=
  h.contDiffAt.continuousAt
protected lemma congr (h : SmoothNear f x) (he : f =ᶠ[𝓝 x] f') : SmoothNear f' x :=
  (Eventually.and h (eventually_eventually_nhds.mpr he.symm)).mono fun _ hy =>
    hy.1.congr_of_eventuallyEq hy.2
protected lemma comp (hg : SmoothNear g (f x)) (hf : SmoothNear f x) :
    SmoothNear (g ∘ f) x :=
  (Eventually.and hf (hf.continuousAt.tendsto.eventually hg)).mono fun _ hy => hy.2.comp _ hy.1
lemma of_contDiff (h : ContDiff ℝ ∞ f) : SmoothNear f x :=
  .of_forall (fun _ => h.contDiffAt)
lemma of_analyticAt [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F]
    (h : AnalyticAt ℂ f x) : SmoothNear f x :=
  h.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ
end SmoothNear
section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]
  {f f' : E → F} {g : F → G} {x : E}
public def ModelRegAt (k : Reg) (f : E → F) (x : E) : Prop := match k with
  | .smooth => SmoothNear f x
  | .hol => AnalyticAt ℂ f x
namespace ModelRegAt
protected lemma congr (h : ModelRegAt k f x) (he : f =ᶠ[𝓝 x] f') : ModelRegAt k f' x := by
  cases k
  · exact SmoothNear.congr h he
  · exact AnalyticAt.congr h he
protected lemma comp (hg : ModelRegAt k g (f x)) (hf : ModelRegAt k f x) :
    ModelRegAt k (g ∘ f) x := by
  cases k
  · exact SmoothNear.comp hg hf
  · exact AnalyticAt.comp hg hf
protected lemma const {y : F} : ModelRegAt k (fun _ => y) x := by
  cases k
  · exact SmoothNear.of_contDiff contDiff_const
  · exact analyticAt_const
protected lemma id : ModelRegAt k id x := by
  cases k
  · exact SmoothNear.of_contDiff contDiff_id
  · exact analyticAt_id
variable [CompleteSpace F]
protected lemma smoothNear (h : ModelRegAt k f x) : SmoothNear f x := by
  cases k
  · exact h
  · exact .of_analyticAt h
protected lemma mono (h : ModelRegAt k f x) (le : l ≤ k) : ModelRegAt l f x := by
  cases l
  · exact h.smoothNear
  · cases Reg.hol_le.mp le; exact h
protected lemma continuousAt (h : ModelRegAt k f x) : ContinuousAt f x :=
  h.smoothNear.continuousAt
protected lemma eventually (h : ModelRegAt k f x) : ∀ᶠ y in 𝓝 x, ModelRegAt k f y := by
  cases k
  · exact SmoothNear.eventually h
  · exact AnalyticAt.eventually_analyticAt h
end ModelRegAt
end
public class Plots (X : Type*) [TopologicalSpace X] where
  PlotAt (k : Reg) {n : ℕ} : (Cn n → X) → Cn n → Prop
  congr {k : Reg} {n : ℕ} {f g : Cn n → X} {x : Cn n} :
    PlotAt k f x → f =ᶠ[𝓝 x] g → PlotAt k g x
  eventually {k : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → ∀ᶠ y in 𝓝 x, PlotAt k f y
  continuousAt {k : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → ContinuousAt f x
  const {k : Reg} {n : ℕ} {x : Cn n} {c : X} : PlotAt k (fun _ => c) x
  mono {k l : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → l ≤ k → PlotAt l f x
  precomp {k : Reg} {m n : ℕ} {f : Cn n → X} {g : Cn m → Cn n} {x : Cn m} :
    PlotAt k f (g x) → ModelRegAt k g x → PlotAt k (f ∘ g) x
export Plots (PlotAt)
namespace Plots.PlotAt
alias congr := Plots.congr
alias eventually := Plots.eventually
alias continuousAt := Plots.continuousAt
alias const := Plots.const
alias mono := Plots.mono
alias precomp := Plots.precomp
end Plots.PlotAt
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Plots X] [Plots Y] [Plots Z]
public def RegAt (k : Reg) (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
    ∀ ⦃l : Reg⦄, l ≤ k → ∀ ⦃n : ℕ⦄ ⦃p : Cn n → X⦄ ⦃t : Cn n⦄,
      p t = y → PlotAt l p t → PlotAt l (f ∘ p) t
public abbrev SmoothAt (f : X → Y) (x : X) : Prop := RegAt Reg.smooth f x
public abbrev HolAt (f : X → Y) (x : X) : Prop := RegAt Reg.hol f x
public def RegOn (k : Reg) (f : X → Y) (s : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ s → RegAt k f x
public abbrev SmoothOn (f : X → Y) (s : Set X) : Prop := RegOn Reg.smooth f s
public abbrev HolOn (f : X → Y) (s : Set X) : Prop := RegOn Reg.hol f s
variable {f f' : X → Y} {x : X} {g : Y → Z}
namespace RegAt
protected lemma eventually (h : RegAt k f x) : ∀ᶠ y in 𝓝 x, RegAt k f y :=
  eventually_eventually_nhds.mpr h
protected lemma continuousAt (h : RegAt k f x) : ContinuousAt f x :=
  (Filter.Eventually.self_of_nhds h).1
lemma comp_plot_of_le {n : ℕ} {p : Cn n → X} {t : Cn n} (h : RegAt k f (p t))
    (le : l ≤ k) (hp : PlotAt l p t) : PlotAt l (f ∘ p) t :=
  (Filter.Eventually.self_of_nhds h).2 le rfl hp
lemma comp_plot {n : ℕ} {p : Cn n → X} {t : Cn n} (h : RegAt k f (p t))
    (hp : PlotAt k p t) : PlotAt k (f ∘ p) t :=
  h.comp_plot_of_le le_rfl hp
protected lemma mono (h : RegAt k f x) (le : l ≤ k) : RegAt l f x :=
  Eventually.mono h fun _ hy => ⟨hy.1, fun _ hl' => hy.2 (hl'.trans le)⟩
lemma smoothAt (h : RegAt k f x) : SmoothAt f x := h.mono (Reg.smooth_le k)
lemma of_holAt (h : HolAt f x) : RegAt k f x := h.mono (Reg.le_hol k)
protected lemma congr (h : RegAt k f x) (he : f =ᶠ[𝓝 x] f') : RegAt k f' x := by
  filter_upwards [h, eventually_eventually_nhds.mpr he] with y hy he'
  refine ⟨hy.1.congr he', ?_⟩
  rintro _ le _ _ _ rfl hp
  exact (hy.2 le rfl hp).congr (hp.continuousAt.tendsto.eventually he')
protected lemma comp (hg : RegAt k g (f x)) (hf : RegAt k f x) : RegAt k (g ∘ f) x := by
  filter_upwards [hf.eventually, hf.continuousAt.tendsto.eventually hg.eventually] with y hf' hg'
  refine ⟨hg'.continuousAt.comp hf'.continuousAt, ?_⟩
  rintro _ le _ p t rfl hp
  exact hg'.comp_plot_of_le (p := f ∘ p) le (hf'.comp_plot_of_le le hp)
lemma fun_comp (hg : RegAt k g (f x)) (hf : RegAt k f x) : RegAt k (fun y => g (f y)) x :=
  hg.comp hf
lemma regOn (h : RegAt k f x) : ∃ s ∈ 𝓝 x, RegOn k f s :=
  ⟨{y | RegAt k f y}, h.eventually, fun _ hy => hy⟩
end RegAt
lemma isOpen_regAt : IsOpen {x | RegAt k f x} :=
  isOpen_iff_mem_nhds.2 fun _ h => RegAt.eventually h
lemma regAt_const {c : Y} : RegAt k (fun _ => c) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ _ _ _ _ _ => Plots.const⟩
lemma regAt_id : RegAt k (fun x => x) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_id, fun _ _ _ _ _ _ hp => hp⟩
variable {s t : Set X} {u : Set Y}
namespace RegOn
protected lemma regAt (h : RegOn k f s) (hx : x ∈ s) : RegAt k f x := h hx
protected lemma continuousOn (h : RegOn k f s) : ContinuousOn f s :=
  fun _ hx => (h hx).continuousAt.continuousWithinAt
protected lemma mono (h : RegOn k f s) (ht : t ⊆ s) : RegOn k f t := fun _ hx => h (ht hx)
protected lemma of_le (h : RegOn k f s) (le : l ≤ k) : RegOn l f s :=
  fun _ hx => (h hx).mono le
protected lemma smoothOn (h : RegOn k f s) : SmoothOn f s := h.of_le (Reg.smooth_le k)
lemma congr' (h : RegOn k f s) (he : ∀ x ∈ s, f =ᶠ[𝓝 x] f') : RegOn k f' s :=
  fun _ hx => (h hx).congr (he _ hx)
protected lemma congr (h : RegOn k f s) (hs : IsOpen s) (he : EqOn f f' s) : RegOn k f' s :=
  h.congr' fun _ hx => (hs.eventually_mem hx).mono fun _ hy => he hy
protected lemma comp (hg : RegOn k g u) (hf : RegOn k f s) (hm : MapsTo f s u) :
    RegOn k (g ∘ f) s :=
  fun _ hx => (hg (hm hx)).comp (hf hx)
end RegOn
lemma regOn_const {c : Y} : RegOn k (fun _ => c) s := fun _ _ => regAt_const
lemma regOn_id : RegOn k id s := fun _ _ => regAt_id
section Initial
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (pr : ∀ i, A → T i) (d : I → Set A)
public def Plots.initial : Plots A where
  PlotAt k _ p t :=
    ∀ᶠ b in 𝓝 t, ContinuousAt p b ∧ ∀ i, p b ∈ d i → PlotAt k (pr i ∘ p) b
  congr h he := by
    filter_upwards [h, he, eventually_eventually_nhds.mpr he] with b hb he' he''
    refine ⟨hb.1.congr he'', fun i hi => ?_⟩
    rw [← he'] at hi
    exact (hb.2 i hi).congr (EventuallyEq.fun_comp he'' (pr i))
  eventually := eventually_eventually_nhds.mpr
  continuousAt h := (Eventually.self_of_nhds h).1
  const := Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ => Plots.const⟩
  mono h le := h.mono fun _ hb => ⟨hb.1, fun i hi => (hb.2 i hi).mono le⟩
  precomp hp hg := by
    filter_upwards [hg.continuousAt.tendsto.eventually hp, hg.eventually] with b hb hg'
    exact ⟨hb.1.comp hg'.continuousAt, fun i hi => (hb.2 i hi).precomp hg'⟩
lemma regOn_initial (i : I) (hd : IsOpen (d i)) (hc : ContinuousOn (pr i) (d i)) :
    letI := Plots.initial pr d
    RegOn k (pr i) (d i) := by
  intro a ha
  filter_upwards [hd.eventually_mem ha] with b hb
  refine ⟨hc.continuousAt (hd.mem_nhds hb), ?_⟩
  rintro l _ _ _ _ rfl hp
  exact (Eventually.self_of_nhds hp).2 i hb
lemma regAt_initial {h : X → A}
    (hreg : ∀ᶠ y in 𝓝 x, ContinuousAt h y ∧
      ∀ i, h y ∈ d i → RegAt k (pr i ∘ h) y) :
    letI := Plots.initial pr d
    RegAt k h x := by
  filter_upwards [hreg, eventually_eventually_nhds.mpr hreg] with y hy hy'
  refine ⟨hy.1, ?_⟩
  rintro l le _ p t rfl hp
  filter_upwards [hp.continuousAt.tendsto.eventually hy', hp.eventually] with b hb hp'
  exact ⟨hb.1.comp hp'.continuousAt, fun i hi => (hb.2 i hi).comp_plot_of_le le hp'⟩
end Initial
section Induced
variable {A : Type*} [TopologicalSpace A] (j : A → Y)
public def Plots.induced : Plots A :=
  Plots.initial (fun _ : Unit => j) (fun _ => univ)
lemma regAt_induced (hj : Continuous j) {a : A} :
    letI := Plots.induced j
    RegAt k j a :=
  regOn_initial (k := k) (fun _ => j) (fun _ => univ) () isOpen_univ hj.continuousOn (mem_univ a)
lemma regAt_induced_of_comp {h : X → A} (hc : ∀ᶠ y in 𝓝 x, ContinuousAt h y)
    (hreg : RegAt k (j ∘ h) x) :
    letI := Plots.induced j
    RegAt k h x :=
  regAt_initial (fun _ : Unit => j) (fun _ => univ)
    ((hc.and hreg.eventually).mono fun _ hy => ⟨hy.1, fun _ _ => hy.2⟩)
lemma regAt_induced_iff (hj : IsInducing j) {h : X → A} :
    letI := Plots.induced j
    RegAt k h x ↔ RegAt k (j ∘ h) x := by
  let := Plots.induced j
  refine ⟨fun hh => (regAt_induced j hj.continuous).comp hh, fun hh =>
    regAt_induced_of_comp j ?_ hh⟩
  exact hh.eventually.mono fun _ hy => hj.continuousAt_iff.mpr hy.continuousAt
end Induced
section Subtype
public instance {p : X → Prop} : Plots (Subtype p) :=
  Plots.induced Subtype.val
lemma regAt_subtype {p : Y → Prop} {h : X → Subtype p} :
    RegAt k h x ↔ RegAt k (fun x => (h x : Y)) x :=
  regAt_induced_iff Subtype.val (IsInducing.subtypeVal (t := {y | p y}))
lemma regAt_subtype_val {p : X → Prop} {x : Subtype p} :
    RegAt k (fun y => y.1) x :=
  regAt_induced Subtype.val continuous_subtype_val
lemma RegAt.subtype_val {p : Y → Prop} {h : X → Subtype p} (hh : RegAt k h x) :
    RegAt k (fun x => (h x : Y)) x := regAt_subtype.mp hh
lemma RegAt.subtype_mk {p : Y → Prop} (hf : RegAt k f x) (hp : ∀ x, p (f x)) :
    RegAt k (fun x => (⟨f x, hp x⟩ : Subtype p)) x :=
  regAt_subtype.mpr hf
lemma RegAt.restrict (hf : RegAt k f x) (hx : x ∈ s) :
    RegAt k (s.domRestrict f) ⟨x, hx⟩ :=
  hf.comp (f := Subtype.val) regAt_subtype_val
end Subtype
public instance : Plots (X × Y) where
  PlotAt k _ p t := PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t
  congr h he := ⟨h.1.congr (he.fun_comp _), h.2.congr (he.fun_comp _)⟩
  eventually h := h.1.eventually.and h.2.eventually
  continuousAt h := h.1.continuousAt.prodMk_nhds h.2.continuousAt
  mono h le := ⟨h.1.mono le, h.2.mono le⟩
  precomp hp hg := ⟨hp.1.precomp hg, hp.2.precomp hg⟩
  const := ⟨Plots.const, Plots.const⟩
lemma plotAt_prod {n : ℕ} {p : Cn n → X × Y} {t : Cn n} :
    PlotAt k p t ↔ PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t := Iff.rfl
lemma regAt_fst {xy : X × Y} : RegAt k Prod.fst xy :=
  Eventually.of_forall fun _ => ⟨continuous_fst.continuousAt, fun _ _ _ _ _ _ hp => hp.1⟩
lemma regAt_snd {xy : X × Y} : RegAt k Prod.snd xy :=
  Eventually.of_forall fun _ => ⟨continuous_snd.continuousAt, fun _ _ _ _ _ _ hp => hp.2⟩
lemma RegAt.fst {h : X → Y × Z} (hh : RegAt k h x) : RegAt k (fun x => (h x).1) x :=
  regAt_fst.comp hh
lemma RegAt.snd {h : X → Y × Z} (hh : RegAt k h x) : RegAt k (fun x => (h x).2) x :=
  regAt_snd.comp hh
lemma RegAt.prodMk {h : X → Z} (hf : RegAt k f x) (hh : RegAt k h x) :
    RegAt k (fun x => (f x, h x)) x := by
  filter_upwards [hf, hh] with y hf' hh'
  exact ⟨hf'.1.prodMk_nhds hh'.1, fun _ le _ _ _ he hp =>
    ⟨hf'.2 le he hp, hh'.2 le he hp⟩⟩
lemma regAt_prod {h : X → Y × Z} :
    RegAt k h x ↔ RegAt k (fun x => (h x).1) x ∧ RegAt k (fun x => (h x).2) x :=
  ⟨fun hh => ⟨hh.fst, hh.snd⟩, fun hh => hh.1.prodMk hh.2⟩
section Pi
variable {I : Type*} {T : I → Type*} [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  {h : X → ∀ i, T i}
public instance : Plots (∀ i, T i) :=
  Plots.initial (fun i h => h i) (fun _ => univ)
lemma regAt_apply (i : I) {a : ∀ i, T i} : RegAt k (fun u => u i) a :=
  regOn_initial (k := k) (fun i (h : ∀ i, T i) => h i) (fun _ => univ) i isOpen_univ
    (continuous_apply i).continuousOn (mem_univ a)
lemma RegAt.apply (hh : RegAt k h x) (i : I) : RegAt k (fun x => h x i) x :=
  (regAt_apply i).comp hh
lemma regAt_pi' :
    RegAt k h x ↔ ∀ᶠ y in 𝓝 x, ∀ i, RegAt k (fun x => h x i) y :=
  ⟨fun hh => hh.eventually.mono fun _ hy => hy.apply,
    fun hh => regAt_initial (fun i (h : ∀ i, T i) => h i) (fun _ => univ)
      (hh.mono fun _ hy => ⟨continuousAt_pi.mpr fun i => (hy i).continuousAt, fun i _ => hy i⟩)⟩
lemma regAt_pi [Finite I] :
    RegAt k h x ↔ ∀ i, RegAt k (fun x => h x i) x :=
  ⟨fun hh => hh.apply,
    fun hh => regAt_pi'.mpr (eventually_all.mpr fun i => (hh i).eventually)⟩
lemma RegAt.pi [Finite I] (hh : ∀ i, RegAt k (fun x => h x i) x) :
    RegAt k (fun x i => h x i) x :=
  regAt_pi.mpr hh
lemma plotAt_pi [Finite I] {n : ℕ} {p : Cn n → ∀ i, T i} {t : Cn n} :
    PlotAt k p t ↔ ∀ i, PlotAt k (fun t => p t i) t := by
  refine ⟨fun hp i => (regAt_apply i).comp_plot hp, fun hp => ?_⟩
  have he : ∀ᶠ b in 𝓝 t, ∀ i, PlotAt k (fun t => p t i) b :=
    eventually_all.mpr fun i => (hp i).eventually
  exact he.mono fun _ hb => ⟨continuousAt_pi.mpr (fun i => (hb i).continuousAt), fun i _ => hb i⟩
end Pi
public class IsSmoothModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E] : Prop where
  plotAt_smooth {n : ℕ} {f : Cn n → E} {x : Cn n} :
    PlotAt .smooth f x ↔ SmoothNear f x
public class IsHolModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] : Prop extends IsSmoothModel E where
  plotAt_hol {n : ℕ} {f : Cn n → E} {x : Cn n} : PlotAt .hol f x ↔ AnalyticAt ℂ f x
export IsSmoothModel (plotAt_smooth)
export IsHolModel (plotAt_hol)
section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
public def Plots.ofReal : Plots E where
  PlotAt _ := SmoothNear
  congr := SmoothNear.congr
  eventually := SmoothNear.eventually
  continuousAt := SmoothNear.continuousAt
  const := .of_contDiff contDiff_const
  mono h _ := h
  precomp h hg := h.comp hg.smoothNear
public instance : @IsSmoothModel E _ _ (Plots.ofReal E) := by
  let := Plots.ofReal E
  exact { plotAt_smooth := .rfl }
variable [NormedSpace ℂ E] [CompleteSpace E]
public def Plots.ofComplex : Plots E where
  PlotAt k := ModelRegAt k
  congr := ModelRegAt.congr
  eventually := ModelRegAt.eventually
  continuousAt := ModelRegAt.continuousAt
  const := .const
  mono := ModelRegAt.mono
  precomp := ModelRegAt.comp
public instance isHolModel_ofComplex : @IsHolModel E _ _ _ (Plots.ofComplex E) := by
  let := Plots.ofComplex E
  exact { plotAt_smooth := .rfl, plotAt_hol := .rfl }
end
public instance : Plots ℂ := Plots.ofComplex ℂ
public instance : IsHolModel ℂ := isHolModel_ofComplex ℂ
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
lemma plotAt_model [NormedSpace ℂ E] [IsHolModel E] {n : ℕ} {p : Cn n → E} {t : Cn n} :
    PlotAt k p t ↔ ModelRegAt k p t := by
  cases k
  · exact plotAt_smooth
  · exact plotAt_hol
public instance [IsSmoothModel E] [IsSmoothModel F] : IsSmoothModel (E × F) where
  plotAt_smooth := by
    intros
    rw [plotAt_prod, plotAt_smooth, plotAt_smooth]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact (Eventually.and h₁ h₂).mono fun _ hb => hb.1.prodMk hb.2
    · intro h
      exact ⟨Eventually.mono h fun _ hb => hb.fst, Eventually.mono h fun _ hb => hb.snd⟩
public instance [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F] :
    IsHolModel (E × F) where
  toIsSmoothModel := inferInstance
  plotAt_hol := by
    intros
    rw [plotAt_prod, plotAt_hol, plotAt_hol]
    exact ⟨fun h => h.1.prod h.2, fun h =>
      ⟨analyticAt_fst.comp h, analyticAt_snd.comp h⟩⟩
section
variable {I : Type*} [Fintype I] {T : I → Type*}
  [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)] [∀ i, Plots (T i)]
public instance [∀ i, IsSmoothModel (T i)] : IsSmoothModel (∀ i, T i) where
  plotAt_smooth := by
    intros
    rw [plotAt_pi]
    simp only [plotAt_smooth, SmoothNear, contDiffAt_pi, eventually_all]
public instance [∀ i, NormedSpace ℂ (T i)] [∀ i, IsHolModel (T i)] :
    IsHolModel (∀ i, T i) where
  toIsSmoothModel := inferInstance
  plotAt_hol := by
    intro n p t
    rw [plotAt_pi]
    simp only [plotAt_hol]
    exact (analyticAt_pi_iff (f := fun i t => p t i)).symm
end
lemma regAt_cn {n : ℕ} {p : Cn n → X} {t : Cn n} :
    RegAt k p t ↔ PlotAt k p t := by
  constructor
  · intro h
    have hid : PlotAt k id t := plotAt_model.mpr .id
    exact h.comp_plot (p := id) hid
  · intro hp
    filter_upwards [hp.eventually] with b hb
    refine ⟨hb.continuousAt, ?_⟩
    rintro l le _ _ _ rfl hq
    exact (hb.mono le).precomp (plotAt_model.mp hq)
alias ⟨RegAt.plotAt, Plots.PlotAt.regAt⟩ := regAt_cn
public instance : Plots ℝ := Plots.induced Complex.ofReal
lemma regAt_ofReal_iff {h : X → ℝ} :
    RegAt k (fun x => (h x : ℂ)) x ↔ RegAt k h x :=
  (regAt_induced_iff _ Complex.isometry_ofReal.isEmbedding.isInducing).symm
lemma RegAt.ofReal {h : X → ℝ} (hh : RegAt k h x) :
    RegAt k (fun x => (h x : ℂ)) x := regAt_ofReal_iff.mpr hh
public instance : IsSmoothModel ℝ where
  plotAt_smooth := by
    intro n p t
    rw [← regAt_cn, ← regAt_ofReal_iff, regAt_cn, plotAt_smooth]
    exact ⟨fun h => (SmoothNear.of_contDiff Complex.reCLM.contDiff).comp h,
      fun h => (SmoothNear.of_contDiff Complex.ofRealCLM.contDiff).comp h⟩
lemma SmoothNear.smoothAt [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : SmoothNear f x) : SmoothAt f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  cases Reg.le_smooth.mp le
  exact plotAt_smooth.mpr (hy.comp (plotAt_smooth.mp hp))
lemma smoothAt_of_contDiff [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : ContDiff ℝ ∞ f) : SmoothAt f x :=
  (SmoothNear.of_contDiff h).smoothAt
section
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [CompleteSpace F] {f : E → F} {x : E}
lemma ModelRegAt.regAt (h : ModelRegAt k f x) : RegAt k f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  exact plotAt_model.mpr ((hy.mono le).comp (plotAt_model.mp hp))
lemma holAt_of_analyticAt (h : AnalyticAt ℂ f x) : HolAt f x :=
  ModelRegAt.regAt h
end
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Analytic.Models ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Set Topology Filter
open scoped ContDiff
variable {k : Reg}
public structure CnSplit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  inc : E →L[ℝ] Cn n
  proj : Cn n →L[ℝ] E
  proj_inc (x : E) : proj (inc x) = x
@[simp] theorem _simp_1e5e_proj_inc_1.{_su0} : ∀ {E : Type _su0} [inst : NormedAddCommGroup.{_su0} E] [inst_1 : NormedSpace.{0, _su0} ℝ E] (self : OAI.NumberTheory.Transcendence.Analytic.CnSplit.{_su0} E) (x : E), Eq.{_su0 + 1} ((OAI.NumberTheory.Transcendence.Analytic.CnSplit.proj.{_su0} self) ((OAI.NumberTheory.Transcendence.Analytic.CnSplit.inc.{_su0} self) x)) x := @_root_.OAI.NumberTheory.Transcendence.Analytic.CnSplit.proj_inc.{_su0}
public def CnSplit.ofFiniteDimensional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CnSplit E :=
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let i : (Fin n → ℝ) →L[ℝ] Cn n :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  let p : Cn n →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j => Complex.reCLM.comp (ContinuousLinearMap.proj j)
  ⟨n, i.comp e.toContinuousLinearMap, e.symm.toContinuousLinearMap.comp p, e.symm_apply_apply⟩
section Model
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
  {f : E → F} {x : E}
section Smooth
variable [IsSmoothModel E] [IsSmoothModel F]
lemma smoothAt_clm (L : E →L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff
lemma smoothAt_cle (L : E ≃L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff
variable [FiniteDimensional ℝ E]
lemma RegAt.smoothNear (hf : RegAt k f x) : SmoothNear f x := by
  let S := CnSplit.ofFiniteDimensional E
  have h : SmoothNear (f ∘ S.proj) (S.inc x) :=
    plotAt_smooth.mp (((S.proj_inc x).symm ▸ hf.smoothAt : SmoothAt f (S.proj (S.inc x))).comp
      (smoothAt_clm S.proj)).plotAt
  refine (h.comp (.of_contDiff S.inc.contDiff)).congr (Eventually.of_forall fun y => ?_)
  exact congrArg f (S.proj_inc y)
lemma RegAt.contDiffAt (hf : RegAt k f x) : ContDiffAt ℝ ∞ f x :=
  hf.smoothNear.contDiffAt
lemma RegAt.differentiableAt (hf : RegAt k f x) : DifferentiableAt ℝ f x :=
  hf.contDiffAt.differentiableAt (by simp)
lemma smoothAt_iff : SmoothAt f x ↔ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y :=
  ⟨RegAt.smoothNear, SmoothNear.smoothAt⟩
lemma RegOn.contDiffOn {s : Set E} (hf : RegOn k f s) : ContDiffOn ℝ ∞ f s :=
  fun _ hx => (hf hx).contDiffAt.contDiffWithinAt
lemma smoothOn_iff {s : Set E} (hs : IsOpen s) :
    SmoothOn f s ↔ ContDiffOn ℝ ∞ f s :=
  ⟨RegOn.contDiffOn, fun hf _ hx => smoothAt_iff.mpr <|
    (hs.eventually_mem hx).mono fun _ hy => hf.contDiffAt (hs.mem_nhds hy)⟩
lemma forall_smoothAt : (∀ x, SmoothAt f x) ↔ ContDiff ℝ ∞ f := by
  rw [← contDiffOn_univ, ← smoothOn_iff isOpen_univ]
  exact ⟨fun h _ _ => h _, fun h _ => h (mem_univ _)⟩
end Smooth
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
lemma holAt_of_smooth_analytic (hs : SmoothAt f x)
    (ha : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ f y) : HolAt f x := by
  filter_upwards [hs.eventually, ha] with y hs' ha'
  refine ⟨hs'.continuousAt, ?_⟩
  rintro (_|_) _ _ _ _ rfl hp
  · exact hs'.comp_plot hp
  · exact plotAt_hol.mpr (ha'.comp (plotAt_hol.mp hp))
lemma regAt_of_entire (hs : ContDiff ℂ ∞ f) (ha : ∀ x, AnalyticAt ℂ f x) :
    RegAt k f x :=
  (holAt_of_smooth_analytic (smoothAt_of_contDiff (hs.restrict_scalars ℝ))
    (Eventually.of_forall ha)).of_holAt
lemma regAt_clm (L : E →L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt
lemma regAt_cle (L : E ≃L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt
variable [FiniteDimensional ℂ E]
lemma RegAt.analyticAt (hf : HolAt f x) : AnalyticAt ℂ f x := by
  let e : E ≃L[ℂ] Cn (Module.finrank ℂ E) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hf' : HolAt f (e.symm (e x)) := by simpa using hf
  have h : AnalyticAt ℂ (f ∘ e.symm) (e x) :=
    plotAt_hol.mp (hf'.comp (regAt_cle _)).plotAt
  exact (h.comp (e.analyticAt x)).congr
    (Eventually.of_forall fun y => congrArg f (e.symm_apply_apply y))
lemma RegOn.analyticOnNhd {s : Set E} (hf : HolOn f s) : AnalyticOnNhd ℂ f s :=
  fun _ hx => (hf hx).analyticAt
variable [CompleteSpace F]
lemma holAt_iff : HolAt f x ↔ AnalyticAt ℂ f x :=
  ⟨RegAt.analyticAt, holAt_of_analyticAt⟩
lemma holOn_iff {s : Set E} : HolOn f s ↔ AnalyticOnNhd ℂ f s :=
  ⟨RegOn.analyticOnNhd, fun hf _ hx => holAt_iff.mpr (hf _ hx)⟩
end Model
public class RegAdd (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Add Y] : Prop where
  regAt_add {y : Y × Y} : RegAt k (fun z => z.1 + z.2) y
public class RegNeg (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Neg Y] : Prop where
  regAt_neg {y : Y} : RegAt k Neg.neg y
public class RegMul (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Mul Y] : Prop where
  regAt_mul {y : Y × Y} : RegAt k (fun z => z.1 * z.2) y
public class RegInv₀ (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Zero Y] [Inv Y] : Prop where
  regAt_inv {y : Y} : y ≠ 0 → RegAt k Inv.inv y
public class RegSMul (k : Reg) (R Y : Type*) [TopologicalSpace R] [Plots R]
    [TopologicalSpace Y] [Plots Y] [SMul R Y] : Prop where
  regAt_smul {y : R × Y} : RegAt k (fun z => z.1 • z.2) y
variable {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {x : X}
namespace RegAt
variable {f g : X → Y}
protected lemma add [Add Y] [RegAdd k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x + g x) x :=
  RegAdd.regAt_add.comp (hf.prodMk hg)
protected lemma neg [Neg Y] [RegNeg k Y] (hf : RegAt k f x) :
    RegAt k (fun x => - f x) x :=
  RegNeg.regAt_neg.comp hf
protected lemma sub [AddGroup Y] [RegAdd k Y] [RegNeg k Y]
    (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x - g x) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
protected lemma mul [Mul Y] [RegMul k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x * g x) x :=
  RegMul.regAt_mul.comp (hf.prodMk hg)
protected lemma inv [Zero Y] [Inv Y] [RegInv₀ k Y] (hf : RegAt k f x) (h : f x ≠ 0) :
    RegAt k (fun x => (f x)⁻¹) x :=
  (RegInv₀.regAt_inv h).comp hf
protected lemma div [GroupWithZero Y] [RegMul k Y] [RegInv₀ k Y]
    (hf : RegAt k f x) (hg : RegAt k g x) (h : g x ≠ 0) :
    RegAt k (fun x => f x / g x) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)
protected lemma pow [Monoid Y] [RegMul k Y] (hf : RegAt k f x) (n : ℕ) :
    RegAt k (fun x => f x ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact regAt_const
  | succ n ih => simp only [pow_succ]; exact ih.mul hf
protected lemma smul {R : Type*} [TopologicalSpace R] [Plots R] [SMul R Y] [RegSMul k R Y]
    {c : X → R} (hc : RegAt k c x) (hf : RegAt k f x) :
    RegAt k (fun x => c x • f x) x :=
  RegSMul.regAt_smul.comp (hc.prodMk hf)
protected lemma sum [AddCommMonoid Y] [RegAdd k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∑ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
protected lemma prod [CommMonoid Y] [RegMul k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∏ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
end RegAt
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E]
  {A : Type*} [NormedRing A] [Plots A]
section Complex
variable [NormedSpace ℂ E] [IsHolModel E]
  [NormedAlgebra ℂ A] [NormedSpace ℝ A] [IsHolModel A]
public instance : RegAdd k E where
  regAt_add := regAt_of_entire (contDiff_fst.add contDiff_snd)
    fun _ => analyticAt_fst.add analyticAt_snd
public instance : RegNeg k E where
  regAt_neg := regAt_of_entire contDiff_id.neg fun _ => analyticAt_id.neg
public instance : RegMul k A where
  regAt_mul := regAt_of_entire (contDiff_fst.mul contDiff_snd)
    fun _ => analyticAt_fst.mul analyticAt_snd
public instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℂ A E] : RegSMul k A E where
  regAt_smul := regAt_of_entire (contDiff_fst.smul contDiff_snd)
    fun _ => analyticAt_fst.smul analyticAt_snd
end Complex
variable [IsSmoothModel E] [NormedAlgebra ℝ A] [IsSmoothModel A]
public instance : RegAdd .smooth E where
  regAt_add := smoothAt_of_contDiff (contDiff_fst.add contDiff_snd)
public instance : RegNeg .smooth E where
  regAt_neg := smoothAt_of_contDiff contDiff_id.neg
public instance : RegMul .smooth A where
  regAt_mul := smoothAt_of_contDiff (contDiff_fst.mul contDiff_snd)
public instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E] : RegSMul .smooth A E where
  regAt_smul := smoothAt_of_contDiff (contDiff_fst.smul contDiff_snd)
end
public instance : RegInv₀ k ℂ where
  regAt_inv h := (holAt_of_analyticAt (analyticAt_inv h)).of_holAt
public instance : RegAdd k ℝ where
  regAt_add := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_add]
    exact regAt_fst.ofReal.add regAt_snd.ofReal
public instance : RegNeg k ℝ where
  regAt_neg := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_neg]
    exact regAt_id.ofReal.neg
public instance : RegMul k ℝ where
  regAt_mul := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_mul]
    exact regAt_fst.ofReal.mul regAt_snd.ofReal
public instance : RegInv₀ k ℝ where
  regAt_inv h := by
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_inv]
    exact regAt_id.ofReal.inv (Complex.ofReal_ne_zero.mpr h)
public instance : RegSMul k ℝ ℝ where
  regAt_smul := RegMul.regAt_mul
public instance (priority := 900) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] [IsHolModel E] : RegSMul k ℝ E where
  regAt_smul := by
    intro y
    have h : RegAt k (fun z : ℝ × E => (z.1 : ℂ) • z.2) y := regAt_fst.ofReal.smul regAt_snd
    exact h.congr (Eventually.of_forall fun z => IsScalarTower.algebraMap_smul ℂ z.1 z.2)
lemma RegAt.re {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (f y).re) x :=
  (smoothAt_clm Complex.reCLM).comp hf
lemma RegAt.im {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (f y).im) x :=
  (smoothAt_clm Complex.imCLM).comp hf
lemma RegAt.conj {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (starRingEnd ℂ) (f y)) x :=
  (smoothAt_cle Complex.conjCLE).comp hf
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.AffineSol ===
section
section
namespace OAI.NumberTheory.Transcendence
variable {R S L M : Type*}
variable [CommRing R] [CommRing S] [CommRing L] [CommRing M]
public structure Sol (ι : R →+* L) (A : Type*) [CommRing A] [Algebra R A] extends A →+* L where
  commutes' (r : R) : toRingHom (algebraMap R A r) = ι r
namespace Sol
variable {ι : R →+* L} {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
public instance : FunLike (Sol ι A) A L where
  coe x := x.toRingHom
  coe_injective := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have : x = y := DFunLike.coe_injective h
    cases this
    rfl
public instance : RingHomClass (Sol ι A) A L where
  map_zero x := map_zero x.toRingHom
  map_one x := map_one x.toRingHom
  map_add x := map_add x.toRingHom
  map_mul x := map_mul x.toRingHom
@[simp] theorem commutes (x : Sol ι A) (r : R) : x (algebraMap R A r) = ι r := x.commutes' r
theorem map_smul (x : Sol ι A) (r : R) (a : A) : x (r • a) = ι r * x a := by
  rw [Algebra.smul_def, map_mul, commutes]
theorem ext {x y : Sol ι A} (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h
@[simp] theorem coe_toRingHom (x : Sol ι A) : ⇑x.toRingHom = x := rfl
@[simp] theorem coe_mk (x : A →+* L) (hx) : ⇑(mk (ι := ι) x hx) = x := rfl
public def ofEq (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') : Sol ι' A :=
  ⟨x.toRingHom, e ▸ x.commutes⟩
@[simp] theorem ofEq_apply (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') (a : A) :
    x.ofEq e a = x a := rfl
public def equivAlgHom [Algebra R L] :
    Sol (algebraMap R L) A ≃ (A →ₐ[R] L) where
  toFun x := { x.toRingHom with commutes' := x.commutes }
  invFun f := ⟨f.toRingHom, f.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem equivAlgHom_apply [Algebra R L] (x : Sol (algebraMap R L) A) (a : A) :
    equivAlgHom x a = x a := rfl
@[simp] theorem equivAlgHom_symm_apply [Algebra R L] (x : A →ₐ[R] L) (a : A) :
    equivAlgHom.symm x a = x a := rfl
public def map (x : Sol ι A) (σ : L →+* M) : Sol (σ.comp ι) A :=
  ⟨σ.comp x.toRingHom, fun r => congrArg σ (x.commutes r)⟩
@[simp] theorem map_apply (x : Sol ι A) (σ : L →+* M) (a : A) :
    x.map σ a = σ (x a) := rfl
public def comp (x : Sol ι B) (f : A →ₐ[R] B) : Sol ι A :=
  ⟨x.toRingHom.comp f.toRingHom, fun r => by simp⟩
@[simp] theorem comp_apply (x : Sol ι B) (f : A →ₐ[R] B) (a : A) :
    x.comp f a = x (f a) := rfl
public def restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) : Sol (ι.comp (algebraMap S R)) A :=
  ⟨x.toRingHom, fun s => by rw [IsScalarTower.algebraMap_apply S R A, x.commutes']; rfl⟩
@[simp] theorem restrictScalars_apply (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) (a : A) :
    x.restrictScalars S a = x a := rfl
section Topology
open Topology
variable [TopologicalSpace L]
public instance : TopologicalSpace (Sol ι A) := .induced (fun x => (x : A → L)) inferInstance
theorem isEmbedding : IsEmbedding fun x : Sol ι A => (x : A → L) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩
public instance [T2Space L] : T2Space (Sol ι A) := isEmbedding.t2Space
theorem continuous_apply (a : A) : Continuous fun x : Sol ι A => x a :=
  (_root_.continuous_apply _).comp isEmbedding.continuous
theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → Sol ι A) :
    Continuous f ↔ ∀ a, Continuous fun x => f x a :=
  isEmbedding.continuous_iff.trans continuous_pi_iff
theorem continuous_comp (f : A →ₐ[R] B) :
    Continuous fun x : Sol ι B => x.comp f :=
  (continuous_iff _).mpr fun _ => continuous_apply _
end Topology
open TensorProduct
section Tensor
variable [Algebra R S] {σ : S →+* L}
public def restrictTensor (x : Sol σ (S ⊗[R] A)) : Sol (σ.comp (algebraMap R S)) A :=
  (x.restrictScalars R).comp Algebra.TensorProduct.includeRight
@[simp] theorem restrictTensor_apply (x : Sol σ (S ⊗[R] A)) (a : A) :
    x.restrictTensor a = x (1 ⊗ₜ[R] a) := rfl
public noncomputable def extendTensor (x : Sol (σ.comp (algebraMap R S)) A) : Sol σ (S ⊗[R] A) := by
  letI := σ.toAlgebra
  letI := (σ.comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact equivAlgHom.symm <|
    Algebra.TensorProduct.lift (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..)
@[simp] theorem extendTensor_tmul (x : Sol (σ.comp (algebraMap R S)) A) (s : S) (a : A) :
    x.extendTensor (s ⊗ₜ[R] a) = σ s * x a := by
  let := σ.toAlgebra
  let := (σ.comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.TensorProduct.lift_tmul (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..) s a
public noncomputable def tensorEquiv : Sol σ (S ⊗[R] A) ≃ Sol (σ.comp (algebraMap R S)) A where
  toFun := restrictTensor
  invFun := extendTensor
  left_inv x := by
    apply Sol.ext; intro v
    induction v with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul s a =>
      rw [extendTensor_tmul, restrictTensor_apply, ← Sol.map_smul]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  right_inv x := by apply Sol.ext; intro _; simp
public noncomputable def tensorHomeomorph [TopologicalSpace L] [IsTopologicalRing L] :
    Sol σ (S ⊗[R] A) ≃ₜ Sol (σ.comp (algebraMap R S)) A where
  toEquiv := tensorEquiv
  continuous_toFun := (continuous_iff _).mpr fun _ => continuous_apply _
  continuous_invFun := by
    change Continuous extendTensor
    refine (continuous_iff _).mpr fun v => ?_
    induction v with
    | zero => simpa only [map_zero] using continuous_const
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | tmul => simp only [extendTensor_tmul]; exact continuous_const.mul (continuous_apply _)
end Tensor
end Sol
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Sol ===
section
section
noncomputable section
open Topology Filter OAI.NumberTheory.Transcendence.Analytic
namespace OAI.NumberTheory.Transcendence.Sol
variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B]
  {ι : R →+* ℂ}
  {X : Type*} [TopologicalSpace X] [Plots X] {x : X} {k : Reg}
public instance : Plots (Sol ι A) :=
  Plots.induced (fun y => (y : A → ℂ))
theorem regAt_coe_iff {f : X → Sol ι A} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => (f x : A → ℂ)) x ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k f x :=
  (regAt_induced_iff _ isEmbedding.isInducing).symm
theorem regAt_iff {f : X → Sol ι A} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k f x ↔ ∀ᶠ y in 𝓝 x, ∀ a : A, OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => f x a) y :=
  regAt_coe_iff.symm.trans regAt_pi'
theorem regOn_iff {f : X → Sol ι A} {s : Set X} (hs : IsOpen s) :
    RegOn k f s ↔ ∀ a : A, RegOn k (fun x => f x a) s :=
  ⟨fun h a _ hx => (regAt_iff.mp (h hx)).self_of_nhds a,
   fun h _ hx => regAt_iff.mpr <| (hs.eventually_mem hx).mono fun _ hy a => h a hy⟩
theorem regAt_apply (p : Sol ι A) (a : A) : OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => y a) p :=
  (regAt_coe_iff.mpr regAt_id).apply a
theorem regAt_comp (p : Sol ι B) (f : A →ₐ[R] B) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => y.comp f) p :=
  regAt_iff.mpr <| Eventually.of_forall fun _ a => regAt_apply _ (f a)
end OAI.NumberTheory.Transcendence.Sol
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.AlgebraDefs ===
section
section
noncomputable section
open KaehlerDifferential
namespace OAI.NumberTheory.Transcendence.Curves
public class SmoothCurve (k A : Type*) [Field k] [CommRing A] [Algebra k A] : Prop
    extends Algebra.Smooth k A where
  rankAtStalk : Module.rankAtStalk (R := A) Ω[A⁄k] = 1
public abbrev HdR (k A : Type*) [Field k] [CommRing A] [Algebra k A] :=
  Ω[A⁄k] ⧸ LinearMap.range (D k A).toLinearMap
public abbrev classOf (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    Ω[A⁄k] →ₗ[k] HdR k A :=
  Submodule.mkQ _
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.OneForm ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Set Topology Filter Analytic
variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D] [Plots C] [Plots D]
  {p q : ℂ → C} {z : ℂ}
public structure FormLaws (v : (ℂ → C) → ℂ → ℂ) : Prop where
  analytic {p : ℂ → C} {z : ℂ} : HolAt p z → AnalyticAt ℂ (v p) z
  congr {p q : ℂ → C} {z : ℂ} : HolAt p z → p =ᶠ[𝓝 z] q → v p z = v q z
  comp {p : ℂ → C} {f : ℂ → ℂ} {z : ℂ} :
    HolAt p (f z) → AnalyticAt ℂ f z →
    v (p ∘ f) z = v p (f z) * deriv f z
variable (C) in
public def formSubmodule : Submodule ℂ ((ℂ → C) → ℂ → ℂ) where
  carrier := {v | FormLaws v ∧ ∀ ⦃p z⦄, ¬ HolAt p z → v p z = 0}
  zero_mem' :=
    ⟨⟨fun _ => analyticAt_const, fun _ _ => rfl, fun _ _ => by simp⟩, fun _ _ _ => rfl⟩
  add_mem' {v w} h k :=
    ⟨⟨fun hp => (h.1.analytic hp).add (k.1.analytic hp),
      fun hp e => congrArg₂ (· + ·) (h.1.congr hp e) (k.1.congr hp e),
      fun hp hf => by simp only [Pi.add_apply, h.1.comp hp hf, k.1.comp hp hf, add_mul]⟩,
      fun _ _ hp => by simp only [Pi.add_apply, h.2 hp, k.2 hp, add_zero]⟩
  smul_mem' c _ h :=
    ⟨⟨fun hp => analyticAt_const.mul (h.1.analytic hp),
      fun hp e => congrArg (c * ·) (h.1.congr hp e),
      fun hp hf => by simp only [Pi.smul_apply, h.1.comp hp hf, smul_eq_mul, mul_assoc]⟩,
      fun _ _ hp => by simp only [Pi.smul_apply, h.2 hp, smul_zero]⟩
public def OneForm (C : Type*) [TopologicalSpace C] [Plots C] : Type _ := formSubmodule C
deriving AddCommGroup, Module ℂ
namespace OneForm
public def eval (ω : OneForm C) : (ℂ → C) → ℂ → ℂ := ω.1
variable (ω η : OneForm C)
theorem laws : FormLaws ω.eval := ω.2.1
theorem analytic (hp : HolAt p z) : AnalyticAt ℂ (ω.eval p) z :=
  ω.laws.analytic hp
theorem congr (hp : HolAt p z) (e : p =ᶠ[𝓝 z] q) :
    ω.eval p z = ω.eval q z := ω.laws.congr hp e
theorem comp {f : ℂ → ℂ} (hp : HolAt p (f z)) (hf : AnalyticAt ℂ f z) :
    ω.eval (p ∘ f) z = ω.eval p (f z) * deriv f z :=
  ω.laws.comp hp hf
theorem eval_zero_of_not (hp : ¬ HolAt p z) : ω.eval p z = 0 := ω.2.2 hp
theorem ext (h : ∀ p z, HolAt p z → ω.eval p z = η.eval p z) : ω = η := by
  apply Subtype.ext
  funext p z
  change ω.eval p z = η.eval p z
  by_cases hp : HolAt p z
  · exact h p z hp
  · rw [ω.eval_zero_of_not hp, η.eval_zero_of_not hp]
@[simp] theorem zero_eval : (0 : OneForm C).eval p z = 0 := rfl
@[simp] theorem add_eval : (ω + η).eval p z = ω.eval p z + η.eval p z := rfl
@[simp] theorem neg_eval : (-ω).eval p z = -ω.eval p z := rfl
@[simp] theorem smul_eval (c : ℂ) : (c • ω).eval p z = c * ω.eval p z := rfl
@[simp] theorem sub_eval : (ω - η).eval p z = ω.eval p z - η.eval p z := rfl
public def evalₗ (p : ℂ → C) (z : ℂ) : OneForm C →ₗ[ℂ] ℂ where
  toFun ω := ω.eval p z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem evalₗ_apply : evalₗ p z ω = ω.eval p z := rfl
open Classical in
public def ofLaws (v : (ℂ → C) → ℂ → ℂ) (h : FormLaws v) : OneForm C :=
  ⟨fun p z => if HolAt p z then v p z else 0, ⟨{
    analytic := fun hp => (h.analytic hp).congr (hp.eventually.mono fun _ h' => (if_pos h').symm)
    congr := fun hp e => by rw [if_pos hp, if_pos (hp.congr e), h.congr hp e]
    comp := fun hp hf => by
      rw [if_pos (hp.comp (holAt_of_analyticAt hf)), if_pos hp, h.comp hp hf]
  }, fun _ _ hp => if_neg hp⟩⟩
theorem ofLaws_eval (v : (ℂ → C) → ℂ → ℂ) (h : FormLaws v) (hp : HolAt p z) :
    (ofLaws v h).eval p z = v p z := by
  classical
  exact if_pos hp
section
variable (f : C → ℂ) (hf : ∀ x, HolAt f x)
public def d (hf : ∀ x, HolAt f x) : OneForm C :=
  ofLaws (fun p => deriv (f ∘ p)) {
    analytic := fun hp => ((hf _).comp hp).analyticAt.deriv
    congr := fun _ e => (e.fun_comp f).deriv_eq
    comp := fun {_ _ z} hp hg =>
      deriv_comp z ((hf _).comp hp).analyticAt.differentiableAt hg.differentiableAt
  }
theorem d_eval (hp : HolAt p z) : (d f hf).eval p z = deriv (f ∘ p) z :=
  ofLaws_eval _ _ hp
public def mul (f : C → ℂ) (hf : ∀ x, HolAt f x) (ω : OneForm C) : OneForm C :=
  ofLaws (fun p z => f (p z) * ω.eval p z) {
    analytic := fun hp => ((hf _).comp hp).analyticAt.mul (ω.analytic hp)
    congr := fun hp e => by rw [ω.congr hp e, e.self_of_nhds]
    comp := fun hp hg => by rw [ω.comp hp hg, mul_assoc]; rfl
  }
@[simp] theorem mul_eval : (mul f hf ω).eval p z = f (p z) * ω.eval p z := by
  by_cases hp : HolAt p z
  · exact ofLaws_eval _ _ hp
  · rw [eval_zero_of_not _ hp, eval_zero_of_not _ hp, mul_zero]
public def ofFun (f g : C → ℂ) (hf : ∀ x, HolAt f x) (hg : ∀ x, HolAt g x) : OneForm C :=
  mul f hf (d g hg)
end
public def pull (f : C → D) (hf : ∀ x, HolAt f x) (ω : OneForm D) : OneForm C :=
  ofLaws (fun p => ω.eval (f ∘ p)) {
    analytic := fun hp => ω.analytic ((hf _).comp hp)
    congr := fun hp e => ω.congr ((hf _).comp hp) (e.fun_comp _)
    comp := fun hp hg => ω.comp ((hf _).comp hp) hg
  }
theorem pull_eval (f : C → D) (hf : ∀ x, HolAt f x) (ω : OneForm D) (hp : HolAt p z) :
    (pull f hf ω).eval p z = ω.eval (f ∘ p) z :=
  ofLaws_eval _ _ hp
end OneForm
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves
open OneForm Analytic KaehlerDifferential
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (ι : k →+* ℂ)
theorem analytic_eval {ι : k →+* ℂ} {p : ℂ → Sol ι A} {z} (hp : HolAt p z) (a : A) :
    AnalyticAt ℂ (fun t => p t a) z :=
  ((Sol.regAt_apply _ a).comp hp).analyticAt
section
local instance : Module k (OneForm (Sol ι A)) := Module.compHom _ ι
local instance : SMul A (OneForm (Sol ι A)) :=
  ⟨fun a => OneForm.mul _ (fun x => x.regAt_apply a)⟩
private theorem eval_smul_left (a : A) (ω : OneForm (Sol ι A)) (p z) :
    (a • ω).eval p z = p z a * ω.eval p z :=
  mul_eval ..
local instance : Module A (OneForm (Sol ι A)) where
  one_smul _ := by apply OneForm.ext; intro _ _ _; simp [eval_smul_left]
  mul_smul _ _ _ := by apply OneForm.ext; intro _ _ _; simp [eval_smul_left, mul_assoc]
  add_smul _ _ _ := by apply OneForm.ext; intro _ _ _; simp [eval_smul_left, add_mul]
  zero_smul _ := by apply OneForm.ext; intro _ _ _; simp [eval_smul_left]
  smul_add _ _ _ := by apply OneForm.ext; intro _ _ _; simp [eval_smul_left, mul_add]
  smul_zero _ := by apply OneForm.ext; intro _ _ _; simp [eval_smul_left]
local instance : IsScalarTower k A (OneForm (Sol ι A)) :=
  .of_algebraMap_smul fun r ω => by
    change _ = ι r • ω
    apply OneForm.ext; intro _ _ _
    simp [eval_smul_left]
public def oneFormDerivation : Derivation k A (OneForm (Sol ι A)) where
  toFun a := d _ (fun x => x.regAt_apply a)
  map_add' a b := by
    apply OneForm.ext; intro p z hp
    simp only [add_eval, d_eval _ _ hp, Function.comp_def, map_add]
    exact deriv_fun_add (analytic_eval hp a).differentiableAt (analytic_eval hp b).differentiableAt
  map_smul' r a := by
    change _ = ι r • d _ _
    apply OneForm.ext; intro p z hp
    simp only [smul_eval, d_eval _ _ hp, Function.comp_def, Sol.map_smul]
    exact deriv_const_mul _ (analytic_eval hp a).differentiableAt
  map_one_eq_zero' := by
    apply OneForm.ext; intro p z hp
    simp [d_eval _ _ hp, Function.comp_def]
  leibniz' a b := by
    apply OneForm.ext; intro p z hp
    simp only [add_eval, LinearMap.coe_mk, AddHom.coe_mk, eval_smul_left, d_eval _ _ hp,
      Function.comp_def, map_mul]
    rw [deriv_fun_mul (analytic_eval hp a).differentiableAt (analytic_eval hp b).differentiableAt,
      add_comm, mul_comm _ (p z b)]
public def oneForm : Ω[A⁄k] →ₛₗ[ι] OneForm (Sol ι A) where
  toFun := (oneFormDerivation ι).liftKaehlerDifferential
  map_add' := map_add _
  map_smul' r := ((oneFormDerivation ι).liftKaehlerDifferential.restrictScalars k).map_smul r
theorem oneForm_D (a : A) :
    oneForm ι (D k A a) = d _ (fun x => x.regAt_apply a) :=
  (oneFormDerivation ι).liftKaehlerDifferential_comp_D a
theorem oneForm_smul (a : A) (ω : Ω[A⁄k]) :
    oneForm ι (a • ω) = OneForm.mul _ (fun x => x.regAt_apply a) (oneForm ι ω) :=
  (oneFormDerivation ι).liftKaehlerDifferential.map_smul a ω
end
theorem oneForm_eval_D {p : ℂ → Sol ι A} {z : ℂ} (hp : HolAt p z) (a : A) :
    (oneForm ι (D k A a)).eval p z = deriv (fun t => p t a) z := by
  rw [oneForm_D, d_eval _ _ hp]
  rfl
theorem oneForm_eval_smul (a : A) (ω : Ω[A⁄k]) (p z) :
    (oneForm ι (a • ω)).eval p z = p z a * (oneForm ι ω).eval p z := by
  rw [oneForm_smul, OneForm.mul_eval]
theorem differential_induction {motive : Ω[A⁄k] → Prop}
    (d : ∀ a, motive (D k A a))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul : ∀ (a : A) b, motive b → motive (a • b)) (ω : Ω[A⁄k]) :
    motive ω := by
  have h : ω ∈ Submodule.span A (Set.range (D k A)) := by
    rw [span_range_derivation]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a, rfl⟩ := h; exact d a
  | zero => simpa using d 0
  | add _ _ _ _ h₁ h₂ => exact add _ _ h₁ h₂
  | smul _ _ _ h => exact smul _ _ h
theorem oneForm_map {L B : Type*} [CommRing L] [CommRing B]
    [Algebra L B] [Algebra A B] [Algebra k L] [Algebra k B]
    [IsScalarTower k A B] [IsScalarTower k L B] [SMulCommClass L A B]
    (κ : L →+* ℂ)
    (f : Sol κ B → Sol ι A) (hf : ∀ x, HolAt f x)
    (hf' : ∀ x a, f x a = x (algebraMap A B a)) (ω : Ω[A⁄k]) :
    oneForm κ (KaehlerDifferential.map k L A B ω) = pull f hf (oneForm ι ω) := by
  apply OneForm.ext; intro p z hp
  rw [pull_eval _ _ _ hp]
  induction ω using differential_induction with
  | d a =>
    rw [map_D, oneForm_eval_D _ hp, oneForm_eval_D _ ((hf _).comp hp)]
    simp only [Function.comp_apply, hf']
  | add _ _ h₁ h₂ => simp only [map_add, add_eval, h₁, h₂]
  | smul a ω h =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul B a, oneForm_eval_smul, oneForm_eval_smul, h]
    simp only [Function.comp_apply, hf']
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.PathDeriv ===
section
section
noncomputable section
open Set Topology Filter
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic
variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
  {x y z : C}
public abbrev PathFn (x : C) (A : Type*) := ∀ ⦃y : C⦄, πpath x y → A
variable {A B : Type*} {F : PathFn x A} {g : C → A} {γ : πpath x y}
public def Continues (F : PathFn x A) (γ : πpath x y) (g : C → A) : Prop :=
  ∃ U ∈ 𝓝 y, ∀ ⦃z : C⦄ (p : Path y z), (∀ t, p t ∈ U) → F (γ.trans (.mk p)) = g z
namespace Continues
theorem self (h : Continues F γ g) : g y = F γ := by
  obtain ⟨U, hU, h⟩ := h
  have := (h (Path.refl y) (fun _ => mem_of_mem_nhds hU)).symm
  simpa using this
theorem congr (h : Continues F γ g) {g' : C → A} (e : g =ᶠ[𝓝 y] g') :
    Continues F γ g' := by
  obtain ⟨U, hU, h⟩ := h
  refine ⟨_, inter_mem hU e, fun z p hp =>
    (h p (fun t => (hp t).1)).trans ?_⟩
  simpa using (hp 1).2
theorem comp (h : Continues F γ g) (f : A → B) :
    Continues (fun _ δ => f (F δ)) γ (fun x => f (g x)) := by
  obtain ⟨U, hU, h⟩ := h
  exact ⟨U, hU, fun _ p hp => congrArg f (h p hp)⟩
theorem comp₂ {E : Type*} {F' : PathFn x B} {g' : C → B}
    (h : Continues F γ g) (h' : Continues F' γ g') (f : A → B → E) :
    Continues (fun _ δ => f (F δ) (F' δ)) γ (fun x => f (g x) (g' x)) := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨V, hV, h'⟩ := h'
  exact ⟨U ∩ V, inter_mem hU hV, fun _ p hp =>
    congrArg₂ f (h p (fun t => (hp t).1)) (h' p (fun t => (hp t).2))⟩
theorem unique [LocallyPathConnectedSpace C] {g' : C → A}
    (h : Continues F γ g) (h' : Continues F γ g') :
    g =ᶠ[𝓝 y] g' := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨V, hV, h'⟩ := h'
  filter_upwards [pathComponentIn_mem_nhds (inter_mem hU hV)] with z hz
  obtain ⟨p, hp⟩ := hz
  exact (h p (fun t => (hp t).1)).symm.trans (h' p (fun t => (hp t).2))
theorem propagate (h : Continues F γ g) :
    ∃ U ∈ 𝓝 y, ∀ ⦃z⦄ (p : Path y z), (∀ t, p t ∈ U) →
      Continues F (γ.trans (.mk p)) g := by
  obtain ⟨V, hV, h⟩ := h
  obtain ⟨U, hUV, hU, hy⟩ := mem_nhds_iff.mp hV
  refine ⟨U, hU.mem_nhds hy, fun z p hp =>
    ⟨U, hU.mem_nhds (by simpa using hp 1), fun t q hq => ?_⟩⟩
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
  apply h
  rw [← range_subset_iff, Path.trans_range]
  exact union_subset (range_subset_iff.mpr hp) (range_subset_iff.mpr hq) |>.trans hUV
theorem exists_eventually [LocallyPathConnectedSpace C] (h : Continues F γ g) :
    ∀ᶠ z in 𝓝 y, ∃ δ : πpath y z, Continues F (γ.trans δ) g := by
  obtain ⟨U, hU, hu⟩ := h.propagate
  filter_upwards [pathComponentIn_mem_nhds hU] with z hz
  obtain ⟨p, hp⟩ := hz
  exact ⟨_, hu p hp⟩
end Continues
section
variable {T : Type*} [TopologicalSpace T] {p : T → C} {q : ∀ t, πpath x (p t)} {t : T}
public def BranchAt (p : T → C) (q : ∀ t, πpath x (p t)) (t : T) : Prop :=
  ∀ U ∈ 𝓝 (p t), ∀ᶠ s in 𝓝 t, ∃ r : Path (p t) (p s),
    (∀ u, r u ∈ U) ∧ q s = (q t).trans (.mk r)
theorem Continues.branch (h : Continues F (q t) g) (hq : BranchAt p q t) :
    ∀ᶠ s in 𝓝 t, F (q s) = g (p s) := by
  obtain ⟨U, hU, hu⟩ := h
  filter_upwards [hq U hU] with s hs
  obtain ⟨r, hr, eq⟩ := hs
  rw [eq, hu r hr]
theorem BranchAt.comp {S : Type*} [TopologicalSpace S] {f : S → T} {s}
    (hq : BranchAt p q (f s)) (hf : ContinuousAt f s) :
    BranchAt (p ∘ f) (fun s => q (f s)) s :=
  fun U hU => hf.tendsto.eventually (hq U hU)
theorem BranchAt.trans (hq : BranchAt p q t) (γ : πpath y x) :
    BranchAt p (fun t => γ.trans (q t)) t := by
  intro U hU
  filter_upwards [hq U hU] with s hs
  obtain ⟨r, hr, e⟩ := hs
  exact ⟨r, hr, by rw [e, Path.Homotopic.Quotient.trans_assoc]⟩
end
open unitInterval
theorem branchAt_subpath (p : Path x y) (a t : I) :
    BranchAt p (fun s => .mk (p.subpath a s)) t := by
  intro U hU
  have hc : Continuous (fun z : I × I => p.subpath t z.1 z.2) :=
    p.subpath_continuous_family.comp (continuous_const.prodMk continuous_id)
  have h : ∀ᶠ s in 𝓝 t, ∀ u ∈ (univ : Set I), p.subpath t s u ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      (hc.tendsto (t, u)).eventually (by simpa [Path.subpath_self] using hU)
  filter_upwards [h] with s hs
  refine ⟨p.subpath t s, fun u => hs u trivial, ?_⟩
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact (Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩).symm
theorem full_subpath_induction {motive : ∀ {x y : C}, Path x y → Prop}
    (h : ∀ ⦃x y⦄ (p : Path x y), motive (p.subpath 0 1)) (p : Path x y) : motive p := by
  have step : ∀ {a b} (hx : a = x) (hy : b = y), motive (p.cast hx hy) → motive p := by
    rintro _ _ rfl rfl; exact id
  have := h p
  rw [Path.subpath_zero_one] at this
  exact step _ _ this
theorem PathFn.constant
    (h : ∀ ⦃y⦄ (γ : πpath x y), Continues F γ (fun _ => F γ)) :
    F γ = F (.refl x) := by
  induction γ using Path.Homotopic.Quotient.ind with
  | _ p =>
    induction p using full_subpath_induction with
    | _ p =>
      have hl : IsLocallyConstant (fun t => F (.mk (p.subpath 0 t))) :=
        (IsLocallyConstant.iff_eventually_eq _).mpr fun t =>
          (h _).branch (branchAt_subpath p 0 t)
      simpa [Path.subpath_self] using hl.apply_eq_of_preconnectedSpace 1 0
variable [Plots C]
public def HasPathDerivAt (F : PathFn x ℂ) (γ : πpath x y) (ω : (ℂ → C) → ℂ → ℂ) : Prop :=
  ∃ g, Continues F γ g ∧ ∀ ⦃p z⦄, p z = y → HolAt p z →
    HasDerivAt (fun t => g (p t)) (ω p z) z
namespace HasPathDerivAt
variable {F G : PathFn x ℂ} {ω η : (ℂ → C) → ℂ → ℂ}
protected theorem congr (h : HasPathDerivAt F γ ω)
    (he : ∀ p z, p z = y → HolAt p z → ω p z = η p z) : HasPathDerivAt F γ η := by
  obtain ⟨g, hg, d⟩ := h
  exact ⟨g, hg, fun p z e hp => he p z e hp ▸ d e hp⟩
protected theorem const (γ : πpath x y) (c : ℂ) :
    HasPathDerivAt (fun _ _ => c) γ (fun _ _ => 0) :=
  ⟨fun _ => c, ⟨_, univ_mem, fun _ _ _ => rfl⟩, fun _ _ _ _ => hasDerivAt_const ..⟩
protected theorem add (h : HasPathDerivAt F γ ω) (k : HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ + G δ) γ (fun p z => ω p z + η p z) := by
  obtain ⟨g, hg, dg⟩ := h
  obtain ⟨f, hf, df⟩ := k
  exact ⟨_, hg.comp₂ hf (· + ·), fun _ _ e hp => (dg e hp).add (df e hp)⟩
protected theorem sub (h : HasPathDerivAt F γ ω) (k : HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ - G δ) γ (fun p z => ω p z - η p z) := by
  obtain ⟨g, hg, dg⟩ := h
  obtain ⟨f, hf, df⟩ := k
  exact ⟨_, hg.comp₂ hf (· - ·), fun _ _ e hp => (dg e hp).sub (df e hp)⟩
protected theorem mul (h : HasPathDerivAt F γ ω) (k : HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ * G δ) γ (fun p z => ω p z * G γ + F γ * η p z) := by
  obtain ⟨g, hg, dg⟩ := h
  obtain ⟨f, hf, df⟩ := k
  refine ⟨_, hg.comp₂ hf (· * ·), fun p z e hp => ?_⟩
  simpa only [e, hf.self, hg.self] using! (dg e hp).mul (df e hp)
protected theorem mul_const (h : HasPathDerivAt F γ ω) (c : ℂ) :
    HasPathDerivAt (fun _ δ => F δ * c) γ (fun p z => ω p z * c) := by
  simpa using h.mul (.const γ c)
protected theorem const_mul (h : HasPathDerivAt F γ ω) (c : ℂ) :
    HasPathDerivAt (fun _ δ => c * F δ) γ (fun p z => c * ω p z) := by
  simpa using (HasPathDerivAt.const γ c).mul h
protected theorem sum {ι : Type*} {F : ι → PathFn x ℂ} {ω : ι → (ℂ → C) → ℂ → ℂ}
    {s : Finset ι} (h : ∀ i ∈ s, HasPathDerivAt (F i) γ (ω i)) :
    HasPathDerivAt (fun _ δ => ∑ i ∈ s, F i δ) γ (fun p z => ∑ i ∈ s, ω i p z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .const ..
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))
theorem deriv [LocallyPathConnectedSpace C] (h : HasPathDerivAt F γ ω)
    {g : C → ℂ} (hg : Continues F γ g)
    {p : ℂ → C} {t} (hp : HolAt p t) (e : p t = y) :
    HasDerivAt (fun u => g (p u)) (ω p t) t := by
  obtain ⟨f, hf, df⟩ := h
  apply (df e hp).congr_of_eventuallyEq
  exact hp.continuousAt.tendsto.eventually (e ▸ hg.unique hf)
theorem branch {p : ℂ → C} {q : ∀ t, πpath x (p t)} {t : ℂ}
    (h : HasPathDerivAt F (q t) ω) (hp : HolAt p t) (hq : BranchAt p q t) :
    HasDerivAt (fun u => F (q u)) (ω p t) t := by
  obtain ⟨g, hg, d⟩ := h
  exact (d rfl hp).congr_of_eventuallyEq (hg.branch hq)
theorem along {δ : πpath y z} (h : HasPathDerivAt F (γ.trans δ) ω) :
    HasPathDerivAt (fun _ p => F (γ.trans p)) δ ω := by
  obtain ⟨g, ⟨U, hU, c⟩, d⟩ := h
  exact ⟨g, ⟨U, hU, fun _ p hp => by
    beta_reduce
    rw [← Path.Homotopic.Quotient.trans_assoc, c p hp]⟩, d⟩
theorem map [Plots D] {f : C(C, D)} {F : PathFn (f x) ℂ} {ω : (ℂ → D) → ℂ → ℂ}
    (h : HasPathDerivAt F (γ.map f) ω) (hf : HolAt f y) :
    HasPathDerivAt (fun _ p => F (p.map f)) γ (fun p => ω (f ∘ p)) := by
  obtain ⟨g, ⟨U, hU, c⟩, d⟩ := h
  refine ⟨g ∘ f, ⟨_, hf.continuousAt hU, fun _ p hp => ?_⟩, ?_⟩
  · beta_reduce
    have eq : (γ.trans (.mk p)).map f =
        (γ.map f).trans (.mk (p.map f.continuous)) := by
      clear c
      induction γ using Path.Homotopic.Quotient.ind with
      | _ _ =>
        rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
          Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map]
    rw [eq]
    exact c _ hp
  · rintro p t rfl hp
    exact d (p := f ∘ p) rfl (hf.comp hp)
end HasPathDerivAt
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.LocalSolve ===
section
section
noncomputable section
open Set Topology
namespace OAI.NumberTheory.Transcendence.Curves
namespace LocalSolve
variable {X : Type*} {S : X → Type*}
public structure IsDomain (ok : (∀ x, S x) → X → Prop) (U : Set X) : Prop where
  existence : ∀ x ∈ U, ∀ s : S x, ∃ f, (∀ y ∈ U, ok f y) ∧ f x = s
  uniqueness : ∀ {f g}, (∀ y ∈ U, ok f y) → (∀ y ∈ U, ok g y) →
    ∀ x ∈ U, f x = g x → ∀ y ∈ U, f y = g y
end LocalSolve
public structure LocalSolve (X : Type*) [TopologicalSpace X] (S : X → Type*) where
  ok : (∀ x, S x) → X → Prop
  domains : ∀ x U, IsOpen U → x ∈ U →
    ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ LocalSolve.IsDomain ok V
namespace LocalSolve
variable {X : Type*} [TopologicalSpace X] {S : X → Type*}
  (P : LocalSolve X S) {x y z : X} {U V : Set X} {f g : (x : X) → S x}
theorem eventually_eq (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) (hg : ∀ y ∈ U, P.ok g y)
    (hx : x ∈ U) (he : f x = g x) : ∀ᶠ y in 𝓝 x, f y = g y := by
  obtain ⟨V, hxV, hV, hVU, h⟩ := P.domains x U hU hx
  exact Filter.eventually_of_mem (hV.mem_nhds hxV)
    (h.uniqueness (fun y hy => hf y (hVU hy)) (fun y hy => hg y (hVU hy)) x hxV he)
public structure Space (P : LocalSolve X S) where
  base : X
  val : S base
public def proj : P.Space → X := Space.base
public def graph (f : ∀ x, S x) (x : X) : P.Space := ⟨x, f x⟩
public instance : TopologicalSpace P.Space where
  IsOpen W := ∀ (U : Set X), IsOpen U → ∀ f, (∀ y ∈ U, P.ok f y) →
    ∀ x ∈ U, P.graph f x ∈ W → ∀ᶠ y in 𝓝 x, P.graph f y ∈ W
  isOpen_univ := by simp
  isOpen_inter _ _ hw hw' _ hu _ hf _ hx h :=
    (hw _ hu _ hf _ hx h.1).and (hw' _ hu _ hf _ hx h.2)
  isOpen_sUnion _ h _ hu _ hf _ hx := by
    rintro ⟨s, hs, hxs⟩
    exact (h s hs _ hu _ hf _ hx hxs).mono fun _ hh => ⟨s, hs, hh⟩
theorem proj_continuous : Continuous P.proj := by
  apply continuous_def.2
  intro W hW U _ f _ x _ hx
  exact hW.mem_nhds hx
theorem graph_continuous (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) :
    ContinuousOn (P.graph f) U := by
  rw [hU.continuousOn_iff]
  intro x hx
  rw [continuousAt_def]
  intro W hW
  obtain ⟨V, hVW, hV, hxV⟩ := mem_nhds_iff.mp hW
  exact (hV U hU f hf x hx hxV).mono fun _ hh => hVW hh
theorem graph_open (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) :
    IsOpen (P.graph f '' U) := by
  rintro V hV g hg x hx ⟨y, hy, h⟩
  have e : y = x := congrArg P.proj h
  subst y
  have hxfg : f x = g x := by simpa [graph] using h
  have he := P.eventually_eq (hU.inter hV)
    (fun y hy => hf y hy.1) (fun y hy => hg y hy.2) ⟨hy, hx⟩ hxfg
  filter_upwards [hU.mem_nhds hy, he] with y hy hef
  exact ⟨y, hy, by simp [graph, hef]⟩
theorem graph_isOpenMap (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) :
    IsOpenMap (fun x : U => P.graph f x) := by
  intro V hV
  rw [← image_image]
  exact P.graph_open (hU.isOpenMap_subtype_val V hV)
    (by rintro _ ⟨x, _, rfl⟩; exact hf x x.property)
private lemma isOpenMap_pair {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (h : A × B → C) (hh : ∀ b, IsOpenMap fun a => h (a, b)) :
    IsOpenMap h := by
  intro U hU
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨⟨a, b⟩, ha, rfl⟩
  have hopen : IsOpen ((fun a => h (a, b)) '' ((fun a => (a, b)) ⁻¹' U)) :=
    hh b _ (hU.preimage (continuous_id.prodMk continuous_const))
  apply Filter.mem_of_superset (hopen.mem_nhds ⟨a, ha, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨(u, b), hu, rfl⟩
theorem covering : IsCoveringMap P.proj := by
  intro x
  obtain ⟨U, hx, hU, _, h⟩ := P.domains x univ isOpen_univ (mem_univ x)
  choose f hf hinit using h.existence x hx
  let j : U × S x → P.proj ⁻¹' U :=
    fun (y, s) => ⟨P.graph (f s) y, y.property⟩
  have hbij : Function.Bijective j := by
    constructor
    · rintro ⟨y, s⟩ ⟨z, t⟩ he
      have eq : y = z := Subtype.ext (congrArg (P.proj ∘ Subtype.val) he)
      subst z
      have eq : f s y = f t y := by simpa [j, graph] using he
      have eq := h.uniqueness (hf s) (hf t) y y.property eq x hx
      simpa [hinit] using eq
    · rintro ⟨⟨y, t⟩, hy⟩
      obtain ⟨g, hg, hgy⟩ := h.existence y hy t
      refine ⟨(⟨y, hy⟩, g x), Subtype.ext ?_⟩
      change P.graph (f (g x)) y = _
      have eq := h.uniqueness (hf (g x)) hg x hx (hinit _) y hy
      simp [graph, eq, hgy]
  let : TopologicalSpace (S x) := ⊥
  have : DiscreteTopology (S x) := ⟨rfl⟩
  have hc : Continuous j := continuous_prod_of_discrete_right.2 fun s =>
    (P.graph_continuous hU (hf s)).domRestrict.subtype_mk _
  have ho : IsOpenMap j := isOpenMap_pair _ fun s =>
    (P.graph_isOpenMap hU (hf s)).subtype_mk _
  let e := (Equiv.ofBijective j hbij).toHomeomorphOfContinuousOpen hc ho
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := S x)
  refine ⟨inferInstance, U, hx, hU, hU.preimage P.proj_continuous, e.symm, ?_⟩
  intro t
  obtain ⟨a, rfl⟩ := e.surjective t
  rw [e.symm_apply_apply]
  rfl
public def fiber (x : X) : S x ≃ P.proj ⁻¹' {x} :=
  Equiv.ofBijective (fun s => ⟨⟨x, s⟩, rfl⟩) <| by
    constructor
    · intro a b he
      have h := congrArg Subtype.val he
      exact eq_of_heq (Space.mk.inj h).2
    · rintro ⟨⟨y, s⟩, hy⟩
      change y = x at hy
      subst y
      exact ⟨s, rfl⟩
public def transport (p : Path.Homotopic.Quotient x y) : S x ≃ S y :=
  (P.fiber x).trans ((Equiv.ofBijective _ (P.covering.monodromy_bijective p)).trans
    (P.fiber y).symm)
theorem fiber_transport (p : Path.Homotopic.Quotient x y) (s : S x) :
    P.fiber y (P.transport p s) = P.covering.monodromy p (P.fiber x s) := by simp [transport]
@[simp]
theorem transport_refl (x : X) (s : S x) :
    P.transport (.refl x) s = s := (P.fiber x).injective <| by
  rw [P.fiber_transport, P.covering.monodromy_refl, id_eq]
theorem transport_trans (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) (s : S x) :
    P.transport (p.trans q) s = P.transport q (P.transport p s) :=
  (P.fiber z).injective <| by
    rw [P.fiber_transport, P.covering.monodromy_trans_apply, P.fiber_transport, P.fiber_transport]
theorem transport_solution (p : Path x y) (hU : IsOpen U) (hp : ∀ t, p t ∈ U)
    (hf : ∀ y ∈ U, P.ok f y) : P.transport (.mk p) (f x) = f y := by
  let q : Path (P.graph f x) (P.graph f y) :=
    p.map' <| (P.graph_continuous hU hf).mono (by rintro _ ⟨t, rfl⟩; exact hp t)
  apply (P.fiber y).injective
  rw [P.fiber_transport]
  apply P.covering.monodromy_eq_of_map_eq (.mk q)
  erw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  rfl
end LocalSolve
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Analytic.Chart ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Set Topology Filter
open scoped ContDiff
public structure RegChart (k : Reg) (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] extends OpenPartialHomeomorph X Y where
  regOn : RegOn k toOpenPartialHomeomorph source
  regOn_symm : RegOn k toOpenPartialHomeomorph.symm target
public abbrev Chart (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] := RegChart .hol X Y
variable {k l : Reg}
  {X Y Z W : Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]
  {x : X} {y : Y}
namespace RegChart
variable (e : RegChart k X Y)
public def coeFn : X → Y := e.toOpenPartialHomeomorph
public instance : CoeFun (RegChart k X Y) fun _ => X → Y := ⟨coeFn⟩
protected def symm : RegChart k Y X :=
  ⟨e.toOpenPartialHomeomorph.symm, e.regOn_symm, e.regOn⟩
@[simp] lemma symm_symm : e.symm.symm = e := rfl
@[simp] lemma symm_source : e.symm.source = e.target := rfl
@[simp] lemma symm_target : e.symm.target = e.source := rfl
@[simp] lemma coe_toOpenPartialHomeomorph : ⇑e.toOpenPartialHomeomorph = e := rfl
@[simp] lemma coe_toOpenPartialHomeomorph_symm : ⇑e.toOpenPartialHomeomorph.symm = e.symm := rfl
@[simp] lemma map_source (hx : x ∈ e.source) : e x ∈ e.target := e.map_source' hx
@[simp] lemma map_target (hy : y ∈ e.target) : e.symm y ∈ e.source := e.map_target' hy
@[simp] lemma left_inv (hx : x ∈ e.source) : e.symm (e x) = x := e.left_inv' hx
@[simp] lemma right_inv (hy : y ∈ e.target) : e (e.symm y) = y := e.right_inv' hy
lemma eventually_left_inv (hx : x ∈ e.source) : ∀ᶠ z in 𝓝 x, e.symm (e z) = z :=
  (e.open_source.eventually_mem hx).mono fun _ hz => e.left_inv hz
lemma eventually_right_inv (hy : y ∈ e.target) : ∀ᶠ z in 𝓝 y, e (e.symm z) = z :=
  e.symm.eventually_left_inv hy
lemma regAt (hx : x ∈ e.source) : RegAt k (fun x => e x) x := e.regOn hx
lemma symm_regAt (hy : y ∈ e.target) : RegAt k (fun y => e.symm y) y :=
  e.symm.regAt hy
lemma smoothAt (hx : x ∈ e.source) : SmoothAt e x := (e.regAt hx).smoothAt
protected lemma continuousAt (hx : x ∈ e.source) : ContinuousAt e x :=
  (e.regAt hx).continuousAt
lemma map_nhds_eq (hx : x ∈ e.source) : Filter.map e (𝓝 x) = 𝓝 (e x) :=
  e.toOpenPartialHomeomorph.map_nhds_eq hx
lemma regAt_comp_iff (le : l ≤ k) (hx : x ∈ e.source) {g : Y → Z} :
    RegAt l (g ∘ e) x ↔ RegAt l g (e x) := by
  refine ⟨fun h => ?_, fun h => h.comp ((e.regAt hx).mono le)⟩
  have he := e.map_source hx
  have h' : RegAt l (g ∘ e) (e.symm (e x)) := (e.left_inv hx).symm ▸ h
  exact (h'.comp ((e.symm_regAt he).mono le)).congr
    ((e.eventually_right_inv he).mono fun _ hy => congrArg g hy)
lemma regAt_postcomp_iff (le : l ≤ k) {f : Z → X} {z : Z}
    (h : ∀ᶠ w in 𝓝 z, f w ∈ e.source) :
    RegAt l (e ∘ f) z ↔ RegAt l f z :=
  ⟨fun hf => (((e.symm_regAt (e.map_source h.self_of_nhds)).mono le).comp (f := e ∘ f) hf).congr
      (h.mono fun _ hw => e.left_inv hw),
    fun hf => ((e.regAt h.self_of_nhds).mono le).comp hf⟩
public def ofLE (le : l ≤ k) : RegChart l X Y :=
  ⟨e.toOpenPartialHomeomorph, e.regOn.of_le le, e.regOn_symm.of_le le⟩
@[simp] lemma ofLE_source (le : l ≤ k) : (e.ofLE le).source = e.source := rfl
@[simp] lemma ofLE_target (le : l ≤ k) : (e.ofLE le).target = e.target := rfl
@[simp] lemma coe_ofLE (le : l ≤ k) : ⇑(e.ofLE le) = e := rfl
@[simp] lemma coe_ofLE_symm (le : l ≤ k) : ⇑(e.ofLE le).symm = e.symm := rfl
section
variable (k X)
protected def refl : RegChart k X X :=
  ⟨.refl _, regOn_id, regOn_id⟩
@[simp] lemma refl_source : (RegChart.refl k X).source = univ := rfl
@[simp] lemma refl_target : (RegChart.refl k X).target = univ := rfl
@[simp] lemma refl_symm : (RegChart.refl k X).symm = RegChart.refl k X := rfl
@[simp] lemma coe_refl : ⇑(RegChart.refl k X) = id := rfl
end
section
variable (e' : RegChart k Y Z)
protected def trans : RegChart k X Z where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.trans e'.toOpenPartialHomeomorph
  regOn := by
    rw [OpenPartialHomeomorph.trans_source]
    exact fun _ hx => (e'.regAt hx.2).comp (e.regAt hx.1)
  regOn_symm := by
    rw [OpenPartialHomeomorph.trans_target]
    exact fun _ hz => (e.symm_regAt hz.2).comp (e'.symm_regAt hz.1)
@[simp] lemma trans_source : (e.trans e').source = e.source ∩ e ⁻¹' e'.source :=
  OpenPartialHomeomorph.trans_source _ _
@[simp] lemma trans_target : (e.trans e').target = e'.target ∩ e'.symm ⁻¹' e.target :=
  OpenPartialHomeomorph.trans_target _ _
@[simp] lemma coe_trans : ⇑(e.trans e') = e' ∘ e := rfl
@[simp] lemma coe_trans_symm : ⇑(e.trans e').symm = e.symm ∘ e'.symm := rfl
end
section
variable (s : Set X)
protected def restr : RegChart k X Y where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.restr s
  regOn := by
    rw [OpenPartialHomeomorph.restr_source]
    exact e.regOn.mono inter_subset_left
  regOn_symm := by
    rw [OpenPartialHomeomorph.restr_target]
    exact e.regOn_symm.mono inter_subset_left
@[simp] lemma restr_source : (e.restr s).source = e.source ∩ interior s :=
  OpenPartialHomeomorph.restr_source _ _
@[simp] lemma restr_target : (e.restr s).target = e.target ∩ e.symm ⁻¹' interior s :=
  OpenPartialHomeomorph.restr_target _ _
@[simp] lemma coe_restr : ⇑(e.restr s) = e := rfl
@[simp] lemma coe_restr_symm : ⇑(e.restr s).symm = e.symm := rfl
end
section
variable (e' : RegChart k Z W)
protected def prod : RegChart k (X × Z) (Y × W) where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.prod e'.toOpenPartialHomeomorph
  regOn _ h := ((e.regAt h.1).comp regAt_fst).prodMk ((e'.regAt h.2).comp regAt_snd)
  regOn_symm _ h := ((e.symm_regAt h.1).comp regAt_fst).prodMk ((e'.symm_regAt h.2).comp regAt_snd)
@[simp] lemma prod_source : (e.prod e').source = e.source ×ˢ e'.source := rfl
@[simp] lemma prod_target : (e.prod e').target = e.target ×ˢ e'.target := rfl
@[simp] lemma prod_apply (x : X × Z) : e.prod e' x = (e x.1, e' x.2) := rfl
@[simp] lemma prod_symm_apply (y : Y × W) :
    (e.prod e').symm y = (e.symm y.1, e'.symm y.2) := rfl
end
section
variable (h : X ≃ₜ Y) (h₁ : ∀ x, RegAt k h x) (h₂ : ∀ y, RegAt k h.symm y)
public def ofHomeomorph : RegChart k X Y :=
  ⟨h.toOpenPartialHomeomorph, fun _ _ => h₁ _, fun _ _ => h₂ _⟩
@[simp] lemma ofHomeomorph_source : (ofHomeomorph h h₁ h₂).source = univ := rfl
@[simp] lemma ofHomeomorph_target : (ofHomeomorph h h₁ h₂).target = univ := rfl
@[simp] lemma coe_ofHomeomorph : ⇑(ofHomeomorph h h₁ h₂) = h := rfl
@[simp] lemma coe_ofHomeomorph_symm : ⇑(ofHomeomorph h h₁ h₂).symm = h.symm := rfl
end
end RegChart
section
variable (e : PartialEquiv X Y) (hs : IsOpen e.source) (ht : IsOpen e.target)
  (hf : RegOn k e e.source) (hg : RegOn k e.symm e.target)
public def RegChart.ofPartialEquiv : RegChart k X Y where
  toPartialEquiv := e
  continuousOn_toFun := hf.continuousOn
  continuousOn_invFun := hg.continuousOn
  open_source := hs
  open_target := ht
  regOn := hf
  regOn_symm := hg
end
section
variable (s : Set X) (hs : s.Nonempty)
public def Chart.subtype : Chart s X := by
  classical
  let g : X → s := fun x => if h : x ∈ s then ⟨x,h⟩ else ⟨_,hs.some_mem⟩
  have hg : ∀ x ∈ interior s, (g x : X) = x :=
    fun x hx => by simp [g, interior_subset hx]
  let e : PartialEquiv s X := {
    toFun := Subtype.val
    invFun := g
    source := Subtype.val ⁻¹' interior s
    target := interior s
    map_source' := fun _ hx => hx
    map_target' := fun x hx => show (g x : X) ∈ interior s by rwa [hg x hx]
    left_inv' := fun _ hx => Subtype.ext (hg _ hx)
    right_inv' := fun _ hx => hg _ hx
  }
  exact RegChart.ofPartialEquiv e (isOpen_interior.preimage continuous_subtype_val)
    isOpen_interior (fun _ _ => regAt_subtype_val)
    (fun _ hx => regAt_subtype.mpr <| regAt_id.congr
      ((isOpen_interior.eventually_mem hx).mono fun _ hy => (hg _ hy).symm))
@[simp] lemma Chart.subtype_source : (Chart.subtype s hs).source = Subtype.val ⁻¹' interior s :=
  rfl
@[simp] lemma Chart.subtype_target : (Chart.subtype s hs).target = interior s := rfl
@[simp] lemma Chart.coe_subtype : ⇑(Chart.subtype s hs) = Subtype.val := rfl
end
lemma regAt_restrict {s : Set X} {x : s} (hs : s ∈ 𝓝 (x : X)) {f : X → Y} :
    RegAt k (s.domRestrict f) x ↔ RegAt k f (x : X) :=
  (Chart.subtype s ⟨_,x.2⟩).regAt_comp_iff (g := f) (x := x) (Reg.le_hol k)
    (mem_interior_iff_mem_nhds.mpr hs)
namespace Plots
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (e : ∀ i, OpenPartialHomeomorph A (T i))
public def ofAtlas : Plots A :=
  initial (fun i => e i) (fun i => (e i).source)
public def chartOfAtlas
    (h : ∀ i j, RegOn k ((e j) ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' (e j).source))
    (i : I) : letI := ofAtlas e; RegChart k A (T i) := by
  letI := ofAtlas e
  refine ⟨e i, ?_, ?_⟩
  · exact regOn_initial (fun j => e j) (fun j => (e j).source) i
      (e i).open_source (e i).continuousOn
  · intro y hy
    exact regAt_initial (fun j => e j) (fun j => (e j).source)
      (((e i).open_target.eventually_mem hy).mono fun _ hz =>
        ⟨(e i).symm.continuousAt hz, fun j hj => h i j ⟨hz,hj⟩⟩)
end Plots
section
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [Plots E] [Plots F]
namespace RegChart
section
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  (e : RegChart k E F) {x : E}
lemma leftInverse_fderiv (hx : x ∈ e.source)
    (hf : DifferentiableAt 𝕜 e x) (hg : DifferentiableAt 𝕜 e.symm (e x)) :
    Function.LeftInverse (fderiv 𝕜 e.symm (e x)) (fderiv 𝕜 e x) := by
  have h := (hg.hasFDerivAt.comp x hf.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq (e.eventually_left_inv hx))
  exact fun v => DFunLike.congr_fun h v
public def fderivEquivOf (hx : x ∈ e.source)
    (hf : DifferentiableAt 𝕜 e x) (hg : DifferentiableAt 𝕜 e.symm (e x)) : E ≃L[𝕜] F :=
  .equivOfInverse (fderiv 𝕜 e x) (fderiv 𝕜 e.symm (e x))
    (e.leftInverse_fderiv hx hf hg)
    (by simpa only [Function.RightInverse, symm_symm, e.left_inv hx] using
      e.symm.leftInverse_fderiv (e.map_source hx) hg (by simpa [e.left_inv hx] using hf))
end
variable [NormedSpace ℝ E] [NormedSpace ℝ F] {x : E}
section
variable [IsSmoothModel E] [IsSmoothModel F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : RegChart k E F)
public def fderivEquiv (hx : x ∈ e.source) : E ≃L[ℝ] F :=
  e.fderivEquivOf hx (e.regAt hx).differentiableAt
    (e.symm_regAt (e.map_source hx)).differentiableAt
lemma fderivEquiv_eq (hx : x ∈ e.source) :
    (e.fderivEquiv hx).toContinuousLinearMap = fderiv ℝ e x := rfl
end
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (e : Chart E F)
public def fderivEquivC (hx : x ∈ e.source) : E ≃L[ℂ] F :=
  e.fderivEquivOf hx (e.regAt hx).analyticAt.differentiableAt
    (e.symm_regAt (e.map_source hx)).analyticAt.differentiableAt
lemma fderivEquivC_eq (hx : x ∈ e.source) :
    (e.fderivEquivC hx).toContinuousLinearMap = fderiv ℂ e x := rfl
end RegChart
namespace Chart
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
  [IsHolModel E] [IsHolModel F] (L : E ≃L[ℂ] F)
public def ofCLE : Chart E F :=
  RegChart.ofHomeomorph L.toHomeomorph (fun _ => regAt_cle L) (fun _ => regAt_cle L.symm)
@[simp] lemma ofCLE_source : (ofCLE L).source = univ := rfl
@[simp] lemma ofCLE_target : (ofCLE L).target = univ := rfl
@[simp] lemma coe_ofCLE : ⇑(ofCLE L) = L := rfl
@[simp] lemma coe_ofCLE_symm : ⇑(ofCLE L).symm = L.symm := rfl
end Chart
end
public def HasDim (x : X) (n : ℕ) : Prop :=
  ∃ e : Chart X (Cn n), x ∈ e.source
public class CManifold (X : Type*) [TopologicalSpace X] [Plots X] : Prop where
  exists_dim (x : X) : ∃ n, HasDim x n
public def PureDim (X : Type*) [TopologicalSpace X] [Plots X] (n : ℕ) : Prop :=
  ∀ x : X, HasDim x n
public def cdim (x : X) : ℕ :=
  open scoped Classical in
  if h : ∃ n, HasDim x n then h.choose else 0
variable {n m : ℕ}
lemma PureDim.cManifold (h : PureDim X n) : CManifold X :=
  ⟨fun x => ⟨n, h x⟩⟩
lemma HasDim.eventually (h : HasDim x n) : ∀ᶠ z in 𝓝 x, HasDim z n := by
  obtain ⟨e,hx⟩ := h
  exact (e.open_source.eventually_mem hx).mono fun _ hz => ⟨e,hz⟩
lemma RegChart.hasDim_iff (e : Chart X Y) (hx : x ∈ e.source) :
    HasDim (e x) n ↔ HasDim x n := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨e.trans f, ?_⟩
    rw [e.trans_source]
    exact ⟨hx,hf⟩
  · rintro ⟨f,hf⟩
    refine ⟨e.symm.trans f, ?_⟩
    rw [RegChart.trans_source]
    exact ⟨e.map_source hx, mem_preimage.mpr (by rwa [e.left_inv hx])⟩
lemma HasDim.unique (hn : HasDim x n) (hm : HasDim x m) : n = m := by
  obtain ⟨e,hx⟩ := hn
  obtain ⟨f,hf⟩ := (e.hasDim_iff hx).mpr hm
  simpa only [Cn, Module.finrank_pi, Fintype.card_fin] using
    (f.fderivEquivC hf).toLinearEquiv.finrank_eq
lemma HasDim.cdim_eq (h : HasDim x n) : cdim x = n := by
  have he : ∃ n, HasDim x n := ⟨n,h⟩
  rw [cdim, dif_pos he]
  exact he.choose_spec.unique h
lemma hasDim_cdim [CManifold X] (x : X) : HasDim x (cdim x) := by
  obtain ⟨n,hn⟩ := CManifold.exists_dim x
  rwa [hn.cdim_eq]
lemma cdim_eventually [CManifold X] (x : X) : ∀ᶠ z in 𝓝 x, cdim z = cdim x :=
  (hasDim_cdim x).eventually.mono fun _ hz => hz.cdim_eq
lemma hasDim_iff [CManifold X] : HasDim x n ↔ cdim x = n :=
  ⟨HasDim.cdim_eq, fun h => h ▸ hasDim_cdim x⟩
section Model
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [Plots E] [IsHolModel E] [FiniteDimensional ℂ E]
lemma pureDim_model : PureDim E (Module.finrank ℂ E) :=
  fun x => ⟨Chart.ofCLE (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv, mem_univ x⟩
public instance (priority := 100) : CManifold E :=
  (pureDim_model E).cManifold
lemma cdim_model (x : E) : cdim x = Module.finrank ℂ E := (pureDim_model E x).cdim_eq
end Model
lemma pureDim_cn (n : ℕ) : PureDim (Cn n) n :=
  fun x => ⟨RegChart.refl _ _, mem_univ x⟩
lemma pureDim_complex : PureDim ℂ 1 := by simpa using pureDim_model ℂ
lemma HasDim.prod (hx : HasDim x n) (hy : HasDim y m) : HasDim (x,y) (n+m) := by
  obtain ⟨e,hx⟩ := hx
  obtain ⟨f,hy⟩ := hy
  apply ((e.prod f).hasDim_iff (x := (x,y)) ⟨hx,hy⟩).mp
  have hd : PureDim (Cn n × Cn m) (n + m) := by
    simpa only [Cn, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] using
      pureDim_model (Cn n × Cn m)
  exact hd _
lemma PureDim.prod (h : PureDim X n) (h' : PureDim Y m) : PureDim (X × Y) (n+m) :=
  fun z => (h z.1).prod (h' z.2)
public instance [CManifold X] [CManifold Y] : CManifold (X × Y) :=
  ⟨fun z => ⟨_, (hasDim_cdim z.1).prod (hasDim_cdim z.2)⟩⟩
lemma cdim_prod [CManifold X] [CManifold Y] (z : X × Y) :
    cdim z = cdim z.1 + cdim z.2 :=
  ((hasDim_cdim z.1).prod (hasDim_cdim z.2)).cdim_eq
lemma hasDim_subtype {s : Set X} {x : s} (hs : s ∈ 𝓝 (x : X)) :
    HasDim x n ↔ HasDim (x : X) n :=
  ((Chart.subtype s ⟨_,x.2⟩).hasDim_iff (x := x) (mem_interior_iff_mem_nhds.mpr hs)).symm
lemma PureDim.subtype (h : PureDim X n) {s : Set X} (hs : IsOpen s) : PureDim s n :=
  fun x => (hasDim_subtype (hs.mem_nhds x.2)).mpr (h x)
lemma cManifold_subtype [CManifold X] {s : Set X} (hs : IsOpen s) : CManifold s :=
  ⟨fun x => ⟨_, (hasDim_subtype (hs.mem_nhds x.2)).mpr (hasDim_cdim _)⟩⟩
public instance [CManifold X] (s : TopologicalSpace.Opens X) : CManifold s :=
  cManifold_subtype s.isOpen
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Basic ===
section
section
noncomputable section
open Set Topology Filter
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic
public class IsAnalyticCurve (C : Type*) [TopologicalSpace C] [Plots C] : Prop where
  charts (x : C) : ∃ e : Chart C ℂ, x ∈ e.source
variable {C : Type*} [TopologicalSpace C] [Plots C]
public instance : IsAnalyticCurve ℂ := ⟨fun _ => ⟨RegChart.refl .., mem_univ _⟩⟩
theorem isAnalyticCurve_iff : IsAnalyticCurve C ↔ PureDim C 1 := by
  constructor
  · intro h x
    obtain ⟨e, hx⟩ := h.charts x
    exact (e.hasDim_iff hx).mp (pureDim_complex _)
  · intro h
    constructor
    intro x
    obtain ⟨e, hx⟩ := h x
    obtain ⟨L : Cn 1 ≃L[ℂ] ℂ⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (𝕜 := ℂ) (E := Cn 1) (F := ℂ) (by simp [Cn])
    refine ⟨e.trans (Chart.ofCLE L), ?_⟩
    simpa using hx
namespace IsAnalyticCurve
theorem of_isOpen [h : IsAnalyticCurve C] {U : Set C} (hU : IsOpen U) :
    IsAnalyticCurve U :=
  isAnalyticCurve_iff.mpr ((isAnalyticCurve_iff.mp h).subtype hU)
variable [IsAnalyticCurve C]
theorem disk (x : C) {U : Set C} (hU : U ∈ 𝓝 x) :
    ∃ (e : Chart C ℂ) (r : ℝ), x ∈ e.source ∧ e.source ⊆ U ∧
      e.target = Metric.ball (e x) r := by
  obtain ⟨f, hx⟩ := charts x
  have hf : f.target ∩ (f.symm ⁻¹' U) ∈ 𝓝 (f x) := inter_mem
    (f.open_target.mem_nhds (f.map_source hx))
    ((f.symm.continuousAt (f.map_source hx)) (by rwa [f.left_inv hx]))
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hf
  refine ⟨(f.symm.restr (Metric.ball (f x) r)).symm, r, ?_, ?_, ?_⟩
  · simpa [Metric.isOpen_ball.interior_eq] using And.intro hx hr
  · simp only [RegChart.symm_source, RegChart.restr_target, RegChart.symm_target,
      RegChart.symm_symm, Metric.isOpen_ball.interior_eq]
    rintro y ⟨hy, hfy⟩
    have : f.symm (f y) ∈ U := (h hfy).2
    rwa [f.left_inv hy] at this
  · simp only [RegChart.symm_target, RegChart.restr_source,
      Metric.isOpen_ball.interior_eq]
    exact inter_eq_self_of_subset_right (h.trans inter_subset_left)
theorem locally : LocallyPathConnectedSpace C := by
  refine ⟨fun x => ⟨fun U => ⟨fun hU => ?_, ?_⟩⟩⟩
  · obtain ⟨e, _, hx, hsub, ht⟩ := disk x hU
    refine ⟨e.source, ⟨e.open_source.mem_nhds hx, ?_⟩, hsub⟩
    have he : Convex ℝ e.target := ht ▸ convex_ball ..
    have := (he.isPathConnected ⟨_, e.map_source hx⟩).image' e.symm.regOn.continuousOn
    rw [← show _ = e.source from e.symm.image_source_eq_target]; exact this
  · rintro ⟨_, ⟨h, _⟩, h'⟩
    exact mem_of_superset h h'
end IsAnalyticCurve
theorem chart_const {e : Chart C ℂ} (hc : IsPreconnected e.target)
    {g : C → ℂ}
    (hd : ∀ (p : ℂ → C) z, p z ∈ e.source → HolAt p z →
      HasDerivAt (fun t => g (p t)) 0 z)
    {x y : C} (hx : x ∈ e.source) (hy : y ∈ e.source) :
    g x = g y := by
  have h : ∀ z ∈ e.target, HasDerivAt (fun t => g (e.symm t)) 0 z :=
    fun _ hz => hd _ _ (e.map_target hz) (e.symm_regAt hz)
  have := e.open_target.is_const_of_deriv_eq_zero hc
    (fun _ hz => (h _ hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (h _ hz).deriv) (e.map_source hx) (e.map_source hy)
  rwa [e.left_inv hx, e.left_inv hy] at this
section
variable [IsAnalyticCurve C] {x : C}
theorem PathFn.const_of_deriv_zero {F : PathFn x ℂ}
    (h : ∀ ⦃y⦄ (γ : πpath x y), HasPathDerivAt F γ (fun _ _ => 0))
    {y} (γ : πpath x y) : F γ = F (.refl x) := by
  have : LocallyPathConnectedSpace C := IsAnalyticCurve.locally
  apply constant
  intro y γ
  obtain ⟨g, hg, _⟩ := h γ
  obtain ⟨e, _, hy, hsub, ht⟩ := IsAnalyticCurve.disk y hg.exists_eventually
  apply hg.congr
  filter_upwards [e.open_source.mem_nhds hy] with z hz
  refine (chart_const ?_ ?_ hz hy).trans hg.self
  · exact ht ▸ (convex_ball ..).isPreconnected
  · intro p t hpt hp
    obtain ⟨δ, hδ⟩ := hsub hpt
    exact (h _).deriv hδ hp rfl
theorem PathFn.unique (F G : PathFn x ℂ)
    (hx : F (.refl x) = G (.refl x))
    (h : ∀ ⦃y⦄ (γ : πpath x y), ∃ ω, HasPathDerivAt F γ ω ∧ HasPathDerivAt G γ ω)
    {y} (γ : πpath x y) : F γ = G γ := by
  rw [← sub_eq_zero]
  refine (const_of_deriv_zero (F := fun _ δ => F δ - G δ) ?_ γ).trans (sub_eq_zero.mpr hx)
  intro y δ
  obtain ⟨_, h₁, h₂⟩ := h δ
  simpa using h₁.sub h₂
theorem PathFn.unique_all {F G : PathFn x ℂ}
    (hx : F (.refl x) = G (.refl x))
    (h : ∀ ⦃y⦄ (γ : πpath x y), ∃ ω, HasPathDerivAt F γ ω ∧ HasPathDerivAt G γ ω) :
    ∀ ⦃y⦄ (γ : πpath x y), F γ = G γ :=
  fun _ γ => unique F G hx h γ
end
namespace Iterated
public def rhs (s : List (OneForm C) → ℂ) (l : List (OneForm C)) (p : ℂ → C) (z : ℂ) : ℂ :=
  match l with
  | [] => 0
  | ω :: t => ω.eval p z * s t
public def Solves (g : C → List (OneForm C) → ℂ) (x : C) : Prop :=
  ∀ ⦃p z⦄, p z = x → HolAt p z → ∀ l,
    HasDerivAt (fun t => g (p t) l) (rhs (g x) l p z) z
private theorem disk_solution
    (p : ℂ → C) (B : Set ℂ) (hB : ∃ a r, B = Metric.ball a r) (hp : HolOn p B)
    (z₀ : ℂ) (s : List (OneForm C) → ℂ) :
    ∃ f : ℂ → List (OneForm C) → ℂ, f z₀ = s ∧
      ∀ l z, z ∈ B → HasDerivAt (fun t => f t l) (rhs (f z) l p z) z := by
  let D := {g : ℂ → ℂ // DifferentiableOn ℂ g B}
  have step (g : D) (ω : OneForm C) (c : ℂ) :
      ∃ h : D, h.1 z₀ = c ∧ ∀ z ∈ B, HasDerivAt h.1 (ω.eval p z * g.1 z) z := by
    have hd : DifferentiableOn ℂ (fun z => ω.eval p z * g.1 z) B :=
      (fun z hz =>
        (ω.analytic (hp hz)).differentiableAt.differentiableWithinAt.mul (g.2 z hz))
    obtain ⟨a, r, rfl⟩ := hB
    obtain ⟨h, h₀, hh⟩ := hd.isExactOn_ball.with_val_at z₀ c
    exact ⟨⟨h, fun z hz => (hh z hz).differentiableAt.differentiableWithinAt⟩, h₀, hh⟩
  choose stepFn init der using step
  let f : List (OneForm C) → D := List.rec
    ⟨fun _ => s [], differentiableOn_const _⟩
    (fun ω t g => stepFn g ω (s (ω :: t)))
  refine ⟨fun z l => (f l).1 z, ?_, ?_⟩
  · funext l
    cases l with
    | nil => rfl
    | cons ω t => exact init (f t) ω _
  · rintro (_|⟨ω, t⟩) z hz
    · exact hasDerivAt_const ..
    · exact der (f t) ω _ z hz
private theorem domain {e : Chart C ℂ} (ht : ∃ a r, e.target = Metric.ball a r) :
    LocalSolve.IsDomain (S := fun _ => _) Solves e.source := by
  constructor
  · intro x hx s
    obtain ⟨f, hfx, hf⟩ := disk_solution e.symm e.target ht e.symm.regOn (e x) s
    refine ⟨fun y => f (e y), ?_, hfx⟩
    rintro _ hy p z rfl hp l
    let q := fun t => e (p t)
    have hq : AnalyticAt ℂ q z := ((e.regAt hy).comp hp).analyticAt
    have hqz : q z ∈ e.target := e.map_source hy
    have eq : p =ᶠ[𝓝 z] e.symm ∘ q :=
      (hp.continuousAt.tendsto.eventually (e.eventually_left_inv hy)).mono fun _ h => h.symm
    have dr : rhs (f (q z)) l p z = rhs (f (q z)) l e.symm (q z) * deriv q z := by
      cases l with
      | nil => simp [rhs]
      | cons ω t =>
        simp only [rhs]
        rw [ω.congr hp eq, ω.comp (e.symm_regAt hqz) hq]
        ring
    rw [dr]
    exact (hf l _ hqz).comp z hq.differentiableAt.hasDerivAt
  · intro f g hf hg x hx he y hy
    funext l
    have aux (l : List (OneForm C)) (hr : ∀ p z, p z ∈ e.source →
        rhs (f (p z)) l p z = rhs (g (p z)) l p z) (y) (hy : y ∈ e.source) :
        f y l = g y l := by
      have hc : IsPreconnected e.target := by
        obtain ⟨a, r, eq⟩ := ht
        exact eq ▸ (convex_ball ..).isPreconnected
      rw [← sub_eq_zero, chart_const (g := fun y => f y l - g y l) hc _ hy hx, he, sub_self]
      intro p z hzp hp
      have := (hf _ hzp rfl hp l).sub (hg _ hzp rfl hp l)
      rw [hr p z hzp, sub_self] at this
      exact this
    induction l generalizing y with
    | nil => exact aux [] (fun _ _ _ => rfl) y hy
    | cons ω l ih =>
      exact aux _ (fun p z h => by simp [rhs, ih (p z) h]) y hy
public def ode [IsAnalyticCurve C] : LocalSolve C (fun _ => List (OneForm C) → ℂ) where
  ok := Solves
  domains x _ h hx := by
    obtain ⟨e, r, hxe, hsub, ht⟩ := IsAnalyticCurve.disk x (h.mem_nhds hx)
    exact ⟨e.source, hxe, e.open_source, hsub, domain ⟨_, r, ht⟩⟩
public def initial : List (OneForm C) → ℂ
  | [] => 1
  | _ :: _ => 0
end Iterated
open Iterated
variable {x y : C}
open Classical in
public def iteratedIntegral (γ : πpath x y) : List (OneForm C) → ℂ :=
  if _ : IsAnalyticCurve C then ode.transport γ initial else 0
variable [IsAnalyticCurve C]
theorem iteratedIntegral_eq (γ : πpath x y) :
    iteratedIntegral γ = ode.transport γ initial :=
  dif_pos (show IsAnalyticCurve C from inferInstance)
theorem iteratedIntegral_refl (x : C) :
    iteratedIntegral (.refl x) = initial := by
  rw [iteratedIntegral_eq, LocalSolve.transport_refl]
@[simp] theorem iteratedIntegral_refl_cons (x : C) (ω : OneForm C) (l) :
    iteratedIntegral (.refl x) (ω :: l) = 0 := by rw [iteratedIntegral_refl]; rfl
theorem iteratedIntegral_deriv (γ : πpath x y) (l) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ l) γ (rhs (iteratedIntegral γ) l) := by
  obtain ⟨U, hy, hU, _, h⟩ := ode.domains y univ isOpen_univ (mem_univ y)
  obtain ⟨g, hg, init⟩ := h.existence y hy (iteratedIntegral γ)
  refine ⟨fun x => g x l, ⟨U, hU.mem_nhds hy, ?_⟩, ?_⟩
  · intro _ p hp
    beta_reduce
    rw [iteratedIntegral_eq, LocalSolve.transport_trans, ← iteratedIntegral_eq,
      ← init, ode.transport_solution p hU hp hg]
  · rw [← init]
    exact fun _ _ e hp => hg y hy e hp l
theorem iteratedIntegral_deriv_cons (γ : πpath x y) (ω : OneForm C) (l) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ (ω :: l)) γ
      (fun p z => ω.eval p z * iteratedIntegral γ l) :=
  iteratedIntegral_deriv γ _
@[simp] theorem iteratedIntegral_nil (γ : πpath x y) :
    iteratedIntegral γ [] = 1 := by
  refine (PathFn.const_of_deriv_zero
    (fun _ δ => iteratedIntegral_deriv δ []) γ).trans ?_
  rw [iteratedIntegral_refl]
  rfl
theorem iteratedIntegral_add (γ : πpath x y) (u : List (OneForm C)) (ω η : OneForm C)
    (v : List (OneForm C)) :
    iteratedIntegral γ (u ++ (ω + η) :: v) =
      iteratedIntegral γ (u ++ ω :: v) + iteratedIntegral γ (u ++ η :: v) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).add (iteratedIntegral_deriv_cons ..)).congr
          (fun _ _ _ _ => by simp [add_mul])⟩
  | cons α u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).add (iteratedIntegral_deriv_cons ..)).congr
          (fun _ _ _ _ => by rw [ih, mul_add])⟩
theorem iteratedIntegral_smul (γ : πpath x y) (u : List (OneForm C)) (c : ℂ) (ω : OneForm C)
    (v : List (OneForm C)) :
    iteratedIntegral γ (u ++ (c • ω) :: v) =
      c * iteratedIntegral γ (u ++ ω :: v) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).const_mul c).congr
          (fun _ _ _ _ => by simp [mul_assoc])⟩
  | cons α u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).const_mul c).congr
          (fun _ _ _ _ => by rw [ih, mul_left_comm])⟩
public def iteratedSlot (γ : πpath x y) (u v : List (OneForm C)) : OneForm C →ₗ[ℂ] ℂ where
  toFun ω := iteratedIntegral γ (u ++ ω :: v)
  map_add' _ _ := iteratedIntegral_add ..
  map_smul' _ _ := iteratedIntegral_smul ..
section Map
variable {D : Type*} [TopologicalSpace D] [Plots D] [IsAnalyticCurve D]
theorem iteratedIntegral_map (γ : πpath x y) (f : C(C, D)) (hf : ∀ x, HolAt f x)
    (l : List (OneForm D)) :
    iteratedIntegral (γ.map f) l = iteratedIntegral γ (l.map (OneForm.pull f hf)) := by
  induction l generalizing y with
  | nil => simp
  | cons ω l ih =>
    simp only [List.map_cons]
    revert y
    apply PathFn.unique_all
    · have : (Path.Homotopic.Quotient.refl x).map f = .refl (f x) := rfl
      simp [this]
    · intro y γ
      refine ⟨_, (iteratedIntegral_deriv_cons ..).map (hf _),
        (iteratedIntegral_deriv_cons ..).congr ?_⟩
      intro p z _ hp
      rw [OneForm.pull_eval _ _ _ hp, ih]
end Map
theorem single_deriv (γ : πpath x y) (ω : OneForm C) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ [ω]) γ ω.eval :=
  (iteratedIntegral_deriv_cons γ ω []).congr fun _ _ _ _ => by simp
theorem single_trans {z : C} (γ : πpath x y) (δ : πpath y z) (ω : OneForm C) :
    iteratedIntegral (γ.trans δ) [ω] = iteratedIntegral γ [ω] + iteratedIntegral δ [ω] := by
  revert z
  apply PathFn.unique_all
  · simp
  · intro _ δ
    exact ⟨_, (single_deriv ..).along,
      ((HasPathDerivAt.const ..).add (single_deriv ..)).congr
        (fun _ _ _ _ => by simp)⟩
omit [IsAnalyticCurve C] in
theorem pathDeriv_of_hol (f : C → ℂ) (hf : ∀ x, HolAt f x) (γ : πpath x y) :
    HasPathDerivAt (fun z _ => f z) γ (OneForm.d f hf).eval := by
  refine ⟨f, ⟨_, univ_mem, fun _ _ _ => rfl⟩, fun p z _ hp => ?_⟩
  rw [OneForm.d_eval _ _ hp]
  exact ((hf _).comp hp).analyticAt.differentiableAt.hasDerivAt
theorem single_d (γ : πpath x y) (f : C → ℂ) (hf : ∀ x, HolAt f x) :
    iteratedIntegral γ [OneForm.d f hf] = f y - f x := by
  revert y
  apply PathFn.unique_all
  · simp
  · intro y γ
    exact ⟨_, single_deriv ..,
      ((pathDeriv_of_hol f hf γ).sub (.const ..)).congr (fun _ _ _ _ => by simp)⟩
theorem exists_primitive [ConnectedSpace C] (x : C) (ω : OneForm C)
    (h : ∀ γ : πpath x x, iteratedIntegral γ [ω] = 0) :
    ∃ f, ∃ hf, OneForm.d f hf = ω := by
  have : LocallyPathConnectedSpace C := IsAnalyticCurve.locally
  have hpc : PathConnectedSpace C := .of_locallyPathConnectedSpace
  let γ (y : C) : πpath x y := .mk (PathConnectedSpace.somePath x y)
  let f y := iteratedIntegral (γ y) [ω]
  have u {y} (δ : πpath x y) : iteratedIntegral δ [ω] = f y := by
    apply add_right_cancel (b := iteratedIntegral (γ y).symm [ω])
    simp only [f, ← single_trans, h]
  have der (p : ℂ → C) z (hp : HolAt p z) :
      HasDerivAt (fun t => f (p t)) (ω.eval p z) z :=
    (single_deriv (γ (p z)) ω).deriv ⟨_, univ_mem, fun _ _ _ => u _⟩ hp rfl
  have hf y : HolAt f y := by
    obtain ⟨e, hy⟩ := IsAnalyticCurve.charts y
    rw [← e.left_inv hy]; dsimp only [HolAt]
    rw [← e.symm.regAt_comp_iff le_rfl (e.map_source hy)]; change HolAt _ _; rw [holAt_iff]
    have hd : DifferentiableOn ℂ (f ∘ e.symm) e.target :=
      fun z hz => (der _ _ (e.symm_regAt hz)).differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd e.open_target _ (e.map_source hy)
  refine ⟨f, hf, ?_⟩
  apply OneForm.ext; intro p z hp
  rw [OneForm.d_eval _ _ hp]
  exact (der p z hp).deriv
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.TWordsCore ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
public inductive Bound where
  | fin (n : ℕ)
  | top
deriving DecidableEq
variable {α R S T : Type*} {b c : Bound} {m n : ℕ}
namespace Bound
public def Allows (b : Bound) (n : ℕ) : Prop :=
  match b with
  | .fin m => n ≤ m
  | .top => True
public instance : Decidable (b.Allows n) := by cases b <;> unfold Allows <;> infer_instance
@[simp] theorem fin_allows : (fin m).Allows n ↔ n ≤ m := Iff.rfl
@[simp] theorem top_allows : top.Allows n := trivial
theorem Allows.mono (h : b.Allows n) (hle : m ≤ n) : b.Allows m := by
  cases b
  · exact hle.trans h
  · trivial
@[simp] theorem allows_zero (b : Bound) : b.Allows 0 := by cases b <;> simp
public instance : PartialOrder Bound where
  le b c := ∀ ⦃n⦄, b.Allows n → c.Allows n
  le_refl _ _ := id
  le_trans _ _ _ hf hg _ h := hg (hf h)
  le_antisymm b c h g := by
    cases b <;> cases c
    · rename_i m n
      exact congrArg fin (Nat.le_antisymm (@h m le_rfl) (@g n le_rfl))
    · rename_i m
      exact (Nat.not_succ_le_self m (@g (m+1) trivial)).elim
    · rename_i n
      exact (Nat.not_succ_le_self n (@h (n+1) trivial)).elim
    · rfl
@[simp] theorem le_top (b : Bound) : b ≤ top := fun _ _ => trivial
@[simp] theorem fin_le : fin n ≤ b ↔ b.Allows n :=
  ⟨fun h => @h n le_rfl, fun h _ hi => h.mono hi⟩
theorem Allows.of_le (h : b.Allows n) (hle : b ≤ c) : c.Allows n := hle h
end Bound
public structure BWord (α : Type*) (b : Bound) where
  val : List α
  isLe : b.Allows val.length
deriving DecidableEq
theorem _root_.OAI.NumberTheory.Transcendence.Curves.BWord.ext_iff.{_su0} {α : Type _su0} {b : OAI.NumberTheory.Transcendence.Curves.Bound} {x y : OAI.NumberTheory.Transcendence.Curves.BWord.{_su0} α b} : Eq.{_su0 + 1} x y ↔ Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.Curves.BWord.val.{_su0} x) (OAI.NumberTheory.Transcendence.Curves.BWord.val.{_su0} y) := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.Curves.BWord.ext.{_su0} {α : Type _su0} {b : OAI.NumberTheory.Transcendence.Curves.Bound} {x y : OAI.NumberTheory.Transcendence.Curves.BWord.{_su0} α b} : Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.Curves.BWord.val.{_su0} x) (OAI.NumberTheory.Transcendence.Curves.BWord.val.{_su0} y) → Eq.{_su0 + 1} x y := by cases x; cases y; intros; simp_all
public instance : CoeOut (BWord α b) (List α) := ⟨BWord.val⟩
public instance : Inhabited (BWord α b) := ⟨⟨[], b.allows_zero⟩⟩
public abbrev Word (α : Type*) (n : ℕ) := BWord α (.fin n)
@[simp] theorem BWord.allows_length (w : BWord α b) : b.Allows w.val.length := w.isLe
@[simp] theorem Word.length_le (w : Word α n) : w.val.length ≤ n := w.isLe
public structure Series (R : Type*) (α : Type*) (b : Bound) where
  ofFn ::
  coeff : BWord α b → R
public abbrev Words (R : Type*) (α : Type*) := Series R α .top
public abbrev TWords (R : Type*) (α : Type*) (n : ℕ) := Series R α (.fin n)
namespace Series
variable {l : List α}
public def coeffEquiv : Series R α b ≃ (BWord α b → R) where
  toFun := coeff
  invFun := ofFn
theorem coeff_injective : Function.Injective (coeff : Series R α b → _) := coeffEquiv.injective
public def of (f : List α → R) : Series R α b := ⟨fun w => f w⟩
section
variable [Zero R] (f : Series R α b)
public def get (l : List α) : R := if h : b.Allows l.length then f.coeff ⟨l, h⟩ else 0
public instance : CoeFun (Series R α b) (fun _ => List α → R) := ⟨get⟩
@[simp] theorem coeff_eq (w : BWord α b) : f.coeff w = f w :=
  by rw [get, dif_pos w.isLe]
theorem apply_long (hl : ¬ b.Allows l.length) : f l = 0 := dif_neg hl
theorem ext {f g : Series R α b}
    (h : ∀ (l : List α), b.Allows l.length → f l = g l) : f = g :=
  coeff_injective <| funext fun w => by rw [coeff_eq, coeff_eq]; exact h _ w.isLe
@[simp] theorem of_apply (p : List α → R) (hl : b.Allows l.length) :
    (of p : Series R α b) l = p l := dif_pos hl
@[simp] theorem of_get : (of f : Series R α b) = f :=
  ext fun _ hl => of_apply _ hl
@[simp] theorem ofFn_apply (p : BWord α b → R) (w : BWord α b) :
    ofFn p w = p w := (coeff_eq _ w).symm
theorem get_injective : Function.Injective (get : Series R α b → _) :=
  fun _ _ h => ext fun _ _ => congrFun h _
end
public instance [Zero R] : Zero (Series R α b) := ⟨⟨0⟩⟩
public instance [Zero R] : Inhabited (Series R α b) := ⟨0⟩
public instance [Add R] : Add (Series R α b) := ⟨fun f g => ⟨f.coeff + g.coeff⟩⟩
public instance [Neg R] : Neg (Series R α b) := ⟨fun f => ⟨-f.coeff⟩⟩
public instance [Sub R] : Sub (Series R α b) := ⟨fun f g => ⟨f.coeff - g.coeff⟩⟩
public instance [SMul S R] : SMul S (Series R α b) := ⟨fun s f => ⟨s • f.coeff⟩⟩
public instance [AddCommMonoid R] : AddCommMonoid (Series R α b) :=
  Function.Injective.addCommMonoid coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ _ => rfl)
public instance [AddCommGroup R] : AddCommGroup (Series R α b) :=
  Function.Injective.addCommGroup coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
public instance [AddCommMonoid R] [Semiring S] [Module S R] : Module S (Series R α b) :=
  Function.Injective.module S (M := BWord α b → R)
    { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ => rfl }
    coeff_injective (fun _ _ => rfl)
public instance [SMul S T] [SMul S R] [SMul T R] [IsScalarTower S T R] :
    IsScalarTower S T (Series R α b) where
  smul_assoc s t f := coeff_injective <| smul_assoc s t f.coeff
public instance [SMul S R] [SMul T R] [SMulCommClass S T R] :
    SMulCommClass S T (Series R α b) where
  smul_comm s t f := coeff_injective <| smul_comm s t f.coeff
@[simp] theorem zero_apply [Zero R] (l : List α) : (0 : Series R α b) l = 0 := by
  unfold get; split <;> rfl
@[simp] theorem add_apply [AddZeroClass R] (f g : Series R α b) (l : List α) :
    (f + g) l = f l + g l := by
  unfold get; split
  · rfl
  · rw [add_zero]
@[simp] theorem neg_apply [AddGroup R] (f : Series R α b) (l : List α) :
    (-f) l = -f l := by
  unfold get; split
  · rfl
  · rw [neg_zero]
@[simp] theorem sub_apply [AddGroup R] (f g : Series R α b) (l : List α) :
    (f - g) l = f l - g l := by
  unfold get; split
  · rfl
  · rw [sub_zero]
@[simp] theorem smul_apply [Zero R] [SMulZeroClass S R] (s : S)
    (f : Series R α b) (l : List α) : (s • f) l = s • f l := by
  unfold get; split
  · rfl
  · rw [smul_zero]
@[simp] theorem sum_apply [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → Series R α b) (l : List α) :
    (∑ i ∈ s, f i) l = ∑ i ∈ s, f i l :=
  map_sum (⟨⟨fun f => f l, zero_apply l⟩, fun _ _ => add_apply _ _ _⟩ :
    Series R α b →+ R) f s
open scoped Classical in
public def splits (l : List α) : Finset (List α × List α) :=
  (Finset.range (l.length + 1)).image (fun i => (l.take i, l.drop i))
@[simp] theorem mem_splits {p : List α × List α} :
    p ∈ splits l ↔ p.1 ++ p.2 = l := by
  classical
  obtain ⟨x, y⟩ := p
  rw [splits, Finset.mem_image]
  constructor
  · rintro ⟨_, _, h⟩; cases h; simp
  · rintro rfl; exact ⟨x.length, by simp [Nat.lt_succ_iff], by simp⟩
@[simp] theorem splits_nil : splits ([] : List α) = {([], [])} := by
  classical
  simp [splits]
theorem split_lengths {p : List α × List α} (hp : p ∈ splits l) :
    p.1.length + p.2.length = l.length := by rw [← mem_splits.mp hp, List.length_append]
theorem allows_split (hl : b.Allows l.length)
    {p : List α × List α} (hp : p ∈ splits l) :
    b.Allows p.1.length ∧ b.Allows p.2.length := by
  rw [← split_lengths hp] at hl
  exact ⟨hl.mono (Nat.le_add_right ..), hl.mono (Nat.le_add_left ..)⟩
private theorem splits_injOn (l : List α) :
    Set.InjOn (fun i => (l.take i, l.drop i))
      (Finset.range (l.length + 1) : Set ℕ) := by
  intro i hi j hj h
  simpa only [List.length_take,
      min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
      min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] using
    congrArg (fun p => p.1.length) h
@[simp] theorem card_splits (l : List α) : (splits l).card = l.length + 1 := by
  classical
  rw [splits, Finset.card_image_of_injOn (splits_injOn l), Finset.card_range]
section
variable [AddCommMonoid R]
theorem sum_splits (l : List α) (f : List α × List α → R) :
    ∑ p ∈ splits l, f p = ∑ i ∈ Finset.range (l.length+1), f (l.take i, l.drop i) := by
  classical
  exact Finset.sum_image (splits_injOn l)
theorem sum_splits_cons (a : α) (l : List α) (f : List α × List α → R) :
    ∑ p ∈ splits (a::l), f p =
      f ([], a::l) + ∑ p ∈ splits l, f (a::p.1, p.2) := by
  rw [sum_splits, sum_splits, List.length_cons, Finset.sum_range_succ', add_comm]
  simp
theorem sum_splits_assoc (l : List α) (f : List α → List α → List α → R) :
    ∑ p ∈ splits l, ∑ q ∈ splits p.1, f q.1 q.2 p.2 =
      ∑ p ∈ splits l, ∑ q ∈ splits p.2, f p.1 q.1 q.2 := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    simp only [sum_splits_cons, splits_nil, Finset.sum_singleton, Finset.sum_add_distrib]
    rw [ih (fun x y z => f (a::x) y z), ← add_assoc]
end
section
variable [Semiring R]
public instance : Mul (Series R α b) :=
  ⟨fun f g => of fun l => ∑ p ∈ splits l, f p.1 * g p.2⟩
theorem mul_apply (f g : Series R α b) (hl : b.Allows l.length) :
    (f * g) l = ∑ p ∈ splits l, f p.1 * g p.2 :=
  of_apply _ hl
@[simp] theorem mul_apply_nil (f g : Series R α b) :
    (f * g) [] = f [] * g [] := by simp [mul_apply]
private theorem assoc (f g h : Series R α b) : f * g * h = f * (g * h) := by
  apply Series.ext; intro l hl
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  refine Eq.trans ?_ ((sum_splits_assoc l (fun x y z => f x * g y * h z)).trans ?_)
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_apply _ _ (allows_split hl hp).1, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_apply _ _ (allows_split hl hp).2, Finset.mul_sum]
    simp_rw [mul_assoc]
public def const (r : R) : Series R α b :=
  of (fun l => match l with
    | [] => r
    | _ => 0)
@[simp] theorem const_apply_nil (r : R) : (const r : Series R α b) [] = r := by simp [const]
@[simp] theorem const_apply_cons (r : R) (a : α) (l : List α) :
    (const r : Series R α b) (a::l) = 0 := by
  by_cases h : b.Allows (a :: l).length
  · exact of_apply _ h
  · exact apply_long _ h
theorem const_apply (r : R) (l : List α) :
    (const r : Series R α b) l = if l = [] then r else 0 := by cases l <;> simp
@[simp] theorem const_mul_apply (r : R) (f : Series R α b) (l : List α) :
    (const r * f : Series R α b) l = r * f l := by
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h, Finset.sum_eq_single_of_mem ([], l) (by simp)]
    · simp
    · rintro ⟨_|_, q⟩ hp hne
      · simp only [mem_splits, List.nil_append] at hp; subst q; contradiction
      · simp
  · rw [apply_long _ h, apply_long _ h, mul_zero]
@[simp] theorem mul_const_apply (f : Series R α b) (r : R) (l : List α) :
    (f * const r : Series R α b) l = f l * r := by
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h, Finset.sum_eq_single_of_mem (l, []) (by simp)]
    · simp
    · rintro ⟨q, _|_⟩ hp hne
      · simp only [mem_splits, List.append_nil] at hp; subst q; contradiction
      · simp
  · rw [apply_long _ h, apply_long _ h, zero_mul]
public instance : One (Series R α b) := ⟨const 1⟩
@[simp] theorem const_zero : const (0 : R) = (0 : Series R α b) := by apply Series.ext; intro l _; simp [const_apply]
@[simp] theorem const_add (r s : R) :
    const (r+s) = (const r + const s : Series R α b) := by
  apply Series.ext; intro l _
  cases l <;> simp
@[simp] theorem const_one : const (1 : R) = (1 : Series R α b) := rfl
@[simp] theorem const_mul (r s : R) :
    const (r*s) = (const r * const s : Series R α b) := by
  apply Series.ext; intro l _
  cases l <;> simp
@[simp] theorem one_apply (l : List α) : (1 : Series R α b) l = if l = [] then 1 else 0 :=
  const_apply 1 l
public instance : Semiring (Series R α b) where
  mul_assoc := by exact assoc
  one_mul f := by apply Series.ext; intro _ _; rw [← const_one, const_mul_apply, one_mul]
  mul_one f := by apply Series.ext; intro _ _; rw [← const_one, mul_const_apply, mul_one]
  zero_mul f := by apply Series.ext; intro l h; rw [mul_apply _ _ h]; simp
  mul_zero f := by apply Series.ext; intro l h; rw [mul_apply _ _ h]; simp
  left_distrib f g h := by
    apply Series.ext; intro l hl
    simp only [add_apply, mul_apply _ _ hl, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    apply Series.ext; intro l hl
    simp only [add_apply, mul_apply _ _ hl, add_mul, Finset.sum_add_distrib]
  natCast n := const n
  natCast_zero := by change const _ = _; simp
  natCast_succ n := by change const _ = const _ + _; simp
public def C : R →+* Series R α b where
  toFun := const
  map_add' := const_add
  map_zero' := const_zero
  map_mul' := const_mul
  map_one' := const_one
public instance [CommSemiring S] [Algebra S R] : Algebra S (Series R α b) where
  algebraMap := C.comp (algebraMap S R)
  commutes' s f := by
    change (const _ * f : Series R α b) = f * const _
    apply Series.ext; intro _ _; rw [const_mul_apply, mul_const_apply, Algebra.commutes]
  smul_def' s f := by
    change _ = (const _ * f : Series R α b)
    apply Series.ext; intro _ _; rw [const_mul_apply, smul_apply, Algebra.smul_def]
theorem algebraMap_eq [CommSemiring S] [Algebra S R] (s : S) :
    algebraMap S (Series R α b) s = const (algebraMap S R s) := rfl
@[simp] theorem algebraMap_apply [CommSemiring S] [Algebra S R] (s : S) (l : List α) :
    algebraMap S (Series R α b) s l = if l = [] then algebraMap S R s else 0 :=
  const_apply _ _
@[simp] theorem natCast_apply (n : ℕ) (l : List α) :
    (n : Series R α b) l = if l = [] then (n : R) else 0 :=
  const_apply _ _
public instance [Nontrivial R] : Nontrivial (Series R α b) :=
  ⟨0, 1, fun he => by simpa using congrArg (fun f => f []) he⟩
end
public instance [Ring R] : Ring (Series R α b) where
  intCast n := const n
  intCast_ofNat n := by change const _ = _; rw [Int.cast_natCast]; rfl
  intCast_negSucc n := by
    change const _ = - const _
    apply Series.ext; intro l _; cases l <;> simp
@[simp] theorem intCast_apply [Ring R] (n : ℤ) (l : List α) :
    (n : Series R α b) l = if l = [] then (n : R) else 0 :=
  const_apply _ _
section
variable [Semiring R]
@[simp] theorem ofNat_apply (n : ℕ) [n.AtLeastTwo] (l : List α) :
    (ofNat(n) : Series R α b) l = if l = [] then ofNat(n) else 0 :=
  natCast_apply n l
open scoped Classical in
public def W (l : List α) : Series R α b := of (fun q => if l = q then 1 else 0)
@[simp] theorem W_apply [DecidableEq α] (l q : List α) :
    (W l : Series R α b) q = if l = q ∧ b.Allows q.length then 1 else 0 := by
  by_cases h : b.Allows q.length
  · rw [W, of_apply _ h]
    by_cases hl : l = q <;> simp [hl, h]
  · rw [apply_long _ h]; simp [h]
theorem W_long (hl : ¬ b.Allows l.length) : W l = (0 : Series R α b) := by
  classical
  apply Series.ext; intro q hq
  have hne : l ≠ q := by rintro rfl; contradiction
  simp [hne]
@[simp] theorem W_nil : W [] = (1 : Series R α b) := by
  classical
  apply Series.ext; intro q _
  cases q <;> simp
@[simp] theorem W_mul_W (l q : List α) :
    (W l * W q : Series R α b) = W (l ++ q) := by
  classical
  apply Series.ext; intro s hs
  rw [mul_apply _ _ hs]
  calc
    _ = ∑ p ∈ splits s, if (l,q) = p then (1 : R) else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1,h2⟩ := allows_split hs hp
      simp [h1, h2, Prod.ext_iff, and_comm, ← ite_and]
    _ = _ := by simp [hs]
public def X (a : α) : Series R α b := W [a]
theorem W_singleton (a : α) : (W [a] : Series R α b) = X a := rfl
@[simp] theorem X_apply [DecidableEq α] (a : α) (q : List α) :
    (X a : Series R α b) q = if [a] = q ∧ b.Allows q.length then 1 else 0 :=
  W_apply _ _
@[simp] theorem X_apply_nil (a : α) : (X a : Series R α b) [] = 0 := by
  classical
  simp
theorem W_cons (a : α) (l : List α) : W (a :: l) = (X a * W l : Series R α b) :=
  (W_mul_W [a] l).symm
@[simp] theorem prod_X (l : List α) :
    (l.map X).prod = (W l : Series R α b) := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons, List.prod_cons, ih, W_cons]
end
section
variable [CommSemiring R]
public def aug : Series R α b →ₐ[R] R where
  toFun f := f []
  map_zero' := by simp
  map_one' := by simp
  map_add' := by simp
  map_mul' := by simp
  commutes' := by simp
theorem aug_apply (f : Series R α b) : aug f = f [] := rfl
@[simp] theorem aug_X (a : α) : aug (X a : Series R α b) = 0 := X_apply_nil _
@[simp] theorem aug_W (l : List α) :
    aug (W l : Series R α b) = if l = [] then 1 else 0 := by
  classical
  simp [aug_apply]
end
section
variable [Semiring R] [Semiring S] [Semiring T]
public def map (φ : R →+* S) : Series R α b →+* Series S α b where
  toFun f := of (fun l => φ (f l))
  map_zero' := by apply Series.ext; intro _ h; simp [h]
  map_one' := by apply Series.ext; intro _ h; simp [h, apply_ite φ]
  map_add' _ _ := by apply Series.ext; intro _ h; simp [h]
  map_mul' f g := by
    apply Series.ext; intro _ h
    rw [of_apply _ h, mul_apply _ _ h, mul_apply _ _ h, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_mul, of_apply _ (allows_split h hp).1, of_apply _ (allows_split h hp).2]
@[simp] theorem map_apply (φ : R →+* S) (f : Series R α b) (l : List α) :
    map φ f l = φ (f l) := by
  by_cases h : b.Allows l.length
  · exact of_apply (fun l => φ (f l)) h
  · rw [apply_long _ h, apply_long _ h, map_zero]
@[simp] theorem map_id (f : Series R α b) : map (.id R) f = f := by apply Series.ext; intro _ _; simp
theorem map_map (ψ : S →+* T) (φ : R →+* S) (f : Series R α b) :
    map ψ (map φ f) = map (ψ.comp φ) f := by apply Series.ext; intro _ _; simp
@[simp] theorem map_W (φ : R →+* S) (l : List α) :
    map φ (W l : Series R α b) = W l := by
  classical
  apply Series.ext; intro _ _; simp [apply_ite φ]
@[simp] theorem map_X (φ : R →+* S) (a : α) :
    map φ (X a : Series R α b) = X a := map_W _ _
theorem map_smul_coeff (φ : R →+* S) (r : R) (f : Series R α b) :
    map φ (r • f) = φ r • map φ f := by apply Series.ext; intro _ _; simp
@[simp] theorem map_const (φ : R →+* S) (r : R) :
    map φ (const r : Series R α b) = const (φ r) := by apply Series.ext; intro l _; cases l <;> simp
theorem map_injective {φ : R →+* S} (h : Function.Injective φ) :
    Function.Injective (map φ : Series R α b → _) := by
  intro f g he
  apply Series.ext; intro l _
  apply h
  rw [← map_apply, ← map_apply, he]
theorem map_surjective {φ : R →+* S} (h : Function.Surjective φ) :
    Function.Surjective (map φ : Series R α b → _) := by
  intro f
  choose g hg using fun l => h (f l)
  exact ⟨of g, ext fun l hl => by rw [map_apply, of_apply _ hl, hg]⟩
end
public def mapₐ [CommSemiring T] [Semiring R] [Semiring S] [Algebra T R] [Algebra T S]
    (φ : R →ₐ[T] S) : Series R α b →ₐ[T] Series S α b where
  __ := map φ.toRingHom
  toFun := map φ.toRingHom
  commutes' t := by rw [algebraMap_eq, map_const, algebraMap_eq]; simp
@[simp] theorem mapₐ_apply [CommSemiring T] [Semiring R] [Semiring S]
    [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) (f : Series R α b) :
    mapₐ φ f = map φ.toRingHom f := rfl
@[simp] theorem aug_map [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : Series R α b) : aug (map φ f) = φ (aug f) := map_apply _ _ _
variable [CommSemiring R]
public def trunc (h : b ≤ c) : Series R α c →ₐ[R] Series R α b where
  toFun f := of f
  map_zero' := by apply Series.ext; intro _ hl; simp [hl]
  map_one' := by apply Series.ext; intro _ hl; simp [hl]
  map_add' _ _ := by apply Series.ext; intro _ hl; simp [hl]
  commutes' _ := by apply Series.ext; intro _ hl; simp [hl]
  map_mul' _ _ := by
    apply Series.ext; intro _ hl
    rw [of_apply _ hl, mul_apply _ _ (hl.of_le h), mul_apply _ _ hl]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [of_apply _ (allows_split hl hp).1, of_apply _ (allows_split hl hp).2]
@[simp] theorem trunc_apply (h : b ≤ c) (f : Series R α c) (hl : b.Allows l.length) :
    trunc h f l = f l := of_apply _ hl
@[simp] theorem trunc_refl (f : Series R α b) : trunc (le_refl b) f = f := of_get _
@[simp] theorem trunc_trunc {d : Bound} (g : b ≤ c) (h : c ≤ d) (f : Series R α d) :
    trunc g (trunc h f) = trunc (le_trans g h) f := by
  apply Series.ext; intro _ hl; simp [hl, hl.of_le g]
@[simp] theorem trunc_of (h : b ≤ c) (f : List α → R) :
    trunc h (of f) = of f := by
  apply Series.ext; intro _ hl; simp [hl, hl.of_le h]
theorem trunc_surjective (h : b ≤ c) :
    Function.Surjective (trunc h : Series R α c → _) :=
  fun f => ⟨of f, by rw [trunc_of, of_get]⟩
@[simp] theorem trunc_W (h : b ≤ c) (l : List α) :
    trunc h (W l : Series R α c) = W l := trunc_of _ _
@[simp] theorem trunc_X (h : b ≤ c) (a : α) :
    trunc h (X a : Series R α c) = X a := trunc_W _ _
@[simp] theorem trunc_const (h : b ≤ c) (r : R) :
    trunc h (const r : Series R α c) = const r := trunc_of _ _
@[simp] theorem aug_trunc (h : b ≤ c) (f : Series R α c) :
    aug (trunc h f) = aug f := trunc_apply _ _ (by simp)
@[simp] theorem trunc_map [CommSemiring S] (h : b ≤ c) (φ : R →+* S)
    (f : Series R α c) : trunc h (map φ f) = map φ (trunc h f) := by
  apply Series.ext; intro _ hl; simp [hl]
theorem trunc_ext {f g : Series R α b}
    (h : ∀ n (hn : Bound.fin n ≤ b), trunc hn f = trunc hn g) : f = g := by
  apply Series.ext; intro l hl
  have hle := Bound.fin_le.mpr hl
  rw [← trunc_apply hle f (Bound.fin_allows.mpr le_rfl), h]
  exact trunc_apply _ _ le_rfl
public def ofTrunc (f : ∀ n, Bound.fin n ≤ b → TWords R α n) : Series R α b :=
  ofFn (fun w => f w.val.length (Bound.fin_le.mpr w.isLe) w.val)
theorem trunc_ofTrunc (f : ∀ n, Bound.fin n ≤ b → TWords R α n)
    (hf : ∀ m n (g : Bound.fin m ≤ .fin n) (h : Bound.fin n ≤ b),
      trunc g (f n h) = f m (g.trans h))
    (n : ℕ) (hn : Bound.fin n ≤ b) :
    trunc hn (ofTrunc f) = f n hn := by
  apply Series.ext; intro l hl
  have hle := Bound.fin_le.mpr hl
  rw [trunc_apply _ _ hl, get, dif_pos (hl.of_le hn)]
  change f l.length _ l = _
  rw [← hf _ _ hle hn]
  exact trunc_apply _ _ le_rfl
public abbrev cut (n : ℕ) : Words R α →ₐ[R] TWords R α n := trunc (Bound.le_top _)
theorem cut_ext {f g : Words R α} (h : ∀ n, cut n f = cut n g) : f = g :=
  trunc_ext fun n _ => h n
end Series
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Punctured ===
section
section
noncomputable section
open Set Filter Path.Homotopic.Quotient
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Curves
namespace πpath
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z : X}
protected theorem ind {motive : πpath x y → Prop}
    (mk : (p : Path x y) → motive (mk p)) (p : πpath x y) : motive p :=
  Path.Homotopic.Quotient.ind mk p
@[simp] lemma symm_refl (x : X) : (refl x).symm = refl x := rfl
@[simp] lemma symm_symm (p : πpath x y) : p.symm.symm = p := by
  induction p using πpath.ind with
  | mk p => exact congrArg mk p.symm_symm
@[simp] lemma symm_of_trans (p : πpath x y) (q : πpath y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using πpath.ind with
  | mk p =>
    induction q using πpath.ind with
    | mk q => exact congrArg mk (Path.trans_symm p q)
@[simp] lemma trans_symm_trans (p : πpath x y) (q : πpath x z) :
    p.trans (p.symm.trans q) = q := by
  rw [← trans_assoc, trans_symm, refl_trans]
@[simp] lemma symm_trans_trans (p : πpath x y) (q : πpath y z) :
    p.symm.trans (p.trans q) = q := by
  rw [← trans_assoc, symm_trans, refl_trans]
@[simp] lemma map_refl (x : X) (f : C(X,Y)) :
    (refl x).map f = refl (f x) := rfl
@[simp] lemma map_symm (p : πpath x y) (f : C(X,Y)) :
    p.symm.map f = (p.map f).symm := by
  induction p using πpath.ind with
  | mk p => rfl
@[simp] lemma map_trans (p : πpath x y) (q : πpath y z) (f : C(X,Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using πpath.ind with
  | mk p =>
    induction q using πpath.ind with
    | mk q => exact congrArg mk (p.map_trans q f.continuous)
@[simp] lemma map_id (p : πpath x y) :
    p.map (.id X) = p := by
  induction p using πpath.ind with
  | mk p => rfl
lemma cast_trans {x' y' z' : X} (p : πpath x y) (q : πpath y z)
    (hx : x' = x) (hy : y' = y) (hz : z' = z) :
    (p.trans q).cast hx hz = (p.cast hx hy).trans (q.cast hy hz) := by
  subst x' y' z'; simp
lemma cast_symm {x' y' : X} (p : πpath x y) (hx : x' = x) (hy : y' = y) :
    p.symm.cast hy hx = (p.cast hx hy).symm := by
  subst x' y'; simp
lemma trans_left_cancel (p : πpath x y) {q₁ q₂ : πpath y z}
    (h : p.trans q₁ = p.trans q₂) : q₁ = q₂ := by
  simpa using congrArg p.symm.trans h
lemma trans_right_cancel {p₁ p₂ : πpath x y} (q : πpath y z)
    (h : p₁.trans q = p₂.trans q) : p₁ = p₂ := by
  simpa using congrArg (·.trans q.symm) h
end πpath
section segments
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t : Set E}
lemma πpath.eq_of_segment {x y : s} (p q : Path x y)
    (h : ∀ b, segment ℝ (p b : E) (q b : E) ⊆ s) : mk p = mk q := by
  let f (a b : unitInterval) : E := Path.segment (p b : E) (q b : E) a
  have hf (a b) : f a b ∈ s := by
    apply h b
    rw [← Path.range_segment]
    exact mem_range_self (f := Path.segment _ _) a
  apply eq.mpr
  refine ⟨{
    toFun := fun (a,b) => ⟨f a b, hf a b⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩
  · exact Continuous.subtype_mk (by
      simp only [f, Path.segment_apply, AffineMap.lineMap_apply_module]
      exact ((continuous_const.sub continuous_fst.subtype_val).smul
        (p.continuous.subtype_val.comp continuous_snd)).add
        (continuous_fst.subtype_val.smul (q.continuous.subtype_val.comp continuous_snd))) _
  · intro b
    apply Subtype.ext
    exact Path.source _
  · intro b
    apply Subtype.ext
    exact Path.target _
  · intro a b hb
    change b = 0 ∨ b = 1 at hb
    rcases hb with hb | hb <;> simp [hb, f]
lemma πpath.eq_of_convex {x y : s} {p q : Path x y}
    (ht : Convex ℝ t) (hts : t ⊆ s)
    (hp : ∀ b, (p b : E) ∈ t)
    (hq : ∀ b, (q b : E) ∈ t) : mk p = mk q :=
  πpath.eq_of_segment p q fun b => (ht.segment_subset (hp b) (hq b)).trans hts
lemma πpath.allEq_of_convex {x y : s} (hs : Convex ℝ s)
    (p q : πpath x y) : p = q := by
  induction p using πpath.ind with | mk p =>
    induction q using πpath.ind with | mk q =>
      exact πpath.eq_of_convex hs (Subset.refl _) (fun b => (p b).prop) (fun b => (q b).prop)
public def segPathRep (x y : s) (h : segment ℝ (x : E) y ⊆ s) : Path x y where
  toFun b := ⟨Path.segment (x : E) y b, h (Path.range_segment (x : E) y ▸ mem_range_self b)⟩
  continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)
public def segPath (x y : s) (h : segment ℝ (x : E) y ⊆ s) : πpath x y :=
  mk (segPathRep x y h)
variable {x y z : s}
lemma segPathRep_apply (h : segment ℝ (x : E) y ⊆ s) (b : unitInterval) :
    (segPathRep x y h b : E) = Path.segment (x : E) y b := rfl
lemma segPathRep_mem (h : segment ℝ (x : E) y ⊆ s) (b : unitInterval) :
    (segPathRep x y h b : E) ∈ segment ℝ (x : E) y := by
  rw [segPathRep_apply, ← Path.range_segment]
  exact mem_range_self b
@[simp] lemma segPath_refl (x : s) (h : segment ℝ (x : E) x ⊆ s) :
    segPath x x h = refl x := by
  apply congrArg mk
  ext b
  rw [segPathRep_apply, Path.segment_same]
  rfl
lemma segPath_symm (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).symm = segPath y x (by rwa [segment_symm]) := by
  unfold segPath
  rw [← mk_symm]
  apply congrArg mk
  ext b
  exact congrArg (fun p => p b) (Path.segment_symm (x : E) y)
lemma segPath_inclusion (hst : s ⊆ t) (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).map (.inclusion hst) = segPath _ _ (by exact h.trans hst) := rfl
lemma segPath_trans (ht : Convex ℝ t) (hts : t ⊆ s)
    (hx : (x : E) ∈ t) (hy : (y : E) ∈ t) (hz : (z : E) ∈ t) :
    (segPath x y ((ht.segment_subset hx hy).trans hts)).trans
        (segPath y z ((ht.segment_subset hy hz).trans hts)) =
      segPath x z ((ht.segment_subset hx hz).trans hts) := by
  let X : t := ⟨x, hx⟩
  let Y : t := ⟨y, hy⟩
  let Z : t := ⟨z, hz⟩
  let p := segPath X Y (ht.segment_subset hx hy)
  let q := segPath Y Z (ht.segment_subset hy hz)
  let r := segPath X Z (ht.segment_subset hx hz)
  let i := ContinuousMap.inclusion hts
  change (p.map i).trans (q.map i) = r.map i
  rw [← πpath.map_trans, πpath.allEq_of_convex ht (p.trans q) r]
lemma segPath_cast (h : segment ℝ (x : E) y ⊆ s) {x' y' : s}
    (hx : x' = x) (hy : y' = y) :
    (segPath x y h).cast hx hy = segPath x' y' (by rwa [hx,hy]) := by
  subst x' y'; simp
lemma exists_open_convex_of_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∃ t ⊆ s, IsOpen t ∧ Convex ℝ t ∧ a ∈ t ∧ b ∈ t := by
  have hc : IsCompact (segment ℝ a b) := Path.range_segment a b ▸
    isCompact_range (Path.segment a b).continuous
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_thickening_subset_open hs h
  exact ⟨_, hsub, Metric.isOpen_thickening, (convex_segment ..).thickening δ,
    Metric.self_subset_thickening hδ _ (left_mem_segment ..),
    Metric.self_subset_thickening hδ _ (right_mem_segment ..)⟩
lemma isOpen_segment_subset (hs : IsOpen s) :
    IsOpen {p : E × E | segment ℝ p.1 p.2 ⊆ s} := by
  refine isOpen_iff_mem_nhds.mpr fun _ hp => ?_
  obtain ⟨t, hsub, ho, hc, ha, hb⟩ := exists_open_convex_of_segment_subset hs hp
  exact mem_of_superset ((ho.prod ho).mem_nhds ⟨ha,hb⟩) fun p hp =>
    (hc.segment_subset hp.1 hp.2).trans hsub
lemma eventually_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∀ᶠ c in 𝓝 b, segment ℝ a c ⊆ s :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually
    ((isOpen_segment_subset hs).eventually_mem h)
end segments
variable (A : Finset ℂ)
lemma isPathConnected_U : IsPathConnected (U A) :=
  A.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two)
public instance U_pathConnectedSpace : PathConnectedSpace (U A) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_U A)
public instance U_locPathConnectedSpace : LocallyPathConnectedSpace (U A) :=
  (isOpen_U A).locallyPathConnectedSpace
open Classical in
public def toU (z : ℂ) : U A :=
  if h : z ∈ U A then ⟨z, h⟩ else Classical.ofNonempty
variable {A}
lemma toU_of_mem {z : ℂ} (h : z ∈ U A) : toU A z = ⟨z, h⟩ := dif_pos h
lemma coe_toU {z : ℂ} (h : z ∈ U A) : (toU A z : ℂ) = z := by rw [toU_of_mem h]
@[simp] lemma toU_coe (x : U A) : toU A x = x := toU_of_mem x.prop
lemma map_coe_nhds_U (x : U A) :
    map (fun y : U A => (y : ℂ)) (𝓝 x) = 𝓝 (x : ℂ) :=
  (map_nhds_subtype_val x).trans ((isOpen_U A).nhdsWithin_eq x.prop)
lemma map_toU_nhds (x : U A) :
    map (toU A) (𝓝 (x : ℂ)) = 𝓝 x := by
  rw [← map_coe_nhds_U, map_map]
  simp [Function.comp_def]
lemma tendsto_toU (x : U A) : Tendsto (toU A) (𝓝 (x : ℂ)) (𝓝 x) :=
  (map_toU_nhds x).le
lemma eventually_coe_toU (x : U A) : ∀ᶠ z in 𝓝 (x : ℂ), (toU A z : ℂ) = z :=
  ((isOpen_U A).eventually_mem x.prop).mono fun _ => coe_toU
private def fallbackLeg (x : U A) : πpath (toU A 0) x :=
  mk (PathConnectedSpace.somePath _ _)
open Classical in
public def direct (x y : U A) : πpath x y :=
  if h : segment ℝ (x : ℂ) y ⊆ U A then segPath x y h
  else (fallbackLeg x).symm.trans (fallbackLeg y)
variable {x y z : U A}
lemma direct_eq (h : segment ℝ (x : ℂ) y ⊆ U A) :
    direct x y = segPath x y h := dif_pos h
@[simp] lemma direct_refl (x : U A) : direct x x = refl x := by
  rw [direct_eq, segPath_refl]
  rw [segment_same]
  exact singleton_subset_iff.mpr x.prop
lemma direct_symm (x y : U A) : (direct x y).symm = direct y x := by
  by_cases h : segment ℝ (x : ℂ) y ⊆ U A
  · rw [direct_eq h, direct_eq (by rwa [segment_symm]), segPath_symm]
  · unfold direct
    rw [dif_neg h, dif_neg (by rwa [segment_symm])]
    simp
lemma direct_trans {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    (hx : (x : ℂ) ∈ s) (hy : (y : ℂ) ∈ s) (hz : (z : ℂ) ∈ s) :
    (direct x y).trans (direct y z) = direct x z := by
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU),
    direct_eq ((hs.segment_subset hy hz).trans hsU),
    direct_eq ((hs.segment_subset hx hz).trans hsU)]
  exact segPath_trans hs hsU hx hy hz
lemma direct_inclusion {B : Finset ℂ} (hAB : U A ⊆ U B)
    (h : segment ℝ (x : ℂ) y ⊆ U A) :
    (direct x y).map (.inclusion hAB) = direct _ _ := by
  rw [direct_eq h, direct_eq (by exact h.trans hAB)]
  exact segPath_inclusion hAB h
lemma direct_cast {x' y' : U A} (hx : x' = x) (hy : y' = y) :
    (direct x y).cast hx hy = direct x' y' := by subst x' y'; simp
lemma eq_direct {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    {p : Path x y} (hp : ∀ b, (p b : ℂ) ∈ s) : mk p = direct x y := by
  have hx : (x : ℂ) ∈ s := p.source ▸ hp 0
  have hy : (y : ℂ) ∈ s := p.target ▸ hp 1
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU)]
  exact πpath.eq_of_convex hs hsU hp
    fun b => hs.segment_subset hx hy (segPathRep_mem _ b)
lemma map_inclusion_eq_direct {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    {a b : s} (p : πpath a b) : p.map (.inclusion hsU) = direct _ _ := by
  induction p using πpath.ind with
  | mk p =>
    rw [← mk_map]
    exact eq_direct hs hsU (fun t => (p t).prop)
lemma eventually_segment_subset_U (x : U A) :
    ∀ᶠ y : U A in 𝓝 x, segment ℝ (x : ℂ) y ⊆ U A :=
  continuous_subtype_val.continuousAt.eventually <|
    eventually_segment_subset (isOpen_U A)
      (by rw [segment_same]; exact singleton_subset_iff.mpr x.prop)
lemma eventually_direct_trans (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ z in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun z hz => direct_trans hc hsub hx hy hz
lemma eventually_direct_trans_left (h : segment ℝ (y : ℂ) z ⊆ U A) :
    ∀ᶠ x in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hy, hz⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun x hx => direct_trans hc hsub hx hy hz
lemma eventually_direct_square (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ p in 𝓝 (x,y), (direct x y).trans (direct y p.2) =
      (direct x p.1).trans (direct p.1 p.2) := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  have ho' := ho.preimage (continuous_subtype_val (p := (· ∈ U A)))
  exact ((ho'.prod ho').eventually_mem (x := (x,y)) ⟨hx,hy⟩).mono fun p hp =>
    (direct_trans hc hsub hx hy hp.2).trans (direct_trans hc hsub hx hp.1 hp.2).symm
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.TWordsBasis ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
variable {α β γ R S T : Type*} {b c d : Bound} {l : List α} {m n : ℕ}
public def Word.equiv : Word α n ≃ (Σ i : Fin (n+1), List.Vector α i.val) where
  toFun w := ⟨⟨w.val.length, Nat.lt_succ_iff.mpr w.isLe⟩, w.val, rfl⟩
  invFun
    | ⟨i, v⟩ => ⟨v.val, by rw [v.property]; exact Nat.lt_succ_iff.mp i.isLt⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨_,_⟩, l, h⟩
    cases h
    rfl
public instance [Finite α] : Fintype (Word α n) := by
  letI := Fintype.ofFinite α
  exact Fintype.ofEquiv _ Word.equiv.symm
theorem Word.card [Fintype α] :
    Fintype.card (Word α n) =
      ∑ i : Fin (n+1), Fintype.card α ^ i.val := by
  rw [Fintype.card_congr Word.equiv]
  simp
namespace Series
public instance [Finite α] [Finite R] : Fintype (TWords R α n) := by
  classical
  letI := Fintype.ofFinite R
  exact Fintype.ofEquiv _ coeffEquiv.symm
theorem card [Finite α] [Fintype R] :
    Fintype.card (TWords R α n) = Fintype.card R ^ Fintype.card (Word α n) := by
  classical
  rw [Fintype.card_congr coeffEquiv, Fintype.card_fun]
section
variable (S) [Semiring S] [AddCommMonoid R] [Module S R]
public def coeffEquivₗ : Series R α b ≃ₗ[S] (BWord α b → R) where
  __ := coeffEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem coeffEquivₗ_apply (f : Series R α b) : coeffEquivₗ S f = f.coeff := rfl
@[simp] theorem coeffEquivₗ_symm_apply (f : BWord α b → R) :
    (coeffEquivₗ S).symm f = ofFn f := rfl
public def coeffₗ (l : List α) : Series R α b →ₗ[S] R where
  toFun f := f l
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..
@[simp] theorem coeffₗ_apply (l : List α) (f : Series R α b) : coeffₗ S l f = f l := rfl
public instance [Finite α] [Module.Finite S R] : Module.Finite S (TWords R α n) :=
  Module.Finite.equiv (coeffEquivₗ S).symm
end
theorem W_of_length_gt [Semiring R] (hl : n < l.length) :
    W l = (0 : TWords R α n) := W_long (by simpa using hl)
theorem apply_of_length_gt [Zero R] (f : TWords R α n) (hl : n < l.length) :
    f l = 0 := apply_long _ (by simpa using hl)
section
variable [Semiring R] [Finite α]
public def basis (R α : Type*) [Semiring R] [Finite α] (n : ℕ) :
    Module.Basis (Word α n) R (TWords R α n) :=
  Module.Basis.ofEquivFun (coeffEquivₗ R)
public instance : Module.Free R (TWords R α n) := Module.Free.of_basis (basis R α n)
@[simp] theorem basis_repr (f : TWords R α n) (w : Word α n) :
    (basis R α n).repr f w = f w := by
  simp [basis, Module.Basis.ofEquivFun_repr_apply]
@[simp] theorem basis_equivFun :
    (basis R α n).equivFun = coeffEquivₗ R := Module.Basis.equivFun_ofEquivFun _
@[simp] theorem basis_apply (w : Word α n) :
    basis R α n w = W w := by
  classical
  apply (basis R α n).ext_elem
  intro q
  rw [Module.Basis.repr_self_apply, basis_repr, W_apply]
  simp [BWord.ext_iff]
theorem sum_W (f : TWords R α n) :
    ∑ w : Word α n, f w • W w = f := by
  simpa using (basis R α n).sum_repr f
theorem induction {P : TWords R α n → Prop}
    (zero : P 0) (add : ∀ f g, P f → P g → P (f+g))
    (smul : ∀ (r : R) f, P f → P (r • f))
    (word : ∀ (l : List α), l.length ≤ n → P (W l))
    (f : TWords R α n) : P f := by
  rw [← sum_W f]
  exact Finset.sum_induction _ _ add zero (fun w _ => smul _ _ (word _ w.isLe))
variable {M : Type*} [AddCommMonoid M] [Module R M]
theorem linear_ext {f g : TWords R α n →ₗ[R] M}
    (h : ∀ (l : List α), l.length ≤ n → f (W l) = g (W l)) : f = g :=
  (basis R α n).ext fun w => by rw [basis_apply]; exact h _ w.isLe
public def constr (x : Word α n → M) : TWords R α n →ₗ[R] M :=
  (basis R α n).constr ℕ x
@[simp] theorem constr_W (x : Word α n → M) (hl : l.length ≤ n) :
    (constr x : TWords R α n →ₗ[R] M) (W l) = x ⟨l, hl⟩ := by
  simpa [constr] using (basis R α n).constr_basis ℕ x ⟨l, hl⟩
theorem constr_apply (x : Word α n → M) (f : TWords R α n) :
    constr x f = ∑ w : Word α n, f w • x w := by
  simp [constr]
end
section
variable [CommSemiring R] [Finite α] [Semiring S] [Algebra R S]
theorem alg_ext {f g : TWords R α n →ₐ[R] S}
    (h : ∀ a, f (X a) = g (X a)) : f = g := by
  apply AlgHom.toLinearMap_injective
  refine linear_ext fun l hl => ?_
  clear hl
  change f (W l) = g (W l)
  induction l with
  | nil => simp
  | cons a l ih => rw [W_cons, map_mul, map_mul, h, ih]
variable (x : α → S) (hx : ∀ (l : List α), n < l.length → (l.map x).prod = 0)
include hx
private theorem eval_aux (l : List α) :
    constr (fun w => (w.val.map x).prod) (W l : TWords R α n) = (l.map x).prod := by
  by_cases h : l.length ≤ n
  · rw [constr_W _ h]
  · rw [W_of_length_gt (Nat.lt_of_not_ge h), map_zero, hx _ (Nat.lt_of_not_ge h)]
public def eval : TWords R α n →ₐ[R] S :=
  .ofLinearMap (constr (fun w => (w.val.map x).prod))
    (by rw [← W_nil, eval_aux x hx]; rfl)
    (by
      intro f g
      induction f using Series.induction with
      | zero => simp
      | add _ _ i j => rw [add_mul, map_add, map_add, add_mul, i, j]
      | smul _ _ i => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, i]
      | word l _ =>
        induction g using Series.induction with
        | zero => simp
        | add _ _ i j => rw [mul_add, map_add, map_add, mul_add, i, j]
        | smul _ _ i => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, i]
        | word _ _ => simp only [W_mul_W, eval_aux x hx, List.map_append, List.prod_append])
@[simp] theorem eval_W (l : List α) :
    eval x hx (W l : TWords R α n) = (l.map x).prod := eval_aux x hx l
@[simp] theorem eval_X (a : α) :
    eval x hx (X a : TWords R α n) = x a := by simp [X]
theorem eval_apply (f : TWords R α n) :
    eval x hx f = ∑ w : Word α n, f w • (w.val.map x).prod := constr_apply _ _
end
public def OrderGE [Zero R] (f : Series R α b) (n : ℕ) : Prop :=
  ∀ l : List α, l.length < n → f l = 0
section
variable [Zero R] {f : Series R α b}
@[simp] theorem orderGE_zero (f : Series R α b) : f.OrderGE 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim
theorem OrderGE.mono (hf : f.OrderGE n) (hm : m ≤ n) : f.OrderGE m :=
  fun l hl => hf l (hl.trans_le hm)
@[simp] theorem OrderGE.zero (n : ℕ) : (0 : Series R α b).OrderGE n :=
  fun _ _ => zero_apply _
theorem OrderGE.eq_zero (hf : f.OrderGE n) (h : ¬ b.Allows n) : f = 0 :=
  ext fun l hl => by rw [hf l (lt_of_not_ge (fun hle => h (hl.mono hle))), zero_apply]
@[simp] theorem orderGE_succ_iff (f : TWords R α n) : f.OrderGE (n+1) ↔ f = 0 :=
  ⟨fun h => h.eq_zero (by simp), by rintro rfl; simp⟩
theorem orderGE_one_nil : f.OrderGE 1 ↔ f [] = 0 := by
  simp [OrderGE]
end
@[simp] theorem orderGE_one [CommSemiring R] {f : Series R α b} :
    f.OrderGE 1 ↔ aug f = 0 := orderGE_one_nil
namespace OrderGE
variable {f g : Series R α b}
theorem add [AddZeroClass R] (hf : f.OrderGE n) (hg : g.OrderGE n) :
    (f+g).OrderGE n := fun l hl => by rw [add_apply, hf _ hl, hg _ hl, add_zero]
theorem neg [AddGroup R] (hf : f.OrderGE n) :
    (-f).OrderGE n := fun l hl => by rw [neg_apply, hf _ hl, neg_zero]
theorem sub [AddGroup R] (hf : f.OrderGE n) (hg : g.OrderGE n) :
    (f-g).OrderGE n := fun l hl => by rw [sub_apply, hf _ hl, hg _ hl, sub_zero]
theorem sum [AddCommMonoid R] {ι : Type*} {s : Finset ι} {f : ι → Series R α b}
    (h : ∀ i ∈ s, (f i).OrderGE n) : (∑ i ∈ s, f i).OrderGE n := by
  intro l hl
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi _ hl
theorem smul [Zero R] [SMulZeroClass S R] (hf : f.OrderGE n) (s : S) :
    (s • f).OrderGE n := fun l hl => by rw [smul_apply, hf _ hl, smul_zero]
variable [Semiring R]
theorem mul (hf : f.OrderGE m) (hg : g.OrderGE n) :
    (f*g).OrderGE (m+n) := by
  intro l hl
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hm : p.1.length < m
    · rw [hf _ hm, zero_mul]
    · rw [hg _ (by have := split_lengths hp; omega), mul_zero]
  · exact apply_long _ h
theorem mul_right (hf : f.OrderGE n) (g : Series R α b) :
    (f*g).OrderGE n := hf.mul (orderGE_zero _)
theorem mul_left (hg : g.OrderGE n) (f : Series R α b) :
    (f*g).OrderGE n := by simpa using (orderGE_zero f).mul hg
theorem pow (hf : f.OrderGE m) (n : ℕ) : (f^n).OrderGE (m*n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hf
theorem map [Semiring S] (hf : f.OrderGE n) (φ : R →+* S) :
    (map φ f).OrderGE n := fun l hl => by rw [map_apply, hf _ hl, map_zero]
end OrderGE
section
variable [Semiring R]
@[simp] theorem orderGE_W (l : List α) : (W l : Series R α b).OrderGE l.length := by
  classical
  intro q hq
  have : l ≠ q := by rintro rfl; exact lt_irrefl _ hq
  simp [this]
theorem orderGE_X (a : α) : (X a : Series R α b).OrderGE 1 := orderGE_W [a]
end
section
variable [CommSemiring R]
theorem OrderGE.trunc {f : Series R α b} (hf : f.OrderGE n) (h : c ≤ b) :
    (trunc h f).OrderGE n := by
  intro l hl
  by_cases h' : c.Allows l.length
  · rw [trunc_apply _ _ h', hf _ hl]
  · exact apply_long _ h'
theorem trunc_eq_zero (h : Bound.fin n ≤ b) {f : Series R α b} :
    trunc h f = 0 ↔ f.OrderGE (n+1) := by
  constructor
  · intro hf l hl
    have hm : (Bound.fin n).Allows l.length := Nat.lt_succ_iff.mp hl
    rw [← trunc_apply h f hm, hf, zero_apply]
  · intro hf
    exact (hf.trunc h).eq_zero (by simp)
theorem orderGE_pow {f : Series R α b} (hf : aug f = 0) (n : ℕ) :
    (f^n).OrderGE n := by simpa using (orderGE_one.mpr hf).pow n
theorem pow_eq_zero {f : TWords R α n} (hf : aug f = 0) :
    f^(n+1) = 0 := (orderGE_succ_iff _).mp (orderGE_pow hf _)
theorem orderGE_prod {x : β → Series R α b} (hx : ∀ i, aug (x i) = 0) (l : List β) :
    (l.map x).prod.OrderGE l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact (orderGE_one.mpr (hx i)).mul ih
theorem prod_eq_zero {x : β → TWords R α n} (hx : ∀ i, aug (x i) = 0)
    (l : List β) (hl : n < l.length) : (l.map x).prod = 0 :=
  (orderGE_prod hx l).eq_zero (by simpa)
end
section
variable [Semiring R] [DecidableEq α]
theorem X_mul_apply_cons (a a' : α) (f : Series R α b)
    (hl : b.Allows (a' :: l).length) :
    (X a * f : Series R α b) (a' :: l) = if a = a' then f l else 0 := by
  have hb : b.Allows 1 := hl.mono (by simp)
  rw [mul_apply _ _ hl, sum_splits_cons, X_apply_nil, zero_mul, zero_add]
  rw [Finset.sum_eq_single_of_mem ([],l) (by simp)]
  · by_cases ha : a = a' <;> simp [ha, hb]
  · rintro ⟨_|_, q⟩ hp hne
    · simp at hp; subst q; contradiction
    · simp
end
section
variable [CommSemiring R]
public def tail (a : α) : Series R α b →ₗ[R] Series R α b where
  toFun f := of (fun l => f (a :: l))
  map_add' _ _ := by apply Series.ext; intro _ h; simp [h]
  map_smul' _ _ := by apply Series.ext; intro _ h; simp [h]
@[simp] theorem tail_apply (a : α) (f : Series R α b) (l : List α) :
    tail a f l = f (a :: l) := by
  by_cases h : b.Allows l.length
  · exact of_apply (fun l => f (a :: l)) h
  · rw [apply_long _ h, apply_long _ (fun h' => h (h'.mono (by simp)))]
theorem OrderGE.tail {f : Series R α b} (hf : f.OrderGE (n+1)) (a : α) :
    (tail a f).OrderGE n := fun l hl => by rw [tail_apply, hf _ (by simpa)]
theorem split_tail [Fintype α] (f : Series R α b) :
    const (aug f) + ∑ a : α, X a * tail a f = f := by
  classical
  apply Series.ext; intro l hl
  cases l with
  | nil => simp [aug_apply]
  | cons _ _ => simp [X_mul_apply_cons _ _ _ hl]
end
section
variable [CommSemiring R] [CommSemiring S] [Finite α]
theorem OrderGE.hom (φ : Series R α b →+* Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := by
  let := Fintype.ofFinite α
  induction n generalizing f with
  | zero => exact orderGE_zero _
  | succ n ih =>
    have hz : aug f = 0 := hf [] (by simp)
    rw [← split_tail f, hz, const_zero, zero_add, map_sum]
    refine OrderGE.sum fun i _ => ?_
    rw [map_mul, Nat.add_comm]
    exact (orderGE_one.mpr (hx i)).mul (ih (hf.tail i))
theorem ring_ext_aug {φ ψ : Series R α b →+* Series S β c}
    (hC : ∀ r, φ (const r) = ψ (const r)) (hX : ∀ i, φ (X i) = ψ (X i))
    (h : ∀ i, aug (φ (X i)) = 0) : φ = ψ := by
  let := Fintype.ofFinite α
  suffices hm : ∀ n (f : Series R α b) (l : List β), l.length < n → φ f l = ψ f l from
    RingHom.ext fun f => ext fun l _ => hm _ f l (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro f l hl
    by_cases hc : c.Allows l.length
    · rw [← split_tail f, map_add, map_add, hC, map_sum, map_sum, add_apply, add_apply,
          sum_apply, sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, ← hX, mul_apply _ _ hc, mul_apply _ _ hc]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp0 : p.1 = []
      · rw [hp0, ← aug_apply, h, zero_mul, zero_mul]
      · have : p.2.length < n := by
          have hne : 0 < p.1.length := Nat.pos_of_ne_zero (by simpa)
          have := split_lengths hp
          omega
        rw [ih _ _ this]
    · rw [apply_long _ hc, apply_long _ hc]
variable [Algebra R S]
omit [Finite α] in
theorem alg_const (φ : Series R α b →ₐ[R] Series S β c) (r : R) :
    φ (const r) = const (algebraMap R S r) :=
  φ.commutes r
theorem alg_ext_aug {φ ψ : Series R α b →ₐ[R] Series S β c}
    (hX : ∀ i, φ (X i) = ψ (X i))
    (h : ∀ i, aug (φ (X i)) = 0) : φ = ψ :=
  AlgHom.coe_ringHom_injective <|
    ring_ext_aug (fun r => (alg_const φ r).trans (alg_const ψ r).symm) hX h
theorem OrderGE.alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := hf.hom φ.toRingHom hx
theorem aug_alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0) (f : Series R α b) :
    aug (φ f) = algebraMap R S (aug f) := by
  let := Fintype.ofFinite α
  have hc (s : S) : aug (const s : Series S β c) = s := const_apply_nil _
  conv_lhs => rw [← split_tail f]
  simp [hx, alg_const, hc]
end
section
variable [CommSemiring R] [Semiring S] [Algebra R S]
variable (f : ∀ n, Bound.fin n ≤ b → S →ₐ[R] TWords R α n)
  (hf : ∀ m n (g : Bound.fin m ≤ .fin n) (h : Bound.fin n ≤ b) (s : S),
    trunc g (f n h s) = f m (g.trans h) s)
include hf
public def ofTruncAlg : S →ₐ[R] Series R α b where
  toFun s := ofTrunc (fun n h => f n h s)
  map_zero' := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), map_zero, map_zero])
  map_one' := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), map_one, map_one])
  map_add' s t := trunc_ext (by
    intro n h
    rw [map_add, trunc_ofTrunc, trunc_ofTrunc, trunc_ofTrunc, map_add] <;>
      exact fun _ _ _ _ => hf ..)
  map_mul' s t := trunc_ext (by
    intro n h
    rw [map_mul, trunc_ofTrunc, trunc_ofTrunc, trunc_ofTrunc, map_mul] <;>
      exact fun _ _ _ _ => hf ..)
  commutes' r := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), AlgHom.commutes, AlgHom.commutes])
theorem trunc_ofTruncAlg (n : ℕ) (h : Bound.fin n ≤ b) (s : S) :
    trunc h (ofTruncAlg f hf s) = f n h s :=
  trunc_ofTrunc (fun n h => f n h s) (fun _ _ _ _ => hf ..) n h
end
section
variable [CommSemiring R] [Finite α]
variable (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
include hx
public def subst : Series R α b →ₐ[R] Series R β b :=
  ofTruncAlg
    (fun n h => (eval (fun i => trunc h (x i)) (prod_eq_zero (by simp [hx]))).comp (trunc h))
    (by
      intro m n g h f
      rw [← AlgHom.comp_apply]
      apply DFunLike.congr_fun
      apply alg_ext_aug
      · simp
      · simp [hx])
@[simp] theorem subst_X (i : α) : subst x hx (X i) = x i := by
  refine trunc_ext fun n h => ?_
  rw [subst, trunc_ofTruncAlg, AlgHom.comp_apply, trunc_X, eval_X]
@[simp] theorem aug_subst (f : Series R α b) : aug (subst x hx f) = aug f :=
  aug_alg _ (by simp [hx]) _
@[simp] theorem subst_const (r : R) : subst x hx (const r) = const r := alg_const _ _
@[simp] theorem subst_W (l : List α) : subst x hx (W l) = (l.map x).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [W_cons, map_mul, subst_X, ih, List.map_cons, List.prod_cons]
theorem OrderGE.subst {f : Series R α b} (hf : f.OrderGE n) :
    (subst x hx f).OrderGE n := hf.alg _ (by simp [hx])
theorem trunc_subst (h : c ≤ b) (f : Series R α b) :
    trunc h (subst x hx f) =
      subst (fun i => trunc h (x i)) (by simp [hx]) (trunc h f) := by
  simp only [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]
theorem subst_subst [Finite β] (y : β → Series R γ b) (hy : ∀ i, aug (y i) = 0)
    (f : Series R α b) :
    subst y hy (subst x hx f) = subst (fun i => subst y hy (x i)) (by simp [hx]) f := by
  rw [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]
theorem map_subst [CommSemiring S] (φ : R →+* S) (f : Series R α b) :
    map φ (subst x hx f) =
      subst (fun i => map φ (x i)) (by simp [hx]) (map φ f) := by
  let y := fun i => map φ (x i)
  have hy : ∀ i, aug (y i) = 0 := by simp [y, hx]
  suffices h : (map φ).comp (subst x hx).toRingHom =
      (subst y hy).toRingHom.comp (map φ) from DFunLike.congr_fun h f
  apply ring_ext_aug
  · simp
  · simp [y]
  · simp [hx]
omit hx in
@[simp] theorem subst_id (f : Series R α b) :
    subst X aug_X f = f :=
  DFunLike.congr_fun (g := AlgHom.id R _) (alg_ext_aug (by simp) (by simp)) f
end
section
variable [CommSemiring R] [Finite α]
theorem subst_fin (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0) :
    subst x hx = eval x (prod_eq_zero hx) := alg_ext (by simp)
theorem subst_fin_apply (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (f : TWords R α n) :
    subst x hx f = ∑ w : Word α n, f w • (w.val.map x).prod := by
  rw [subst_fin, eval_apply]
theorem subst_apply (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) (l : List β) :
    subst x hx f l = ∑ w : Word α l.length, f w • (w.val.map x).prod l := by
  by_cases hl : b.Allows l.length
  · have h := Bound.fin_le.mpr hl
    have h' : (Bound.fin l.length).Allows l.length := le_rfl
    rw [← trunc_apply h _ h', trunc_subst, subst_fin_apply, sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_apply, trunc_apply _ _ w.isLe, ← trunc_apply h (w.val.map x).prod h',
        map_list_prod, List.map_map, Function.comp_def]
  · simp [apply_long _ hl]
end
theorem map_ring_inverse {M N F : Type*} [MonoidWithZero M] [MonoidWithZero N]
    [FunLike F M N] [MonoidHomClass F M N] (φ : F) {x : M} (h : IsUnit x) :
    φ (Ring.inverse x) = Ring.inverse (φ x) :=
  left_inv_eq_right_inv (by rw [← map_mul, Ring.inverse_mul_cancel _ h, map_one])
    (Ring.mul_inverse_cancel _ (h.map φ))
variable [CommRing R]
private theorem geom {f : TWords R α n} (hf : aug f = 1) :
    let g := ∑ i ∈ Finset.range (n+1), (1 - f)^i
    f * g = 1 ∧ g * f = 1 := by
  have hz : (1-f)^(n+1) = 0 := pow_eq_zero (by simp [hf])
  constructor
  · simpa [hz] using mul_neg_geom_sum (1-f) (n+1)
  · simpa [hz] using geom_sum_mul_neg (1-f) (n+1)
private theorem unit_fin {f : TWords R α n} (hf : aug f = 1) : IsUnit f :=
  isUnit_iff_exists.mpr ⟨_, geom hf⟩
theorem isUnit_of_aug_one {f : Series R α b} (hf : aug f = 1) : IsUnit f := by
  let g := ofTrunc (fun _ h => Ring.inverse (trunc h f))
  have hu (n) (h : Bound.fin n ≤ b) : IsUnit (trunc h f) := unit_fin (by simp [hf])
  have hg (n) (h : Bound.fin n ≤ b) : trunc h g = Ring.inverse (trunc h f) :=
    trunc_ofTrunc _ (fun _ _ _ _ => by rw [map_ring_inverse _ (hu ..), trunc_trunc]) n h
  refine isUnit_iff_exists.mpr ⟨g, trunc_ext fun n h => ?_, trunc_ext fun n h => ?_⟩
  · rw [map_mul, map_one, hg, Ring.mul_inverse_cancel _ (hu n h)]
  · rw [map_mul, map_one, hg, Ring.inverse_mul_cancel _ (hu n h)]
theorem isUnit_iff {f : Series R α b} : IsUnit f ↔ IsUnit (aug f) := by
  refine ⟨fun h => h.map aug, ?_⟩
  rintro ⟨u, hu⟩
  have h : aug (C (↑(u⁻¹ : Rˣ) : R) * f) = 1 := by
    rw [map_mul, ← hu]
    rw [show aug (C (↑(u⁻¹ : Rˣ) : R) : Series R α b) = _ from const_apply_nil _]
    exact Units.inv_mul u
  simpa [← mul_assoc, ← map_mul] using
    (u.isUnit.map C).mul (isUnit_of_aug_one h)
theorem inverse_eq_sum {f : TWords R α n} (hf : aug f = 1) :
    Ring.inverse f = ∑ i ∈ Finset.range (n+1), (1-f)^i :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (isUnit_of_aug_one hf)) (geom hf).1
@[simp] theorem aug_inverse (f : Series R α b) :
    aug (Ring.inverse f) = Ring.inverse (aug f) := by
  by_cases h : IsUnit f
  · exact map_ring_inverse _ h
  · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ (mt isUnit_iff.mpr h), map_zero]
@[simp] theorem trunc_inverse (h : c ≤ b) (f : Series R α b) :
    trunc h (Ring.inverse f) = Ring.inverse (trunc h f) := by
  by_cases hu : IsUnit f
  · exact map_ring_inverse _ hu
  · have hu' : ¬ IsUnit (trunc h f) := by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]
@[simp] theorem subst_inverse [Finite α] (x : α → Series R β b)
    (hx : ∀ i, aug (x i) = 0) (f : Series R α b) :
    subst x hx (Ring.inverse f) = Ring.inverse (subst x hx f) := by
  by_cases hu : IsUnit f
  · exact map_ring_inverse _ hu
  · have hu' : ¬ IsUnit (subst x hx f) := by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]
public def principal (R α : Type*) [CommRing R] (b : Bound) : Submonoid (Series R α b) where
  carrier := {f | aug f = 1}
  one_mem' := map_one aug
  mul_mem' := by simp +contextual
@[simp] theorem mem_principal {f : Series R α b} :
    f ∈ principal R α b ↔ aug f = 1 := Iff.rfl
@[simp] theorem aug_principal (f : principal R α b) : aug (f : Series R α b) = 1 := f.property
public instance : Group (principal R α b) where
  inv f := ⟨Ring.inverse f.val, by simp [Ring.inverse_one]⟩
  inv_mul_cancel f := Subtype.ext (Ring.inverse_mul_cancel _ (isUnit_of_aug_one f.property))
@[simp] theorem coe_principal_inv (f : principal R α b) :
    ((f⁻¹ : principal R α b) : Series R α b) = Ring.inverse f.val := rfl
end Series
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.PathBasis ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Path.Homotopic.Quotient Series
public structure PathBasis (C : Type*) [TopologicalSpace C] (α : Type*) where
  equiv {x y : C} : πpath x y ≃ FreeGroup α
  equiv_trans {x y z : C} (p : πpath x y) (q : πpath y z) :
    equiv (p.trans q) = equiv q * equiv p
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.ext_iff.{_su0, _su1} {C : Type _su0} {inst : TopologicalSpace.{_su0} C} {α : Type _su1} {x y : OAI.NumberTheory.Transcendence.Curves.PathBasis.{_su0, _su1} C α} : Eq.{max (_su0 + 1) (_su1 + 1)} x y ↔ Eq.{max (_su0 + 1) (_su1 + 1)} (@OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv.{_su0, _su1} C inst α x) (@OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv.{_su0, _su1} C inst α y) := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.ext.{_su0, _su1} {C : Type _su0} {inst : TopologicalSpace.{_su0} C} {α : Type _su1} {x y : OAI.NumberTheory.Transcendence.Curves.PathBasis.{_su0, _su1} C α} : Eq.{max (_su0 + 1) (_su1 + 1)} (@OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv.{_su0, _su1} C inst α x) (@OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv.{_su0, _su1} C inst α y) → Eq.{max (_su0 + 1) (_su1 + 1)} x y := by cases x; cases y; intros; simp_all
@[simp] theorem _simp_a73b_equiv_trans_1.{_su0, _su1} : ∀ {C : Type _su0} [inst : TopologicalSpace.{_su0} C] {α : Type _su1} (self : OAI.NumberTheory.Transcendence.Curves.PathBasis.{_su0, _su1} C α) {x y z : C} (p : OAI.NumberTheory.Transcendence.Curves.πpath.{_su0} x y) (q : OAI.NumberTheory.Transcendence.Curves.πpath.{_su0} y z), Eq.{_su1 + 1} ((OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv.{_su0, _su1} self) (Path.Homotopic.Quotient.trans.{_su0} p q)) (HMul.hMul.{_su1, _su1, _su1} ((OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv.{_su0, _su1} self) q) ((OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv.{_su0, _su1} self) p)) := @_root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_trans.{_su0, _su1}
variable {C D α β R S : Type*} [TopologicalSpace C] [TopologicalSpace D]
variable {a x y z : C} {n : ℕ}
namespace PathBasis
variable (b : PathBasis C α)
@[simp] theorem equiv_cast (p : πpath x y) {u v : C} (hx : u = x) (hy : v = y) :
    b.equiv (p.cast hx hy) = b.equiv p := by subst u v; simp
public def loops (x : C) : FundamentalGroup C x ≃* FreeGroup α where
  __ := b.equiv
  map_mul' p q := b.equiv_trans q p
theorem loops_apply (p : FundamentalGroup C x) :
    b.loops x p = b.equiv p := rfl
@[simp] theorem equiv_refl (x : C) : b.equiv (refl x) = 1 := map_one (b.loops x)
@[simp] theorem equiv_symm (p : πpath x y) :
    b.equiv p.symm = (b.equiv p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← equiv_trans, trans_symm, equiv_refl])
public def refPath (x y : C) : πpath x y := b.equiv.symm 1
@[simp] theorem equiv_refPath (x y : C) : b.equiv (b.refPath x y) = 1 :=
  b.equiv.apply_symm_apply _
@[simp] theorem refPath_self (x : C) : b.refPath x x = refl x :=
  b.equiv.injective (by simp)
@[simp] theorem refPath_symm (x y : C) : (b.refPath x y).symm = b.refPath y x :=
  b.equiv.injective (by simp)
@[simp] theorem refPath_trans (x y z : C) :
    (b.refPath x y).trans (b.refPath y z) = b.refPath x z :=
  b.equiv.injective (by simp)
include b in
theorem joined (x y : C) : Joined x y := by
  obtain ⟨p, _⟩ := mk_surjective (b.refPath x y)
  exact ⟨p⟩
public def gen (x : C) (i : α) : πpath x x := b.equiv.symm (FreeGroup.of i)
@[simp] theorem equiv_gen (x : C) (i : α) :
    b.equiv (b.gen x i) = FreeGroup.of i := b.equiv.apply_symm_apply _
theorem gen_change_point (x y : C) (i : α) :
    b.gen y i =
      (b.refPath y x).trans ((b.gen x i).trans (b.refPath x y)) :=
  b.equiv.injective (by simp)
theorem hom_ext {M : Type*} [Monoid M] {f g : FundamentalGroup C x →* M}
    (h : ∀ i, f (b.gen x i) = g (b.gen x i)) : f = g := by
  let e := (b.loops x).symm
  have he : f.comp e.toMonoidHom = g.comp e.toMonoidHom := FreeGroup.ext_hom _ _ h
  exact MonoidHom.ext fun p => by
    obtain ⟨q, rfl⟩ := e.surjective p
    exact DFunLike.congr_fun he q
public def reindex (e : α ≃ β) : PathBasis C β where
  equiv := b.equiv.trans (FreeGroup.freeGroupCongr e).toEquiv
  equiv_trans p q := by
    change FreeGroup.freeGroupCongr e (b.equiv _) = _
    rw [equiv_trans, map_mul]
    rfl
theorem reindex_equiv (e : α ≃ β) (p : πpath x y) :
    (b.reindex e).equiv p = FreeGroup.freeGroupCongr e (b.equiv p) := rfl
@[simp] theorem reindex_refPath (e : α ≃ β) (x y : C) :
    (b.reindex e).refPath x y = b.refPath x y :=
  (b.reindex e).equiv.injective (by rw [equiv_refPath, reindex_equiv]; simp)
@[simp] theorem reindex_gen (e : α ≃ β) (x : C) (i : β) :
    (b.reindex e).gen x i = b.gen x (e.symm i) :=
  (b.reindex e).equiv.injective (by rw [equiv_gen, reindex_equiv]; simp)
public def toLoop (path : ∀ x : C, πpath a x) (x y : C) :
    πpath x y ≃ FundamentalGroup C a :=
  show πpath x y ≃ πpath a a from
  { toFun := fun p => (path x).trans (p.trans (path y).symm)
    invFun := fun q => (path x).symm.trans (q.trans (path y))
    left_inv := by intro; simp
    right_inv := by intro; simp }
section
variable (path : ∀ x : C, πpath a x) (e : FundamentalGroup C a ≃* FreeGroup α)
public def ofFundamentalGroup : PathBasis C α where
  equiv := (toLoop path _ _).trans e.toEquiv
  equiv_trans {x y z} p q := by
    change e ((path x).trans ((p.trans q).trans (path z).symm)) =
      e ((path y).trans (q.trans (path z).symm)) *
        e ((path x).trans (p.trans (path y).symm))
    rw [← map_mul, FundamentalGroup.mul_def]
    simp
theorem ofFundamentalGroup_equiv (p : πpath x y) :
    (ofFundamentalGroup path e).equiv p =
      e ((path x).trans (p.trans (path y).symm)) := rfl
theorem ofFundamentalGroup_refPath (x y : C) :
    (ofFundamentalGroup path e).refPath x y = (path x).symm.trans (path y) := by
  apply (ofFundamentalGroup path e).equiv.injective
  rw [equiv_refPath, ofFundamentalGroup_equiv]
  simp
  exact (map_one e).symm
theorem ofFundamentalGroup_loops (h : path a = refl a) :
    (ofFundamentalGroup path e).loops a = e := by
  ext p
  rw [loops_apply, ofFundamentalGroup_equiv, h]
  simp
theorem ofFundamentalGroup_gen (h : path a = refl a) (i : α) :
    (ofFundamentalGroup path e).gen a i = e.symm (FreeGroup.of i) :=
  congrArg (fun f => MulEquiv.symm f (FreeGroup.of i)) (ofFundamentalGroup_loops path e h)
end
theorem exists_ofFundamentalGroup [PathConnectedSpace C]
    (e : FundamentalGroup C a ≃* FreeGroup α) :
    ∃ b : PathBasis C α, b.loops a = e := by
  classical
  let p : ∀ x : C, πpath a x := fun x => .mk (PathConnectedSpace.somePath a x)
  exact ⟨ofFundamentalGroup (Function.update p a (refl a)) e,
    ofFundamentalGroup_loops _ _ (Function.update_self ..)⟩
end PathBasis
public structure PathSeries (C : Type*) [TopologicalSpace C] (R : Type*) [CommRing R]
    (β : Type*) (n : ℕ) where
  app {x y : C} : πpath x y → TWords R β n
  aug_app {x y : C} (p : πpath x y) : aug (app p) = 1
  app_trans {x y z : C} (p : πpath x y) (q : πpath y z) :
    app (p.trans q) = app q * app p
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.ext_iff.{_su0, _su1, _su2} {C : Type _su0} {inst : TopologicalSpace.{_su0} C} {R : Type _su1} {inst_1 : CommRing.{_su1} R} {β : Type _su2} {n : ℕ} {x y : OAI.NumberTheory.Transcendence.Curves.PathSeries.{_su0, _su1, _su2} C R β n} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y ↔ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (@OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_su0, _su1, _su2} C inst R inst_1 β n x) (@OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_su0, _su1, _su2} C inst R inst_1 β n y) := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.ext.{_su0, _su1, _su2} {C : Type _su0} {inst : TopologicalSpace.{_su0} C} {R : Type _su1} {inst_1 : CommRing.{_su1} R} {β : Type _su2} {n : ℕ} {x y : OAI.NumberTheory.Transcendence.Curves.PathSeries.{_su0, _su1, _su2} C R β n} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (@OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_su0, _su1, _su2} C inst R inst_1 β n x) (@OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_su0, _su1, _su2} C inst R inst_1 β n y) → Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y := by cases x; cases y; intros; simp_all
@[simp] theorem _simp_a73b_app_trans_2.{_su0, _su1, _su2} : ∀ {C : Type _su0} [inst : TopologicalSpace.{_su0} C] {R : Type _su1} [inst_1 : CommRing.{_su1} R] {β : Type _su2} {n : ℕ} (self : OAI.NumberTheory.Transcendence.Curves.PathSeries.{_su0, _su1, _su2} C R β n) {x y z : C} (p : OAI.NumberTheory.Transcendence.Curves.πpath.{_su0} x y) (q : OAI.NumberTheory.Transcendence.Curves.πpath.{_su0} y z), Eq.{max (_su1 + 1) (_su2 + 1)} (OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_su0, _su1, _su2} self (Path.Homotopic.Quotient.trans.{_su0} p q)) (HMul.hMul.{max _su1 _su2, max _su1 _su2, max _su1 _su2} (OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_su0, _su1, _su2} self q) (OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_su0, _su1, _su2} self p)) := @_root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_trans.{_su0, _su1, _su2}
@[simp] theorem _simp_a73b_aug_app_3.{_su0, _su1, _su2} : ∀ {C : Type _su0} [inst : TopologicalSpace.{_su0} C] {R : Type _su1} [inst_1 : CommRing.{_su1} R] {β : Type _su2} {n : ℕ} (self : OAI.NumberTheory.Transcendence.Curves.PathSeries.{_su0, _su1, _su2} C R β n) {x y : C} (p : OAI.NumberTheory.Transcendence.Curves.πpath.{_su0} x y), Eq.{_su1 + 1} (OAI.NumberTheory.Transcendence.Curves.Series.aug.{_su2, _su1} (OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_su0, _su1, _su2} self p)) 1 := @_root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.aug_app.{_su0, _su1, _su2}
namespace PathSeries
variable [CommRing R] (s : PathSeries C R β n)
@[simp] theorem app_cast (p : πpath x y) {u v : C} (hx : u = x) (hy : v = y) :
    s.app (p.cast hx hy) = s.app p := by subst u v; simp
theorem isUnit_app (p : πpath x y) : IsUnit (s.app p) := isUnit_of_aug_one (s.aug_app p)
@[simp] theorem app_refl (x : C) : s.app (refl x) = 1 :=
  (s.isUnit_app (refl x)).mul_left_cancel (by rw [← app_trans, refl_trans, mul_one])
@[simp] theorem app_symm (p : πpath x y) :
    s.app p.symm = Ring.inverse (s.app p) :=
  (s.isUnit_app p).mul_left_cancel (by
    rw [Ring.mul_inverse_cancel _ (s.isUnit_app p), ← app_trans]
    simp)
public def loopHom (x : C) : FundamentalGroup C x →* TWords R β n where
  toFun := s.app
  map_one' := s.app_refl x
  map_mul' p q := s.app_trans q p
theorem loopHom_apply (p : FundamentalGroup C x) :
    s.loopHom x p = s.app p := rfl
public def pull (f : C(D,C)) : PathSeries D R β n where
  app p := s.app (p.map f)
  aug_app := by simp
  app_trans := by simp
@[simp] theorem pull_app (f : C(D,C)) {x y : D} (p : πpath x y) :
    (s.pull f).app p = s.app (p.map f) := rfl
end PathSeries
namespace Series
variable [CommRing R] {d : Bound}
public def magnusPrincipal (R : Type*) [CommRing R] (d : Bound) :
    FreeGroup α →* principal R α d :=
  FreeGroup.lift (fun i => ⟨1 + X i, by simp⟩)
public def magnus (R : Type*) [CommRing R] (d : Bound) :
    FreeGroup α →* Series R α d :=
  (principal R α d).subtype.comp (magnusPrincipal R d)
@[simp] theorem aug_magnus (g : FreeGroup α) :
    aug (magnus R d g) = 1 := aug_principal (magnusPrincipal R d g)
@[simp] theorem magnus_of (i : α) :
    magnus R d (FreeGroup.of i) = 1 + X i := by
  simp [magnus, magnusPrincipal]
@[simp] theorem trunc_magnus {c : Bound} (h : c ≤ d) (g : FreeGroup α) :
    trunc h (magnus R d g) = magnus R c g :=
  DFunLike.congr_fun (f := (trunc h).toMonoidHom.comp (magnus R d))
    (FreeGroup.ext_hom _ _ (by simp)) g
@[simp] theorem map_magnus [CommRing S] (φ : R →+* S) (g : FreeGroup α) :
    map φ (magnus R d g) = magnus S d g :=
  DFunLike.congr_fun (f := (map φ).toMonoidHom.comp (magnus R d))
    (FreeGroup.ext_hom _ _ (by simp)) g
end Series
namespace PathBasis
variable (b : PathBasis C α)
public def betti (R : Type*) [CommRing R] (n : ℕ) (p : πpath x y) : TWords R α n :=
  magnus R _ (b.equiv p)
variable [CommRing R]
@[simp] theorem betti_cast (p : πpath x y) {u v : C} (hx : u = x) (hy : v = y) :
    b.betti R n (p.cast hx hy) = b.betti R n p := by subst u v; simp
@[simp] theorem aug_betti (p : πpath x y) : aug (b.betti R n p) = 1 := aug_magnus _
@[simp] theorem betti_nil (p : πpath x y) : b.betti R n p [] = 1 :=
  (b.aug_betti (R := R) (n := n) p)
@[simp] theorem betti_refl (x : C) : b.betti R n (refl x) = 1 := by simp [betti]
@[simp] theorem betti_refPath (x y : C) : b.betti R n (b.refPath x y) = 1 := by simp [betti]
@[simp] theorem betti_gen (x : C) (i : α) : b.betti R n (b.gen x i) = 1 + X i := by simp [betti]
@[simp] theorem betti_trans (p : πpath x y) (q : πpath y z) :
    b.betti R n (p.trans q) = b.betti R n q * b.betti R n p := by simp [betti]
@[simp] theorem map_betti [CommRing S] (φ : R →+* S) (p : πpath x y) :
    Series.map φ (b.betti R n p) = b.betti S n p := map_magnus φ _
@[simp] theorem trunc_betti {m : ℕ} (h : Bound.fin m ≤ .fin n) (p : πpath x y) :
    trunc h (b.betti R n p) = b.betti R m p := trunc_magnus h _
public def bettiSeries (R : Type*) [CommRing R] (n : ℕ) : PathSeries C R α n where
  app := b.betti R n
  aug_app := b.aug_betti
  app_trans := b.betti_trans
@[simp] theorem bettiSeries_app (p : πpath x y) :
    (b.bettiSeries R n).app p = b.betti R n p := rfl
theorem isUnit_betti (p : πpath x y) : IsUnit (b.betti R n p) :=
  isUnit_of_aug_one (b.aug_betti p)
@[simp] theorem betti_symm (p : πpath x y) :
    b.betti R n p.symm = Ring.inverse (b.betti R n p) :=
  (b.bettiSeries R n).app_symm p
variable [Finite α]
theorem betti_induction (x y : C) ⦃R : Type*⦄ [CommRing R] {n : ℕ}
    {P : TWords R α n → Prop}
    (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (r : R) f, P f → P (r • f))
    (path : ∀ p : πpath x y, P (b.betti R n p))
    (f : TWords R α n) : P f := by
  refine Series.induction ?_ add smul ?_ f
  · simpa using smul 0 _ (path (b.refPath x y))
  · intro l hl
    clear hl
    suffices h : ∀ p : πpath x y, P (b.betti R n p * W l) by
      simpa using h (b.refPath x y)
    induction l with
    | nil => simpa
    | cons i l ih =>
      intro p
      have h := add _ _ (ih ((b.gen x i).trans p)) (smul (-1) _ (ih p))
      rw [betti_trans, betti_gen, mul_add, mul_one, add_mul, neg_one_smul,
          add_comm _ (_ * _ * _), add_assoc, add_neg_cancel, add_zero, mul_assoc,
          ← W_cons] at h
      exact h
theorem span_betti (x y : C) :
    Submodule.span R (Set.range (b.betti R n : πpath x y → _)) = ⊤ := by
  refine top_unique fun f hf => ?_
  clear hf
  induction f using b.betti_induction x y with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p => exact Submodule.subset_span ⟨p, rfl⟩
theorem betti_ext (x y : C) {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : TWords R α n →ₗ[R] M}
    (h : ∀ p : πpath x y, f (b.betti R n p) = g (b.betti R n p)) : f = g := by
  refine LinearMap.ext fun u => ?_
  induction u using b.betti_induction x y with
  | add _ _ i j => rw [map_add, map_add, i, j]
  | smul _ _ i => rw [map_smul, map_smul, i]
  | path p => exact h p
section
variable (s : PathSeries C R β n)
public def liftLoop (x : C) : TWords R α n →ₐ[R] TWords R β n :=
  Series.subst (fun i => s.app (b.gen x i) - 1) (by simp)
@[simp] theorem liftLoop_X (x : C) (i : α) :
    b.liftLoop s x (X i) = s.app (b.gen x i) - 1 := subst_X ..
@[simp] theorem liftLoop_betti (p : πpath x x) :
    b.liftLoop s x (b.betti R n p) = s.app p := by
  have h : (b.liftLoop s x).toMonoidHom.comp ((b.bettiSeries R n).loopHom x) =
      s.loopHom x := by
    apply b.hom_ext
    intro i
    change b.liftLoop s x (b.betti R n _) = s.app _
    simp
  exact DFunLike.congr_fun h p
public def lift (x y : C) : TWords R α n →ₗ[R] TWords R β n :=
  (LinearMap.mulLeft R (s.app (b.refPath x y))).comp (b.liftLoop s x).toLinearMap
theorem lift_apply (x y : C) (f : TWords R α n) :
    b.lift s x y f = s.app (b.refPath x y) * b.liftLoop s x f := rfl
theorem lift_self (x : C) :
    b.lift s x x = (b.liftLoop s x).toLinearMap :=
  LinearMap.ext fun _ => by simp [lift_apply]
@[simp] theorem lift_one (x y : C) :
    b.lift s x y 1 = s.app (b.refPath x y) := by simp [lift_apply]
@[simp] theorem lift_betti (p : πpath x y) :
    b.lift s x y (b.betti R n p) = s.app p := by
  have h : b.betti R n p = b.betti R n (p.trans (b.refPath y x)) := by simp
  rw [h, lift_apply, liftLoop_betti, ← s.app_trans]
  simp
theorem lift_mul (x y z : C) (f g : TWords R α n) :
    b.lift s x z (f * g) = b.lift s y z f * b.lift s x y g := by
  induction f using b.betti_induction y z with
  | add _ _ i j => rw [add_mul, map_add, i, j, map_add, add_mul]
  | smul _ _ i => rw [smul_mul_assoc, map_smul, i, map_smul, smul_mul_assoc]
  | path q =>
    induction g using b.betti_induction x y with
    | add _ _ i j => rw [mul_add, map_add, i, j, map_add, mul_add]
    | smul _ _ i => rw [mul_smul_comm, map_smul, i, map_smul, mul_smul_comm]
    | path p => rw [← betti_trans, lift_betti, s.app_trans, lift_betti, lift_betti]
@[simp] theorem aug_liftLoop (x : C) (f : TWords R α n) :
    aug (b.liftLoop s x f) = aug f := aug_subst ..
@[simp] theorem aug_lift (x y : C) (f : TWords R α n) :
    aug (b.lift s x y f) = aug f := by simp [lift_apply]
theorem orderGE_lift (x y : C) {f : TWords R α n} {m : ℕ}
    (hf : f.OrderGE m) : (b.lift s x y f).OrderGE m := by
  rw [lift_apply, liftLoop]
  exact (hf.subst _ _).mul_left _
theorem lift_W (x y : C) (l : List α) :
    b.lift s x y (W l) =
      s.app (b.refPath x y) * (l.map (fun i => s.app (b.gen x i) - 1)).prod := by
  rw [lift_apply, liftLoop, subst_W]
theorem map_lift [CommRing S] (s' : PathSeries C S β n) (φ : R →+* S)
    (x y : C) (h : ∀ p : πpath x y, Series.map φ (s.app p) = s'.app p)
    (f : TWords R α n) :
    Series.map φ (b.lift s x y f) = b.lift s' x y (Series.map φ f) := by
  induction f using b.betti_induction x y with
  | add _ _ i j => simp only [map_add, i, j]
  | smul _ _ i => simp only [map_smul_coeff, map_smul, i]
  | path _ => rw [lift_betti, h, map_betti, lift_betti]
theorem trunc_lift {m : ℕ} (s' : PathSeries C R β m) (hle : Bound.fin m ≤ .fin n)
    (x y : C) (h : ∀ p : πpath x y, trunc hle (s.app p) = s'.app p)
    (f : TWords R α n) :
    trunc hle (b.lift s x y f) = b.lift s' x y (trunc hle f) := by
  induction f using b.betti_induction x y <;> simp [*]
end
public def push (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis D β)
    (f : C(C,D)) (x y : C) : TWords R α n →ₗ[R] TWords R β n :=
  b.lift ((b'.bettiSeries R n).pull f) x y
section
variable (b' : PathBasis D β) (f : C(C,D))
@[simp] theorem push_betti (p : πpath x y) :
    b.push R n b' f x y (b.betti R n p) = b'.betti R n (p.map f) :=
  b.lift_betti ((b'.bettiSeries R n).pull f) p
@[simp] theorem aug_push (x y : C) (v : TWords R α n) :
    aug (b.push R n b' f x y v) = aug v := b.aug_lift ..
theorem orderGE_push (x y : C) {v : TWords R α n} {m : ℕ} (h : v.OrderGE m) :
    (b.push R n b' f x y v).OrderGE m := b.orderGE_lift _ x y h
theorem push_mul (x y z : C) (v w : TWords R α n) :
    b.push R n b' f x z (v * w) =
      b.push R n b' f y z v * b.push R n b' f x y w :=
  b.lift_mul ..
theorem map_push [CommRing S] (φ : R →+* S) (x y : C) (v : TWords R α n) :
    Series.map φ (b.push R n b' f x y v) = b.push S n b' f x y (Series.map φ v) := by
  apply map_lift
  simp
theorem trunc_push {m : ℕ} (h : Bound.fin m ≤ .fin n) (x y : C) (v : TWords R α n) :
    trunc h (b.push R n b' f x y v) = b.push R m b' f x y (trunc h v) := by
  apply trunc_lift
  simp
variable [Finite β]
theorem push_surjective (x y : C) (h : Function.Surjective (fun p : πpath x y => p.map f)) :
    Function.Surjective (b.push R n b' f x y) := by
  intro v
  change v ∈ LinearMap.range _
  induction v using b'.betti_induction (f x) (f y) with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p =>
    obtain ⟨q, rfl⟩ := h p
    exact ⟨_, b.push_betti b' f q⟩
theorem push_push {E γ : Type*} [TopologicalSpace E]
    (b'' : PathBasis E γ) (g : C(D,E)) (x y : C) (v : TWords R α n) :
    b'.push R n b'' g (f x) (f y) (b.push R n b' f x y v) =
      b.push R n b'' (g.comp f) x y v := by
  induction v using b.betti_induction x y <;> simp [*, map_comp]
end
@[simp] theorem push_id (x y : C) (v : TWords R α n) :
    b.push R n b (.id C) x y v = v := by
  induction v using b.betti_induction x y <;> simp [*]
theorem push_bijective [Finite β] (b' : PathBasis D β) (e : C ≃ₜ D) (x y : C) :
    Function.Bijective (b.push R n b' e x y) := by
  have h : Function.LeftInverse (b'.push R n b e.symm (e x) (e y)) (b.push R n b' e x y) := by
    intro v
    simpa [show (e.symm : C(D,C)).comp e = .id C from ContinuousMap.ext e.left_inv] using
      b.push_push b' e b e.symm x y v
  refine ⟨h.injective, fun w => ⟨b'.push R n b e.symm (e x) (e y) w, ?_⟩⟩
  simpa [show (e : C(C,D)).comp e.symm = .id D from ContinuousMap.ext e.right_inv] using
    b'.push_push b e.symm b' e (e x) (e y) w
variable [Finite β]
public def changeBasis (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis C β)
    (x y : C) : TWords R α n ≃ₗ[R] TWords R β n :=
  LinearEquiv.ofLinearMap (b.lift (b'.bettiSeries R n) x y) (b'.lift (b.bettiSeries R n) x y)
    (b'.betti_ext x y (by simp)) (b.betti_ext x y (by simp))
section
variable (b' : PathBasis C β)
variable {γ : Type*} [Finite γ]
@[simp] theorem changeBasis_symm (x y : C) :
    (b.changeBasis R n b' x y).symm = b'.changeBasis R n b x y := rfl
theorem changeBasis_apply (x y : C) (v : TWords R α n) :
    b.changeBasis R n b' x y v = b.lift (b'.bettiSeries R n) x y v := rfl
@[simp] theorem changeBasis_betti (p : πpath x y) :
    b.changeBasis R n b' x y (b.betti R n p) = b'.betti R n p :=
  b.lift_betti (b'.bettiSeries R n) p
@[simp] theorem changeBasis_self (x y : C) :
    b.changeBasis R n b x y = .refl R _ :=
  LinearEquiv.toLinearMap_injective (b.betti_ext x y (by simp))
@[simp] theorem changeBasis_changeBasis (b'' : PathBasis C γ) (x y : C)
    (v : TWords R α n) :
    b'.changeBasis R n b'' x y (b.changeBasis R n b' x y v) =
      b.changeBasis R n b'' x y v := by
  induction v using b.betti_induction x y <;> simp [*]
@[simp] theorem changeBasis_one (x y : C) :
    b.changeBasis R n b' x y 1 = b'.betti R n (b.refPath x y) :=
  b.lift_one (b'.bettiSeries R n) x y
theorem changeBasis_mul (x y z : C) (u v : TWords R α n) :
    b.changeBasis R n b' x z (u * v) =
      b.changeBasis R n b' y z u * b.changeBasis R n b' x y v :=
  b.lift_mul (b'.bettiSeries R n) x y z u v
@[simp] theorem aug_changeBasis (x y : C) (v : TWords R α n) :
    aug (b.changeBasis R n b' x y v) = aug v := b.aug_lift ..
@[simp] theorem orderGE_changeBasis (x y : C) (v : TWords R α n) (m : ℕ) :
    (b.changeBasis R n b' x y v).OrderGE m ↔ v.OrderGE m := by
  refine ⟨fun h => ?_, b.orderGE_lift _ x y⟩
  rw [← (b.changeBasis R n b' x y).symm_apply_apply v, changeBasis_symm]
  exact b'.orderGE_lift _ x y h
theorem map_changeBasis [CommRing S] (φ : R →+* S) (x y : C) (v : TWords R α n) :
    Series.map φ (b.changeBasis R n b' x y v) =
      b.changeBasis S n b' x y (Series.map φ v) := by
  simp only [changeBasis_apply]
  apply map_lift
  simp
theorem trunc_changeBasis {m : ℕ} (h : Bound.fin m ≤ .fin n) (x y : C) (v : TWords R α n) :
    trunc h (b.changeBasis R n b' x y v) =
      b.changeBasis R m b' x y (trunc h v) := by
  simp only [changeBasis_apply]
  apply trunc_lift
  simp
theorem push_id_eq (x y : C) :
    b.push R n b' (.id C) x y = (b.changeBasis R n b' x y).toLinearMap :=
  b.betti_ext x y (by simp)
end
public def transport (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis C β)
    (a : C) (p : πpath x y) : TWords R α n ≃ₗ[R] TWords R β n :=
  (b.changeBasis R n b' a x).trans (Units.mulLeftLinearEquiv R _ (b'.isUnit_betti p).unit)
variable (b' : PathBasis C β)
theorem transport_apply (a : C) (p : πpath x y) (v : TWords R α n) :
    b.transport R n b' a p v =
      b'.betti R n p * b.changeBasis R n b' a x v := rfl
@[simp] theorem transport_betti (p : πpath x y) (q : πpath a x) :
    b.transport R n b' a p (b.betti R n q) = b'.betti R n (q.trans p) := by
  rw [transport_apply, changeBasis_betti, betti_trans]
@[simp] theorem transport_refl (a x : C) :
    b.transport R n b' a (refl x) = b.changeBasis R n b' a x :=
  LinearEquiv.ext fun _ => by simp [transport_apply]
theorem transport_same (a : C) (p : πpath x y) (v : TWords R α n) :
    b.transport R n b a p v = b.betti R n p * v := by simp [transport_apply]
theorem transport_transport {γ : Type*} [Finite γ] (b'' : PathBasis C γ)
    (a : C) (p : πpath x y) (q : πpath y z) (v : TWords R α n) :
    b'.transport R n b'' a q (b.transport R n b' a p v) =
      b.transport R n b'' a (p.trans q) v := by
  induction v using b.betti_induction a x <;> simp [*, -betti_trans]
@[simp] theorem transport_symm (a : C) (p : πpath x y) :
    (b.transport R n b' a p).symm = b'.transport R n b a p.symm :=
  LinearEquiv.ext fun _ => (b.transport R n b' a p).injective (by simp [transport_transport])
@[simp] theorem aug_transport (a : C) (p : πpath x y) (v : TWords R α n) :
    aug (b.transport R n b' a p v) = aug v := by simp [transport_apply]
@[simp] theorem orderGE_transport (a : C) (p : πpath x y) (v : TWords R α n) (m : ℕ) :
    (b.transport R n b' a p v).OrderGE m ↔ v.OrderGE m := by
  constructor
  · intro h
    rw [← (b.transport R n b' a p).symm_apply_apply v, transport_symm, transport_apply]
    exact OrderGE.mul_left (by simpa) _
  · intro h
    rw [transport_apply]
    exact OrderGE.mul_left (by simpa) _
theorem map_transport [CommRing S] (φ : R →+* S) (a : C) (p : πpath x y) (v : TWords R α n) :
    Series.map φ (b.transport R n b' a p v) =
      b.transport S n b' a p (Series.map φ v) := by
  simp [transport_apply, map_changeBasis]
theorem trunc_transport {m : ℕ} (h : Bound.fin m ≤ .fin n)
    (a : C) (p : πpath x y) (v : TWords R α n) :
    trunc h (b.transport R n b' a p v) =
      b.transport R m b' a p (trunc h v) := by
  simp [transport_apply, trunc_changeBasis]
end PathBasis
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial
public structure Line (k : Type) [Field k] where
  d : k[X]
  ne : d ≠ 0
variable {k : Type} [Field k]
namespace Line
variable (L : Line k)
public def R : Type := Localization.Away L.d
public instance : CommRing L.R := inferInstanceAs (CommRing (Localization.Away L.d))
public instance : Algebra k L.R := inferInstanceAs (Algebra k (Localization.Away L.d))
public instance : Algebra k[X] L.R := inferInstanceAs (Algebra k[X] (Localization.Away L.d))
public instance : IsScalarTower k k[X] L.R := inferInstanceAs (IsScalarTower k k[X] (Localization.Away L.d))
public instance : IsLocalization.Away L.d L.R :=
  inferInstanceAs (IsLocalization.Away L.d (Localization.Away L.d))
public instance : IsDomain L.R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
theorem injective : Function.Injective (algebraMap k[X] L.R) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
theorem d_unit : IsUnit (algebraMap k[X] L.R L.d) :=
  IsLocalization.Away.algebraMap_isUnit L.d
public instance : IsPrincipalIdealRing L.R := by
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers L.d) L.R I]
  infer_instance
public def t : L.R := algebraMap k[X] L.R X
variable {M : Type*} [CommRing M] (ι : k →+* M)
public def eval (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : Sol ι L.R :=
  ⟨IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz, fun r => by
    erw [IsScalarTower.algebraMap_apply k k[X] L.R, IsLocalization.Away.lift_eq]
    simp⟩
@[simp] theorem eval_t (z : M) (hz) : L.eval ι z hz L.t = z := by
  change (IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz : L.R →+* M) (algebraMap _ _ X) = z
  erw [IsLocalization.Away.lift_eq]
  simp
variable {ι}
theorem sol_poly (p : Sol ι L.R) (f : k[X]) :
    p (algebraMap _ _ f) = f.eval₂ ι (p L.t) := by
  have h : p.toRingHom.comp (algebraMap k[X] L.R) = eval₂RingHom ι (p L.t) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      simp
    · simp [t]
  exact DFunLike.congr_fun h f
theorem sol_ext {p q : Sol ι L.R} (h : p L.t = q L.t) : p = q := by
  have H : p.toRingHom = q.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers L.d)
    apply DFunLike.ext
    intro f
    simp only [RingHom.coe_comp, Function.comp_apply, Sol.coe_toRingHom]
    rw [L.sol_poly, L.sol_poly, h]
  have := DFunLike.congr_fun H
  exact Sol.ext this
theorem eval_isUnit (p : Sol ι L.R) : IsUnit (L.d.eval₂ ι (p L.t)) := by
  rw [← L.sol_poly]
  exact L.d_unit.map p
public def poles (ι : k →+* ℂ) : Finset ℂ :=
  (L.d.map ι).roots.toFinset
theorem mem_poles (ι : k →+* ℂ) (z : ℂ) : z ∈ L.poles ι ↔ L.d.eval₂ ι z = 0 := by
  simp [poles, mem_roots (Polynomial.map_ne_zero L.ne), IsRoot, eval_map]
public def map {K : Type} [Field K] (ι : k →+* K) : Line K :=
  ⟨L.d.map ι, Polynomial.map_ne_zero L.ne⟩
public def punctured (S : Finset k) : Line k :=
  ⟨∏ a ∈ S, (X - C a), Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _⟩
end Line
public structure Cover (L : Line k) where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra L.R carrier]
  [poly : Algebra k[X] carrier]
  [base : Algebra k carrier]
  [towerPoly : IsScalarTower k[X] L.R carrier]
  [tower : IsScalarTower k L.R carrier]
  [finite : Module.Finite L.R carrier]
  [etale : Algebra.Etale L.R carrier]
namespace Cover
variable {L : Line k}
public noncomputable instance _inst_8183_ring_1 : {k : Type} → [inst : Field.{0} k] → {L : OAI.NumberTheory.Transcendence.Curves.Line k} → (self : OAI.NumberTheory.Transcendence.Curves.Cover L) → CommRing.{0} self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.ring
public noncomputable instance _inst_8183_alg_2 : {k : Type} → [inst : Field.{0} k] → {L : OAI.NumberTheory.Transcendence.Curves.Line k} → (self : OAI.NumberTheory.Transcendence.Curves.Cover L) → Algebra.{0, 0} L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.alg
public noncomputable instance _inst_8183_poly_3 : {k : Type} → [inst : Field.{0} k] → {L : OAI.NumberTheory.Transcendence.Curves.Line k} → (self : OAI.NumberTheory.Transcendence.Curves.Cover L) → Algebra.{0, 0} (Polynomial.{0} k) self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.poly
public noncomputable instance _inst_8183_base_4 : {k : Type} → [inst : Field.{0} k] → {L : OAI.NumberTheory.Transcendence.Curves.Line k} → (self : OAI.NumberTheory.Transcendence.Curves.Cover L) → Algebra.{0, 0} k self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.base
public noncomputable instance _inst_8183_towerPoly_5 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI.NumberTheory.Transcendence.Curves.Line k} (self : OAI.NumberTheory.Transcendence.Curves.Cover L), IsScalarTower.{0, 0, 0} (Polynomial.{0} k) L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.towerPoly
public noncomputable instance _inst_8183_tower_6 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI.NumberTheory.Transcendence.Curves.Line k} (self : OAI.NumberTheory.Transcendence.Curves.Cover L), IsScalarTower.{0, 0, 0} k L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.tower
public noncomputable instance _inst_8183_finite_7 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI.NumberTheory.Transcendence.Curves.Line k} (self : OAI.NumberTheory.Transcendence.Curves.Cover L), Module.Finite.{0, 0} L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.finite
public noncomputable instance _inst_8183_etale_8 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI.NumberTheory.Transcendence.Curves.Line k} (self : OAI.NumberTheory.Transcendence.Curves.Cover L), Algebra.Etale.{0, 0} L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.etale
public instance : CoeSort (Cover L) Type := ⟨carrier⟩
variable (A : Cover L)
public instance : IsScalarTower k k[X] A :=
  .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k L.R A,
      IsScalarTower.algebraMap_apply k k[X] L.R,
      ← IsScalarTower.algebraMap_apply]
public instance : Module.Free L.R A := by infer_instance
public def deg : ℕ := Module.finrank L.R A
public def basis : Module.Basis (Fin A.deg) L.R A := Module.finBasis _ _
public def t : A := algebraMap L.R A L.t
theorem t_eq : A.t = algebraMap k[X] A X :=
  (IsScalarTower.algebraMap_apply k[X] L.R A X).symm
variable {M : Type*} [CommRing M]
public abbrev Pt (ι : k →+* M) := Sol ι A
public def z {ι : k →+* M} (p : A.Pt ι) : M := p A.t
public abbrev Fiber (ι : k →+* M) (z₀ : M) := {p : A.Pt ι // A.z p = z₀}
public def res {ι : k →+* M} (p : A.Pt ι) : Sol ι L.R :=
  p.comp (IsScalarTower.toAlgHom k L.R A)
theorem eval_isUnit {ι : k →+* M} (p : A.Pt ι) :
    IsUnit (L.d.eval₂ ι (A.z p)) := L.eval_isUnit (A.res p)
theorem z_notMem_poles {ι : k →+* ℂ} (p : A.Pt ι) :
    A.z p ∉ L.poles ι :=
  mt (L.mem_poles ..).mp (A.eval_isUnit p).ne_zero
theorem continuous_z [TopologicalSpace M] (ι : k →+* M) :
    Continuous (A.z (ι := ι)) := Sol.continuous_apply _
variable {A} {B : Cover L}
public def pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) : A.Pt ι :=
  p.comp (f.restrictScalars k)
@[simp] theorem pull_apply (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) (a : A) :
    pull f p a = p (f a) := rfl
@[simp] theorem z_pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) :
    A.z (pull f p) = B.z p := by simp [z, t]
theorem continuous_pull [TopologicalSpace M] (f : A →ₐ[L.R] B) (ι : k →+* M) :
    Continuous (pull f (ι := ι)) := Sol.continuous_comp _
public def unit (L : Line k) : Cover L where carrier := L.R
public def unitPt {ι : k →+* M} (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : (unit L).Pt ι :=
  L.eval ι z hz
public def ofRing (L : Line k) (A : Type) [CommRing A] [Algebra L.R A]
    [Module.Finite L.R A] [Algebra.Etale L.R A] : Cover L := by
  letI := Algebra.compHom A (algebraMap k L.R)
  letI := Algebra.compHom A (algebraMap k[X] L.R)
  exact {
    carrier := A
    tower := .of_algebraMap_eq fun _ => rfl
    towerPoly := .of_algebraMap_eq fun _ => rfl }
variable (A) {ι : k →+* M}
public def fiberEquiv (z : M) (hz : IsUnit (L.d.eval₂ ι z)) :
    A.Fiber ι z ≃ Sol (L.eval ι z hz).toRingHom A where
  toFun p := ⟨p.val.toRingHom, fun r => by
    have e : A.res p.val = L.eval ι z hz := L.sol_ext (p.2.trans (L.eval_t ..).symm)
    have := DFunLike.congr_fun e r
    exact this⟩
  invFun p :=
    ⟨⟨p.toRingHom, fun a => by
      rw [IsScalarTower.algebraMap_apply k L.R A, p.commutes']
      exact (L.eval ι z hz).commutes a⟩, by
      change p (algebraMap L.R A _) = _
      rw [p.commutes]
      exact L.eval_t ..⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Algebra ===
section
section
noncomputable section
open KaehlerDifferential TensorProduct
namespace OAI.NumberTheory.Transcendence.Curves
section Omega
variable {k A B C : Type*} [CommRing k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
lemma omega_induction {P : Ω[A⁄k] → Prop} (w : Ω[A⁄k])
    (term : ∀ a b : A, P (a • D k A b)) (add : ∀ w v, P w → P v → P (w+v)) : P w := by
  obtain ⟨w,rfl⟩ := tensorProductTo_surjective k A w
  induction w with
  | zero => simpa using term 0 0
  | tmul a b => rw [Derivation.tensorProductTo_tmul]; exact term a b
  | add w v hw hv => rw [map_add]; exact add _ _ hw hv
noncomputable local instance _linst_510f_of_commMonoid_1.{_su0, _su1, _su2} : ∀ (A : Type _su0) (B : Type _su1) (G : Type _su2) [inst : CommMonoid.{_su2} G] [inst_1 : SMul.{_su0, _su2} A G] [inst_2 : SMul.{_su1, _su2} B G] [IsScalarTower.{_su0, _su2, _su2} A G G] [IsScalarTower.{_su1, _su2, _su2} B G G], SMulCommClass.{_su0, _su1, _su2} A B G := @_root_.SMulCommClass.of_commMonoid.{_su0, _su1, _su2}
section
variable (K : Type*) [CommRing K] [Algebra k K] [Algebra K B] [IsScalarTower k K B]
public def omegaMapTo (f : A →ₐ[k] B) : Ω[A⁄k] →ₗ[k] Ω[B⁄K] :=
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  (KaehlerDifferential.map k K A B).restrictScalars k
@[simp]
lemma omegaMapTo_D (f : A →ₐ[k] B) (a : A) :
    omegaMapTo K f (D k A a) = D K B (f a) :=
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  map_D k K A B a
@[simp]
lemma omegaMapTo_smul (f : A →ₐ[k] B) (a : A) (w : Ω[A⁄k]) :
    omegaMapTo K f (a • w) = f a • omegaMapTo K f w := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  change _ = algebraMap A B a • _
  rw [algebraMap_smul]
  exact LinearMap.map_smul (KaehlerDifferential.map k K A B) a w
lemma omegaMapTo_toAlgHom [Algebra A B] [IsScalarTower k A B] :
    omegaMapTo K (IsScalarTower.toAlgHom k A B) =
      (KaehlerDifferential.map k K A B).restrictScalars k := by
  refine LinearMap.ext ?_
  intro w
  change _ = KaehlerDifferential.map k K A B w
  induction w using omega_induction with
  | term a b => rw [omegaMapTo_smul, omegaMapTo_D,
      LinearMap.map_smul, map_D, IsScalarTower.toAlgHom_apply, algebraMap_smul]; rfl
  | add w v hw hv => rw [map_add, map_add, hw, hv]
end
public def omegaMap (f : A →ₐ[k] B) : Ω[A⁄k] →ₗ[k] Ω[B⁄k] := omegaMapTo k f
@[simp]
lemma omegaMap_D (f : A →ₐ[k] B) (a : A) :
    omegaMap f (D k A a) = D k B (f a) :=
  omegaMapTo_D _ f a
@[simp]
lemma omegaMap_smul (f : A →ₐ[k] B) (a : A) (w : Ω[A⁄k]) :
    omegaMap f (a • w) = f a • omegaMap f w :=
  omegaMapTo_smul _ f a w
@[simp]
lemma omegaMap_id (w : Ω[A⁄k]) : omegaMap (AlgHom.id k A) w = w := by
  induction w using omega_induction <;> simp [*]
lemma omegaMap_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    omegaMap (g.comp f) w = omegaMap g (omegaMap f w) := by
  induction w using omega_induction <;> simp [*]
public def omegaExpr (k : Type*) [CommRing k] [Algebra k A] (l : List (A × A)) : Ω[A⁄k] :=
  (l.map fun p => p.1 • D k A p.2).sum
lemma exists_omegaExpr (w : Ω[A⁄k]) : ∃ l, omegaExpr k l = w := by
  induction w using omega_induction with
  | term a b => exact ⟨[(a,b)], by simp [omegaExpr]⟩
  | add w v hw hv =>
    obtain ⟨l,rfl⟩ := hw
    obtain ⟨m,rfl⟩ := hv
    exact ⟨l++m, by simp [omegaExpr]⟩
end Omega
variable {k A B C : Type*} [Field k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
lemma classOf_eq_zero (w : Ω[A⁄k]) :
    classOf k A w = 0 ↔ ∃ a, D k A a = w :=
  Submodule.Quotient.mk_eq_zero _
@[simp]
lemma classOf_D (a : A) : classOf k A (D k A a) = 0 :=
  (classOf_eq_zero _).mpr ⟨a,rfl⟩
variable (k A) in
lemma classOf_surjective : Function.Surjective (classOf k A) :=
  Submodule.mkQ_surjective _
namespace HdR
section
variable (K : Type*) [Field K] [Algebra k K] [Algebra K B] [IsScalarTower k K B]
public def mapTo (f : A →ₐ[k] B) : HdR k A →ₗ[k] HdR K B :=
  Submodule.liftQ _ (((classOf K B).restrictScalars k).comp (omegaMapTo K f)) <| by
    rintro _ ⟨x,rfl⟩
    change classOf K B (omegaMapTo K f (D k A x)) = 0
    rw [omegaMapTo_D, classOf_D]
@[simp]
lemma mapTo_classOf (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    mapTo K f (classOf k A w) = classOf K B (omegaMapTo K f w) := rfl
end
public def map (f : A →ₐ[k] B) : HdR k A →ₗ[k] HdR k B := mapTo k f
@[simp]
lemma map_classOf (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    map f (classOf k A w) = classOf k B (omegaMap f w) := rfl
@[simp]
lemma map_id (x : HdR k A) : map (AlgHom.id k A) x = x := by
  obtain ⟨w,rfl⟩ := classOf_surjective k A x
  rw [map_classOf, omegaMap_id]
lemma map_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (x : HdR k A) :
    map (g.comp f) x = map g (map f x) := by
  obtain ⟨w,rfl⟩ := classOf_surjective k A x
  rw [map_classOf, map_classOf, map_classOf, omegaMap_comp]
end HdR
section Pushout
variable (k K A B : Type*) [Field k] [Field K] [CommRing A] [CommRing B]
  [Algebra k K] [Algebra k A] [Algebra k B] [Algebra K B] [Algebra A B]
  [IsScalarTower k K B] [IsScalarTower k A B]
noncomputable local instance _linst_510f_of_commMonoid_2.{_su0, _su1, _su2} : ∀ (A : Type _su0) (B : Type _su1) (G : Type _su2) [inst : CommMonoid.{_su2} G] [inst_1 : SMul.{_su0, _su2} A G] [inst_2 : SMul.{_su1, _su2} B G] [IsScalarTower.{_su0, _su2, _su2} A G G] [IsScalarTower.{_su1, _su2, _su2} B G G], SMulCommClass.{_su0, _su1, _su2} A B G := @_root_.SMulCommClass.of_commMonoid.{_su0, _su1, _su2}
namespace HdR
public def mapBase : HdR k A →ₗ[k] HdR K B :=
  mapTo K (IsScalarTower.toAlgHom k A B)
@[simp]
lemma mapBase_classOf (w : Ω[A⁄k]) :
    mapBase k K A B (classOf k A w) = classOf K B (KaehlerDifferential.map k K A B w) := by
  rw [mapBase, mapTo_classOf, omegaMapTo_toAlgHom]; rfl
lemma isBaseChange [h : Algebra.IsPushout k K A B] :
    IsBaseChange K (mapBase k K A B) := by
  refine IsBaseChange.of_right_exact K _ _ _ (f := (D k A).toLinearMap)
    (g := classOf k A) (f' := (D K B).toLinearMap) (g' := classOf K B)
    ?_ ?_ h.out (KaehlerDifferential.isBaseChange k K A B)
    classOf_eq_zero (classOf_surjective k A) classOf_eq_zero (classOf_surjective K B)
  · exact LinearMap.ext fun a => map_D k K A B a
  · exact LinearMap.ext fun w => mapBase_classOf k K A B w
end HdR
lemma SmoothCurve.of_isPushout [Algebra.IsPushout k K A B] [SmoothCurve k A] :
    SmoothCurve K B := by
  let := Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv k K A B)
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquiv k K A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl
end Pushout
noncomputable local instance _linst_510f_rightAlgebra_3.{_su0, _su1, _su2} : {R : Type _su0} → {A : Type _su1} → {B : Type _su2} → [inst : CommSemiring.{_su0} R] → [inst_1 : Semiring.{_su1} A] → [inst_2 : Algebra.{_su0, _su1} R A] → [inst_3 : CommSemiring.{_su2} B] → [inst_4 : Algebra.{_su0, _su2} R B] → Algebra.{_su2, max _su2 _su1} B (TensorProduct.{_su0, _su1, _su2} R A B) := @_root_.Algebra.TensorProduct.rightAlgebra.{_su0, _su1, _su2}
public instance (K : Type*) [Field K] [Algebra k K] [SmoothCurve k A] :
    SmoothCurve K (K ⊗[k] A) :=
  SmoothCurve.of_isPushout k K A _
noncomputable local instance _linst_510f_rightAlgebra_4.{_su0, _su1, _su2} : {R : Type _su0} → {A : Type _su1} → {B : Type _su2} → [inst : CommSemiring.{_su0} R] → [inst_1 : Semiring.{_su1} A] → [inst_2 : Algebra.{_su0, _su1} R A] → [inst_3 : CommSemiring.{_su2} B] → [inst_4 : Algebra.{_su0, _su2} R B] → Algebra.{_su2, max _su2 _su1} B (TensorProduct.{_su0, _su1, _su2} R A B) := @_root_.Algebra.TensorProduct.rightAlgebra.{_su0, _su1, _su2}
lemma HdR.isBaseChange_tensor (k K A : Type*) [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] :
    IsBaseChange K (HdR.mapTo K (Algebra.TensorProduct.includeRight :
      A →ₐ[k] (K ⊗[k] A))) :=
  HdR.isBaseChange k K A _
variable (k A B) in
lemma SmoothCurve.of_etale [SmoothCurve k A] [Algebra A B] [IsScalarTower k A B]
    [Algebra.Etale A B] : SmoothCurve k B := by
  let := Algebra.Smooth.comp k A B
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquivOfFormallyEtale k A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl
public instance [SmoothCurve k A] (a : A) : SmoothCurve k (Localization.Away a) :=
  SmoothCurve.of_etale k A _
public instance (k : Type*) [Field k] : SmoothCurve k (Polynomial k) where
  rankAtStalk := by
    rw [Module.rankAtStalk_eq_of_equiv (polynomialEquiv k),
      Module.rankAtStalk_self]
section Line
variable {k : Type} [Field k]
public instance (L : Line k) : SmoothCurve k L.R := by
  let : Algebra.Etale (Polynomial k) L.R :=
    Algebra.Etale.of_isLocalizationAway L.d
  exact SmoothCurve.of_etale k (Polynomial k) _
public instance {L : Line k} (A : Cover L) : SmoothCurve k A :=
  SmoothCurve.of_etale k L.R A
end Line
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.SolMaps ===
section
section
noncomputable section
open Topology Filter
namespace OAI.NumberTheory.Transcendence.Sol
variable {R A B L : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing L]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
section Restrict
variable {ι : R →+* L}
variable (A) in
public def restrict (q : Sol ι B) : Sol ι A := q.comp (IsScalarTower.toAlgHom R A B)
@[simp] theorem restrict_apply (q : Sol ι B) (a : A) :
    q.restrict A a = q (algebraMap _ _ a) := rfl
variable (A) in
theorem continuous_restrict [TopologicalSpace L] : Continuous (restrict A (ι := ι) (B := B)) :=
  continuous_comp _
variable (A) in
public def restrictC [TopologicalSpace L] : C(Sol ι B, Sol ι A) :=
  ⟨_, continuous_restrict A⟩
@[simp] theorem coe_restrictC [TopologicalSpace L] :
    ⇑(restrictC A (ι := ι) (B := B)) = (restrict A : _ → Sol ι A) := rfl
theorem restrict_injective (S : Submonoid A) [IsLocalization S B] :
    Function.Injective (restrict A (ι := ι) (B := B)) := by
  intro q r h
  apply Sol.ext
  apply DFunLike.congr_fun (f := q.toRingHom) (g := r.toRingHom)
  apply IsLocalization.ringHom_ext S
  exact congrArg toRingHom h
end Restrict
section Away
variable (B) {ι : R →+* L} (s : A) [IsLocalization.Away s B]
public def liftAway (q : Sol ι A) (h : IsUnit (q s)) : Sol ι B :=
  ⟨IsLocalization.Away.lift s (g := q.toRingHom) h, fun a => by
    rw [IsScalarTower.algebraMap_apply R A B, IsLocalization.Away.lift_eq]
    exact q.commutes a⟩
@[simp] theorem liftAway_apply (q : Sol ι A) (h) (a : A) :
    q.liftAway B s h (algebraMap A B a) = q a :=
  IsLocalization.Away.lift_eq s (g := q.toRingHom) h a
@[simp] theorem restrict_liftAway (q : Sol ι A) (h) :
    (q.liftAway B s h).restrict A = q :=
  Sol.ext (liftAway_apply B s q h)
variable {B}
theorem restrict_isUnit (q : Sol ι B) : IsUnit (q.restrict A s) :=
  (IsLocalization.Away.algebraMap_isUnit (S := B) s).map q
theorem range_restrict_away :
    Set.range (restrict A (ι := ι) (B := B)) = {x | IsUnit (x s)} :=
  Set.ext fun x => ⟨by rintro ⟨q,rfl⟩; exact q.restrict_isUnit s,
    fun h => ⟨x.liftAway B s h, restrict_liftAway ..⟩⟩
end Away
open Analytic
variable (A) in
theorem regAt_restrict {k : Reg} {ι : R →+* ℂ} (q : Sol ι B) :
    RegAt k (restrict A) q :=
  q.regAt_comp _
theorem regAt_restrict_iff (S : Submonoid A) [IsLocalization S B] {ι : R →+* ℂ}
    {X : Type*} [TopologicalSpace X] [Plots X] {x : X} {f : X → Sol ι B} {k : Reg} :
    RegAt k (restrict A ∘ f) x ↔ RegAt k f x := by
  refine ⟨fun h => ?_, fun h => (regAt_restrict _ _).comp h⟩
  rw [regAt_iff] at h ⊢
  filter_upwards [h] with y hy b
  obtain ⟨⟨a,s⟩,hb⟩ := IsLocalization.surj S b
  have hn (z : X) : (restrict A ∘ f) z s ≠ 0 :=
    ((IsLocalization.map_units B s).map (f z)).ne_zero
  have eq : (fun z => f z b) =
      (fun z => (restrict A ∘ f) z a / (restrict A ∘ f) z s) := by
    funext z
    rw [eq_div_iff (hn z)]
    change _ * f z _ = f z _
    rw [← map_mul]
    exact congrArg (f z) hb
  rw [eq]
  exact (hy a).div (hy s) (hn y)
section AwayComplex
variable (B) {ι : R →+* ℂ} (s : A) [IsLocalization.Away s B]
public def awayHomeo : Sol ι B ≃ₜ {x : Sol ι A | x s ≠ 0} where
  toFun q := ⟨q.restrict A, (q.restrict_isUnit s).ne_zero⟩
  invFun x := x.val.liftAway B s (isUnit_iff_ne_zero.mpr x.property)
  left_inv _ := restrict_injective (Submonoid.powers s) (restrict_liftAway ..)
  right_inv _ := Subtype.ext (restrict_liftAway ..)
  continuous_toFun := (continuous_restrict _).subtype_mk _
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro x
    apply RegAt.continuousAt (k := .hol)
    rw [← regAt_restrict_iff (Submonoid.powers s)]
    simpa only [Function.comp_def, restrict_liftAway] using
      (regAt_subtype_val (k := .hol) (x := x))
@[simp]
theorem val_awayHomeo (q : Sol ι B) : (awayHomeo B s q).val = q.restrict A := rfl
@[simp]
theorem restrict_awayHomeo_symm (x : {x : Sol ι A | x s ≠ 0}) :
    ((awayHomeo B s).symm x).restrict A = x.val := restrict_liftAway ..
theorem regAt_awayHomeo {k : Reg} (q : Sol ι B) :
    RegAt k (awayHomeo B s) q :=
  regAt_subtype.mpr (regAt_restrict ..)
theorem regAt_awayHomeo_symm {k : Reg} (x : {x : Sol ι A | x s ≠ 0}) :
    RegAt k (awayHomeo B s).symm x := by
  rw [← regAt_restrict_iff (Submonoid.powers s)]
  simpa only [Function.comp_def, restrict_awayHomeo_symm] using
    (regAt_subtype_val (k := k) (x := x))
theorem isOpen_away : IsOpen {x : Sol ι A | x s ≠ 0} :=
  isOpen_ne_fun (continuous_apply _) continuous_const
include s in
theorem isOpenEmbedding_restrict_away :
    IsOpenEmbedding (restrict A (ι := ι) (B := B)) :=
  (isOpen_away _).isOpenEmbedding_subtypeVal.comp (awayHomeo (ι := ι) B s).isOpenEmbedding
theorem exists_chart_away (hne : Nonempty (Sol ι B)) :
    ∃ e : Chart (Sol ι B) (Sol ι A),
      ⇑e = restrict A ∧ e.source = Set.univ ∧ e.target = {x | x s ≠ 0} := by
  let e := RegChart.ofHomeomorph (k := .hol) (awayHomeo (ι := ι) B s)
    (regAt_awayHomeo B s) (regAt_awayHomeo_symm B s)
  obtain ⟨q⟩ := hne
  refine ⟨e.trans (Chart.subtype _ ⟨_,(e q).property⟩), rfl, ?_, ?_⟩
  · erw [RegChart.trans_source, Chart.subtype_source, (isOpen_away _).interior_eq,
      Subtype.coe_preimage_self, Set.preimage_univ, Set.inter_univ]
    rfl
  · erw [RegChart.trans_target, Chart.subtype_target, (isOpen_away _).interior_eq,
      show e.target = Set.univ from rfl, Set.preimage_univ, Set.inter_univ]
end AwayComplex
section Proper
variable {ι : R →+* L}
open Polynomial
theorem isRoot_restrict {b : B} {p : A[X]} (h : aeval b p = 0) (q : Sol ι B) :
    (p.map (q.restrict A).toRingHom).IsRoot (q b) := by
  change (p.map (q.toRingHom.comp (algebraMap A B))).IsRoot (q.toRingHom b)
  rw [IsRoot, ← Polynomial.map_map, eval_map, eval₂_at_apply, eval_map,
    ← aeval_def, h, map_zero]
open scoped NNReal
private theorem continuous_cb {A R : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : R →+* ℂ} {p : A[X]} (hp : p.Monic) :
    Continuous (fun q : Sol ι A => (p.map q.toRingHom).cauchyBound) := by
  simp only [cauchyBound, (hp.map _).leadingCoeff, nnnorm_one, div_one, hp.natDegree_map,
    coeff_map, coe_toRingHom]
  exact Continuous.add (Continuous.finset_sup_apply (fun i _ =>
    (continuous_apply (p.coeff i)).nnnorm)) continuous_const
variable (A) in
theorem isProperMap_restrict [Algebra.IsIntegral A B] {σ : R →+* ℂ} :
    IsProperMap (restrict A (ι := σ) (B := B)) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_restrict _, ?_⟩
  intro 𝒰 x hx
  have hcoord (b : B) : ∃ z : ℂ, Tendsto (fun q => q b) (𝒰 : Filter (Sol σ B)) (𝓝 z) := by
    obtain ⟨p, hp, hb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    obtain ⟨d,hd⟩ := exists_gt (p.map x.toRingHom).cauchyBound
    have hd' : ∀ᶠ q in (𝒰 : Filter (Sol σ B)), (p.map (q.restrict A).toRingHom).cauchyBound < d :=
      ((continuous_cb hp).continuousAt.tendsto.comp hx).eventually (gt_mem_nhds hd)
    have hlim : ↑(𝒰.map fun q => q b) ≤ 𝓟 (Metric.closedBall (0 : ℂ) d) := by
      apply le_principal_iff.mpr
      change ∀ᶠ q in (𝒰 : Filter (Sol σ B)), dist (q b) 0 ≤ d
      filter_upwards [hd'] with q hq
      rw [dist_zero_right]
      exact NNReal.coe_le_coe.mpr
        (((isRoot_restrict hb q).norm_lt_cauchyBound (hp.map _).ne_zero).trans hq).le
    obtain ⟨z,-,hz⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds _ hlim
    exact ⟨z,hz⟩
  choose z hz using hcoord
  let q : Sol σ B :=
    { toFun := z
      map_add' := fun a b => tendsto_nhds_unique_of_eventuallyEq (hz _) ((hz a).add (hz b))
        (.of_forall fun q => map_add q _ _)
      map_mul' := fun a b => tendsto_nhds_unique_of_eventuallyEq (hz _) ((hz a).mul (hz b))
        (.of_forall fun q => map_mul q _ _)
      map_zero' := tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => map_zero q)
      map_one' := tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => map_one q)
      commutes' := fun _ => tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => q.commutes _) }
  refine ⟨q, Sol.ext fun a => tendsto_nhds_unique (hz (algebraMap A B a))
    ((continuous_apply a).continuousAt.tendsto.comp hx), ?_⟩
  exact tendsto_id'.mp (isEmbedding.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hz))
end Proper
section Fiber
variable (B) {ι : R →+* L}
public def restrictFiberEquiv (p : Sol ι A) :
    {q : Sol ι B // q.restrict A = p} ≃ Sol p.toRingHom B where
  toFun q := ⟨q.val.toRingHom, fun a => DFunLike.congr_fun q.property a⟩
  invFun q := ⟨⟨q.toRingHom, fun r => by
    rw [IsScalarTower.algebraMap_apply R A B, q.commutes']
    exact p.commutes r⟩, Sol.ext fun a => q.commutes a⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem finite_restrictFiber [Module.Finite A B] {K : Type*} [Field K]
    {σ : R →+* K} (p : Sol σ A) :
    {q : Sol σ B | q.restrict A = p}.Finite := by
  let := p.toRingHom.toAlgebra
  exact Set.finite_coe_iff.mp (Finite.of_equiv (B →ₐ[A] K)
    ((restrictFiberEquiv B p).trans equivAlgHom).symm)
end Fiber
section Poly
open Polynomial
public def polynomialEquiv (ι : R →+* L) : Sol ι R[X] ≃ L where
  toFun p := p X
  invFun z := ⟨eval₂RingHom ι z, fun a => by rw [Polynomial.algebraMap_eq]; simp⟩
  right_inv z := eval₂_X ..
  left_inv p := by
    apply Sol.ext
    change ∀ a, (eval₂RingHom ι (p X)) a = p.toRingHom a
    apply DFunLike.congr_fun
    apply Polynomial.ringHom_ext
    · intro a; simpa [Polynomial.algebraMap_eq] using (p.commutes a).symm
    · simp
@[simp] theorem polynomialEquiv_apply (ι : R →+* L) (p) : polynomialEquiv ι p = p X := rfl
@[simp] theorem polynomialEquiv_symm_apply (ι : R →+* L) (z) (a : R[X]) :
    (polynomialEquiv ι).symm z a = a.eval₂ ι z := rfl
theorem regAt_polynomialEquiv_symm {k : Reg} (ι : R →+* ℂ) (z) :
    RegAt k (polynomialEquiv ι).symm z := by
  refine regAt_iff.mpr <| .of_forall fun w a => ?_
  induction a using Polynomial.induction_on' with
  | monomial =>
    simp only [polynomialEquiv_symm_apply, eval₂_monomial]
    exact regAt_const.mul (regAt_id.pow _)
  | add a b ha hb => simp only [map_add]; exact ha.add hb
public def polynomialHomeo (ι : R →+* ℂ) : Sol ι R[X] ≃ₜ ℂ where
  toEquiv := polynomialEquiv ι
  continuous_toFun := continuous_apply _
  continuous_invFun := continuous_iff_continuousAt.mpr fun z =>
    (regAt_polynomialEquiv_symm (k := .hol) ι z).continuousAt
@[simp] theorem polynomialHomeo_apply (ι : R →+* ℂ) (p) : polynomialHomeo ι p = p X := rfl
@[simp] theorem polynomialHomeo_symm_apply (ι : R →+* ℂ) (z) (a : R[X]) :
    (polynomialHomeo ι).symm z a = a.eval₂ ι z := rfl
end Poly
end OAI.NumberTheory.Transcendence.Sol
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.ShrinkSpec ===
section
section
noncomputable section
open Polynomial TensorProduct
namespace OAI.NumberTheory.Transcendence.Curves
public def GeoConn (k A : Type) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K], ConnectedSpace (PrimeSpectrum (K ⊗[k] A))
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
public structure Projection (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  t : A
  finite : (aeval (R := k) t).Finite
  L : Line k
  B : Cover L
  [alg : Algebra A B]
  [tower : IsScalarTower k A B]
  t_map : algebraMap A B t = B.t
  away : IsLocalization.Away (aeval t L.d) B
  good : L.d.eval 0 ≠ 0
  one : L.d.eval 1 = 0
  neg_one : L.d.eval (-1) = 0
public noncomputable instance _inst_2ecc_alg_1 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.Projection k A) → Algebra.{0, 0} A self.B.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Projection.alg
public noncomputable instance _inst_2ecc_tower_2 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.Projection k A), IsScalarTower.{0, 0, 0} k A self.B.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Projection.tower
namespace Projection
variable (P : Projection k A)
public def s : A := aeval P.t P.L.d
public instance : IsLocalization.Away P.s P.B := P.away
variable {K : Type} [Field K] {ι : k →+* K}
public def z (x : Sol ι A) := x P.t
@[simp]
lemma z_restrict (y : Sol ι P.B) :
    P.z (y.restrict A) = P.B.z y := by
  rw [z, Sol.restrict_apply, P.t_map]; rfl
lemma apply_s (x : Sol ι A) :
    x P.s = P.L.d.eval₂ ι (P.z x) := by
  let := ι.toAlgebra
  change Sol.equivAlgHom x (aeval _ _) = aeval (P.z x) _
  rw [← aeval_algHom_apply]; rfl
lemma ne_zero_of_z {x : Sol ι A} (h : P.z x = 0) : x P.s ≠ 0 := by
  rw [P.apply_s, h, ← map_zero ι, eval₂_at_apply]
  exact ι.injective.ne P.good
section
variable [Algebra k[X] A] [IsScalarTower k k[X] A]
private lemma z_eq (h : algebraMap k[X] A X = P.t) :
    P.z (ι := ι) = Sol.polynomialEquiv ι ∘ Sol.restrict k[X] := by
  funext x
  simp only [z, Function.comp_apply, Sol.polynomialEquiv_apply, Sol.restrict_apply, h]
end
lemma finite_fiber (a : K) : {x : Sol ι A | P.z x = a}.Finite := by
  let := (aeval (R := k) P.t).toRingHom.toAlgebra
  let : IsScalarTower k k[X] A := .of_algebraMap_eq (fun a => (aeval P.t |>.commutes a).symm)
  let : Module.Finite k[X] A := P.finite
  simp_rw [P.z_eq (aeval_X ..), Function.comp_apply, ← Equiv.eq_symm_apply]
  exact Sol.finite_restrictFiber ..
variable (σ : k →+* ℂ)
lemma isProperMap : IsProperMap (P.z (ι := σ)) := by
  let := (aeval (R := k) P.t).toRingHom.toAlgebra
  let : IsScalarTower k k[X] A := .of_algebraMap_eq (fun a => (aeval P.t |>.commutes a).symm)
  let : Module.Finite k[X] A := P.finite
  rw [P.z_eq (aeval_X ..)]
  exact (Sol.polynomialHomeo σ).isProperMap.comp (Sol.isProperMap_restrict _)
lemma mem_poles (x : Sol σ A) : P.z x ∈ P.L.poles σ ↔ x P.s = 0 := by
  rw [P.apply_s, P.L.mem_poles]
lemma range_restrict :
    Set.range (Sol.restrict A (ι := σ) (B := P.B)) = P.z ⁻¹' U (P.L.poles σ) := by
  rw [Sol.range_restrict_away P.s]
  ext; simp [P.mem_poles]
lemma finite_compl :
    (Set.range (Sol.restrict A (ι := σ) (B := P.B)))ᶜ.Finite := by
  rw [P.range_restrict, ← Set.preimage_compl, U, compl_compl]
  exact (P.L.poles σ).finite_toSet.preimage' fun z _ => P.finite_fiber z
lemma one_mem_poles : 1 ∈ P.L.poles σ := by
  rw [P.L.mem_poles, ← map_one σ, eval₂_at_apply, P.one, map_zero]
lemma neg_one_mem_poles : -1 ∈ P.L.poles σ := by
  rw [P.L.mem_poles, ← map_one σ, ← map_neg, eval₂_at_apply, P.neg_one, map_zero]
lemma two_le_poles : 2 ≤ (P.L.poles σ).card :=
  Finset.one_lt_card.mpr ⟨_,P.one_mem_poles σ,_,P.neg_one_mem_poles σ,by norm_num⟩
end Projection
public class Shrinking : Prop where
  projection (k A : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (S : Finset (MaximalSpectrum A)) :
    ∃ P : Projection k A, ∀ m ∈ S, P.t ∈ m.asIdeal
  inside (k : Type) {A : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (p : Ideal A) [p.IsPrime] (x : A) (hx : x ∉ p) :
    ∃ (L : Line k) (B : Cover L) (_ : Algebra A B) (s : A),
      IsScalarTower k A B ∧ IsLocalization.Away s B ∧ x ∣ s ∧ s ∉ p
lemma Shrinking.rational [Shrinking] [CharZero k] [SmoothCurve k A]
    (S : Finset (Sol (RingHom.id k) A)) :
    ∃ P : Projection k A, ∀ x ∈ S, P.z x = 0 := by
  classical
  let m (x : Sol (RingHom.id k) A) : MaximalSpectrum A :=
    ⟨RingHom.ker x, RingHom.ker_isMaximal_of_surjective x fun a => ⟨_, x.commutes a⟩⟩
  obtain ⟨P,h⟩ := Shrinking.projection k A (S.image m)
  exact ⟨P,fun x hx => h (m x) (Finset.mem_image_of_mem m hx)⟩
open Analytic Topology
public class CurveTopo : Prop where
  chart {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {σ : k →+* ℂ} (x : Sol σ A) :
    ∃ e : Chart (Sol σ A) ℂ, x ∈ e.source
  loc {k : Type} (A : Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (σ : k →+* ℂ) :
    LocallyPathConnectedSpace (Sol σ A)
  finite {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {σ : k →+* ℂ} {X : Type} [TopologicalSpace X]
      (f : C(X, Sol σ A)) (hf : IsOpenEmbedding f) (hfin : (Set.range f)ᶜ.Finite) :
    DenseRange f ∧ (ConnectedSpace X ↔ ConnectedSpace (Sol σ A)) ∧
    ∀ x y : X, Function.Surjective (fun p : πpath x y => p.map f)
public class CurveConn : Prop where
  iff_connected {k : Type} (A : Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (σ : k →+* ℂ) :
    GeoConn k A ↔ ConnectedSpace (Sol σ A)
variable [SmoothCurve k A]
lemma GeoConn.connected [CurveConn] (h : GeoConn k A) (σ : k →+* ℂ) :
    ConnectedSpace (Sol σ A) :=
  (CurveConn.iff_connected A σ).mp h
lemma GeoConn.pathConnected [CurveConn] [CurveTopo] (h : GeoConn k A) (σ : k →+* ℂ) :
    PathConnectedSpace (Sol σ A) := by
  have := CurveTopo.loc A σ
  exact pathConnectedSpace_iff_connectedSpace.mpr (h.connected σ)
namespace Projection
variable [CurveTopo] (P : Projection k A) (σ : k →+* ℂ)
lemma denseRange : DenseRange (Sol.restrict A (B := P.B) (ι := σ)) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).1
lemma connected_iff : ConnectedSpace (Sol σ P.B) ↔ ConnectedSpace (Sol σ A) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).2.1
lemma surjective_path (x y : Sol σ P.B) :
    Function.Surjective (fun p : πpath x y => p.map (Sol.restrictC A)) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).2.2 x y
include σ in
lemma geoConn_iff [CurveConn] : GeoConn k P.B ↔ GeoConn k A := by
  rw [CurveConn.iff_connected _ σ, CurveConn.iff_connected A σ, P.connected_iff]
end Projection
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.ComparisonSpec ===
section
section
noncomputable section
open KaehlerDifferential TensorProduct
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {x y : Sol ι A}
public def regularWord (γ : πpath x y) (w : List Ω[A⁄k]) : ℂ :=
  iteratedIntegral γ (w.map (oneForm ι))
lemma analyticCurve [CurveTopo] [SmoothCurve k A] : IsAnalyticCurve (Sol ι A) :=
  ⟨CurveTopo.chart⟩
namespace regularWord
variable [IsAnalyticCurve (Sol ι A)]
@[simp]
lemma nil (γ : πpath x y) : regularWord γ [] = 1 :=
  iteratedIntegral_nil γ
lemma single_trans {z : Sol ι A} (γ : πpath x y) (δ : πpath y z) (w) :
    regularWord (γ.trans δ) [w] = regularWord γ [w] + regularWord δ [w] :=
  Curves.single_trans γ δ _
@[simp]
lemma single_d (γ : πpath x y) (a : A) :
    regularWord γ [D k A a] = y a - x a := by
  rw [regularWord, List.map_cons, List.map_nil, oneForm_D, Curves.single_d]
public def slot (γ : πpath x y) (u v : List Ω[A⁄k]) :
    Ω[A⁄k] →ₛₗ[ι] ℂ :=
  (iteratedSlot γ (u.map (oneForm ι)) (v.map (oneForm ι))).comp (oneForm ι)
@[simp]
lemma slot_apply (γ : πpath x y) (u v : List Ω[A⁄k]) (w) :
    slot γ u v w = regularWord γ (u ++ w :: v) := by
  rw [regularWord, List.map_append]
  rfl
lemma add (γ : πpath x y) (u : List Ω[A⁄k]) (s t : Ω[A⁄k]) (v : List Ω[A⁄k]) :
    regularWord γ (u ++ (s+t) :: v) =
    regularWord γ (u ++ s :: v) + regularWord γ (u ++ t :: v) := by
  simp only [← slot_apply, map_add]
lemma smul (γ : πpath x y) (u : List Ω[A⁄k]) (a : k) (s : Ω[A⁄k]) (v : List Ω[A⁄k]) :
    regularWord γ (u ++ (a • s) :: v) =
    ι a * regularWord γ (u ++ s :: v) := by
  simp only [← slot_apply, map_smulₛₗ, smul_eq_mul]
section
variable {K B : Type} [Field K] [CommRing B] [Algebra k K]
  [Algebra k B] [Algebra K B] [IsScalarTower k K B]
  {σ : K →+* ℂ} [IsAnalyticCurve (Sol σ B)] {y z : Sol σ B}
lemma mapTo (γ : πpath y z) (f : A →ₐ[k] B) (g : C(Sol σ B, Sol ι A))
    (h : ∀ p a, g p a = p (f a)) (w : List Ω[A⁄k]) :
    regularWord (γ.map g) w = regularWord γ (w.map (omegaMapTo K f)) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq (fun a => (f.commutes a).symm)
  have : SMulCommClass K A B := .of_commMonoid ..
  have hg (p) : HolAt g p := by
    refine Sol.regAt_iff.mpr (.of_forall fun q a => ?_)
    simp_rw [h]
    exact Sol.regAt_apply ..
  rw [regularWord, regularWord, iteratedIntegral_map γ g hg,
    List.map_map, List.map_map]
  congr 2
  funext v
  exact (oneForm_map ι σ g hg h v).symm
end
section
variable {B : Type} [CommRing B] [Algebra k B]
  [IsAnalyticCurve (Sol ι B)] {y z : Sol ι B}
lemma comp (γ : πpath y z) (f : A →ₐ[k] B) (w : List Ω[A⁄k]) :
    regularWord (γ.map ⟨_, Sol.continuous_comp f⟩) w =
    regularWord γ (w.map (omegaMap f)) :=
  mapTo γ f _ (fun _ _ => rfl) w
lemma restrict [Algebra A B] [IsScalarTower k A B] (γ : πpath y z) (w : List Ω[A⁄k]) :
    regularWord (γ.map (Sol.restrictC A)) w =
    regularWord γ (w.map (omegaMap (IsScalarTower.toAlgHom k A B))) :=
  comp γ _ w
end
omit [IsAnalyticCurve (Sol ι A)] in
@[simp] lemma cast (γ : πpath x y) {x' y'} (hx : x' = x) (hy : y' = y) (w) :
    regularWord (γ.cast hx hy) w = regularWord γ w := by subst_vars; simp
end regularWord
section LoopChar
variable {X : Type*} [TopologicalSpace X]
public def loopChars (x : X) : Submodule ℂ (πpath x x → ℂ) where
  carrier := {f | ∀ p q, f (p.trans q) = f p + f q}
  zero_mem' := by simp
  add_mem' := fun hf hg p q => by simp only [Pi.add_apply, hf p q, hg p q]; abel
  smul_mem' := fun a f hf p q => by simp only [Pi.smul_apply, hf p q, smul_add]
public def LoopChar (x : X) : Type _ := loopChars x
deriving AddCommGroup, Module ℂ
namespace LoopChar
variable {x : X}
public instance : FunLike (LoopChar x) (πpath x x) ℂ where
  coe := Subtype.val
  coe_injective := Subtype.val_injective
public def mk (f : πpath x x → ℂ) (h : ∀ p q, f (p.trans q) = f p + f q) : LoopChar x := ⟨f,h⟩
lemma ext {f g : LoopChar x} (h : ∀ p, f p = g p) : f = g := DFunLike.ext _ _ h
@[simp] lemma mk_apply (f : πpath x x → ℂ) (h) (p) : mk f h p = f p := rfl
@[simp] lemma trans (f : LoopChar x) (p q) : f (p.trans q) = f p + f q := f.2 p q
@[simp] lemma refl (f : LoopChar x) : f (.refl x) = 0 := by
  simpa only [Path.Homotopic.Quotient.refl_trans, left_eq_add] using f.trans (.refl x) (.refl x)
@[simp] lemma zero_apply (p) : (0 : LoopChar x) p = 0 := rfl
@[simp] lemma add_apply (f g : LoopChar x) (p) : (f+g) p = f p + g p := rfl
@[simp] lemma sub_apply (f g : LoopChar x) (p) : (f-g) p = f p - g p := rfl
@[simp] lemma smul_apply (a : ℂ) (f : LoopChar x) (p) : (a • f) p = a * f p := rfl
public def eval (p : πpath x x) : LoopChar x →ₗ[ℂ] ℂ where
  toFun f := f p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] lemma eval_apply (p : πpath x x) (f) : eval p f = f p := rfl
variable {Y : Type*} [TopologicalSpace Y]
public def pull (g : C(X,Y)) (f : LoopChar (g x)) : LoopChar x :=
  mk (fun p => f (p.map g)) <| by
    rintro ⟨p⟩ ⟨q⟩
    rw [← f.trans]
    exact congrArg (fun r => f (.mk r)) (p.map_trans q g.continuous)
@[simp] lemma pull_apply (g : C(X,Y)) (f : LoopChar (g x)) (p) : pull g f p = f (p.map g) := rfl
end LoopChar
end LoopChar
namespace HdR
variable [IsAnalyticCurve (Sol ι A)]
public def formIntegral (x : Sol ι A) : Ω[A⁄k] →ₛₗ[ι] LoopChar x where
  toFun w := .mk (fun γ => regularWord γ [w]) (fun p q => regularWord.single_trans p q w)
  map_add' s t := LoopChar.ext fun γ => regularWord.add γ [] s t []
  map_smul' a s := LoopChar.ext fun γ => regularWord.smul γ [] a s []
@[simp] lemma formIntegral_apply (x : Sol ι A) (w γ) :
    formIntegral x w γ = regularWord γ [w] := rfl
public def integral (x : Sol ι A) : HdR k A →ₛₗ[ι] LoopChar x :=
  Submodule.liftQ _ (formIntegral x) <| by
    rintro _ ⟨a,rfl⟩
    change formIntegral x (D k A a) = 0
    apply LoopChar.ext; intro _; simp
@[simp] lemma integral_classOf (x : Sol ι A) (w γ) :
    integral x (classOf k A w) γ = regularWord γ [w] := rfl
end HdR
public class Perfect : Prop where
  equiv_exists {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
      [Algebra k ℂ] [ConnectedSpace (Sol (algebraMap k ℂ) A)] (x : Sol (algebraMap k ℂ) A) :
    ∃ e : ℂ ⊗[k] HdR k A ≃ₗ[ℂ] LoopChar x,
      ∀ w γ, e (1 ⊗ₜ[k] classOf k A w) γ = regularWord γ [w]
public class PerfectCover : Prop where
  bijective {L : Line ℂ} (B : Cover L)
      [IsAnalyticCurve (Sol (RingHom.id ℂ) B)]
      [ConnectedSpace (Sol (RingHom.id ℂ) B)]
      (x : Sol (RingHom.id ℂ) B) :
    Function.Bijective (HdR.integral x)
theorem classOf_inj [Perfect] [SmoothCurve k A] [ConnectedSpace (Sol ι A)]
    (x : Sol ι A) (s t : Ω[A⁄k])
    (h : ∀ γ : πpath x x, regularWord γ [s] = regularWord γ [t]) :
    classOf k A s = classOf k A t := by
  let := ι.toAlgebra
  obtain ⟨e,he⟩ := Perfect.equiv_exists x
  apply Module.Flat.tensorProduct_mk_injective k _ ℂ
  change 1 ⊗ₜ[k] _ = 1 ⊗ₜ[k] _
  apply e.injective
  exact LoopChar.ext fun γ => (he s γ).trans ((h γ).trans (he t γ).symm)
theorem Projection.injective_dR [CurveTopo] [Perfect] [SmoothCurve k A]
    (P : Projection k A) (ι : k →+* ℂ) [ConnectedSpace (Sol ι A)] :
    Function.Injective (HdR.map (IsScalarTower.toAlgHom k A P.B)) := by
  intro s t h
  obtain ⟨s,rfl⟩ := classOf_surjective _ _ s
  obtain ⟨t,rfl⟩ := classOf_surjective _ _ t
  rw [HdR.map_classOf, HdR.map_classOf] at h
  have : IsAnalyticCurve (Sol ι A) := analyticCurve
  have : IsAnalyticCurve (Sol ι P.B) := analyticCurve
  have := (P.connected_iff ι).mpr inferInstance
  obtain ⟨y⟩ := (inferInstance : Nonempty (Sol ι P.B))
  refine classOf_inj ((Sol.restrictC A) y) s t fun γ => ?_
  obtain ⟨γ,rfl⟩ := P.surjective_path ι y y γ
  rw [regularWord.restrict, regularWord.restrict]
  exact congrArg (fun w => HdR.integral y w γ) h
lemma cast_map_map_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Y ≃ₜ X) {x y : X} (γ : πpath x y) :
    ((γ.map ⟨_,e.symm.continuous⟩).map ⟨_,e.continuous⟩).cast
      (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm = γ := by
  obtain ⟨p⟩ := γ
  exact congrArg (fun q => Path.Homotopic.Quotient.mk q) (Path.ext <| funext fun t =>
    e.apply_symm_apply (p t))
lemma regularWord.homeo {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    {σ : K →+* ℂ} [IsAnalyticCurve (Sol ι A)] [IsAnalyticCurve (Sol σ B)]
    (γ : πpath x y) (f : A →ₐ[k] B) (e : Sol σ B ≃ₜ Sol ι A)
    (h : ∀ p a, e p a = p (f a)) (w : List Ω[A⁄k]) :
    regularWord (γ.map ⟨_, e.symm.continuous⟩) (w.map (omegaMapTo K f)) =
      regularWord γ w := by
  rw [← regularWord.mapTo _ f ⟨_,e.continuous⟩ h, ← regularWord.cast _
    (show x = _ from (e.apply_symm_apply x).symm)
    (show y = _ from (e.apply_symm_apply y).symm), cast_map_map_symm]
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
public class FreeCurve : Prop where
  exists_basis {k : Type} (A : Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (ι : k →+* ℂ) [ConnectedSpace (Sol ι A)] :
    ∃ α : Type, Finite α ∧ Nonempty (PathBasis (Sol ι A) α)
section
variable {C : Type*} [TopologicalSpace C]
public def LoopChar.hom {x : C} (f : LoopChar x) :
    FundamentalGroup C x →* Multiplicative ℂ where
  toFun p := Multiplicative.ofAdd (f p)
  map_one' := congrArg Multiplicative.ofAdd f.refl
  map_mul' p q := congrArg Multiplicative.ofAdd ((f.trans q p).trans (add_comm ..))
namespace PathBasis
variable {α : Type*} (b : PathBasis C α)
theorem char_ext {x : C} {f g : LoopChar x}
    (h : ∀ i, f (b.gen x i) = g (b.gen x i)) : f = g := by
  have he : f.hom = g.hom := b.hom_ext (fun i => congrArg Multiplicative.ofAdd (h i))
  exact LoopChar.ext fun p => congrArg Multiplicative.toAdd (DFunLike.congr_fun he p)
public def equivLoopChar (x : C) : LoopChar x ≃ₗ[ℂ] (α → ℂ) where
  toFun f i := f (b.gen x i)
  invFun u :=
    LoopChar.mk
      (fun p => (FreeGroup.lift (fun i => Multiplicative.ofAdd (u i))
        (b.equiv p)).toAdd)
      (by simp [add_comm])
  left_inv f := b.char_ext (by simp)
  right_inv u := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem equivLoopChar_apply (x : C) (f : LoopChar x) (i : α) :
    b.equivLoopChar x f i = f (b.gen x i) := rfl
@[simp] theorem equivLoopChar_symm_gen (x : C) (u : α → ℂ) (i : α) :
    (b.equivLoopChar x).symm u (b.gen x i) = u i :=
  congrFun ((b.equivLoopChar x).apply_symm_apply u) i
include b in
theorem finite_loopChar [Finite α] (x : C) : Module.Finite ℂ (LoopChar x) :=
  Module.Finite.equiv (b.equivLoopChar x).symm
include b in
theorem finrank_loopChar [Finite α] (x : C) :
    Module.finrank ℂ (LoopChar x) = Nat.card α := by
  let := Fintype.ofFinite α
  rw [(b.equivLoopChar x).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]
public def indexEquiv {β : Type*} [Nonempty C] (b' : PathBasis C β) : α ≃ β :=
  let x := Classical.ofNonempty (α := C)
  Equiv.ofFreeGroupEquiv ((b.loops x).symm.trans (b'.loops x))
end PathBasis
end
public class FreeCover : Prop where
  basis_card {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)
      [ConnectedSpace (A.Pt ι)] :
    ∃ β : Type, Finite β ∧ Nonempty (PathBasis (A.Pt ι) β) ∧
      0 < A.deg ∧ Nat.card β + A.deg = 1 + A.deg * (L.poles ι).card
namespace PathBasis
section
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : k →+* ℂ}
  [ConnectedSpace (A.Pt ι)] [FreeCover] {α : Type*} (b : PathBasis (A.Pt ι) α)
include b
theorem card_cover :
    Nat.card α + A.deg = 1 + A.deg * (L.poles ι).card := by
  obtain ⟨β, _, ⟨b'⟩, _, he⟩ := FreeCover.basis_card A ι
  rwa [Nat.card_congr (b.indexEquiv b')]
theorem card_poles_le : (L.poles ι).card ≤ Nat.card α := by
  obtain ⟨β,_,_,hd,_⟩ := FreeCover.basis_card A ι
  have he := b.card_cover
  cases hc : (L.poles ι).card with
  | zero => exact Nat.zero_le _
  | succ c =>
    rw [hc, Nat.mul_succ] at he
    have : c ≤ A.deg * c := Nat.le_mul_of_pos_left _ hd
    omega
end
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι : k →+* ℂ} [ConnectedSpace (Sol ι A)] {α β : Type*}
    (b : PathBasis (Sol ι A) α)
include b in
theorem finite_index [FreeCurve] : Finite α := by
  obtain ⟨β, _, ⟨b'⟩⟩ := FreeCurve.exists_basis A ι
  exact Finite.of_equiv β (b.indexEquiv b').symm
variable [Perfect]
include b in
theorem finrank_hdR [Finite α] :
    Module.finrank k (HdR k A) = Nat.card α := by
  let := ι.toAlgebra
  obtain ⟨x⟩ := (inferInstance : Nonempty (Sol ι A))
  obtain ⟨e,_⟩ := Perfect.equiv_exists x
  calc
    _ = Module.finrank ℂ (LoopChar x) :=
      (Module.finrank_baseChange (R := ℂ)).symm.trans e.finrank_eq
    _ = _ := b.finrank_loopChar x
include b in
theorem indices_equiv [Finite α] (c : Module.Basis β k (HdR k A)) : Nonempty (α ≃ β) := by
  let := ι.toAlgebra
  obtain ⟨x⟩ := (inferInstance : Nonempty (Sol ι A))
  obtain ⟨e,_⟩ := Perfect.equiv_exists x
  exact ⟨(Module.Basis.ofEquivFun (b.equivLoopChar x)).indexEquiv ((c.baseChange ℂ).map e)⟩
variable [FreeCurve]
variable (ι)
theorem nonempty_of_basis (c : Module.Basis α k (HdR k A)) :
    Nonempty (PathBasis (Sol ι A) α) := by
  obtain ⟨β, _, ⟨b'⟩⟩ := FreeCurve.exists_basis A ι
  obtain ⟨e⟩ := b'.indices_equiv c
  exact ⟨b'.reindex e⟩
include ι in
theorem finite_hdR : Module.Finite k (HdR k A) := by
  let c := Module.Free.chooseBasis k (HdR k A)
  obtain ⟨b'⟩ := nonempty_of_basis ι c
  have := b'.finite_index
  exact Module.Finite.of_basis c
theorem nonempty_finrank :
    Nonempty (PathBasis (Sol ι A) (Fin (Module.finrank k (HdR k A)))) := by
  have := finite_hdR (A := A) ι
  exact nonempty_of_basis ι (Module.finBasis ..)
end PathBasis
theorem FreeCover.loopChar [FreeCover] {k : Type} [Field k] {L : Line k}
    (A : Cover L) (ι : k →+* ℂ) [ConnectedSpace (A.Pt ι)] (x : A.Pt ι) :
    Module.Finite ℂ (LoopChar x) ∧
      Module.finrank ℂ (LoopChar x) + A.deg = 1 + A.deg * (L.poles ι).card := by
  obtain ⟨α, _, ⟨b⟩, _, he⟩ := FreeCover.basis_card A ι
  exact ⟨b.finite_loopChar x, by rwa [b.finrank_loopChar x]⟩
public def PositiveAround {s : Set ℂ} (a : ℂ) {x : s} (γ : πpath x x) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (u : ℂ) (y : s) (p : πpath x y) (q : Path y y),
    u ≠ 0 ∧ ‖u‖ < ε ∧
    (∀ t, (q t : ℂ) = a + u * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))) ∧
    γ = (p.trans (.mk q)).trans p.symm
public class FreeLine : Prop where
  positive {α : Type} [Finite α] (s : Set ℂ) (p : α ↪ ℂ)
    (hs : s = (Set.range p)ᶜ) :
    ∃ b : PathBasis s α, ∀ (x : s) (i : α), PositiveAround (p i) (b.gen x i)
theorem FreeLine.basis_U [FreeLine] (S : Finset ℂ) :
    Nonempty (PathBasis (U S) S) := by
  obtain ⟨b,_⟩ := FreeLine.positive (U S) (Function.Embedding.subtype fun x => x ∈ S)
    (by simp [U])
  exact ⟨b⟩
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Operations ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix Groups
variable {Q : Prop} {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable {δ : ι → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]
public instance [IsEmpty ι] : Subsingleton (Vertex K ι) :=
  ⟨fun _ _ => Vertex.ext (Subsingleton.elim ..) (MonoidHom.ext fun _ => Subsingleton.elim ..)⟩
lemma Vertex.continuous_galMod (V : Vertex K ι) (hv : Continuous V.gal) (n : ℕ) [NeZero n] :
    Continuous (V.galMod n) :=
  (ZHat.continuous_mod n).generalLinearGroup_map.comp hv
public def Vertex.baseChange (V : Vertex K ι) (h : K ≤ L) : Vertex L ι where
  P := V.P
  gal := V.gal.comp (Subgroup.inclusion (GK_antitone h))
@[simp]
lemma Vertex.baseChange_P (V : Vertex K ι) (h : K ≤ L) :
    (V.baseChange h).P = V.P := rfl
@[simp]
lemma Vertex.baseChange_gal (V : Vertex K ι) (h : K ≤ L) (σ : GK L) :
    (V.baseChange h).gal σ = V.gal (Subgroup.inclusion (GK_antitone h) σ) := rfl
lemma Vertex.continuous_gal_baseChange {V : Vertex K ι} (hv : Continuous V.gal) (h : K ≤ L) :
    Continuous (V.baseChange h).gal :=
  hv.comp (continuous_subtype_val.subtype_mk _)
public def Deck.baseChange {n : ℕ} (D : Deck K ι n) (h : K ≤ L) : Deck L ι n :=
  { D with gal := D.gal.comp (Subgroup.inclusion (GK_antitone h)) }
lemma Vertex.HasDecks.baseChange {V : Vertex K ι} {k c : ℕ}
    (hv : V.HasDecks Q k c) (h : K ≤ L) :
    (V.baseChange h).HasDecks Q k c := by
  intro n A _ hn hA
  obtain ⟨D, hd⟩ := hv hn hA
  refine ⟨D.baseChange h, {
    quant := hd.quant
    card := hd.card
    small := hd.small
    frame_gal := fun σ => hd.frame_gal (Subgroup.inclusion (GK_antitone h) σ)
    frame_move := hd.frame_move
    move_add := hd.move_add
    gate := ?_
  }⟩
  intro J _ _ d m ρ hd' hm ht hρ
  obtain ⟨G⟩ := hd.gate hd' hm ht hρ
  exact ⟨{ G with invariant := fun a σ => G.invariant a (Subgroup.inclusion (GK_antitone h) σ) }⟩
lemma Vertex.Ready.baseChange {V : Vertex K ι} (hv : V.Ready Q) (h : K ≤ L) :
    (V.baseChange h).Ready Q := by
  intro k
  obtain ⟨c,hc,hv'⟩ := hv k
  exact ⟨c,hc,hv'.baseChange h⟩
namespace Vertex
public def unit (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] :
    Vertex K ι where
  P := 1
  gal := 1
@[simp] lemma unit_P : (unit K ι).P = 1 := rfl
@[simp] lemma unit_gal (σ : GK K) : (unit K ι).gal σ = 1 := rfl
public def reindex (V : Vertex K ι) (e : ι ≃ J) : Vertex K J where
  P := glReindex e V.P
  gal := (glReindex e).toMonoidHom.comp V.gal
public def sum (V : Vertex K ι) (W : Vertex K J) : Vertex K (ι ⊕ J) where
  P := glSum (V.P, W.P)
  gal := glSum.comp (V.gal.prod W.gal)
public def sigma (V : ∀ i, Vertex K (δ i)) : Vertex K (Σ i, δ i) where
  P := glBlock fun i => (V i).P
  gal := glBlock.comp (MonoidHom.pi fun i => (V i).gal)
public def copies (J : Type) [DecidableEq J] [Fintype J] (V : Vertex K ι) : Vertex K (J × ι) where
  P := glCopies J V.P
  gal := (glCopies J).comp V.gal
section
variable (V : Vertex K ι) (W : Vertex K J)
@[simp] lemma sum_P :
    (V.sum W).P = glSum (V.P, W.P) := rfl
@[simp] lemma sum_gal (σ : GK K) :
    (V.sum W).gal σ = glSum (V.gal σ, W.gal σ) := rfl
@[simp] lemma sum_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.sum W).galMod n σ = glSum (V.galMod n σ, W.galMod n σ) :=
  map_glSum _ _ _
end
section
variable (V : ∀ i, Vertex K (δ i))
@[simp] lemma sigma_P :
    (sigma V).P = glBlock (fun i => (V i).P) := rfl
@[simp] lemma sigma_gal (σ : GK K) :
    (sigma V).gal σ = glBlock (fun i => (V i).gal σ) := rfl
@[simp] lemma sigma_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (sigma V).galMod n σ = glBlock (fun i => (V i).galMod n σ) :=
  map_glBlock _ _
end
section
variable (V : Vertex K ι)
@[simp] lemma copies_P :
    (V.copies J).P = glCopies J (V.P) := rfl
@[simp] lemma copies_gal (σ : GK K) :
    (V.copies J).gal σ = glCopies J (V.gal σ) := rfl
@[simp] lemma copies_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.copies J).galMod n σ = glCopies J (V.galMod n σ) :=
  map_glCopies _ _ _
end
section
variable (V : Vertex K ι) (e : ι ≃ J)
@[simp] lemma reindex_P :
    (V.reindex e).P = glReindex e (V.P) := rfl
@[simp] lemma reindex_gal (σ : GK K) :
    (V.reindex e).gal σ = glReindex e (V.gal σ) := rfl
@[simp] lemma reindex_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.reindex e).galMod n σ = glReindex e (V.galMod n σ) :=
  rfl
end
lemma continuous_gal_reindex {V : Vertex K ι} (hv : Continuous V.gal) (e : ι ≃ J) :
    Continuous (V.reindex e).gal :=
  (continuous_glReindex e).comp hv
lemma continuous_gal_sum {V : Vertex K ι} {W : Vertex K J}
    (hv : Continuous V.gal) (hw : Continuous W.gal) :
    Continuous (V.sum W).gal :=
  continuous_glSum.comp (hv.prodMk hw)
lemma continuous_gal_sigma {V : ∀ i, Vertex K (δ i)} (hv : ∀ i, Continuous (V i).gal) :
    Continuous (sigma V).gal :=
  continuous_glBlock.comp (continuous_pi hv)
lemma continuous_gal_copies {V : Vertex K ι} (hv : Continuous V.gal) :
    Continuous (V.copies J).gal :=
  (continuous_glCopies J).comp hv
lemma sigma_split (V : ∀ i, Vertex K (δ i)) (i : ι) :
    (sigma V).reindex (blockSplit δ i) =
      (V i).sum (sigma (fun j : {j // j ≠ i} => V j)) :=
  Vertex.ext (glBlock_split _ _) (MonoidHom.ext fun _ => glBlock_split _ _)
lemma copies_eq_sigma (V : Vertex K ι) :
    V.copies J = (sigma fun _ : J => V).reindex (Equiv.sigmaEquivProd J ι) :=
  Vertex.ext (glCopies_eq_block _ _) (MonoidHom.ext fun _ => glCopies_eq_block _ _)
@[simp]
lemma reindex_symm_reindex (V : Vertex K ι) (e : ι ≃ J) :
    (V.reindex e).reindex e.symm = V :=
  Vertex.ext ((glReindex _).symm_apply_apply _) (MonoidHom.ext fun _ => (glReindex _).symm_apply_apply _)
end Vertex
public class Closure : Prop where
  empty {Q : Prop} {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
      [IsEmpty ι] (V : Vertex K ι) : V.Ready Q
  sum {Q : Prop} {K : IntermediateField ℚ ℂ} {ι J : Type}
      [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
      {V : Vertex K ι} {W : Vertex K J} :
      V.Ready Q → W.Ready Q → (V.sum W).Ready Q
  reindex {Q : Prop} {K : IntermediateField ℚ ℂ} {ι J : Type}
      [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
      {V : Vertex K ι} :
      V.Ready Q → ∀ e : ι ≃ J, (V.reindex e).Ready Q
namespace Vertex.Ready
variable [Closure]
lemma sum {V : Vertex K ι} {W : Vertex K J} (hv : V.Ready Q) (hw : W.Ready Q) :
    (V.sum W).Ready Q := Closure.sum hv hw
lemma reindex {V : Vertex K ι} (hv : V.Ready Q) (e : ι ≃ J) :
    (V.reindex e).Ready Q := Closure.reindex hv e
lemma sigma {V : ∀ i, Vertex K (δ i)} (hv : ∀ i, (V i).Ready Q) :
    (Vertex.sigma V).Ready Q := by
  induction h : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι
    · exact Closure.empty _
    · obtain ⟨i⟩ := ‹Nonempty ι›
      rw [← Vertex.reindex_symm_reindex (Vertex.sigma V) (blockSplit δ i), Vertex.sigma_split]
      apply reindex
      apply sum (hv i)
      refine ih _ ?_ (fun j => hv j) rfl
      rw [← h]
      exact Fintype.card_subtype_lt (x := i) (by simp)
variable (J) in
lemma copies {V : Vertex K ι} (hv : V.Ready Q) :
    (V.copies J).Ready Q := by
  rw [Vertex.copies_eq_sigma]
  exact reindex (sigma (fun _ => hv)) _
end Vertex.Ready
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.StdEmb ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open Cardinal
variable (p : ℕ) [Fact p.Prime]
theorem mk_padic_le_continuum : #(ℚ_[p]) ≤ 𝔠 := by
  let f : ℚ_[p] → ℚ → ℝ := fun x q => dist x q
  have hf : Function.Injective f := by
    intro x y h
    have H : dist x = dist y :=
      (Padic.denseRange_ratCast p).equalizer (by fun_prop) (by fun_prop) h
    exact dist_eq_zero.mp ((congrFun H y).trans (dist_self _))
  apply (mk_le_of_injective hf).trans
  rw [mk_arrow, mk_real, Cardinal.mkRat, lift_id, lift_id, continuum_power_aleph0]
private theorem embed_domain {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (h : #R = 𝔠) : ∃ f : R →+* ℂ, Function.Injective f := by
  let F := FractionRing R
  have hF : #F = 𝔠 := (mk_fractionRing R).trans h
  let L := AlgebraicClosure F
  have hi := (algebraMap F L).injective
  have hL : #L = 𝔠 := by
    apply le_antisymm _ (hF.ge.trans (mk_le_of_injective hi))
    exact (Algebra.IsAlgebraic.cardinalMk_le_max F L).trans
      (max_le hF.le aleph0_le_continuum)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := L) (L := ℂ)
    (aleph0_lt_continuum.trans_eq hL.symm)
    (Cardinal.eq.mp (hL.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp ((algebraMap F L).comp (algebraMap R F)),
    e.injective.comp (hi.comp (IsFractionRing.injective R F))⟩
private theorem exists_emb :
    ∃ σ : ℚ_[p] →+* ℂ,
      ∃ f : MvPolynomial ℂ ℚ_[p] →+* ℂ,
        Function.Injective f ∧ f.comp MvPolynomial.C = σ := by
  have h : #(MvPolynomial ℂ ℚ_[p]) = 𝔠 := by
    rw [MvPolynomial.cardinalMk_eq_max, mk_complex, sup_eq_right.mpr (mk_padic_le_continuum p),
      sup_eq_left.mpr aleph0_le_continuum]
  obtain ⟨f, hf⟩ := embed_domain h
  exact ⟨_, f, hf, rfl⟩
section
public def stdEmb : ℚ_[p] →+* ℂ := (exists_emb p).choose
theorem exists_injective_mvPolynomial_stdEmb :
    ∃ f : MvPolynomial ℂ ℚ_[p] →+* ℂ, Function.Injective f ∧ f.comp MvPolynomial.C = stdEmb p :=
  (exists_emb p).choose_spec
public def stdEmbInt : ℤ_[p] →+* ℂ :=
  (stdEmb p).comp (algebraMap _ _)
theorem stdEmbInt_apply (x : ℤ_[p]) : stdEmbInt p x = stdEmb p ↑x := rfl
theorem stdEmbInt_injective : Function.Injective (stdEmbInt p) :=
  (stdEmb p).injective.comp Subtype.val_injective
end
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open Function (Injective Surjective)
section
variable {R n : Type*} [CommSemiring R] [Fintype n]
public def MatStable (A : Matrix n n R) (S : Submodule R (n → R)) : Prop :=
  ∀ ⦃v⦄, v ∈ S → A *ᵥ v ∈ S
lemma matStable_iff (A : Matrix n n R) (S : Submodule R (n → R)) :
    MatStable A S ↔ S ∈ Module.End.invtSubmodule A.mulVecLin := Iff.rfl
end
public structure RSys (K : IntermediateField ℚ ℂ) (I : Type*) (n : Type)
    [DecidableEq n] [Fintype n] where
  P : GL n ℂ
  T : I → GL n ℂ
theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.ext_iff.{_su0} {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n} : Eq.{_su0 + 1} x y ↔ Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} y) ∧ Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} y) := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.ext.{_su0} {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n} : Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} y) → Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} y) → Eq.{_su0 + 1} x y := by cases x; cases y; intros; simp_all
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m)
public def dR (f : Matrix m n ℂ) : Matrix m n ℂ :=
  Y.P.val * f * (X.P⁻¹).val
public structure IsHom (f : Matrix m n ℂ) : Prop where
  rat : IsRationalPoint ℚ f
  rat_dR : IsRationalPoint K (X.dR Y f)
  comm (i : I) : f * (X.T i).val = (Y.T i).val * f
public def dRSub (S : Submodule ℂ (n → ℂ)) : Submodule ℂ (n → ℂ) :=
  S.map X.P.val.mulVecLin
public structure IsSub (S : Submodule ℂ (n → ℂ)) : Prop where
  defined : DefinedOver ℚ (SetLike.coe S)
  defined_dR : DefinedOver K (SetLike.coe (X.dRSub S))
  stable (i : I) : MatStable (X.T i).val S
public def Subquotient : Prop :=
  ∃ (u : FI) (Z : RSys K I u) (i : Matrix m u ℂ) (p : Matrix n u ℂ),
    Z.IsHom Y i ∧ Injective i.mulVec ∧ Z.IsHom X p ∧ Surjective p.mulVec
variable (K I n) in
public def trivialSys : RSys K I n where
  P := 1
  T _ := 1
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys_P.{_su0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _su0) (n : Type) [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n], Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys.{_su0} K I n)) 1 := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys_T.{_su0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _su0) (n : Type) [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (x : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys.{_su0} K I n) x) 1 := by intros; rfl
variable (K I) in
public def unit : RSys K I Unit where
  P := 1
  T _ := 1
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.unit_P.{_su0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _su0), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.unit.{_su0} K I)) 1 := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.unit_T.{_su0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _su0) (x : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.unit.{_su0} K I) x) 1 := by intros; rfl
public def sum : RSys K I (n ⊕ m) where
  P := glSum (X.P, Y.P)
  T i := glSum (X.T i, Y.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.sum_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I m) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.sum.{_su0} X Y) i) (OAI.NumberTheory.Transcendence.Groups.glSum.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} Y i))) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.sum_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I m), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.sum.{_su0} X Y)) (OAI.NumberTheory.Transcendence.Groups.glSum.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} Y))) := by intros; rfl
public def tens : RSys K I (n × m) where
  P := glTens (X.P, Y.P)
  T i := glTens (X.T i, Y.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.tens_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I m) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.tens.{_su0} X Y) i) (OAI.NumberTheory.Transcendence.Groups.glTens.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} Y i))) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.tens_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I m), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.tens.{_su0} X Y)) (OAI.NumberTheory.Transcendence.Groups.glTens.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} Y))) := by intros; rfl
public def dual : RSys K I n where
  P := glDual X.P
  T i := glDual (X.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.dual_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.dual.{_su0} X)) (OAI.NumberTheory.Transcendence.Groups.glDual.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.dual_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.dual.{_su0} X) i) (OAI.NumberTheory.Transcendence.Groups.glDual.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) := by intros; rfl
public def eval (e : TensorExpr) : RSys K I (e.idx n) where
  P := e.eval X.P
  T i := e.eval (X.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.eval_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (e : OAI.NumberTheory.Transcendence.Groups.TensorExpr) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.eval.{_su0} X e) i) ((OAI.NumberTheory.Transcendence.Groups.TensorExpr.eval.{0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.eval_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (e : OAI.NumberTheory.Transcendence.Groups.TensorExpr), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.eval.{_su0} X e)) ((OAI.NumberTheory.Transcendence.Groups.TensorExpr.eval.{0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) := by intros; rfl
lemma eval_x : X.eval .x = X := rfl
lemma eval_one : X.eval .one = unit K I := rfl
lemma eval_plus (e f : TensorExpr) :
    X.eval (e.plus f) = (X.eval e).sum (X.eval f) := rfl
lemma eval_tens (e f : TensorExpr) :
    X.eval (e.tens f) = (X.eval e).tens (X.eval f) := rfl
lemma eval_dual (e : TensorExpr) :
    X.eval e.dual = (X.eval e).dual := rfl
public def GeneratedBy : Prop :=
  ∃ e : TensorExpr, X.Subquotient (Y.eval e)
public def reindex (e : n ≃ m) : RSys K I m where
  P := glReindex e X.P
  T i := glReindex e (X.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.reindex_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (e : Equiv.{1, 1} n m) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.reindex.{_su0} X e) i) ((OAI.NumberTheory.Transcendence.Groups.glReindex.{0, 0, 0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.reindex_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (e : Equiv.{1, 1} n m), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.reindex.{_su0} X e)) ((OAI.NumberTheory.Transcendence.Groups.glReindex.{0, 0, 0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) := by intros; rfl
public def changeFrames (b d : GL n ℂ) : RSys K I n where
  P := d * X.P * b⁻¹
  T i := b * X.T i * b⁻¹
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (b d : Matrix.GeneralLinearGroup.{0, 0} n ℂ) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames.{_su0} X b d) i) (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} b (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) (Inv.inv.{0} b)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (b d : Matrix.GeneralLinearGroup.{0, 0} n ℂ), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames.{_su0} X b d)) (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} d (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) (Inv.inv.{0} b)) := by intros; rfl
public def restrict (L : IntermediateField ℚ ℂ) {J : Type*} (r : J → I) : RSys L J n where
  P := X.P
  T j := X.T (r j)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.restrict_P.{_su0, _su1} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (L : IntermediateField.{0, 0} ℚ ℂ) {J : Type _su1} (r : J → I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su1} (OAI.NumberTheory.Transcendence.Groups.RSys.restrict.{_su0, _su1} X L r)) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.restrict_T.{_su0, _su1} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (L : IntermediateField.{0, 0} ℚ ℂ) {J : Type _su1} (r : J → I) (j : J), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su1} (OAI.NumberTheory.Transcendence.Groups.RSys.restrict.{_su0, _su1} X L r) j) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X (r j)) := by intros; rfl
variable (K I) in
public abbrev Pred :=
  ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a], RSys K I a → Prop
public structure Pred.TensorClosed (p : Pred K I) : Prop where
  unit : p (unit K I)
  sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p A → p B → p (A.sum B)
  tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p A → p B → p (A.tens B)
  dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ : p A → p A.dual
  subquotient ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p B → A.Subquotient B → p A
public inductive Pred.Generate (p : Pred K I) : Pred K I where
  | of ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ : p A → p.Generate A
  | unit : p.Generate (unit K I)
  | sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate A → p.Generate B → p.Generate (A.sum B)
  | tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate A → p.Generate B → p.Generate (A.tens B)
  | dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ :
    p.Generate A → p.Generate A.dual
  | subquotient ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate B → A.Subquotient B → p.Generate A
namespace Pred
variable {X Y}
lemma tensorClosed_generate (p : Pred K I) : p.Generate.TensorClosed where
  unit := .unit
  sum := .sum
  tens := .tens
  dual := .dual
  subquotient := .subquotient
variable {p q : Pred K I}
lemma le_generate (p : Pred K I) : p ≤ p.Generate :=
  fun _ _ _ _ h => Generate.of h
lemma generate_le (h : p ≤ q) (hq : q.TensorClosed) : p.Generate ≤ q := by
  intro a _ _ X hX
  induction hX with
  | of hX => exact h _ _ _ _ hX
  | unit => exact hq.unit
  | sum _ _ ih jh => exact hq.sum ih jh
  | tens _ _ ih jh => exact hq.tens ih jh
  | dual _ ih => exact hq.dual ih
  | subquotient _ hsub ih => exact hq.subquotient ih hsub
lemma TensorClosed.eval (hp : p.TensorClosed) (hX : p X) (e : TensorExpr) :
    p (X.eval e) := by
  induction e with
  | x => exact hX
  | one => exact hp.unit
  | plus _ _ ih jh => exact hp.sum ih jh
  | tens _ _ ih jh => exact hp.tens ih jh
  | dual _ ih => exact hp.dual ih
lemma TensorClosed.generatedBy (hp : p.TensorClosed) (hY : p Y) (h : X.GeneratedBy Y) :
    p X := by
  obtain ⟨e, he⟩ := h
  exact hp.subquotient (hp.eval hY e) he
end Pred
public def jump (σ : GalC) : GL n ℂ :=
  X.P⁻¹ * twist σ X.P
public abbrev Gen (K : IntermediateField ℚ ℂ) (I : Type*) :=
  I ⊕ {σ : GalC // Fixes σ K}
public def gen : Gen K I → GL n ℂ :=
  Sum.elim X.T (fun σ => X.jump σ.val)
@[simp]
lemma gen_inl (i : I) : X.gen (.inl i) = X.T i := rfl
@[simp]
lemma gen_inr (σ : {σ : GalC // Fixes σ K}) : X.gen (.inr σ) = X.jump σ.val := rfl
public def «group» : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range X.gen)
public def torsor : Set (GL n ℂ) :=
  {q | X.P⁻¹ * q ∈ X.group}
public def Generic : Prop :=
  zClosureOver K {X.P} = X.torsor
lemma gen_mem_group (i : Gen K I) : X.gen i ∈ X.group :=
  subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self i)
lemma T_mem_group (i : I) : X.T i ∈ X.group :=
  X.gen_mem_group (.inl i)
lemma jump_mem_group {σ : GalC} (hσ : Fixes σ K) : X.jump σ ∈ X.group :=
  X.gen_mem_group (.inr ⟨σ, hσ⟩)
lemma zClosed_group : ZClosed (SetLike.coe X.group) :=
  zClosed_zSubgroupClosureOver ..
lemma definedOver_group : DefinedOver ℚ (SetLike.coe X.group) :=
  definedOver_zSubgroupClosureOver ℚ _
lemma group_minimal {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (h : ∀ i, X.gen i ∈ G) :
    X.group ≤ G :=
  zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr h) hG hQ
lemma group_le {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (hT : ∀ i, X.T i ∈ G) (hj : ∀ σ, Fixes σ K → X.jump σ ∈ G) :
    X.group ≤ G :=
  X.group_minimal hG hQ (Sum.rec hT (fun σ => hj σ.val σ.property))
public def genElt (i : Gen K I) : X.group :=
  ⟨X.gen i, X.gen_mem_group i⟩
@[simp]
lemma genElt_val (i : Gen K I) : (X.genElt i).val = X.gen i := rfl
lemma mem_torsor {q : GL n ℂ} : q ∈ X.torsor ↔ X.P⁻¹ * q ∈ X.group := Iff.rfl
lemma P_mem_torsor : X.P ∈ X.torsor := by
  rw [mem_torsor, inv_mul_cancel]
  exact X.group.one_mem
lemma P_mul_mem_torsor (g : GL n ℂ) : X.P * g ∈ X.torsor ↔ g ∈ X.group := by
  rw [mem_torsor, inv_mul_cancel_left]
lemma torsor_eq_image : X.torsor = (X.P * ·) '' SetLike.coe X.group := by
  ext q
  exact ⟨fun h => ⟨_, (X.mem_torsor.mp h), mul_inv_cancel_left ..⟩, by
    rintro ⟨_, hg, rfl⟩
    exact (X.P_mul_mem_torsor _).mpr hg⟩
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.RSys ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive.Vertex
open Groups Matrix Arith.Local
variable {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable (V : Vertex K ι)
public def galC (p : Nat.Primes) : GK K →* GL ι ℂ :=
  (GeneralLinearGroup.map ((stdEmbInt p).comp (ZHat.proj p))).comp V.gal
lemma galC_apply (p : Nat.Primes) (σ : GK K) :
    V.galC p σ =
      GeneralLinearGroup.map ((stdEmbInt p).comp (ZHat.proj p)) (V.gal σ) := rfl
public def sys (S : Set Nat.Primes) : RSys qbar (↥S × ↥(GK K)) ι where
  P := V.P
  T i := V.galC i.1 i.2
@[simp]
lemma sys_P (S : Set Nat.Primes) :
    (V.sys S).P = V.P := rfl
@[simp]
lemma sys_T (S : Set Nat.Primes) (i : ↥S × ↥(GK K)) :
    (V.sys S).T i = V.galC i.1 i.2 := rfl
lemma baseChange_sys {S T : Set Nat.Primes} (h : K ≤ L) (hS : T ⊆ S) :
    (V.baseChange h).sys T =
      (V.sys S).restrict qbar
        (Prod.map (Set.inclusion hS) (Subgroup.inclusion (GK_antitone h))) := rfl
@[simp]
lemma baseChange_galC (h : K ≤ L) (p : Nat.Primes) (σ : GK L) :
    (V.baseChange h).galC p σ = V.galC p (Subgroup.inclusion (GK_antitone h) σ) :=
  rfl
@[simp]
lemma unit_galC (p : Nat.Primes) (σ : GK K) : (unit K ι).galC p σ = 1 :=
  by rw [galC_apply, unit_gal, map_one]
lemma unit_sys (S : Set Nat.Primes) :
    (unit K ι).sys S = RSys.trivialSys qbar (↥S × ↥(GK K)) ι :=
  RSys.ext rfl (funext fun _ => unit_galC _ _)
@[simp]
lemma reindex_galC (e : ι ≃ J) (p : Nat.Primes) (σ : GK K) :
    (V.reindex e).galC p σ = glReindex e (V.galC p σ) := rfl
lemma reindex_sys (e : ι ≃ J) (S : Set Nat.Primes) :
    (V.reindex e).sys S = (V.sys S).reindex e := rfl
@[simp]
lemma sum_galC (W : Vertex K J) (p : Nat.Primes) (σ : GK K) :
    (V.sum W).galC p σ = glSum (V.galC p σ, W.galC p σ) :=
  map_glSum _ _ _
lemma sum_sys (W : Vertex K J) (S : Set Nat.Primes) :
    (V.sum W).sys S = (V.sys S).sum (W.sys S) :=
  RSys.ext rfl (funext fun _ => sum_galC _ _ _ _)
@[simp]
lemma copies_galC (p : Nat.Primes) (σ : GK K) :
    (V.copies J).galC p σ = glCopies J (V.galC p σ) :=
  map_glCopies _ _ _
@[simp]
lemma sigma_galC {δ : ι → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]
    (W : ∀ i, Vertex K (δ i)) (p : Nat.Primes) (σ : GK K) :
    (sigma W).galC p σ = glBlock (fun i => (W i).galC p σ) :=
  map_glBlock _ _
end OAI.NumberTheory.Transcendence.Drive.Vertex
end
end
end


namespace OMA.R_Transcendental_exp_add_pi_transcendental_R1_H1_R2_H1_R1

open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Exponential

def H1 : Prop := CurveTopo ∧ Shrinking
def H2 : Prop := FreeLine
def H3 : Prop := CurveTopo → Shrinking → FreeLine → Kummer.Obstruction

theorem main : H1 → H2 → H3 → OMA.R_Transcendental_exp_add_pi_transcendental_R1_H1_R2.H1 :=
  fun ⟨hT, hS⟩ hF h3 => h3 hT hS hF

end OMA.R_Transcendental_exp_add_pi_transcendental_R1_H1_R2_H1_R1
