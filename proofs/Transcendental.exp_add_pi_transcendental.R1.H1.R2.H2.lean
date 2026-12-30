import OMAReductions.R_Transcendental_exp_add_pi_transcendental_R1_H1_R2

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/Transcendence, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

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
abbrev GQ := Gal(qbar/ℚ)
def galRes : Gal(ℂ/ℚ) →* GQ :=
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
def qPart : IntermediateField ℚ qbar := K.comap qbar.val
@[simp]
theorem mem_qPart {x : qbar} : x ∈ qPart K ↔ (x : ℂ) ∈ K := Iff.rfl
def GK : Subgroup GQ := (qPart K).fixingSubgroup
theorem mem_GK {g : GQ} : g ∈ GK K ↔ ∀ x : qbar, (x : ℂ) ∈ K → g x = x :=
  (qPart K).mem_fixingSubgroup_iff _
theorem GK_antitone : Antitone GK := by
  intro S T h g hg
  exact (mem_GK S).mpr fun x hx => (mem_GK T).mp hg x (h hx)
theorem isClosed_GK : IsClosed (GK K : Set GQ) :=
  InfiniteGalois.fixingSubgroup_isClosed (qPart K)
instance compactSpace_GK : CompactSpace (GK K) :=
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
instance numberField_bot : NumberField (⊥ : IntermediateField ℚ L) :=
  NumberField.of_module_finite ℚ _
instance numberField_sup : NumberField ↥(S ⊔ T) :=
  NumberField.of_module_finite ℚ _
instance numberField_map (i : L →ₐ[ℚ] M) : NumberField (S.map i) :=
  NumberField.of_ringEquiv _ _ (S.equivMap i).toRingEquiv
end Instances
section Finite
variable [NumberField K]
theorem nf_le_qbar : K ≤ qbar := le_algebraicClosure ℚ ℂ K
def inclQbar : K →ₐ[ℚ] qbar := inclusion (nf_le_qbar K)
@[simp]
theorem coe_inclQbar (x : K) : (inclQbar K x : ℂ) = x := rfl
theorem inclQbar_injective : Function.Injective (inclQbar K) := (inclQbar K).injective
def equivQPart : K ≃ₐ[ℚ] qPart K where
  __ := (inclQbar K).codRestrict (qPart K).toSubalgebra (fun x => x.prop)
  invFun x := ⟨x.1.1, x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp]
theorem coe_equivQPart (x : K) : (equivQPart K x : qbar) = inclQbar K x := rfl
instance numberField_qPart : NumberField (qPart K) :=
  NumberField.of_ringEquiv _ _ (equivQPart K).toRingEquiv
theorem isOpen_GK : IsOpen (GK K : Set GQ) := fixingSubgroup_isOpen _
theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm
instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'
theorem normal_GK_iff : (GK K).Normal ↔ IsGalois ℚ K :=
  (InfiniteGalois.normal_iff_isGalois (qPart K)).trans (equivQPart K).transfer_galois.symm
instance normal_GK [IsGalois ℚ K] : (GK K).Normal := (normal_GK_iff K).mpr inferInstance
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
def restrictK : GQ →* Gal(K/ℚ) :=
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

-- === MOD: OAI.NumberTheory.Transcendence.Fields.Automorphism ===
section
section
noncomputable section
open Function Set IntermediateField Cardinal
universe u v
namespace OAI.NumberTheory.Transcendence.Fields
variable {F : Type*} {E : Type u} {D : Type v} [Field F] [Field E] [Field D]
  [Algebra F E] [Algebra F D]
  {I : Type*} {a : I → E} {b : I → D}
  {K : IntermediateField F E}
theorem exists_adjoin_equiv (ha : AlgebraicIndependent F a)
    (hb : AlgebraicIndependent F b) :
    ∃ e : adjoin F (range a) ≃ₐ[F] adjoin F (range b),
      ∀ i, (e ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ : D) = b i := by
  refine ⟨ha.aevalEquivField.symm.trans hb.aevalEquivField, fun i => ?_⟩
  let p : MvPolynomial I F := MvPolynomial.X i
  have h : ha.aevalEquivField (algebraMap _ _ p) =
      ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ :=
    Subtype.ext (by rw [ha.aevalEquivField_algebraMap_apply_coe]; exact MvPolynomial.aeval_X ..)
  rw [← h, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    hb.aevalEquivField_algebraMap_apply_coe]
  exact MvPolynomial.aeval_X ..
theorem exists_algHom_tb [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : AlgebraicIndependent F b) :
    ∃ f : E →ₐ[F] D, ∀ i, f (a i) = b i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha.1 hb
  have := ha.isAlgebraic_field
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E)
    ((adjoin F (range b)).val.comp e.toAlgHom)
  refine ⟨f, fun i => ?_⟩
  have h := DFunLike.congr_fun hf ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩
  exact h.trans (he i)
theorem exists_equiv_tb [IsAlgClosed E] [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : IsTranscendenceBasis F b) :
    ∃ e : E ≃ₐ[F] D, ∀ i, e (a i) = b i := by
  obtain ⟨f, hf⟩ := exists_algHom_tb ha hb.1
  have : IsAlgClosed f.fieldRange := isAlgClosed_transfer f.equivFieldRange.toRingEquiv
  have hr : adjoin F (range b) ≤ f.fieldRange :=
    adjoin_le_iff.mpr (range_subset_iff.mpr fun i => ⟨_, hf i⟩)
  replace hr := acl_mono hr
  rw [(tb_iff.mp hb).2, acl_eq_self] at hr
  have hs : Surjective f := fun y => hr (show y ∈ (⊤ : IntermediateField F D) from trivial)
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective, hs⟩, hf⟩
theorem equiv_trdeg [IsAlgClosed E] [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) = Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E ≃ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp h
  obtain ⟨f, _⟩ := exists_equiv_tb hs ((isTranscendenceBasis_equiv e).mpr ht)
  exact ⟨f⟩
theorem algHom_trdeg [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) ≤ Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E →ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp h
  obtain ⟨f, _⟩ := exists_algHom_tb hs (ht.1.comp e e.injective)
  exact ⟨f⟩
private theorem cancel_small {x y z t : Cardinal.{u}} (h₁ : x + y = t) (h₂ : x + z = t)
    (h : x < ℵ₀ ∨ x < t) : y = z := by
  rcases lt_or_ge x ℵ₀ with hf | hi
  · rw [add_comm] at h₁ h₂
    exact (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₁.trans h₂.symm).le).antisymm
      (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₂.trans h₁.symm).le)
  have hx := h.resolve_left hi.not_gt
  have hi' := hi.trans hx.le
  have eq {w : Cardinal} (hw : x + w = t) : w = t :=
    (le_add_self.trans_eq hw).antisymm (not_lt.mp fun hw' =>
      (add_lt_of_lt hi' hx hw').ne hw)
  exact (eq h₁).trans (eq h₂).symm
variable [IsAlgClosed E]
theorem exists_extend_equiv {B : Type u} [Field B] [Algebra F B] [IsAlgClosed B]
    (f : K →ₐ[F] B)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E)
    (he : Algebra.trdeg F E = Algebra.trdeg F B) :
    ∃ σ : E ≃ₐ[F] B, ∀ x : K, σ x = f x := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower F K B := .of_algebraMap_eq (fun x => (f.commutes x).symm)
  have hd : Algebra.trdeg K E = Algebra.trdeg K B :=
    cancel_small (trdeg_add_eq F K) ((trdeg_add_eq F K).trans he.symm) h
  obtain ⟨e⟩ : Nonempty (E ≃ₐ[K] B) := equiv_trdeg (by simpa)
  exact ⟨e.restrictScalars F, fun x => e.commutes x⟩
theorem exists_extend (f : K →ₐ[F] E)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : K, σ x = f x :=
  exists_extend_equiv f h rfl
theorem exists_extend_adjoin {s : Set E} (h : s.Finite) (f : adjoin F s →ₐ[F] E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : adjoin F s, σ x = f x := by
  apply exists_extend f
  left
  rw [trdeg_adjoin_eq_cRk]
  exact (Matroid.cRk_le_cardinalMk _ _).trans_lt (mk_lt_aleph0_iff.mpr h.to_subtype)
theorem exists_auto_ai [Finite I] {a' : I → E}
    (ha : AlgebraicIndependent F a) (ha' : AlgebraicIndependent F a') :
    ∃ σ : E ≃ₐ[F] E, ∀ i, σ (a i) = a' i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha ha'
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_range a)
    ((adjoin F (range a')).val.comp e.toAlgHom)
  exact ⟨σ, fun i => (hσ ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩).trans (he i)⟩
theorem exists_auto_transcendental {x y : E} (hx : Transcendental F x)
    (hy : Transcendental F y) :
    ∃ σ : E ≃ₐ[F] E, σ x = y := by
  obtain ⟨σ, hσ⟩ := exists_auto_ai (algebraicIndependent_iff_transcendental.mpr hx)
    (algebraicIndependent_iff_transcendental.mpr hy)
  exact ⟨σ, hσ 0⟩
variable (F)
theorem fixed_iff [CharZero F] (x : E) :
    (∀ σ : E ≃ₐ[F] E, σ x = x) ↔ x ∈ (⊥ : IntermediateField F E) := by
  refine ⟨fun h => ?_, ?_⟩
  · have ha : IsAlgebraic F x := by
      by_contra hx
      have hy : Transcendental F (x + 1) :=
        fun h' => hx (by simpa using h'.sub isAlgebraic_one)
      obtain ⟨σ, hσ⟩ := exists_auto_transcendental hx hy
      have := hσ.symm.trans (h σ)
      simp at this
    have huniq (f : F⟮x⟯ →ₐ[F] E) : f = F⟮x⟯.val := by
      obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_singleton x) f
      apply adjoin_algHom_ext
      intro y hy
      obtain rfl : y = x := hy
      exact (hσ ⟨y, mem_adjoin_simple_self _ _⟩).symm.trans (h σ)
    have : Unique (F⟮x⟯ →ₐ[F] E) := ⟨⟨_⟩, huniq⟩
    have he : F⟮x⟯ = ⊥ := by
      rw [← IntermediateField.finrank_eq_one_iff, adjoin.finrank ha.isIntegral,
        ← card_algHom_adjoin_integral (K := E) F ha.isIntegral
          (minpoly.irreducible ha.isIntegral).separable (IsAlgClosed.splits _)]
      exact Nat.card_unique
    exact he ▸ mem_adjoin_simple_self F x
  · rintro ⟨y, rfl⟩ σ
    exact σ.commutes y
variable {F}
theorem fixed_iff_mem [CharZero E] (K : IntermediateField F E) (x : E) :
    (∀ σ : E ≃ₐ[K] E, σ x = x) ↔ x ∈ K := by
  rw [fixed_iff]
  exact ⟨fun ⟨y,hy⟩ => hy ▸ y.2, fun h => ⟨⟨x,h⟩,rfl⟩⟩
theorem exists_auto_eqOn (f : E →ₐ[F] E) {s : Set E} (h : s.Finite) :
    ∃ σ : E ≃ₐ[F] E, EqOn σ f s := by
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin h (f.comp (adjoin F s).val)
  exact ⟨σ, fun _ hx => hσ ⟨_, subset_adjoin _ _ hx⟩⟩
theorem isAlgebraic_of_countable_orbit [Uncountable E] (x : E)
    (h : (range fun σ : E ≃ₐ[F] E => σ x).Countable) :
    IsAlgebraic F x := by
  by_contra hx
  let s := range fun σ : E ≃ₐ[F] E => σ x
  have hcover : Set.univ ⊆ s ∪ ((· - x) '' s) := by
    intro y _
    by_cases hy : IsAlgebraic F y
    · right
      exact ⟨y + x, exists_auto_transcendental hx
        (fun ha => hx (by simpa using ha.sub hy)), add_sub_cancel_right ..⟩
    · left
      exact exists_auto_transcendental hx hy
  exact not_countable_univ ((h.union (h.image _)).mono hcover)
end OAI.NumberTheory.Transcendence.Fields
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Columns ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME
def eisCoeff (p : ℕ) (c : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 1 else c * ArithmeticFunction.sigma p n
def eis (p : ℕ) (c : ℤ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, eisCoeff p c n * q ^ n
abbrev eq2 := eis 1 (-24)
abbrev eq4 := eis 3 240
abbrev eq6 := eis 5 (-504)
abbrev Col (k d : ℕ) := Fin d × Fin d × Fin k
section
variable {k d L : ℕ}
def total (d : ℕ) := 8 * d
def fiberDegree (i : Fin d) := 4 * (d + i.val)
def frequency (i : Fin d) := total d - fiberDegree i
lemma fiber_degree_add (i : Fin d) :
    fiberDegree i + frequency i = total d := by
  unfold frequency total fiberDegree
  omega
lemma frequency_injective : Function.Injective (frequency (d := d)) := by
  intro i j h
  have hi := fiber_degree_add i
  have hj := fiber_degree_add j
  unfold fiberDegree at hi hj
  exact Fin.ext (by omega)
namespace Col
variable (c : Col k d)
def e := 2 * c.2.1.val
def x := fiberDegree c.1 - c.e
def a := 2 * c.2.2.val
def b := 3 * (k - c.2.2.val) + (d + c.1.val - c.2.1.val)
lemma fiber_degree : c.x + c.e = fiberDegree c.1 := by
  unfold x e fiberDegree
  omega
lemma weight : 4 * c.b + 6 * c.a + c.e = 12 * k + c.x := by
  have := c.fiber_degree
  unfold fiberDegree e at this
  unfold b a e
  omega
def val {R : Type*} [CommSemiring R] (E4 E6 X B : R) : R :=
  E4 ^ c.b * E6 ^ c.a * X ^ c.x * B ^ c.e
def cusp (q X Y : ℂ) : ℂ :=
  c.val (eq4 q) (eq6 q) X (eq2 q * X + 12 * Y)
end Col
def jet (r n i : ℕ) : ℕ :=
  r.descFactorial i * n ^ (r - i)
abbrev ArrayCoeff (k d L : ℕ) := (Col k d × Fin L) → ℤ
namespace ArrayCoeff
def test (P : ArrayCoeff k d L) (r : ℕ) (c : Col k d) : ℤ :=
  ∑ i : Fin L, P (c, i) * (jet r (frequency c.1) i.val : ℤ)
def testCusp (P : ArrayCoeff k d L) (r : ℕ) (q X Y : ℂ) : ℂ :=
  ∑ c : Col k d, (P.test r c : ℂ) * c.cusp q X Y
end ArrayCoeff
end
open Filter
abbrev Param := ℕ × ℕ
abbrev large : Filter Param := atTop.curry atTop
namespace Param
variable (p : Param)
def depth : ℕ := p.1 ^ 40
def d : ℕ := p.1 ^ 53
def L : ℕ := 2 ^ p.2
def k : ℕ := p.2 * p.L
def tests : ℕ := p.depth * p.L
abbrev ArrayCoeff := ME.ArrayCoeff p.k p.d p.L
structure Deep (c V : ℝ) (θ : ℂ) (P : p.ArrayCoeff) : Prop where
  nz : P ≠ 0
  coefficients (r : ℕ) (hr : r < p.tests) (j : Col p.k p.d) :
    |(P.test r j : ℝ)| ≤ Real.exp ((p.1 : ℝ) ^ 2 * p.k)
  small (r : ℕ) (hr : r < p.tests) (q X : ℂ)
    (hq : ‖q‖ ≤ Real.exp (-c * p.depth)) (hX : ‖X‖ ≤ V) :
    ‖P.testCusp r q X θ‖ ≤ Real.exp (-((p.1 : ℝ) ^ 43 * p.k))
end Param
def Obstruction (θ : ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ V : ℕ → ℝ,
    ∀ᶠ p : Param in large, ∀ P : p.ArrayCoeff, ¬ p.Deep c (V p.1) θ P
end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Rank ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Complex Filter
open scoped Real
structure Rank : Prop where
  vanishing : ∀ᶠ p : Param in large, ∀ P : p.ArrayCoeff,
    (∀ r : ℕ, r < p.tests →
      ↑(p.depth ^ 2 * p.k : ℕ) ≤ analyticOrderAt (fun q => P.testCusp r q 1 0) 0) → P = 0
  inversion {k d L : ℕ} (P : ArrayCoeff k d L) (r : ℕ) (z : ℂ) (hz : 0 < z.im) :
    P.testCusp r (exp (2 * π * I * (-1/z))) 1 0 =
      z ^ (12*k) * P.testCusp r (exp (2 * π * I * z)) z (1/(2 * π * I))
end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME
def Separated (z : ℂ) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ κ : qbar, (minpoly ℚ κ).natDegree ≤ d →
    Real.exp (-C * (1 + Arith.height κ)) ≤ ‖z - κ‖
def TateSeparation : Prop :=
  ∀ α : qbar, Separated ((2 * Real.pi * Complex.I) * Complex.exp α)
def ExpSeparation : Prop :=
  ∀ α : qbar, α ≠ 0 → Separated (Complex.exp α)
def LindemannWeierstrass : Prop :=
  LinearIndependent qbar (fun x : qbar => Complex.exp x)
def Auxiliary : Prop :=
  ∀ θ : ℂ, θ ≠ 0 → Obstruction θ → ∀ α : qbar, Separated (Complex.exp α / θ)
lemma Separated.transcendental {z : ℂ} (hz : Separated z) : Transcendental qbar z := by
  intro h
  have hm := mem_algebraicClosure_iff.mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure qbar ℂ),
    IntermediateField.mem_bot] at hm
  obtain ⟨κ, hκ⟩ := hm
  change (κ : ℂ) = z at hκ
  obtain ⟨C, _, hb⟩ := hz (minpoly ℚ κ).natDegree
  have := hb κ le_rfl
  rw [hκ, sub_self, norm_zero] at this
  exact (Real.exp_pos _).not_ge this
end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.TaylorSeries ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Filter PowerSeries Metric
open scoped Topology
def taylorSeries (x : ℂ) (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f x / n.factorial
variable {x : ℂ} {f g : ℂ → ℂ} {ι : Type*}
lemma coeff_taylorSeries (x f) (n : ℕ) :
    coeff n (taylorSeries x f) = iteratedDeriv n f x / n.factorial :=
  coeff_mk ..
@[simp] lemma constantCoeff_taylorSeries (x f) :
    constantCoeff (taylorSeries x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylorSeries]
  simp
@[simp] lemma coeff_one_taylorSeries (x f) :
    coeff 1 (taylorSeries x f) = deriv f x := by
  simp [coeff_taylorSeries]
lemma iteratedDeriv_eq_factorial_mul_coeff_taylorSeries (n : ℕ) (f) (x) :
    iteratedDeriv n f x = n.factorial * coeff n (taylorSeries x f) := by
  rw [coeff_taylorSeries]
  field_simp [Nat.factorial_ne_zero]
lemma taylorSeries_congr (h : f =ᶠ[𝓝 x] g) : taylorSeries x f = taylorSeries x g := by
  ext
  rw [coeff_taylorSeries, coeff_taylorSeries, h.iteratedDeriv_eq]
@[simp] lemma taylorSeries_const (x c) :
    taylorSeries x (fun _ => c) = C c := by
  ext n
  cases n <;> simp [coeff_taylorSeries, coeff_C, iteratedDeriv_const]
@[simp] lemma taylorSeries_zero (x) : taylorSeries x 0 = 0 :=
  (taylorSeries_const x 0).trans (map_zero _)
@[simp] lemma taylorSeries_one (x) : taylorSeries x 1 = 1 :=
  (taylorSeries_const x 1).trans (map_one _)
@[simp] lemma taylorSeries_id (x) :
    taylorSeries x id = X + C x := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_id, map_add, coeff_X, coeff_C]
  match n with
  | 0 | 1 | _ + 2 => simp
@[simp] lemma taylorSeries_fun_id (x) :
    taylorSeries x (fun z => z) = X + C x := taylorSeries_id x
lemma taylorSeries_smul (x) (c : ℂ) (f) :
    taylorSeries x (c • f) = c • taylorSeries x f := by
  ext
  simp [coeff_taylorSeries, iteratedDeriv_const_smul_field, mul_div_assoc]
lemma taylorSeries_const_mul (x c f) :
    taylorSeries x (fun z => c * f z) = C c * taylorSeries x f := by
  rw [← smul_eq_C_mul]
  exact taylorSeries_smul ..
@[simp] lemma taylorSeries_neg (x f) :
    taylorSeries x (-f) = -taylorSeries x f := by simpa using taylorSeries_smul x (-1) f
lemma taylorSeries_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f + g) = taylorSeries x f + taylorSeries x g := by
  ext
  simp only [coeff_taylorSeries, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, map_add, add_div]
lemma taylorSeries_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f - g) = taylorSeries x f - taylorSeries x g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, taylorSeries_add hf hg.neg, taylorSeries_neg]
@[simp] lemma taylorSeries_fun_sub_center (x) :
    taylorSeries x (fun z => z - x) = X := by
  change taylorSeries x (id - fun _ => x) = X
  rw [taylorSeries_sub analyticAt_id analyticAt_const, taylorSeries_id,
    taylorSeries_const, add_sub_cancel_right]
lemma taylorSeries_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f * g) = taylorSeries x f * taylorSeries x g := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_taylorSeries, coeff_taylorSeries, Nat.cast_choose _
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]
lemma taylorSeries_pow (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (f ^ n) = taylorSeries x f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, taylorSeries_mul (hf.pow n) hf, ih, pow_succ]
lemma taylorSeries_deriv (x f) :
    taylorSeries x (deriv f) = PowerSeries.derivative ℂ (taylorSeries x f) := by
  ext n
  rw [coeff_taylorSeries, coeff_derivative, coeff_taylorSeries, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, ← Nat.cast_succ]
  field_simp
lemma taylorSeries_inv (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x f⁻¹ = (taylorSeries x f)⁻¹ := by
  apply left_inv_eq_right_inv _ (PowerSeries.mul_inv_cancel _ (by simpa))
  rw [← taylorSeries_mul (hf.inv hn) hf, ← taylorSeries_one x]
  refine taylorSeries_congr ?_
  filter_upwards [hf.continuousAt.eventually_ne hn] with _ h using inv_mul_cancel₀ h
lemma taylorSeries_div (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (f / g) = taylorSeries x f * (taylorSeries x g)⁻¹ := by
  rw [div_eq_mul_inv, taylorSeries_mul hf (hg.inv hn), taylorSeries_inv hg hn]
lemma taylorSeries_prod {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∏ i ∈ s, f i) = ∏ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      taylorSeries_mul h.1 (s.analyticAt_prod h.2), ih h.2]
lemma taylorSeries_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∑ i ∈ s, f i) = ∑ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      taylorSeries_add h.1 (s.analyticAt_sum h.2), ih h.2]
@[simp] lemma taylorSeries_fun_neg (x : ℂ) (f : ℂ → ℂ) :
    taylorSeries x (fun z => -f z) = -taylorSeries x f :=
  taylorSeries_neg x f
lemma taylorSeries_fun_add {x : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z + g z) = taylorSeries x f + taylorSeries x g :=
  taylorSeries_add hf hg
lemma taylorSeries_fun_sub {x : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z - g z) = taylorSeries x f - taylorSeries x g :=
  taylorSeries_sub hf hg
lemma taylorSeries_fun_mul {x : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z * g z) = taylorSeries x f * taylorSeries x g :=
  taylorSeries_mul hf hg
lemma taylorSeries_fun_pow {x : ℂ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (fun z => f z ^ n) = taylorSeries x f ^ n :=
  taylorSeries_pow hf n
lemma taylorSeries_fun_inv {x : ℂ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x (fun z => (f z)⁻¹) = (taylorSeries x f)⁻¹ :=
  taylorSeries_inv hf hn
lemma taylorSeries_fun_div {x : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (fun z => f z / g z) = taylorSeries x f * (taylorSeries x g)⁻¹ :=
  taylorSeries_div hf hg hn
lemma taylorSeries_fun_prod {ι : Type*} {x : ℂ}
    {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∏ i ∈ s, f i z) = ∏ i ∈ s, taylorSeries x (f i) := by
  convert taylorSeries_prod h using 2
  funext z; simp
lemma taylorSeries_fun_sum {ι : Type*} {x : ℂ}
    {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorSeries x (f i) := by
  convert taylorSeries_sum h using 2
  funext z; simp
def analyticAtSubalgebra (x : ℂ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  algebraMap_mem' _ := analyticAt_const
@[simp] lemma mem_analyticAtSubalgebra : f ∈ analyticAtSubalgebra x ↔ AnalyticAt ℂ f x := .rfl
def taylorSeriesHom (x : ℂ) : analyticAtSubalgebra x →ₐ[ℂ] PowerSeries ℂ where
  toFun f := taylorSeries x f
  map_one' := taylorSeries_one x
  map_zero' := taylorSeries_zero x
  map_mul' f g := taylorSeries_mul f.2 g.2
  map_add' f g := taylorSeries_add f.2 g.2
  commutes' r := taylorSeries_const x r
lemma taylorSeriesHom_apply (x f) : taylorSeriesHom x f = taylorSeries x f := rfl
lemma natCast_le_analyticOrderAt_iff_coeff_taylorSeries (hf : AnalyticAt ℂ f x) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f x ↔ ∀ i < n, coeff i (taylorSeries x f) = 0 := by
  simp [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf, coeff_taylorSeries,
    div_eq_zero_iff, Nat.factorial_ne_zero]
lemma order_taylorSeries (hf : AnalyticAt ℂ f x) :
    (taylorSeries x f).order = analyticOrderAt f x := by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries hf]
  exact ⟨fun h i hi => coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h), nat_le_order _ _⟩
lemma taylorSeries_eq_zero_iff (hf : AnalyticAt ℂ f x) :
    taylorSeries x f = 0 ↔ f =ᶠ[𝓝 x] 0 := by
  rw [← order_eq_top, order_taylorSeries hf, analyticOrderAt_eq_top]
  rfl
lemma taylorSeries_eq_iff (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x f = taylorSeries x g ↔ f =ᶠ[𝓝 x] g := by
  rw [← sub_eq_zero, ← taylorSeries_sub hf hg, taylorSeries_eq_zero_iff (hf.sub hg)]
  simp [EventuallyEq, sub_eq_zero]
variable {r C₀ : ℝ}
lemma norm_coeff_taylorSeries_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    (hC : ∀ z ∈ sphere x r, ‖f z‖ ≤ C₀) (n : ℕ) :
    ‖coeff n (taylorSeries x f)‖ ≤ C₀ / r ^ n := by
  rw [coeff_taylorSeries, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity),
    ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC
lemma hasSum_taylorSeries (hf : DifferentiableOn ℂ f (ball x r)) {z : ℂ} (hz : z ∈ ball x r) :
    HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  simpa [coeff_taylorSeries, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using Complex.hasSum_taylorSeries_on_ball hf hz
open scoped NNReal ENNReal
variable {a : ℕ → ℂ}
lemma hasFPowerSeriesOnBall_of_hasSum {r : ℝ≥0} (hr : 0 < r)
    (h : ∀ z ∈ ball x (r : ℝ), HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) x r := by
  constructor
  · refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    apply FormalMultilinearSeries.le_radius_of_summable
    have hs' : x + s ∈ ball x (r : ℝ) := by simpa [mem_ball, dist_eq_norm] using hs
    simpa [FormalMultilinearSeries.ofScalars_norm] using (h _ hs').summable.norm
  · positivity
  · intro y hy
    have hy' : x + y ∈ ball x (r : ℝ) := by
      simpa [eball_coe, mem_ball, dist_eq_norm] using hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, add_sub_cancel_left]
      using h _ hy'
lemma analyticOnNhd_ball_of_hasSum
    (h : ∀ z ∈ ball x r, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticOnNhd ℂ f (ball x r) := by
  intro z hz
  have hr := pos_of_mem_ball hz
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr h).analyticOnNhd z (by rwa [eball_coe])
lemma eventually_hasSum_taylorSeries (hf : AnalyticAt ℂ f x) :
    ∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  obtain ⟨r, hr, ha⟩ := nhds_basis_ball.eventually_iff.mp hf.eventually_analyticAt
  exact mem_of_superset (ball_mem_nhds _ hr) fun z hz =>
    hasSum_taylorSeries (AnalyticOnNhd.differentiableOn ha) hz
lemma hasFPowerSeriesAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) x := by
  obtain ⟨r, hr, h⟩ := nhds_basis_ball.eventually_iff.mp h
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr (fun _ hz => h hz)).hasFPowerSeriesAt
lemma hasFPowerSeriesAt_taylorSeries (hf : AnalyticAt ℂ f x) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      (fun n => coeff n (taylorSeries x f))) x :=
  hasFPowerSeriesAt_of_eventually_hasSum (eventually_hasSum_taylorSeries hf)
lemma coeff_taylorSeries_of_hasFPowerSeriesAt {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (h : HasFPowerSeriesAt f p x) (n : ℕ) :
    coeff n (taylorSeries x f) = p.coeff n := by
  rw [h.eq_formalMultilinearSeries (hasFPowerSeriesAt_taylorSeries h.analyticAt),
    FormalMultilinearSeries.coeff_ofScalars]
lemma analyticAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticAt ℂ f x := (hasFPowerSeriesAt_of_eventually_hasSum h).analyticAt
lemma coeff_taylorSeries_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) (n : ℕ) :
    coeff n (taylorSeries x f) = a n := by
  rw [coeff_taylorSeries_of_hasFPowerSeriesAt (hasFPowerSeriesAt_of_eventually_hasSum h),
    FormalMultilinearSeries.coeff_ofScalars]
lemma eventually_hasSum_iff {p : PowerSeries ℂ} :
    (∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n p * (z - x) ^ n) (f z)) ↔
      AnalyticAt ℂ f x ∧ taylorSeries x f = p := by
  constructor
  · exact fun h => ⟨analyticAt_of_eventually_hasSum h,
      PowerSeries.ext (coeff_taylorSeries_of_eventually_hasSum h)⟩
  · rintro ⟨hf, rfl⟩
    exact eventually_hasSum_taylorSeries hf
lemma taylorSeries_comp_const_add (x c f) :
    taylorSeries x (fun z => f (c + z)) = taylorSeries (c + x) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_const_add]
lemma taylorSeries_comp_add_const (x c f) :
    taylorSeries x (fun z => f (z + c)) = taylorSeries (x + c) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_add_const]
lemma taylorSeries_zero_polynomial (p : Polynomial ℂ) :
    taylorSeries 0 (fun z => p.eval z) = p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    rw [taylorSeries_fun_add (AnalyticOnNhd.eval_polynomial p 0 trivial)
      (AnalyticOnNhd.eval_polynomial q 0 trivial), ip, iq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow (f := fun z => z) analyticAt_id]
    simp
lemma taylorSeries_polynomial (x) (p : Polynomial ℂ) :
    taylorSeries x (fun z => p.eval z) = Polynomial.taylor x p := by
  rw [← taylorSeries_zero_polynomial]
  simp_rw [Polynomial.taylor_eval]
  simpa using (taylorSeries_comp_add_const 0 x (fun z => p.eval z)).symm
private lemma split_center (hf : AnalyticAt ℂ f x) :
    ∃ h, AnalyticAt ℂ h x ∧ f =ᶠ[𝓝 x] (fun z => f x + (z - x) * h z) := by
  have ha : AnalyticAt ℂ (fun z => f z - f x) x := hf.sub analyticAt_const
  have ho : (1 : ℕ) ≤ analyticOrderAt (fun z => f z - f x) x := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
    simp
  obtain ⟨h, hh, eq⟩ := (natCast_le_analyticOrderAt ha).mp ho
  refine ⟨h, hh, ?_⟩
  simpa [EventuallyEq, sub_eq_iff_eq_add'] using eq
lemma taylorSeries_comp (hf : AnalyticAt ℂ f (g x)) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f ∘ g) =
      (taylorSeries (g x) f).subst (taylorSeries x g - C (g x)) := by
  let b := taylorSeries x g - C (g x)
  have b0 : constantCoeff b = 0 := by simp [b]
  have hb : HasSubst b := HasSubst.of_constantCoeff_zero b0
  change taylorSeries x (f ∘ g) = (taylorSeries (g x) f).subst b
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    obtain ⟨h, hh, he⟩ := split_center hf
    have e1 : taylorSeries (g x) f =
        C (f (g x)) + X * taylorSeries (g x) h := by
      have ha : AnalyticAt ℂ (fun z => z - g x) (g x) := analyticAt_id.sub analyticAt_const
      rw [taylorSeries_congr he, taylorSeries_fun_add analyticAt_const (ha.fun_mul hh),
        taylorSeries_const, taylorSeries_fun_mul ha hh, taylorSeries_fun_sub_center]
    have e2 : taylorSeries x (f ∘ g) =
        C (f (g x)) + b * taylorSeries x (h ∘ g) := by
      have ha : AnalyticAt ℂ (fun z => g z - g x) x := hg.sub analyticAt_const
      rw [taylorSeries_congr (he.comp_tendsto hg.continuousAt)]
      change taylorSeries x (fun z => _ + _ * (h ∘ g) z) = _
      rw [taylorSeries_fun_add analyticAt_const (ha.fun_mul (hh.comp hg)),
        taylorSeries_const, taylorSeries_fun_mul ha (hh.comp hg),
        taylorSeries_fun_sub hg analyticAt_const, taylorSeries_const]
    have e3 : ((taylorSeries (g x) f).subst b : PowerSeries ℂ) =
        C (f (g x)) + b * ((taylorSeries (g x) h).subst b : PowerSeries ℂ) := by
      rw [e1, subst_add hb, subst_mul hb, subst_C, subst_X hb]
      rfl
    rw [e2, e3, map_add, map_add, coeff_mul, coeff_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hij
    have : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : i = 0
    · simp [hi, b0]
    · rw [ih j (by omega) hh]
lemma taylorSeries_comp_zero (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g x)
    (h : g x = 0) :
    taylorSeries x (f ∘ g) = (taylorSeries 0 f).subst (taylorSeries x g) := by
  rw [taylorSeries_comp (h.symm ▸ hf) hg, h, map_zero, sub_zero]
variable {R : Type*} [CommSemiring R] [Algebra R ℂ]
lemma taylorSeries_aeval_polynomial (hf : AnalyticAt ℂ f x) (p : Polynomial R) :
    taylorSeries x (fun z => Polynomial.aeval (f z) p) =
      Polynomial.aeval (taylorSeries x f) p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (hf.aeval_polynomial p) (hf.aeval_polynomial q), ip, iq]
  | monomial n c =>
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow hf, PowerSeries.algebraMap_apply]
lemma taylorSeries_aeval_mvPolynomial {f : ℂ → ι → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) x) (p : MvPolynomial ι R) :
    taylorSeries x (fun z => MvPolynomial.aeval (f z) p) =
      MvPolynomial.aeval (fun i => taylorSeries x (fun z => f z i)) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [PowerSeries.algebraMap_apply]
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (.aeval_mvPolynomial hf p) (.aeval_mvPolynomial hf q), ip, iq]
  | mul_X p i ih =>
    simp_rw [map_mul, MvPolynomial.aeval_X]
    rw [taylorSeries_fun_mul (.aeval_mvPolynomial hf p) (hf i), ih]
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Fourier ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open PowerSeries Metric
variable {q : ℂ}
private lemma eis_majorant (p : ℕ) (c : ℤ) (hq : ‖q‖ < 1) :
    ∃ g, HasSum g ((1 + |(c : ℝ)|) * (p+1).factorial / (1 - ‖q‖) ^ (p+2)) ∧
      ∀ n, ‖(eisCoeff p c n : ℂ) * q ^ n‖ ≤ g n := by
  rw [div_eq_mul_one_div]
  exact ⟨_, (hasSum_choose_mul_geometric_of_norm_lt_one (r := ‖q‖) (p+1)
    (by simpa using hq)).mul_left _, by
      intro n
      rw [← mul_assoc, norm_mul, norm_pow, mul_assoc (1 + _), ← Nat.cast_mul,
        ← Nat.ascFactorial_eq_factorial_mul_choose]
      gcongr
      unfold eisCoeff
      split
      · simp only [Int.cast_one, norm_one]
        refine one_le_mul_of_one_le_of_one_le (by simp) ?_
        exact_mod_cast (Nat.one_le_pow _ _ (Nat.succ_pos n)).trans
          (Nat.pow_succ_le_ascFactorial _ (p+1))
      · rw [Int.cast_mul, Int.cast_natCast, norm_mul, Complex.norm_intCast, Complex.norm_natCast]
        gcongr
        · simp
        · exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ p n).trans
            ((Nat.pow_le_pow_left (Nat.le_succ n) _).trans (Nat.pow_succ_le_ascFactorial ..))⟩
lemma hasSum_eis (p c) (hq : ‖q‖ < 1) :
    HasSum (fun n => (eisCoeff p c n : ℂ) * q ^ n) (eis p c q) := by
  obtain ⟨_, hs, hb⟩ := eis_majorant p c hq
  exact (hs.summable.of_norm_bounded hb).hasSum
lemma norm_eis_le (p c) (hq : ‖q‖ < 1) :
    ‖eis p c q‖ ≤ (1 + |(c : ℝ)|) * (p+1).factorial / (1 - ‖q‖) ^ (p+2) := by
  obtain ⟨_, hs, hb⟩ := eis_majorant p c hq
  exact tsum_of_norm_bounded hs hb
lemma analyticAt_eis (p c) (hq : ‖q‖ < 1) : AnalyticAt ℂ (eis p c) q := by
  apply analyticOnNhd_ball_of_hasSum (x := 0) (r := 1)
    (a := fun n => eisCoeff p c n) _ q (by simpa)
  simpa using (@hasSum_eis · p c)
lemma coeff_taylorSeries_eis (p c n) :
    coeff n (taylorSeries 0 (eis p c)) = eisCoeff p c n := by
  refine coeff_taylorSeries_of_eventually_hasSum (a := fun n => eisCoeff p c n) ?_ n
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with q hq
  rw [sub_zero]
  exact hasSum_eis p c (by simpa using hq)
@[simp] lemma eis_zero (p c) : eis p c 0 = 1 := by
  simpa [eisCoeff] using coeff_taylorSeries_eis p c 0
def eisSeries (p : ℕ) (c : ℤ) : PowerSeries ℤ := PowerSeries.mk (eisCoeff p c)
lemma taylorSeries_eis (p c) :
    taylorSeries 0 (eis p c) = (eisSeries p c).map (Int.castRingHom ℂ) := by
  ext
  rw [coeff_taylorSeries_eis, coeff_map, eisSeries, coeff_mk]
  rfl
variable {k d L : ℕ}
namespace Col
variable (c : Col k d)
lemma analyticAt_cusp (X Y : ℂ) (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (fun q => c.cusp q X Y) q := by
  unfold cusp val
  exact ((((analyticAt_eis _ _ hq).pow _).mul ((analyticAt_eis _ _ hq).pow _)).mul
    analyticAt_const).mul ((((analyticAt_eis _ _ hq).mul analyticAt_const).add
    analyticAt_const).pow _)
lemma cusp_smul (q X Y t : ℂ) :
    c.cusp q (t * X) (t * Y) = t ^ fiberDegree c.1 * c.cusp q X Y := by
  unfold cusp val
  rw [← fiber_degree, pow_add, mul_pow, show eq2 q * (t * X) + 12 * (t * Y) =
    t * (eq2 q * X + 12 * Y) from by ring, mul_pow]
  ring
def cuspSeries (X Y : ℤ) : PowerSeries ℤ :=
  c.val (eisSeries 3 240) (eisSeries 5 (-504)) (C X)
    (eisSeries 1 (-24) * C X + C (12 * Y))
lemma taylorSeries_cusp_int (X Y : ℤ) :
    taylorSeries 0 (fun q => c.cusp q X Y) =
      (c.cuspSeries X Y).map (Int.castRingHom ℂ) := by
  have h (p c) := analyticAt_eis p c (q := 0) (by simp)
  unfold cusp cuspSeries val eq2 eq4 eq6
  simp (disch := fun_prop) only [taylorSeries_fun_mul, taylorSeries_fun_pow,
    taylorSeries_fun_add, taylorSeries_const, taylorSeries_eis]
  simp [map_ofNat]
lemma coeff_taylorSeries_cusp_int (X Y : ℤ) (n) :
    coeff n (taylorSeries 0 (fun q => c.cusp q X Y)) =
      (coeff n (c.cuspSeries X Y) : ℤ) := by
  rw [taylorSeries_cusp_int, coeff_map]
  rfl
end Col
lemma exists_weights (k d) (X Y : ℂ) :
    ∃ w : Fin (total d + 1) → ℂ, ∀ (c : Col k d) (q : ℂ),
      c.cusp q X Y = ∑ i, w i * c.cusp q (i.val : ℂ) Y := by
  let v : Fin (total d + 1) → ℂ := fun i => i.val
  have hv : Function.Injective v := fun _ _ h => Fin.ext (Nat.cast_inj (R := ℂ) |>.mp h)
  refine ⟨fun i => (Lagrange.basis Finset.univ v i).eval X, fun c q => ?_⟩
  let f : Polynomial ℂ :=
    c.val (Polynomial.C (eq4 q)) (Polynomial.C (eq6 q)) Polynomial.X
      (Polynomial.C (eq2 q) * Polynomial.X + Polynomial.C (12 * Y))
  have hd : f.natDegree ≤ total d := by
    unfold f Col.val
    compute_degree!
    rw [c.fiber_degree]
    have := fiber_degree_add c.1
    omega
  have hd' : f.degree < (Finset.univ : Finset (Fin (total d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact f.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd)
  have heval (z) : f.eval z = c.cusp q z Y := by simp [f, Col.cusp, Col.val]
  have he := congrArg (Polynomial.eval X) (Lagrange.eq_interpolate hv.injOn hd')
  simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, heval, v, mul_comm] using he
lemma exists_coeff_weights (k d) (X : ℂ) {θ : ℂ} (hθ : θ ≠ 0) :
    ∃ w : Fin (total d + 1) → ℂ, ∀ (c : Col k d) (m : ℕ),
      θ ^ frequency c.1 * coeff m (taylorSeries 0 (fun q => c.cusp q X θ)) =
        ∑ i, w i * (coeff m (c.cuspSeries i.val 1) : ℤ) := by
  obtain ⟨w, hw⟩ := exists_weights k d (X / θ) 1
  let v i := θ ^ total d * w i
  refine ⟨v, fun c m => ?_⟩
  have he : (fun q => θ ^ frequency c.1 * c.cusp q X θ) =
      (fun q => ∑ i, v i * c.cusp q (i.val : ℂ) 1) := by
    funext q
    have := c.cusp_smul q (X / θ) 1 θ
    rw [mul_one, mul_div_cancel₀ _ hθ] at this
    rw [this, hw, ← mul_assoc, ← pow_add, add_comm, fiber_degree_add]
    simp_rw [v, mul_assoc]
    rw [Finset.mul_sum]
  rw [← coeff_C_mul, ← taylorSeries_const_mul, he, taylorSeries_fun_sum, map_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [taylorSeries_const_mul, coeff_C_mul, ← c.coeff_taylorSeries_cusp_int,
      Int.cast_one, Int.cast_natCast]
  · exact fun _ _ => analyticAt_const.mul (c.analyticAt_cusp _ _ (by simp))
namespace Col
variable (c : Col k d)
lemma norm_val_le {E4 E6 X B : ℂ} {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (h4 : ‖E4‖ ≤ U) (h6 : ‖E6‖ ≤ U) (hX : ‖X‖ ≤ V) (hB : ‖B‖ ≤ U * V) :
    ‖c.val E4 E6 X B‖ ≤ U ^ (12*k + total d) * V ^ total d := by
  simp only [val, norm_mul, norm_pow]
  have td : c.x + c.e ≤ total d := by
    rw [c.fiber_degree]; have := fiber_degree_add c.1; omega
  calc
    _ ≤ U ^ c.b * U ^ c.a * V ^ c.x * (U * V) ^ c.e := by gcongr
    _ = U ^ (c.b + c.a + c.e) * V ^ (c.x + c.e) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr U ^ ?_ * V ^ ?_; have := c.weight; omega
lemma norm_cusp_le {ρ V : ℝ} {X Y : ℂ} (hq : ‖q‖ ≤ ρ) (hr : ρ < 1)
    (hV : 1 ≤ V) (hX : ‖X‖ ≤ V) (hY : ‖Y‖ ≤ V) :
    ‖c.cusp q X Y‖ ≤ (10^6 / (1 - ρ)^7) ^ (12*k + total d) * V ^ total d := by
  have hr0 := (norm_nonneg q).trans hq
  have hd : (1 - ρ)^7 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hp := sub_pos.mpr hr
  have hn (p : ℕ) (a : ℤ) (hp' : p+2 ≤ 7)
      (ha : (1 + |(a : ℝ)|) * ((p+1).factorial : ℝ) + 12 ≤ 10^6) :
      ‖eis p a q‖ + 12 ≤ 10^6 / (1 - ρ)^7 := by
    have hh : (1 - ρ)^7 ≤ (1 - ‖q‖)^(p+2) :=
      (pow_le_pow_of_le_one hp.le (by linarith) hp').trans (by gcongr)
    apply (le_div_iff₀ (by positivity)).mpr
    rw [add_mul]
    refine le_trans (add_le_add ?_ (mul_le_of_le_one_right (by norm_num) hd)) ha
    exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans
      ((le_div_iff₀ ((pow_pos hp _).trans_le hh)).mp (norm_eis_le p a (hq.trans_lt hr)))
  have h2 := hn 1 (-24) (by decide) (by norm_num [Nat.factorial])
  apply c.norm_val_le _ hV _ _ hX
  · apply (norm_add_le ..).trans
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
    unfold eq2
    rw [add_mul]
    gcongr
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · exact le_trans (le_add_of_nonneg_right (by norm_num)) (hn _ _ (by decide) (by norm_num [Nat.factorial]))
  · exact le_trans (le_add_of_nonneg_right (by norm_num)) (hn _ _ (by decide) (by norm_num [Nat.factorial]))
lemma abs_coeff_cuspSeries_le (i : Fin (total d + 1)) (n : ℕ) :
    |((coeff n (c.cuspSeries i.val 1) : ℤ) : ℝ)| ≤
      (10^6 / (1 - 1/2)^7) ^ (12*k + total d) * ((total d : ℝ)+1) ^ total d * 2^n := by
  rw [← Complex.norm_intCast, ← coeff_taylorSeries_cusp_int, Int.cast_natCast, Int.cast_one,
    ← div_inv_eq_mul, ← inv_pow, ← one_div]
  apply norm_coeff_taylorSeries_le (by norm_num)
  · apply DifferentiableOn.diffContOnCl_ball _ (closedBall_subset_ball (show 1/2 < (1:ℝ) by norm_num))
    exact fun q hq => (c.analyticAt_cusp _ _ (by simpa using hq)).differentiableAt.differentiableWithinAt
  · intro q hq
    have : ‖q‖ = 1/2 := by simpa using hq
    refine c.norm_cusp_le this.le (by norm_num) (by simp) ?_ (by simp)
    rw [Complex.norm_natCast]
    exact_mod_cast i.isLt.le
end Col
namespace ArrayCoeff
variable (P : ME.ArrayCoeff k d L)
lemma analyticAt_testCusp (r) (X Y : ℂ) (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (fun q => P.testCusp r q X Y) q := by
  unfold testCusp
  exact Finset.analyticAt_fun_sum _ fun _ _ =>
    analyticAt_const.mul (Col.analyticAt_cusp _ _ _ hq)
lemma exists_int_coeff_taylorSeries_testCusp (r) (X Y : ℤ) (n) :
    ∃ a : ℤ, coeff n (taylorSeries 0 (fun q => P.testCusp r q X Y)) = a := by
  use ∑ c, P.test r c * coeff n (c.cuspSeries X Y)
  unfold testCusp
  rw [taylorSeries_fun_sum, map_sum, Int.cast_sum]
  · simp_rw [taylorSeries_const_mul, coeff_C_mul, Col.coeff_taylorSeries_cusp_int, Int.cast_mul]
  · exact fun c _ => analyticAt_const.mul (Col.analyticAt_cusp _ _ _ (by simp))
lemma norm_testCusp_le (r) {A ρ V : ℝ} {X Y : ℂ}
    (hA : ∀ c, |(P.test r c : ℝ)| ≤ A)
    (hq : ‖q‖ ≤ ρ) (hr : ρ < 1)
    (hV : 1 ≤ V) (hX : ‖X‖ ≤ V) (hY : ‖Y‖ ≤ V) :
    ‖P.testCusp r q X Y‖ ≤
      (d * (d * (k : ℝ))) *
        (A * ((10^6 / (1 - ρ)^7) ^ (12*k + total d) * V ^ total d)) := by
  rw [show d * (d * (k : ℝ)) = Fintype.card (Col k d) by simp [Col]]
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply norm_sum_le_of_le
  intro c _
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul (hA c) (c.norm_cusp_le hq hr hV hX hY) (norm_nonneg _)
    ((abs_nonneg _).trans (hA c))
end ArrayCoeff
end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Arc ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Filter Metric PowerSeries
open scoped Topology
lemma exists_div_power {s : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f s) (hs : 0 ∈ s) {n : ℕ} (hn : n ≤ analyticOrderAt f 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g s ∧ (∀ z, f z = z ^ n * g z) ∧
      coeff n (taylorSeries 0 f) = g 0 := by
  obtain ⟨g, ha, hg⟩ := (hf _ hs).exists_eq_sum_add_pow_mul n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf _ hs)] at hn
  have he z : f z = z ^ n * g z := by
    rw [hg, Finset.sum_eq_zero, zero_add, smul_eq_mul]
    exact fun i hi => by rw [hn i (Finset.mem_range.mp hi), smul_zero]
  refine ⟨g, ?_, he, ?_⟩
  · intro z hz
    by_cases hz0 : z = 0
    · rwa [hz0]
    have hd : AnalyticAt ℂ (fun w => f w / w ^ n) z :=
      (hf z hz).div (analyticAt_id.pow _) (pow_ne_zero _ hz0)
    apply hd.congr
    filter_upwards [eventually_ne_nhds hz0] with w hw
    rw [he, mul_div_cancel_left₀ _ (pow_ne_zero _ hw)]
  · have : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
    rw [funext he, taylorSeries_fun_mul (this.fun_pow n) ha, taylorSeries_fun_pow this]
    simpa using coeff_X_pow_mul (taylorSeries 0 g) n 0
private lemma re_kernel_nonpos {a z : ℂ} (h : ‖a‖ ≤ ‖z‖) :
    ((a+z) / (a-z)).re ≤ 0 := by
  rw [Complex.div_re, ← add_div]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (Complex.normSq_nonneg _)
  have h' := pow_le_pow_left₀ (norm_nonneg a) h 2
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply] at h'
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  linarith
private lemma re_kernel_le (a z : ℂ) (hn : a - z ≠ 0) :
    ((a+z) / (a-z)).re ≤ 2 * ‖a‖ / ‖a-z‖ := by
  rw [show (a+z)/(a-z) = 2*a/(a-z)-1 from by field_simp; ring,
    Complex.sub_re, Complex.one_re]
  grw [sub_le_self _ zero_le_one, Complex.re_le_norm]
  simp
lemma arc {a : ℂ} {R r A B : ℝ} (hr : 0 < r) (hr' : r < ‖a‖) (ha : ‖a‖ ≤ R)
    (hB : 0 ≤ B) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    {n : ℕ} (hn : n ≤ analyticOrderAt f 0)
    (hOuter : ∀ z, ‖z‖ = R → ‖f z‖ ≤ ‖z‖ ^ n * Real.exp A)
    (hInner : ∀ z, ‖a-z‖ = r → ‖f z‖ ≤ ‖z‖ ^ n * Real.exp (A - B * (2 * ‖a‖ / r))) :
    ‖coeff n (taylorSeries 0 f)‖ ≤ Real.exp (A - B) := by
  have ha0 := hr.trans hr'
  have hR := ha0.trans_le ha
  obtain ⟨g, hg, he, hc⟩ := exists_div_power hf (mem_closedBall_self hR.le) hn
  let F z := g z * Complex.exp (B * ((a+z)/(a-z)))
  let s := closedBall 0 R \ ball a r
  have hs : IsClosed s := isClosed_closedBall.sdiff isOpen_ball
  have mem (z) : z ∈ s ↔ ‖z‖ ≤ R ∧ r ≤ ‖a-z‖ := by
    simp [s, norm_sub_rev, dist_eq_norm]
  have interior_mem (z) (ho : ‖z‖ < R) (hi : r < ‖a-z‖) : z ∈ interior s := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [continuous_norm.continuousAt.eventually_le_const ho,
      (continuousAt_const.sub (continuousAt_id' z)).norm.eventually_const_le hi]
      with w ho hi using (mem w).mpr ⟨ho, hi⟩
  have hz0 := interior_mem 0 (by simpa) (by simpa)
  have hfa : AnalyticOnNhd ℂ F s := by
    intro z hz
    have hz' : a - z ≠ 0 := norm_pos_iff.mp (hr.trans_le ((mem z).mp hz).2)
    exact (hg z hz.1).mul (analyticAt_const.mul
      ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hz')).cexp
  have nf (z) : ‖F z‖ = ‖g z‖ * Real.exp (B * ((a+z)/(a-z)).re) := by
    simp [F, Complex.norm_exp]
  rw [hc, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  have nf0 : ‖F 0‖ = ‖g 0‖ * Real.exp B := by
    simp [nf, norm_pos_iff.mp ha0]
  rw [← nf0]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (hU := isBounded_closedBall.subset (Set.sdiff_subset : s ⊆ _))
    (hd := .mk hfa.differentiableOn (by rw [hs.closure_eq]; exact hfa.continuousOn))
    (hz := subset_closure (interior_subset hz0))
  intro z hz
  have hz' := (mem z).mp (hs.frontier_subset hz)
  have hnz : z ≠ 0 := fun h => hz.2 (h.symm ▸ hz0)
  rw [nf, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  apply (mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.mpr hnz) n)).mp
  rw [show ‖z‖ ^ n * ‖g z‖ = ‖f z‖ by rw [he, norm_mul, norm_pow]]
  rcases hz'.1.eq_or_lt with ho | ho
  · apply (hOuter z ho).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp, le_sub_iff_add_le, add_le_iff_nonpos_right]
    exact mul_nonpos_of_nonneg_of_nonpos hB (re_kernel_nonpos (ho.symm ▸ ha))
  · have hi : ‖a - z‖ = r := by
      exact le_antisymm (not_lt.mp fun h => hz.2 (interior_mem z ho h)) hz'.2
    apply (hInner z hi).trans
    gcongr
    simpa only [hi] using re_kernel_le a z (norm_pos_iff.mp (hr.trans_le hz'.2))
private lemma pow_loss {x t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hx : 1 - t ≤ x) (n : ℕ) :
    Real.exp (-2 * n * t) ≤ x ^ n := by
  rw [show (-2 : ℝ) * n * t = n * (-(2*t)) by ring, Real.exp_nat_mul]
  gcongr
  apply le_trans _ hx
  rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by linarith)]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [← one_div, div_le_iff₀ (by linarith)]
  nlinarith
lemma arc_vanishing {f : ℂ → ℂ} {y G : ℝ} (hy : 0 < y) (hy' : y ≤ 1/8)
    (hG : 0 < G) (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hi : ∀ n, ∃ a : ℤ, coeff n (taylorSeries 0 f) = a)
    (hOuter : ∀ z, ‖z‖ = 1 - y^2 → ‖f z‖ ≤ Real.exp G)
    (hInner : ∀ z, ‖(1 - y : ℂ) - z‖ = y/2 → ‖f z‖ ≤ Real.exp (-32 * G/y))
    (N : ℕ) (hN : N * y^2 ≤ G) :
    ↑N ≤ analyticOrderAt f 0 := by
  have h0 := hf 0 (by simp)
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries h0]
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn' : n ≤ analyticOrderAt f 0 :=
      (natCast_le_analyticOrderAt_iff_coeff_taylorSeries h0 n).mpr
        fun i h => ih i h (h.trans hn)
    have hnG : n * y^2 ≤ G :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) (sq_nonneg y)).trans hN
    suffices h : ‖coeff n (taylorSeries 0 f)‖ ≤ Real.exp (3*G - 4*G) by
      obtain ⟨a, ha⟩ := hi n
      rw [ha, Complex.norm_intCast] at h
      have : a = 0 := Int.abs_lt_one_iff.mp
        (by exact_mod_cast h.trans_lt (Real.exp_lt_one_iff.mpr (by linarith)))
      simp [ha, this]
    have ha : ‖(1-y : ℂ)‖ = 1-y := by
      simpa using Complex.norm_of_nonneg (show 0 ≤ 1-y by linarith)
    refine arc (a := 1-y) (r := y/2) (R := 1-y^2) (by positivity)
      (by rw [ha]; linarith) (by rw [ha]; nlinarith) (by positivity)
      (hf.mono (closedBall_subset_ball (by nlinarith))) hn' ?_ ?_
    · intro z hz
      grw [hOuter z hz, ← pow_loss (sq_nonneg y) (by nlinarith) hz.ge]
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    · intro z hz
      have hl : 1 - 2*y ≤ ‖z‖ := by
        linarith [norm_sub_norm_le (1 - y : ℂ) z]
      grw [hInner z hz, ← pow_loss (by positivity) (by linarith) hl]
      rw [← Real.exp_add, Real.exp_le_exp, ha]
      field_simp
      nlinarith
open Complex
open scoped Real
private lemma inner_circle {y : ℝ} {q : ℂ} (hy : 0 < y) (hy' : y ≤ 1/8)
    (hq : ‖1 - y - q‖ = y/2) :
    ∃ z : ℂ, 0 < z.im ∧ ‖z‖ ≤ 20/y ∧ ‖exp (2*π*I*z)‖ ≤ Real.exp (-1/y) ∧
      exp (2*π*I*(-1/z)) = q := by
  have ha : ‖(1-y : ℂ)‖ = 1-y := by
    simpa using Complex.norm_of_nonneg (show 0 ≤ 1-y by linarith)
  have hq0 : 0 < ‖q‖ := by linarith [norm_sub_norm_le (1-y : ℂ) q]
  have hr : (log q).re ≤ -y/2 := by
    have := norm_sub_norm_le q (1-y)
    rw [norm_sub_rev q, hq, ha] at this
    rw [log_re]
    linarith [Real.log_le_sub_one_of_pos hq0]
  have hl : y/2 ≤ ‖log q‖ := by linarith [(abs_le.mp (abs_re_le_norm (log q))).1]
  have hl0 := (half_pos hy).trans_le hl
  have hx : ‖q - 1‖ ≤ y/2 + y := by
    rw [norm_sub_rev, ← hq]
    simpa [abs_of_pos hy, show 1 - y - q + y = 1 - q by ring] using norm_add_le (1 - y - q) (y : ℂ)
  have hu : ‖log q‖ ≤ 3*y := by
    have := norm_log_one_add_half_le_self (z := q-1) (by linarith)
    rw [add_sub_cancel] at this
    linarith
  let z := -(2*π*I) / log q
  have hz : 1/(4*y) ≤ z.im := by
    have : z.im = 2 * π * (-(log q).re) / ‖log q‖^2 := by
      simp [z, Complex.div_im, normSq_eq_norm_sq]
    rw [this]
    calc
      _ ≤ 2 * 3 * (y/2) / (3*y)^2 := by field_simp; norm_num
      _ ≤ _ := by
        have hr0 : 0 ≤ -(log q).re := by linarith
        gcongr <;> linarith [Real.pi_gt_three]
  refine ⟨z, lt_of_lt_of_le (by positivity) hz, ?_, ?_, ?_⟩
  · unfold z
    rw [norm_div, norm_neg, norm_mul, norm_mul, norm_I, norm_ofNat, mul_one,
      Complex.norm_of_nonneg Real.pi_pos.le]
    grw [Real.pi_lt_four, ← hl]
    field_simp
    norm_num
  · rw [norm_exp, Real.exp_le_exp]
    have : (2*π*I*z).re = -(2*π*z.im) := by simp
    rw [this, neg_div, neg_le_neg_iff]
    grw [← hz, ← Real.pi_gt_three]
    field_simp
    norm_num
  · have : 2*π*I*(-1/z) = log q := by unfold z; field_simp [I_ne_zero, Real.pi_ne_zero]
    rw [this, exp_log (norm_pos_iff.mp hq0)]
namespace Param
def y (p : Param) := (p.depth : ℝ)⁻¹
structure ArcConditions (p : Param) (G : ℝ) : Prop where
  y_pos : 0 < p.y
  y_le : p.y ≤ 1/8
  pos : 0 < G
  order : (↑(p.depth ^ 2 * p.k : ℕ)) * p.y^2 ≤ G
  outer :
    (p.d * (p.d * (p.k : ℝ))) *
      (Real.exp ((p.1 : ℝ)^2 * p.k) *
        (10^6 / (p.y^2)^7) ^ (12*p.k + total p.d)) ≤ Real.exp G
  inner :
    (20/p.y) ^ (12*p.k) * Real.exp (-((p.1 : ℝ)^43 * p.k)) ≤
      Real.exp (-32 * G / p.y)
end Param
lemma obstruction_tate (rank : Rank)
    (h : ∀ᶠ p : Param in large, ∃ G, p.ArcConditions G) :
    Obstruction (1/(2*π*I)) := by
  refine ⟨1, one_pos, (fun z => 20 * (↑(z^40 : ℕ) : ℝ)), ?_⟩
  filter_upwards [rank.vanishing, h] with p hv hac
  obtain ⟨G, ac⟩ := hac
  intro P hd
  refine hd.nz (hv P fun r hr => ?_)
  refine arc_vanishing ac.y_pos ac.y_le ac.pos
    (fun q hq => P.analyticAt_testCusp _ _ _ (by simpa using hq)) ?_ ?_ ?_ _ ac.order
  · intro n
    simpa using P.exists_int_coeff_taylorSeries_testCusp r 1 0 n
  · intro q hq
    apply (P.norm_testCusp_le _ (hd.coefficients _ hr) hq.le
      (sub_lt_self _ (pow_pos ac.y_pos 2)) le_rfl (by simp) (by simp)).trans
    simpa using ac.outer
  · intro q hq
    obtain ⟨z, hz, hzn, hq', he⟩ := inner_circle ac.y_pos ac.y_le hq
    rw [← he, rank.inversion _ _ _ hz, norm_mul, norm_pow]
    apply le_trans _ ac.inner
    have := ac.y_pos
    gcongr
    exact hd.small r hr _ z (by simpa [Param.y] using hq')
      (by simpa [Param.y, Param.depth] using hzn)
end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Transfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open PowerSeries Complex Metric
variable {R : Type*} [CommSemiring R]
def sourceJet (a : R) (s n i : ℕ) : R :=
  ∑ j ∈ Finset.range (i+1), (i.choose j : R) * jet s n j * a ^ (i-j)
lemma map_sourceJet {S : Type*} [CommSemiring S] (f : R →+* S) (a : R) (s n i : ℕ) :
    f (sourceJet a s n i) = sourceJet (f a) s n i := by
  simp [sourceJet]
lemma deriv_pow_cexp (a : ℂ) (s n i : ℕ) :
    iteratedDeriv i (fun z => z ^ s * exp (a*z)) n =
      exp a ^ n * sourceJet a s n i := by
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop), sourceJet, Finset.mul_sum]
  simp_rw [iteratedDeriv_pow, iteratedDeriv_cexp_const_mul, mul_comm a (n : ℂ),
    exp_nat_mul, jet, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun _ _ => by ring
def twistJet (a b : ℂ) (H r n i : ℕ) : ℂ :=
  ∑ h ∈ Finset.range H, ((-a) ^ h / h.factorial) * (b ^ n * sourceJet a (r+h) n i)
lemma twistJet_eq (a b : ℂ) (H r n i : ℕ) :
    twistJet a b H r n i =
      iteratedDeriv i (fun z =>
        (b / exp a)^n * (z^r * exp (a*z) *
          ∑ h ∈ Finset.range H, (-a*z)^h / h.factorial)) n := by
  rw [iteratedDeriv_const_mul_field]
  simp_rw [Finset.mul_sum]
  rw [iteratedDeriv_fun_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun h _ => ?_
    simp_rw [show ∀ z, z^r * exp (a*z) * ((-a*z)^h / h.factorial) =
      ((-a)^h / h.factorial) * (z^(r+h) * exp (a*z)) from fun z => by ring]
    rw [iteratedDeriv_const_mul_field, deriv_pow_cexp, div_pow]
    field_simp
  · intro h _
    fun_prop
private lemma pow_error {u : ℂ} {δ : ℝ} (h : ‖u - 1‖ ≤ δ) (hδ : δ ≤ 1) (n : ℕ) :
    ‖u^n - 1‖ ≤ 2^n * δ := by
  have hu : ‖u‖ ≤ 2 := by linarith [norm_sub_norm_le u 1, norm_one (α := ℂ)]
  have hd : 0 ≤ δ := (norm_nonneg _).trans h
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [show u^(n+1) - 1 = u^n - 1 + u^n * (u-1) by ring]
    grw [norm_add_le, ih, norm_mul, norm_pow, hu, h]
    rw [pow_succ]
    linarith
private lemma trunc_error {u w : ℂ} {δ A : ℝ} (h : ‖u - 1‖ ≤ δ) (hδ : δ ≤ 1)
    (hw : ‖w‖ ≤ A) {H : ℕ} (hp : 0 < H) (hH : 2*A ≤ H) (n : ℕ) :
    ‖u^n * (exp w * (∑ j ∈ Finset.range H, (-w)^j / j.factorial)) - 1‖ ≤
      2^n * (δ + Real.exp A * (A^H * (Real.exp H / H^H) * 2)) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hw
  have hu : ‖u‖ ≤ 2 := by linarith [norm_sub_norm_le u 1, norm_one (α := ℂ)]
  have hw' : ‖-w‖ / H.succ ≤ 1/2 := by
    rw [norm_neg, div_le_iff₀ (by positivity), Nat.cast_succ]
    linarith
  have hf : ((H.factorial : ℝ))⁻¹ ≤ Real.exp H / H^H := by
    rw [le_div_iff₀' (by positivity), ← div_eq_mul_inv]
    exact Real.pow_div_factorial_le_exp _ (by positivity) _
  rw [show ∀ z, u^n * (exp w * z) - 1 =
    u^n - 1 - u^n * (exp w * (exp (-w) - z)) from fun z => by
      rw [mul_sub, ← exp_add, add_neg_cancel, exp_zero]; ring]
  grw [norm_sub_le, pow_error h hδ, norm_mul, norm_mul, norm_pow, hu,
    norm_exp_le_exp_norm, exp_bound' hw', norm_neg, hw]
  rw [mul_add, div_eq_mul_inv (‖w‖^H)]
  gcongr
def jetErr (A δ : ℝ) (H D S L : ℕ) : ℝ :=
  (L+1 : ℝ)^L * ((D+1 : ℝ)^S *
    (2^D * (δ + Real.exp A * (A^H * (Real.exp H / H^H) * 2))))
lemma norm_twistJet_sub {H D S L r n i : ℕ} (hr : r ≤ S) (hn : n ≤ D) (hi : i ≤ L)
    {a b : ℂ} {A δ : ℝ} (hA : ‖a‖ * (D+1 : ℝ) ≤ A) (hp : 0 < H) (hH : 2*A ≤ H)
    (h : ‖b / exp a - 1‖ ≤ δ) (hδ : δ ≤ 1) :
    ‖twistJet a b H r n i - jet r n i‖ ≤ jetErr A δ H D S L := by
  let g (z : ℂ) :=
    (b / exp a)^n * (z^r * exp (a*z) * ∑ j ∈ Finset.range H, (-a*z)^j / j.factorial)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have hz : Differentiable ℂ (fun z : ℂ => z ^ r) := by fun_prop
  have eq : twistJet a b H r n i - jet r n i =
      iteratedDeriv i (fun z => g z - z^r) n := by
    rw [iteratedDeriv_fun_sub hg.contDiff.contDiffAt hz.contDiff.contDiffAt, twistJet_eq,
      iteratedDeriv_pow, jet, Nat.cast_mul, Nat.cast_pow]
  have hf : (i.factorial : ℝ) ≤ (L+1 : ℝ)^L := by
    exact_mod_cast ((Nat.factorial_le_pow i).trans
      ((Nat.pow_le_pow_left (hi.trans (Nat.le_succ L)) _).trans
        (Nat.pow_le_pow_right (by omega) hi)))
  have hA0 : 0 ≤ A := (by positivity : 0 ≤ ‖a‖ * (D+1 : ℝ)).trans hA
  have hδ0 := (norm_nonneg _).trans h
  rw [eq, jetErr]
  grw [← hf]
  conv_rhs => rw [← div_one (_ * _)]; rhs; rw [← one_pow i]
  apply norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i zero_lt_one
    (hg.fun_sub hz).diffContOnCl
  intro z hz
  have hzD : ‖z‖ ≤ (D+1 : ℝ) := by
    rw [mem_sphere, dist_eq_norm] at hz
    have := norm_sub_norm_le z (n : ℂ)
    rw [norm_natCast] at this
    linarith [show (n : ℝ) ≤ D by exact_mod_cast hn]
  have hw : ‖a*z‖ ≤ A := by grw [norm_mul, hzD]; exact hA
  unfold g
  simp_rw [neg_mul]
  rw [show ∀ Z, (b / exp a)^n * (z^r * exp (a*z) * Z) - z^r =
    z^r * ((b / exp a)^n * (exp (a*z) * Z) - 1) from fun Z => by ring,
    norm_mul, norm_pow]
  grw [trunc_error h hδ hw hp hH, hzD]
  gcongr <;> simp
lemma jet_le {r n i S D L : ℕ} (hr : r ≤ S) (hn : n ≤ D) (hi : i ≤ L) :
    jet r n i ≤ (S+1)^L * (D+1)^S := by
  unfold jet
  grw [Nat.descFactorial_le_pow, hn.trans (Nat.le_succ _)]
  have he : r ^ i ≤ (S+1)^L := (Nat.pow_le_pow_left (hr.trans (Nat.le_succ _)) i).trans
    (Nat.pow_le_pow_right (by omega) hi)
  exact Nat.mul_le_mul he (Nat.pow_le_pow_right (by omega) (by omega))
lemma frequency_le {d} (i : Fin d) : frequency i ≤ total d := Nat.sub_le ..
namespace Param
variable (p : Param)
def H := p.1^44 * p.L
def M := p.1^4 * p.k
def D := total p.d
def src := p.tests + p.H
def size : ℝ := Real.exp ((p.1 : ℝ) * p.k)
def testSize : ℝ := Real.exp ((p.1 : ℝ)^2 * p.k)
abbrev Var := Col p.k p.d × Fin p.L
abbrev Row := Fin p.src × Fin p.M × Fin (p.D+1)
def entry {K : Type*} [CommRing K] (a κ : K) (u : p.Row) (v : p.Var) : K :=
  κ ^ frequency v.1.1 * sourceJet a u.1 (frequency v.1.1) v.2 *
    (coeff u.2.1 (v.1.cuspSeries u.2.2.val 1) : ℤ)
lemma map_entry {K K' : Type*} [CommRing K] [CommRing K'] (f : K →+* K')
    (a κ : K) (u : p.Row) (v : p.Var) :
    f (p.entry a κ u v) = p.entry (f a) (f κ) u v := by
  simp [entry, map_sourceJet]
structure Source (a κ : ℂ) (P : p.ArrayCoeff) : Prop where
  nz : P ≠ 0
  size (v) : |(P v : ℝ)| ≤ p.size
  vanishes (u) : ∑ v, p.entry a κ u v * (P v : ℂ) = 0
def twist (P : p.ArrayCoeff) (a κ X θ : ℂ) (r : ℕ) (q : ℂ) : ℂ :=
  ∑ v, (P v : ℂ) * twistJet a (κ * θ) p.H r (frequency v.1.1) v.2 * v.1.cusp q X θ
variable {p} {P : p.ArrayCoeff} {a κ θ : ℂ} {r : ℕ}
lemma analyticAt_twist (P : p.ArrayCoeff) (a κ X θ r) {q : ℂ} (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (p.twist P a κ X θ r) q :=
  Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (Col.analyticAt_cusp _ _ _ hq)
lemma Source.order_twist (src : p.Source a κ P)
    (hθ : θ ≠ 0) (X) (hr : r < p.tests) :
    p.M ≤ analyticOrderAt (p.twist P a κ X θ r) 0 := by
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries (analyticAt_twist P a κ X θ r (by simp))]
  intro m hm
  obtain ⟨w, hw⟩ := exists_coeff_weights p.k p.d X hθ
  unfold twist
  rw [taylorSeries_fun_sum (fun _ _ => analyticAt_const.fun_mul
    (Col.analyticAt_cusp _ _ _ (by simp))), map_sum]
  simp_rw [taylorSeries_const_mul, coeff_C_mul, twistJet, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro h hh
  let u (i : Fin (total p.d + 1)) : p.Row :=
    (⟨r+h, Nat.add_lt_add hr (Finset.mem_range.mp hh)⟩, ⟨m, hm⟩, i)
  calc
    _ = ∑ v, ∑ i, ((-a)^h / h.factorial * w i) * (p.entry a κ (u i) v * (P v : ℂ)) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_pow, show ∀ P A k t s c : ℂ, P * (A * (k * t * s)) * c =
        P * A * k * s * (t * c) from by intros; ring, hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [entry, u]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, src.vanishes, mul_zero, Finset.sum_const_zero]
variable (p)
def precision := Real.exp (-((p.1 : ℝ)^44 * p.k))
def goal := Real.exp (-((p.1 : ℝ)^43 * p.k))
def ncol : ℕ := p.d * (p.d * p.k)
def outer (V : ℝ) := (10^6 / (1 - 1/2)^7) ^ (12*p.k + p.D) * V ^ p.D
structure TransferConditions (c V A : ℝ) : Prop where
  coeff :
    p.L * (p.size * ((p.tests + 1 : ℝ)^p.L * (p.D + 1 : ℝ)^p.tests)) ≤ p.testSize
  hp : 0 < p.H
  hH : 2*A ≤ p.H
  error :
    ↑(p.ncol * p.L : ℕ) *
      (p.size * jetErr A p.precision p.H p.D p.tests p.L * p.outer V) ≤ p.goal / 2
  depth : Real.exp (-c*p.depth) ≤ 1/2
  save :
    (p.ncol * (p.testSize * p.outer V) + 1) *
      (Real.exp (-c*p.depth) / (1/2))^p.M ≤ p.goal / 2
variable {p} {c V A : ℝ}
lemma Source.coeff_bound (src : p.Source a κ P) (tc : p.TransferConditions c V A)
    (hr : r < p.tests) (j) : |(P.test r j : ℝ)| ≤ p.testSize := by
  apply le_trans _ tc.coeff
  rw [show (p.L : ℝ) = (Finset.univ : Finset (Fin p.L)).card by simp,
    ← nsmul_eq_mul, ← Finset.sum_const]
  unfold ArrayCoeff.test
  rw [Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
  have : 0 ≤ p.size := (Real.exp_pos _).le
  refine mul_le_mul (src.size _) ?_ (by positivity) this
  exact_mod_cast jet_le hr.le (frequency_le _) i.isLt.le
lemma testCusp_eq (P : p.ArrayCoeff) (r) (q X θ : ℂ) :
    P.testCusp r q X θ =
      ∑ v, (P v : ℂ) * jet r (frequency v.1.1) v.2 * v.1.cusp q X θ := by
  rw [Fintype.sum_prod_type]
  simp [ArrayCoeff.testCusp, ArrayCoeff.test, Finset.sum_mul]
lemma Source.error (src : p.Source a κ P) (tc : p.TransferConditions c V A)
    (he : ‖κ * θ / exp a - 1‖ ≤ p.precision) (hr : r < p.tests)
    (hA : ‖a‖ * (p.D+1 : ℝ) ≤ A) (hV : 1 ≤ V)
    {q X : ℂ} (hX : ‖X‖ ≤ V) (hθ : ‖θ‖ ≤ V) (hq : ‖q‖ ≤ 1/2) :
    ‖p.twist P a κ X θ r q - P.testCusp r q X θ‖ ≤ p.goal / 2 := by
  apply le_trans _ tc.error
  rw [twist, testCusp_eq, ← Finset.sum_sub_distrib,
    show p.ncol * p.L = (Finset.univ : Finset p.Var).card from by simp [ncol, Var, Col],
    ← nsmul_eq_mul, ← Finset.sum_const]
  apply norm_sum_le_of_le
  intro v _
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, Complex.norm_intCast]
  have : 0 ≤ p.size := (Real.exp_pos _).le
  have hp : p.precision ≤ 1 := by
    rw [precision, Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hj := norm_twistJet_sub hr.le (frequency_le v.1.1) v.2.isLt.le hA tc.hp tc.hH he hp
  exact mul_le_mul
    (mul_le_mul (src.size _) hj (norm_nonneg _) this)
    (v.1.norm_cusp_le hq (by norm_num) hV hX hθ)
    (norm_nonneg _) (mul_nonneg this ((norm_nonneg _).trans hj))
end Param
lemma schwarz_order {r B : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) {m : ℕ} (hm : m ≤ analyticOrderAt f 0)
    (hB : ∀ z, ‖z‖ = r → ‖f z‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ B * (‖z‖ / r)^m := by
  obtain ⟨g, hg, he, -⟩ := exists_div_power hf (mem_closedBall_self hr.le) hm
  rw [he, norm_mul, norm_pow, div_pow, ← mul_div_assoc, mul_comm B, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.differentiableOn.diffContOnCl_ball .rfl) ?_ ?_
  · intro w hw
    have hw' : ‖w‖ = r := by simpa using frontier_ball_subset_sphere hw
    rw [le_div_iff₀' (by positivity)]
    simpa [he, hw'] using hB w hw'
  · simpa [closure_ball _ hr.ne'] using hz
namespace Param
lemma Source.deep {p : Param} {P : p.ArrayCoeff} {a κ θ : ℂ} {c V A : ℝ}
    (src : p.Source a κ P) (tc : p.TransferConditions c V A)
    (he : ‖κ * θ / exp a - 1‖ ≤ p.precision)
    (hA : ‖a‖ * (p.D+1 : ℝ) ≤ A) (hV : 1 ≤ V)
    (hθ : ‖θ‖ ≤ V) (hne : θ ≠ 0) :
    p.Deep c V θ P := by
  refine ⟨src.nz, fun r hr => src.coeff_bound tc hr, fun r hr q X hq hX => ?_⟩
  let f := p.twist P a κ X θ r
  have hf : AnalyticOnNhd ℂ f (closedBall 0 (1/2)) := by
    intro z hz
    exact analyticAt_twist _ _ _ _ _ _ (lt_of_le_of_lt (by simpa using hz) (by norm_num))
  have hb z (hz : ‖z‖ = 1/2) :
      ‖f z‖ ≤ p.ncol * (p.testSize * p.outer V) + 1 := by
    have h1 : ‖P.testCusp r z X θ‖ ≤ p.ncol * (p.testSize * p.outer V) := by
      simpa [ncol, D, outer] using
        P.norm_testCusp_le _ (src.coeff_bound tc hr) hz.le (by norm_num) hV hX hθ
    have h2 : ‖f z - P.testCusp r z X θ‖ ≤ p.goal / 2 :=
      src.error tc he hr hA hV hX hθ hz.le
    have : p.goal ≤ 1 := by rw [goal, Real.exp_le_one_iff, neg_nonpos]; positivity
    linarith [norm_sub_norm_le (f z) (P.testCusp r z X θ)]
  have hq' := hq.trans tc.depth
  have hfq : ‖f q‖ ≤ p.goal / 2 := by
    apply (schwarz_order (by norm_num) hf (src.order_twist hne X hr) hb hq').trans
    apply le_trans _ tc.save
    gcongr
    exact (norm_nonneg _).trans (hb (1/2) (by norm_num))
  have herr : ‖f q - P.testCusp r q X θ‖ ≤ p.goal / 2 :=
    src.error tc he hr hA hV hX hθ hq'
  change _ ≤ p.goal
  rw [norm_sub_rev] at herr
  linarith [norm_sub_norm_le (P.testCusp r q X θ) (f q)]
open Filter
def budget (p : Param) := (p.k : ℝ) / (p.1 : ℝ)^54
private lemma exists_k (Z m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 0 ≤ h) :
    ∃ n ≥ m, h ≤ (k (Z,n) : ℝ) ∧ (k (Z,n) : ℝ) ≤ 4*h + k (Z,m) := by
  classical
  have ex : ∃ n ≥ m, h ≤ (k (Z,n) : ℝ) := by
    obtain ⟨l, hl⟩ := exists_nat_gt h
    refine ⟨m+l, by omega, hl.le.trans (Nat.cast_le.mpr ?_)⟩
    exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  let n := Nat.find ex
  obtain ⟨hn, hn'⟩ := Nat.find_spec ex
  change m ≤ n at hn
  refine ⟨n, hn, hn', ?_⟩
  rcases hn.eq_or_lt with eq | lt
  · rw [← eq]
    linarith
  · obtain ⟨l, hl⟩ : ∃ l, n = l+1 := ⟨n-1, by omega⟩
    have hlh : (k (Z,l) : ℝ) < h := lt_of_not_ge fun bad =>
      Nat.find_min ex (show l < n by omega) ⟨by omega, bad⟩
    have hstep : k (Z,n) ≤ 4 * k (Z,l) := by
      rw [hl]
      change (l+1) * 2^(l+1) ≤ 4 * (l * 2^l)
      rw [pow_succ]
      grw [show l+1 ≤ 2*l by omega]
      exact le_of_eq (by ring)
    linarith [show (k (Z,n) : ℝ) ≤ 4 * k (Z,l) by exact_mod_cast hstep]
lemma select {Q : Param → Prop} (hq : ∀ᶠ p in large, Q p) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → ∃ p, Q p ∧ h ≤ p.budget ∧
      Real.exp (-C * (1+h)) * B ≤ p.precision := by
  obtain ⟨Z, hq', hz⟩ := ((eventually_curry_iff.mp hq).and (eventually_ge_atTop 1)).exists
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hq'.and (eventually_ge_atTop 1))
  have hz' : 0 < (Z : ℝ) := by exact_mod_cast hz
  refine ⟨(Z:ℝ)^44 * (4*Z^54 + k (Z,m)) + |B|, by positivity, fun h hh => ?_⟩
  obtain ⟨n, hn, hn1, hn2⟩ := exists_k Z m (hm m le_rfl).2 (h * Z^54) (by positivity)
  refine ⟨(Z,n), (hm n hn).1, (le_div_iff₀ (pow_pos hz' _)).mpr hn1, ?_⟩
  have hb : B ≤ Real.exp |B| := (le_abs_self _).trans (Real.add_one_le_exp _ |>.trans' (by linarith))
  apply le_trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
  rw [← Real.exp_add, precision, Real.exp_le_exp]
  dsimp
  have hpos : 0 ≤ (Z : ℝ)^44 * k (Z,m) * h + (Z : ℝ)^98 * 4 + |B| * h := by positivity
  linear_combination (Z : ℝ)^44 * hn2 + hpos
end Param
open Filter
lemma auxiliary_of_source
    (htc : ∀ c : ℝ, 0 < c → ∀ V : ℕ → ℝ, (∀ z, 1 ≤ V z) →
      ∀ a : ℂ, ∀ᶠ p : Param in large, ∃ A, ‖a‖ * (p.D+1 : ℝ) ≤ A ∧
        p.TransferConditions c (V p.1) A)
    (hn : ∀ κ : qbar, 0 ≤ Arith.height κ)
    (hs : ∀ a : qbar, ∀ d : ℕ, ∀ᶠ p : Param in large,
      ∀ κ : qbar, (minpoly ℚ κ).natDegree ≤ d → Arith.height κ ≤ p.budget →
        ∃ P, p.Source a κ P) :
    Auxiliary := by
  intro θ hθ hob a d
  obtain ⟨c, hc, V, hob⟩ := hob
  let V' z := max 1 (max (V z) ‖θ‖)
  have hv' : ∀ z, 1 ≤ V' z := fun _ => le_max_left ..
  obtain ⟨C, hC, sel⟩ := Param.select
    (hob.and ((htc c hc V' hv' a).and (hs a d))) ‖θ / exp a‖
  refine ⟨C, hC, fun κ hd => ?_⟩
  obtain ⟨p, ⟨hob', ⟨A, hA, tc⟩, hs'⟩, hb, hprec⟩ := sel _ (hn κ)
  obtain ⟨P, src⟩ := hs' κ hd hb
  by_contra! hκ
  have he : ‖κ * θ / exp a - 1‖ ≤ p.precision := by
    rw [show (κ:ℂ) * θ / exp a - 1 = (κ - exp a / θ) * (θ / exp a) by field_simp,
      norm_mul, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right hκ.le (norm_nonneg _)).trans hprec
  have hd' := src.deep tc he hA (hv' _) (by simp [V']) hθ
  exact hob' P ⟨hd'.nz, hd'.coefficients, fun r hr q X hq hX =>
    hd'.small r hr q X hq (hX.trans (by simp [V']))⟩
end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.ConjugateSiegel ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared
open Finset
variable {I J : Type*}
lemma exists_galois_list [Fintype I] (x : I → qbar)
    (d : ℕ) (hd : ∏ i, (minpoly ℚ (x i)).natDegree ≤ d) :
    ∃ g : Fin d → GQ, ∀ σ : GQ, ∃ j, ∀ i, σ (x i) = g j (x i) := by
  classical
  let s i := ((minpoly ℚ (x i)).aroots qbar).toFinset
  have hmem (σ : GQ) i : σ (x i) ∈ s i :=
    Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr
      ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
        minpoly.aeval_algHom ℚ σ.toAlgHom _⟩)
  let f (σ : GQ) (i : I) : ↥(s i) := ⟨σ (x i), hmem _ _⟩
  have hc : Fintype.card ((i : I) → ↥(s i)) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_pi, Fintype.card_fin]
    refine le_trans (Finset.prod_le_prod' fun i _ => ?_) hd
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let y := e ∘ f
  refine ⟨Function.invFun y, fun σ => ⟨y σ, fun i => ?_⟩⟩
  exact congrArg Subtype.val (congrFun (e.injective
    (Function.invFun_eq (f := y) ⟨σ, rfl⟩).symm) i)
lemma finite_galois_range (x : qbar) : (Set.range fun σ : GQ => σ x).Finite := by
  obtain ⟨g,hg⟩ := exists_galois_list (fun _ : Unit => x) _ le_rfl
  refine (Set.finite_range fun i => g i x).subset ?_
  rintro _ ⟨σ, rfl⟩
  obtain ⟨i,h⟩ := hg σ
  exact ⟨i, (h ()).symm⟩
lemma intCast_of_galois_fixed {x : qbar} (hx : IsIntegral ℤ x)
    (hf : ∀ σ : GQ, σ x = x) : ∃ n : ℤ, (n : qbar) = x := by
  obtain ⟨q,rfl⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed x).mpr hf)
  obtain ⟨n,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.tower_bot (algebraMap ℚ qbar).injective hx)
  exact ⟨n, by simp⟩
lemma zero_of_conjugates_small {x : qbar} (hx : IsIntegral ℤ x)
    (h : ∀ σ : GQ, ‖σ x‖ < 1) : x = 0 := by
  let S := (finite_galois_range x).toFinset
  have mem y : y ∈ S ↔ ∃ σ : GQ, σ x = y := (finite_galois_range x).mem_toFinset
  have stable (σ : GQ) (y) (hy : y ∈ S) : σ y ∈ S := by
    obtain ⟨τ, rfl⟩ := (mem y).mp hy
    exact (mem _).mpr ⟨σ * τ, rfl⟩
  by_contra hx0
  have nz y (hy : y ∈ S) : y ≠ 0 := by
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact (map_ne_zero _).mpr hx0
  have hp : IsIntegral ℤ (∏ y ∈ S, y) := IsIntegral.prod _ (by
    intro y hy
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact hx.map σ)
  have hf (σ : GQ) : σ (∏ y ∈ S, y) = ∏ y ∈ S, y := by
    rw [map_prod]
    exact Finset.prod_bij' (fun y _ => σ y) (fun y _ => σ.symm y)
      (stable _) (stable _) (fun _ _ => σ.symm_apply_apply _)
      (fun _ _ => σ.apply_symm_apply _) (fun _ _ => rfl)
  obtain ⟨n, hn⟩ := intCast_of_galois_fixed hp hf
  have hu : ‖(n : qbar)‖ < 1 := by
    rw [hn, norm_prod, ← Finset.prod_const_one (s := S)]
    refine Finset.prod_lt_prod (fun y hy => norm_pos_iff.mpr (nz y hy)) ?_
      ⟨x, (mem _).mpr ⟨1, rfl⟩, h 1⟩
    intro y hy
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact (h σ).le
  change ‖qbar.val (n : qbar)‖ < 1 at hu
  rw [map_intCast, Complex.norm_intCast] at hu
  have : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hu)
  rw [this, Int.cast_zero] at hn
  exact (Finset.prod_ne_zero_iff.mpr nz) hn.symm
private lemma exists_close [Fintype I] [Fintype J] (f : I → J → ℂ)
    {A : ℝ} (hA : 0 ≤ A) (hf : ∀ i j, ‖f i j‖ ≤ A)
    (hc : (4*A+1) ^ (2*Fintype.card J) < (Fintype.card I : ℝ)) :
    ∃ x y, x ≠ y ∧ ∀ j, ‖f x j - f y j‖ < 1 := by
  classical
  let n := ⌊4*A⌋₊ + 1
  let bucket (u : ℝ) (h : |u| ≤ A) : Fin n :=
    ⟨⌊2*(u+A)⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by linarith [le_abs_self u]))⟩
  have close (u v hu hv) (h : bucket u hu = bucket v hv) : |u-v| < 1/2 := by
    obtain ⟨u1,u2⟩ := abs_le.mp hu
    obtain ⟨v1,v2⟩ := abs_le.mp hv
    have u3 := Nat.floor_le (show 0 ≤ 2*(u+A) by linarith)
    have v3 := Nat.floor_le (show 0 ≤ 2*(v+A) by linarith)
    have u4 := Nat.lt_floor_add_one (2*(u+A))
    have v4 := Nat.lt_floor_add_one (2*(v+A))
    rw [show ⌊2*(u+A)⌋₊ = ⌊2*(v+A)⌋₊ from congrArg Fin.val h] at u3 u4
    rw [abs_lt]
    constructor <;> linarith
  have hr' i j := (Complex.abs_re_le_norm _).trans (hf i j)
  have hi' i j := (Complex.abs_im_le_norm _).trans (hf i j)
  let b i j := (bucket _ (hr' i j), bucket _ (hi' i j))
  have hbc : Fintype.card (J → Fin n × Fin n) < Fintype.card I := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul,
      ← Nat.cast_lt (α := ℝ), Nat.cast_pow]
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) ?_ _) hc
    unfold n
    push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  obtain ⟨x,y,hne,hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt b hbc
  refine ⟨x,y,hne,fun j => (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  rw [Complex.sub_re, Complex.sub_im]
  obtain ⟨hr,hi⟩ := Prod.mk.inj (congrFun hxy j)
  linarith [close _ _ (hr' x j) (hr' y j) hr, close _ _ (hi' x j) (hi' y j) hi]
lemma conjugate_siegel [Fintype I] [Fintype J] (a : I → J → qbar)
    (hint : ∀ i j, IsIntegral ℤ (a i j))
    {d : ℕ} (hd : ∀ i, ∃ g : Fin d → GQ,
      ∀ σ : GQ, ∃ l, ∀ j, σ (a i j) = g l (a i j))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i j (σ : GQ), ‖σ (a i j)‖ ≤ A)
    (hc : (4 * (Fintype.card J * (A * B)) + 1) ^ (2 * (Fintype.card I * d)) <
      B ^ Fintype.card J) :
    ∃ x : J → ℤ, x ≠ 0 ∧ (∀ j, |(x j : ℝ)| ≤ B) ∧ (∀ i, ∑ j, a i j * x j = 0) := by
  classical
  choose g hg using hd
  let n := ⌊B⌋₊ + 1
  have hb (u : Fin n) : (u.val : ℝ) ≤ B :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ u.isLt)).trans (Nat.floor_le hB)
  let f (x : J → Fin n) (r : I × Fin d) : ℂ :=
    ∑ j, qbar.val (g r.1 r.2 (a r.1 j)) * (x j).val
  have hf x r : ‖f x r‖ ≤ Fintype.card J * (A * B) := by
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    apply norm_sum_le_of_le
    intro j _
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (ha _ _ _) (hb _) (by positivity) hA
  obtain ⟨x, y, hne, hxy⟩ := exists_close f (by positivity) hf (by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    exact hc.trans_le (pow_le_pow_left₀ hB
      (by simpa [n] using (Nat.lt_floor_add_one B).le) _))
  refine ⟨fun j => (x j).val - (y j).val, ?_, ?_, fun i => ?_⟩
  · intro h
    exact hne (funext fun j => Fin.ext (by simpa [sub_eq_zero] using congrFun h j))
  · intro j
    push_cast
    rw [abs_le]
    constructor <;> linarith [hb (x j), hb (y j)]
  · apply zero_of_conjugates_small
    · exact IsIntegral.sum _ (fun j _ => (hint i j).mul (isIntegral_algebraMap))
    · intro σ
      obtain ⟨l, hl⟩ := hg i σ
      change ‖qbar.val (σ _)‖ < 1
      simp only [map_sum, map_mul, Int.cast_sub, Int.cast_natCast, hl, map_sub,
        map_natCast, mul_sub, sum_sub_distrib]
      exact hxy (i,l)
end OAI.NumberTheory.Transcendence.Shared
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Source ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Filter
structure HouseDen (a : qbar) (d : ℕ) (A : ℝ) : Prop where
  degree : (minpoly ℚ a).natDegree ≤ d
  one_le : 1 ≤ A
  house (σ : GQ) : ‖σ a‖ ≤ A
  den : ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ A ∧ IsIntegral ℤ ((m : qbar) * a)
structure HeightInput : Prop where
  nonneg (a : qbar) : 0 ≤ Arith.height a
  bound (a : qbar) (d : ℕ) (hd : (minpoly ℚ a).natDegree ≤ d)
    (b : ℝ) (hb : Arith.height a ≤ b) : HouseDen a d (Real.exp ((d+1 : ℝ)*b))
lemma HeightInput.fixed (h : HeightInput) (a : qbar) :
    ∃ d : ℕ, 0 < d ∧ ∃ A, HouseDen a d A :=
  ⟨_, Nat.succ_pos _, _, h.bound a _ (Nat.le_succ _) _ le_rfl⟩
lemma integral_power {x : qbar} {m : ℕ} (h : IsIntegral ℤ ((m : qbar) * x))
    {l n : ℕ} (hn : n ≤ l) :
    IsIntegral ℤ ((m : qbar)^l * x^n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, pow_add, mul_assoc, ← mul_pow]
  exact ((isIntegral_natCast m).pow k).mul (h.pow n)
namespace Param
variable (p : Param) {a κ : qbar}
lemma integral_entry (u : p.Row) (v : p.Var) {m n : ℕ}
    (ha : IsIntegral ℤ ((m : qbar) * a)) (hκ : IsIntegral ℤ ((n : qbar) * κ)) :
    IsIntegral ℤ ((n^p.D * (m:qbar)^p.L) * p.entry a κ u v) := by
  unfold entry
  rw [← mul_assoc, mul_mul_mul_comm ((n:qbar)^p.D)]
  apply IsIntegral.mul _ (isIntegral_intCast _)
  apply IsIntegral.mul (integral_power hκ (frequency_le _))
  unfold sourceJet
  rw [Finset.mul_sum]
  apply IsIntegral.sum
  intro j hj
  rw [mul_left_comm]
  exact ((isIntegral_natCast _).mul (isIntegral_natCast _)).mul
    (integral_power ha ((Nat.sub_le _ _).trans v.2.isLt.le))
lemma norm_qbar_intCast (z : ℤ) : ‖(z : qbar)‖ = |(z : ℝ)| := by
  change ‖qbar.val _‖ = _
  rw [map_intCast, Complex.norm_intCast]
lemma norm_qbar_natCast (n : ℕ) : ‖(n : qbar)‖ = (n : ℝ) := by
  change ‖qbar.val _‖ = _
  rw [map_natCast, Complex.norm_natCast]
def jetBound (A : ℝ) : ℝ :=
  p.L * (2^p.L * ((p.src + 1 : ℝ)^p.L * (p.D + 1 : ℝ)^p.src) * A^p.L)
lemma norm_sourceJet_le {A : ℝ} (hA : 1 ≤ A) (ha : ‖a‖ ≤ A)
    {s n i : ℕ} (hs : s < p.src) (hn : n ≤ p.D) (hi : i < p.L) :
    ‖sourceJet a s n i‖ ≤ p.jetBound A := by
  unfold sourceJet jetBound
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show (Finset.range (i+1)).card ≤ p.L from by
      rwa [Finset.card_range])) (by positivity))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply norm_sum_le_of_le
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [norm_mul, norm_mul, norm_qbar_natCast, norm_qbar_natCast, norm_pow]
  grw [ha]
  gcongr
  · exact_mod_cast (Nat.choose_le_two_pow i j).trans (Nat.pow_le_pow_right (by decide) hi.le)
  · exact_mod_cast jet_le hs.le hn (hj'.trans hi.le)
  · omega
def entryBound (A K : ℝ) : ℝ :=
  (K^p.D * A^p.L) *
    (K^p.D * p.jetBound A * (p.outer (p.D+1) * 2^p.M))
lemma norm_entry_le (u : p.Row) (v : p.Var) {m n : ℕ} {A K : ℝ}
    (hA : 1 ≤ A) (hK : 1 ≤ K)
    (hm : (m:ℝ) ≤ A) (hn : (n:ℝ) ≤ K) (ha : ‖a‖ ≤ A) (hκ : ‖κ‖ ≤ K) :
    ‖(n^p.D * (m:qbar)^p.L) * p.entry a κ u v‖ ≤ p.entryBound A K := by
  unfold entry entryBound
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  simp_rw [norm_pow, norm_qbar_natCast, norm_qbar_intCast]
  have hf : frequency v.1.1 ≤ p.D := frequency_le _
  have : 0 ≤ p.jetBound A := by unfold jetBound; positivity
  grw [hκ]
  gcongr
  · exact p.norm_sourceJet_le hA ha u.1.isLt hf v.2.isLt
  · apply (v.1.abs_coeff_cuspSeries_le u.2.2 _).trans
    unfold outer D
    gcongr
    · norm_num
    · exact u.2.1.isLt.le
def nvar := p.ncol * p.L
def nrow := p.src * (p.M * (p.D + 1))
def CountCondition (da dk : ℕ) (A K : ℝ) : Prop :=
  (4 * (p.nvar * (p.entryBound A K * p.size)) + 1) ^ (2 * (p.nrow * (da * dk))) <
    p.size ^ p.nvar
lemma source_exists {A K : ℝ} {da dk : ℕ} (ha : HouseDen a da A) (hκ : HouseDen κ dk K)
    (hc : p.CountCondition da dk A K) :
    ∃ P, p.Source a κ P := by
  obtain ⟨m, hm0, hm, hma⟩ := ha.den
  obtain ⟨n, hn0, hn, hnκ⟩ := hκ.den
  let d : qbar := n^p.D * (m:qbar)^p.L
  have nea : (m:qbar) ≠ 0 := by exact_mod_cast hm0.ne'
  have nek : (n:qbar) ≠ 0 := by exact_mod_cast hn0.ne'
  have dne : d ≠ 0 := mul_ne_zero (pow_ne_zero _ nek) (pow_ne_zero _ nea)
  let F (u : p.Row) (v : p.Var) : qbar := d * p.entry a κ u v
  have mapF (σ : GQ) u v : σ (F u v) = d * p.entry (σ a) (σ κ) u v := by
    have he : σ (p.entry a κ u v) = _ :=
      p.map_entry σ.toAlgHom.toRingHom a κ u v
    unfold F d
    rw [map_mul, he]
    simp
  let x : Bool → qbar := fun b => if b then a else κ
  obtain ⟨g,hg⟩ := Shared.exists_galois_list x (da * dk) (by
    simpa [x] using Nat.mul_le_mul ha.degree hκ.degree)
  have hlist (u : p.Row) : ∃ g : Fin (da*dk) → GQ,
      ∀ σ : GQ, ∃ j, ∀ v, σ (F u v) = g j (F u v) := by
    refine ⟨g, fun σ => ?_⟩
    obtain ⟨j, hj⟩ := hg σ
    refine ⟨j, fun v => ?_⟩
    rw [mapF, mapF, show σ a = g j a from hj true, show σ κ = g j κ from hj false]
  obtain ⟨P, hP, hb, hv⟩ := Shared.conjugate_siegel (A := p.entryBound A K) (B := p.size)
    F (fun u v => p.integral_entry _ _ hma hnκ) hlist (by
      have h1 := ha.one_le
      have h2 := hκ.one_le
      unfold entryBound outer jetBound
      positivity) (Real.exp_pos _).le (fun u v σ => by
        rw [mapF]
        exact p.norm_entry_le u v ha.one_le hκ.one_le hm hn (ha.house σ) (hκ.house σ)) (by
      simpa [CountCondition, Var, Row, Col, nrow, nvar, ncol] using hc)
  refine ⟨P, hP, hb, fun u => ?_⟩
  have h : ∑ v, p.entry a κ u v * P v = 0 := by
    have := hv u
    unfold F at this
    simp_rw [mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.mp this).resolve_left dne
  have := congrArg qbar.val.toRingHom h
  simp only [map_sum, map_mul, map_entry, map_intCast, map_zero] at this
  exact this
end Param
def ArcEstimates : Prop :=
  ∀ᶠ p : Param in large, ∃ G, p.ArcConditions G
structure AuxEstimates : Prop where
  count (da dk : ℕ) (ha : 0 < da) (hk : 0 < dk) (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ p : Param in large, p.CountCondition da dk A (Real.exp ((dk+1 : ℝ) * p.budget))
  transfer (c : ℝ) (hc : 0 < c) (V : ℕ → ℝ) (hv : ∀ z, 1 ≤ V z) (a : ℂ) :
    ∀ᶠ p : Param in large, ∃ A, ‖a‖ * (p.D+1 : ℝ) ≤ A ∧ p.TransferConditions c (V p.1) A
theorem Auxiliary.assemblyStep (height : HeightInput) (est : AuxEstimates) : Auxiliary := by
  apply auxiliary_of_source est.transfer height.nonneg
  intro a d
  obtain ⟨da, hda, A, ha⟩ := height.fixed a
  filter_upwards [est.count da (d+1) hda (Nat.succ_pos _) A ha.one_le] with p hc
  intro κ hd hb
  exact p.source_exists ha (height.bound κ (d+1) (hd.trans (Nat.le_succ _)) _ hb) hc
open scoped Real
theorem TateSeparation.assemblyStep (rank : Rank) (est : ArcEstimates) (aux : Auxiliary) :
    TateSeparation := by
  intro a
  have hne : 1/(2*π*Complex.I) ≠ 0 :=
    one_div_ne_zero (by simp [Real.pi_ne_zero])
  rw [mul_comm, ← div_inv_eq_mul, ← one_div]
  exact aux _ hne (obstruction_tate rank est) a
end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Degree ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
variable {ι κ : Type*}
section
variable {α β γ : Type*} {x : ι → α}
lemma finiteRange_map (hx : (Set.range x).Finite) (f : α → β) :
    (Set.range (fun i ↦ f (x i))).Finite := by
  rw [← Function.comp_def, Set.range_comp]
  exact hx.image _
lemma finiteRange_map_iff {f : α → β} (hf : Function.Injective f) :
    (Set.range (fun i ↦ f (x i))).Finite ↔ (Set.range x).Finite := by
  refine ⟨fun h ↦ ?_, fun hx ↦ finiteRange_map hx _⟩
  rw [← Function.comp_def, Set.range_comp] at h
  exact h.of_finite_image hf.injOn
lemma finiteRange_comp (hx : (Set.range x).Finite) (f : κ → ι) :
    (Set.range (fun i ↦ x (f i))).Finite :=
  hx.subset (Set.range_comp_subset_range _ _)
lemma finiteRange_option (hx : (Set.range x).Finite) (a : α) :
    (Set.range (fun i ↦ Option.elim i a x)).Finite := by
  rw [Option.range_elim]
  exact hx.insert _
lemma finiteRange_sumElim {y : κ → α} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    (Set.range (Sum.elim x y)).Finite := by
  rw [Set.Sum.elim_range]
  exact hx.union hy
lemma finiteRange_map₂ {y : ι → β} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite)
    (f : α → β → γ) :
    (Set.range (fun i ↦ f (x i) (y i))).Finite := by
  refine (hx.image2 f hy).subset ?_
  rintro _ ⟨i, rfl⟩
  exact Set.mem_image2_of_mem (Set.mem_range_self _) (Set.mem_range_self _)
end
open IntermediateField
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  {x : ι → K} {y : κ → K}
def jointField (x : ι → K) : IntermediateField ℚ K := adjoin ℚ (Set.range x)
lemma jointDegree_eq (x : ι → K) : jointDegree x = Module.finrank ℚ (jointField x) := rfl
lemma mem_jointField (x : ι → K) (i : ι) : x i ∈ jointField x :=
  subset_adjoin ℚ _ ⟨i, rfl⟩
lemma jointField_le {F : IntermediateField ℚ K} :
    jointField x ≤ F ↔ ∀ i, x i ∈ F :=
  adjoin_le_iff.trans Set.range_subset_iff
lemma jointField_mono (h : Set.range x ⊆ Set.range y) :
    jointField x ≤ jointField y :=
  adjoin.mono ℚ _ _ h
def jointRep (x : ι → K) (i : ι) : jointField x := ⟨x i, mem_jointField x i⟩
@[simp] lemma coe_jointRep (x : ι → K) (i : ι) : (jointRep x i : K) = x i := rfl
lemma finiteRange_jointRep (h : (Set.range x).Finite) :
    (Set.range (jointRep x)).Finite :=
  (finiteRange_map_iff Subtype.val_injective).mp h
lemma jointField_sumElim (x : ι → K) (y : κ → K) :
    jointField (Sum.elim x y) = jointField x ⊔ jointField y := by
  rw [jointField, Set.Sum.elim_range, adjoin_union]
  rfl
lemma jointDegree_sumElim_le (x : ι → K) (y : κ → K) :
    jointDegree (Sum.elim x y) ≤ jointDegree x * jointDegree y := by
  rw [jointDegree_eq, jointField_sumElim]
  exact finrank_sup_le _ _
lemma jointField_const [Nonempty ι] (x : K) :
    jointField (fun _ : ι ↦ x) = ℚ⟮x⟯ := by
  rw [jointField, Set.range_const]
lemma jointDegree_const_of_isAlgebraic [Nonempty ι] {x : K} (hx : IsAlgebraic ℚ x) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree := by
  rw [jointDegree_eq, jointField_const, adjoin.finrank hx.isIntegral]
lemma jointField_map (f : K →ₐ[ℚ] L) (x : ι → K) :
    jointField (fun i ↦ f (x i)) = (jointField x).map f := by
  rw [jointField, ← Function.comp_def, Set.range_comp]
  exact (adjoin_map ℚ _ _).symm
lemma jointDegree_map {F : Type*} [FunLike F K L] [RingHomClass F K L]
    (f : F) (x : ι → K) :
    jointDegree (fun i ↦ f (x i)) = jointDegree x := by
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  change jointDegree (fun i ↦ g (x i)) = _
  rw [jointDegree_eq, jointField_map]
  exact ((jointField x).equivMap g).toLinearEquiv.finrank_eq.symm
lemma jointDegree_pos_iff : 0 < jointDegree x ↔ NumberField (jointField x) := by
  rw [jointDegree_eq]
  refine ⟨fun h ↦ ?_, fun _ ↦ Module.finrank_pos⟩
  exact @NumberField.mk _ _ _ (Module.finite_of_finrank_pos h)
lemma jointDegree_one_iff : jointDegree x = 1 ↔ ∀ i, x i ∈ (⊥ : IntermediateField ℚ K) :=
  finrank_adjoin_eq_one_iff.trans Set.range_subset_iff
@[simp] lemma jointDegree_rat (x : ι → ℚ) : jointDegree x = 1 :=
  jointDegree_one_iff.mpr fun i ↦ (⊥ : IntermediateField ℚ ℚ).algebraMap_mem (x i)
@[simp] lemma jointDegree_ratCast (x : ι → ℚ) : jointDegree (fun i ↦ (x i : K)) = 1 :=
  jointDegree_one_iff.mpr fun i ↦ (⊥ : IntermediateField ℚ K).algebraMap_mem (x i)
@[simp] lemma jointDegree_zero : jointDegree (0 : ι → K) = 1 :=
  jointDegree_one_iff.mpr fun _ ↦ zero_mem _
@[simp] lemma jointDegree_one : jointDegree (1 : ι → K) = 1 :=
  jointDegree_one_iff.mpr fun _ ↦ one_mem _
lemma jointDegree_pos_iff_of_finite (hx : (Set.range x).Finite) :
    0 < jointDegree x ↔ ∀ i, IsAlgebraic ℚ (x i) := by
  rw [jointDegree_pos_iff]
  refine ⟨fun _ i ↦ ?_, fun h ↦ ?_⟩
  · exact (Algebra.IsAlgebraic.isAlgebraic (jointRep x i)).algHom (jointField x).val
  · have := hx.to_subtype
    exact @NumberField.mk _ _ _ <| finiteDimensional_adjoin <| by
      rintro _ ⟨i, rfl⟩
      exact (h i).isIntegral
lemma jointDegree_le_of_mem (F : IntermediateField ℚ K) [NumberField F]
    (h : ∀ i, x i ∈ F) :
    jointDegree x ≤ Module.finrank ℚ F :=
  finrank_le_of_le_right (jointField_le.mpr h)
lemma jointDegree_le [NumberField K] (x : ι → K) :
    jointDegree x ≤ Module.finrank ℚ K := by
  rw [jointDegree_eq, ← finrank_top' (E := K)]
  exact finrank_le_of_le_right le_top
lemma jointDegree_mono_of_pos (hy : 0 < jointDegree y) (h : ∀ i, x i ∈ jointField y) :
    jointDegree x ≤ jointDegree y :=
  have := jointDegree_pos_iff.mp hy
  jointDegree_le_of_mem (jointField y) h
variable [Algebra.IsAlgebraic ℚ K]
lemma jointDegree_const [Nonempty ι] (x : K) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree :=
  jointDegree_const_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)
lemma jointDegree_pos (hx : (Set.range x).Finite) : 0 < jointDegree x :=
  (jointDegree_pos_iff_of_finite hx).mpr fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _
lemma numberField_jointField (hx : (Set.range x).Finite) : NumberField (jointField x) :=
  jointDegree_pos_iff.mp (jointDegree_pos hx)
lemma jointDegree_mono (hy : (Set.range y).Finite) (h : ∀ i, x i ∈ jointField y) :
    jointDegree x ≤ jointDegree y :=
  jointDegree_mono_of_pos (jointDegree_pos hy) h
lemma jointDegree_le_of_subset (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    jointDegree x ≤ jointDegree y :=
  jointDegree_mono hy (jointField_le.mp (jointField_mono h))
lemma jointDegree_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    jointDegree (fun i ↦ x (f i)) ≤ jointDegree x :=
  jointDegree_mono hx fun i ↦ mem_jointField x (f i)
lemma minpoly_degree_le_jointDegree (hx : (Set.range x).Finite) (i : ι) :
    (minpoly ℚ (x i)).natDegree ≤ jointDegree x := by
  rw [← jointDegree_const (ι := Unit)]
  exact jointDegree_comp_le hx (fun _ ↦ i)
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
section
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
noncomputable local instance _linst_92ea_primes_fact_1 : ∀ (p : Nat.Primes), Fact (Nat.Prime ↑p) := @_root_.OAI.NumberTheory.Transcendence.Arith.primes_fact
abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val
abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]
section
variable (p : Option Nat.Primes)
instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance
instance : CharZero (closureAt p) := by cases p <;> infer_instance
instance : CharZero (completedAt p) := by cases p <;> infer_instance
instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance
instance : CompleteSpace (completedAt p) := by cases p <;> infer_instance
instance : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance
lemma closureAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (closureAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma closureAt.denseRange_algebraMap : DenseRange (algebraMap (closureAt p) (completedAt p)) := by
  cases p with
  | none => exact denseRange_id
  | some _ => exact UniformSpace.Completion.denseRange_coe
end
structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base
namespace Emb
variable {K L : Type*} [Field K] [Field L] (v : Emb K)
def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom
lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl
def abv : AbsoluteValue K ℝ := NumberField.place v.hom
@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl
@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]
lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..
def arch (c : ℝ) : ℝ := if v.base = none then c else 0
@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]
lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl
lemma arch_le {c : ℝ} (h : 0 ≤ c) : v.arch c ≤ c := by
  unfold arch
  split
  · exact le_rfl
  · exact h
lemma arch_add (a b : ℝ) : v.arch (a + b) = v.arch a + v.arch b := by
  unfold arch
  split <;> simp
lemma arch_mono : Monotone v.arch := by
  intro a b h
  unfold arch
  split
  · exact h
  · exact le_rfl
def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩
section
variable (f : K →+* L) (w : Emb L)
@[simp] lemma base_comap : (w.comap f).base = w.base := rfl
lemma hom_comap : (w.comap f).hom = w.hom.comp f := rfl
lemma cHom_comap : (w.comap f).cHom = w.cHom.comp f := rfl
@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl
@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl
end
def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base
end Emb
end
namespace Emb
open Filter Topology
section
variable {ι : Type*} (l : Filter ι) [l.NeBot]
lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)
def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose
lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h
lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx
end
open scoped BigOperators
section
variable {E F A : Type*} [Field E] [Field F] [Field A]
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩
lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]
variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]
lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]
end
variable (K : Type*) [Field K] [CharZero K]
structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field
namespace Stage
variable {K}
instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd
instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩
instance : Preorder (Stage K) := Preorder.lift field
instance : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩
lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)
variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]
def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose
lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x
variable [CharZero A]
def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm
lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩
lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)
end Stage
variable [Algebra.IsAlgebraic ℚ K]
def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))
variable {K} {p : Option Nat.Primes}
lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm
def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))
lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl
variable (K) in
def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))
lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)
end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Emb
variable {K L : Type*} [Field K] [Field L]
section
variable [CharZero K] [CharZero L] [Algebra.IsAlgebraic ℚ L]
lemma base_surjective : Function.Surjective (base (K := L)) :=
  fun p ↦ ⟨⟨p, Classical.ofNonempty⟩, rfl⟩
instance : Nonempty (Emb L) := base_surjective.nonempty
lemma comap_surjective (i : K →+* L) : Function.Surjective (comap i) := by
  rintro ⟨p, σ⟩
  obtain ⟨τ, ht⟩ := exists_comp_eq i σ
  exact ⟨⟨p, τ⟩, congrArg (mk p) ht⟩
end
section
variable {ι : Type*} {f g : Emb K → ℝ}
lemma light.mono (hg : light g) (h : ∀ v, |f v| ≤ |g v|) : light f := by
  obtain ⟨G, hG, hb⟩ := hg
  exact ⟨G, hG, fun v ↦ (h v).trans (hb v)⟩
lemma light.of_nonneg_of_le (hg : light g) (hf : ∀ v, 0 ≤ f v) (h : ∀ v, f v ≤ g v) :
    light f :=
  hg.mono fun v ↦ ((abs_of_nonneg (hf v)).trans_le (h v)).trans (le_abs_self _)
lemma light.comp_base {g : Option Nat.Primes → ℝ} (hg : Summable g) :
    light (fun v : Emb K ↦ g v.base) :=
  ⟨_, hg.abs, fun _ ↦ le_rfl⟩
lemma light_zero : light (fun _ : Emb K ↦ (0 : ℝ)) := light.comp_base summable_zero
lemma light.add (hf : light f) (hg : light g) : light (fun v ↦ f v + g v) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  exact ⟨_, hF.add hG, fun v ↦
    (abs_add_le _ _).trans (add_le_add (hF' v) (hG' v))⟩
lemma light.neg (hf : light f) : light (fun v ↦ -f v) :=
  hf.mono fun _ ↦ (abs_neg _).le
lemma light.abs (hf : light f) : light (fun v ↦ |f v|) :=
  hf.mono fun _ ↦ (abs_abs _).le
lemma light.sub (hf : light f) (hg : light g) : light (fun v ↦ f v - g v) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg
lemma light.const_mul (hf : light f) (a : ℝ) : light (fun v ↦ a * f v) := by
  obtain ⟨F, hF, hb⟩ := hf
  refine ⟨_, hF.mul_left |a|, fun v ↦ ?_⟩
  rw [abs_mul]
  gcongr
  exact hb v
lemma light_sum {s : Finset ι} {f : ι → Emb K → ℝ} (h : ∀ i ∈ s, light (f i)) :
    light (fun v ↦ ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact light_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi)))
lemma light_squeeze {h : Emb K → ℝ} (hf : light f) (hg : light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  exact le_trans (abs_le'.mpr ⟨(hr v).trans ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _))),
    (neg_le_neg (hl v)).trans ((neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩)
    (le_abs_self _)
lemma light.max (hf : light f) (hg : light g) : light (fun v ↦ max (f v) (g v)) :=
  light_squeeze hf (hf.abs.add hg.abs) (fun _ ↦ le_max_left ..)
    (fun _ ↦ max_le ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
lemma light.indicator (hf : light f) (s : Set (Emb K)) : light (s.indicator f) := by
  exact hf.mono (fun v ↦ norm_indicator_le_norm_self (s := s) f v)
lemma light.comap (hf : light f) (i : K →+* L) : light (fun w ↦ f (w.comap i)) := by
  obtain ⟨F, hF, hb⟩ := hf
  exact ⟨F, hF, fun w ↦ hb (w.comap i)⟩
lemma light_of_supported (p : Option Nat.Primes) (c : ℝ) (hb : ∀ v, |f v| ≤ c)
    (h : ∀ v, v.base ≠ p → f v = 0) : light f := by
  refine ⟨(fun q ↦ if q = p then c else 0), ?_, ?_⟩
  · exact (hasSum_single p (fun q hq ↦ if_neg hq)).summable
  · intro v
    beta_reduce
    split
    · exact hb v
    · rename_i hv
      rw [h v hv, abs_zero]
lemma light_arch (c : ℝ) : light (fun v : Emb K ↦ v.arch c) := by
  refine light_of_supported none |c| ?_ (fun _ h ↦ if_neg h)
  intro v
  unfold arch
  split
  · exact le_rfl
  · simp
lemma light.bounded (hf : light f) : ∃ C, ∀ v, |f v| ≤ C := by
  obtain ⟨F, hF, hb⟩ := hf
  exact ⟨_, fun v ↦ (hb v).trans ((le_abs_self _).trans
    (hF.abs.le_tsum _ (fun _ _ ↦ abs_nonneg _)))⟩
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}
section
variable {f g : (K →+* closureAt p) → ℝ}
lemma localMean_mono (hf : ∃ a, ∀ σ, a ≤ f σ) (hg : ∃ b, ∀ σ, g σ ≤ b)
    (h : ∀ σ, f σ ≤ g σ) :
    localMean K p f ≤ localMean K p g := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  rw [← sub_nonneg, ← map_sub]
  exact (localMean_mem_Icc (b := b - a) (fun σ ↦
    ⟨sub_nonneg.mpr (h σ), sub_le_sub (hb σ) (ha σ)⟩)).1
lemma localMean_abs_le {b : ℝ} (h : ∀ σ, |f σ| ≤ b) : |localMean K p f| ≤ b :=
  abs_le.mpr (localMean_mem_Icc (fun σ ↦ abs_le.mp (h σ)))
@[simp] lemma localMean_const (a : ℝ) : localMean K p (fun _ ↦ a) = a :=
  let h := localMean_mem_Icc (p := p) (K := K) (f := fun _ ↦ a) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  le_antisymm h.2 h.1
end
variable {f g : Emb K → ℝ}
lemma light.hasSum (hf : light f) : HasSum (fun p ↦ contribution p f) (mean K f) := by
  obtain ⟨F, hF, hb⟩ := hf
  have hs : Summable (fun p ↦ contribution p f) :=
    hF.of_norm_bounded (fun p ↦ localMean_abs_le (fun σ ↦ hb ⟨p, σ⟩))
  rw [mean_eq_of_hasSum hs.hasSum]
  exact hs.hasSum
lemma contribution_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ contribution p f := by
  obtain ⟨c, hc⟩ := hf.bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (b := c) (fun σ ↦
    ⟨h ⟨p, σ⟩, (le_abs_self _).trans (hc ⟨p, σ⟩)⟩)).1
lemma mean_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean K f :=
  hf.hasSum.nonneg (fun _ ↦ contribution_nonneg hf h)
lemma mean_mono (hf : light f) (hg : light g) (h : ∀ v, f v ≤ g v) :
    mean K f ≤ mean K g := by
  rw [← sub_nonneg, ← map_sub]
  exact mean_nonneg (hg.sub hf) (fun v ↦ sub_nonneg.mpr (h v))
lemma contribution_le_mean (p : Option Nat.Primes) (hf : light f) (h : ∀ v, 0 ≤ f v) :
    contribution p f ≤ mean K f :=
  le_hasSum hf.hasSum _ (fun _ _ ↦ contribution_nonneg hf h)
lemma mean_eq_of_supported (p : Option Nat.Primes) (h : ∀ v, v.base ≠ p → f v = 0) :
    mean K f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := by
  rw [← contribution_apply]
  refine mean_eq_of_hasSum (hasSum_single p (fun q hq ↦ ?_))
  rw [contribution_apply, show (fun σ ↦ f ⟨q, σ⟩) = 0 from funext (fun _ ↦ h _ hq), map_zero]
@[simp] lemma mean_arch (c : ℝ) : mean K (fun v ↦ v.arch c) = c := by
  rw [mean_eq_of_supported (f := fun v : Emb K ↦ v.arch c) none (fun _ h ↦ if_neg h)]
  exact localMean_const c
lemma mean_add (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v + g v) = mean K f + mean K g := map_add _ f g
lemma mean_neg (f : Emb K → ℝ) : mean K (fun v ↦ -f v) = -mean K f := map_neg _ f
lemma mean_sub (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v - g v) = mean K f - mean K g := map_sub _ f g
lemma mean_const_mul (c : ℝ) (f : Emb K → ℝ) :
    mean K (fun v ↦ c * f v) = c * mean K f := map_smul (mean K) c f
lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → Emb K → ℝ) :
    mean K (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, mean K (f i) := by
  simp only [← map_sum, ← Finset.sum_apply]
end
section
open scoped BigOperators
variable [NumberField K] [CharZero L] [Algebra.IsAlgebraic ℚ L]
lemma localMean_eq_expect (p : Option Nat.Primes) (f : (K →+* closureAt p) → ℝ) :
    localMean K p f = 𝔼 σ, f σ := localMean_comp (RingHom.id K) f
lemma contribution_comap (i : K →+* L) (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p (fun w ↦ f (w.comap i)) = contribution p f := by
  rw [contribution_apply _ f, localMean_eq_expect]
  exact localMean_comp i (fun σ ↦ f ⟨p, σ⟩)
lemma mean_comap (i : K →+* L) {f : Emb K → ℝ} (hf : light f) :
    mean L (fun w ↦ f (w.comap i)) = mean K f := by
  apply mean_eq_of_hasSum
  simp only [contribution_comap]
  exact hf.hasSum
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K] (p : Option Nat.Primes)
def completedEquiv : (K →+* closureAt p) ≃ (K →+* completedAt p) :=
  (RingHom.equivRatAlgHom K (closureAt p)).trans
    ((Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits _ _ (fun _ ↦ IsAlgClosed.splits _)).trans
      (RingHom.equivRatAlgHom K (completedAt p)).symm)
abbrev ofCompleted (κ : K →+* completedAt p) : Emb K :=
  ⟨p, (completedEquiv p).symm κ⟩
lemma completedEquiv_eq (σ : K →+* closureAt p) :
    completedEquiv p σ = (mk p σ).cHom := by
  ext x
  rfl
lemma cHom_ofCompleted (κ : K →+* completedAt p) : (ofCompleted p κ).cHom = κ := by
  unfold ofCompleted
  rw [← completedEquiv_eq, Equiv.apply_symm_apply]
lemma ofCompleted_cHom (v : Emb K) : ofCompleted v.base v.cHom = v := by
  obtain ⟨p, σ⟩ := v
  unfold ofCompleted
  rw [← completedEquiv_eq]
  change mk p ((completedEquiv p).symm _) = _
  rw [Equiv.symm_apply_apply]
end
end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Defs ===
section
section
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
abbrev FinPlace := HeightOneSpectrum (𝓞 K)
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)
variable {K}
variable {L : Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v : FinPlace K)
def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩
lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _
lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff
lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]
lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]
lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm
abbrev place : Place K := .fin v
def e : ℕ := v.asIdeal.ramificationIdx ℤ
def f : ℕ := v.asIdeal.inertiaDeg ℤ
def deg : ℕ := v.e * v.f
lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..
lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..
lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos
def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)
lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'
lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w
omit [NumberField K] [NumberField L] in
lemma comap_asIdeal (g : K →+* L) (w : FinPlace L) :
    (w.comap g).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom g) := rfl
omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl
@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm
end FinPlace
abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}
variable {p : ℕ}
namespace PPlace
def place (v : PPlace K p) : Place K := .fin v.val
def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩
end PPlace
namespace Place
variable (v : Place K)
def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv
def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg
def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime
def IsInf : Prop := v.base = none
def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)
section
variable (w : InfinitePlace K) (z : FinPlace K)
@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl
end
lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos
lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity
lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean
def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)
omit [NumberField K] [NumberField L] in
lemma comap_inf (f : K →+* L) (z : InfinitePlace L) :
    (inf z).comap f = inf (z.comap f) := rfl
omit [NumberField K] [NumberField L] in
lemma comap_fin (f : K →+* L) (z : FinPlace L) :
    (fin z).comap f = fin (z.comap f) := rfl
@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]
@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]
end Place
lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x
namespace Place
variable (v : Place K)
lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)
structure Completion where
  toRaw : AbsoluteValue.Completion v.abv
def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl
instance : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }
def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }
instance : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }
instance : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl
instance : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance
@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)
lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩
instance : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩
lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b
instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
instance (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)
section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)
include hf
omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)
def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp v.completionEquiv.toRingHom
lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp v.completionEquiv_isometry
@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)
@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0
end
end Place
namespace PPlace
variable (v : PPlace K p)
@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Value ===
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}
namespace FinPlace
variable (v : FinPlace K)
def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹
lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))
lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step
lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]
lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step
def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)
lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _
lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h
private lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp]
@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl
@[simp] lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]
@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n
lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]
lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]
lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]
lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]
lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _
lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]
lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1
lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)
lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]
lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property
lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]
lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]
lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)
lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩
end FinPlace
lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top
namespace FinPlace
variable (v : FinPlace K)
lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw
lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))
lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩
lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x
@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl
end FinPlace
namespace PPlace
lemma abv_p (v : PPlace K p) : v.val.abv p = (p : ℝ)⁻¹ := by
  simpa only [v.property] using v.val.abv_resPrime
@[simp] lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..
lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩
lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective
end PPlace
lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]
instance : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩
namespace Place
variable (v : Place K)
@[simp] lemma abv_comap (f : K →+* L) (w : Place L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..
lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩
lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)
lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)
lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)
@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp)
lemma comap_comp {M : Type*} [Field M] [NumberField M]
    (f : L →+* K) (g : M →+* L) : v.comap (f.comp g) = (v.comap f).comap g :=
  ext (by simp)
lemma rat_base_injective : Function.Injective (base (K := ℚ)) := by
  intro v w h
  cases v <;> cases w <;> simp at h
  · exact congrArg inf (Subsingleton.elim ..)
  · exact congrArg fin (FinPlace.rat_resPrime_injective h)
lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)
open Filter
lemma eventually_not_isInf : ∀ᶠ v : Place K in cofinite, ¬v.IsInf := by
  simpa [eventually_cofinite] using finite_isInf (K := K)
lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩
lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]
lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)
lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le
lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]
lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)
end Place
lemma FinPlace.abv_lt_step_iff (v : FinPlace K) (x : K) :
    v.abv x < v.step ↔ v.abv x ≤ 1 := by
  refine ⟨?_, fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))
lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim
instance : Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype
lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩
instance (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype
lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm
instance : Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Padic ===
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace PPlace
variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
lemma exists_place (σ : K →+* F) :
    ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
def ofHom (σ : K →+* F) : PPlace K p :=
  (exists_place p σ).choose
@[simp] lemma abv_ofHom (σ : K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]
variable {p}
lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) :
    ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp
@[simp] lemma comap_ofHom (σ : L →+* F) (f : K →+* L) :
    (ofHom p σ).comap f = ofHom p (σ.comp f) :=
  ((ofHom_eq_iff _ _).mpr (by simp)).symm
abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ
instance : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩
variable (v : PPlace K p)
lemma abv_ratCast (x : ℚ) : v.val.abv x = ‖(x : ℚ_[p])‖ := by
  have h : v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]) := Subsingleton.elim ..
  simpa using ((ofHom_eq_iff _ _).mp h.symm x).symm
lemma exists_padicMap :
    ∃ f : ℚ_[p] →+* v.place.Completion, ∀ x, ‖f x‖ = ‖x‖ := by
  let w := v.comap (Rat.castHom K)
  let f := Rat.castHom ℚ_[p]
  let g := (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x : ℚ) : ‖f x‖ = w.place.abv x := (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x : ℚ) : ‖g x‖ = w.place.abv x := by simp only [w, g, RingHom.comp_apply,
    Place.norm_algebraMap, abv_place, abv_comap]
  have surj : Function.Surjective (w.place.extend f hf) := by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q, rfl⟩
    exact ⟨_, w.place.extend_apply f hf q⟩
  let e := RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective, surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply, Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm
instance : NormedAlgebra ℚ_[p] v.place.Completion where
  toAlgebra := v.exists_padicMap.choose.toAlgebra
  norm_smul_le x y := by
    change ‖v.exists_padicMap.choose x * y‖ ≤ _
    rw [norm_mul, v.exists_padicMap.choose_spec]
variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma exists_intermediate (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)
instance : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩
instance proper : ProperSpace v.place.Completion :=
  FiniteDimensional.proper ℚ_[p] _
lemma continuous_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) : Continuous τ :=
  τ.toLinearMap.continuous_of_finiteDimensional
lemma exists_extension (σ : K →+* F) (h : ofHom p σ = v) :
    ∃ τ : v.place.Completion →ₐ[ℚ_[p]] F, ∀ x, τ (algebraMap K _ x) = σ x := by
  obtain ⟨E, fd, hE⟩ := exists_intermediate p σ
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f := σ.codRestrict E hE
  have hf (x) : ‖f x‖ = v.place.abv x := ((ofHom_eq_iff σ v).mp h x)
  let g := E.val.toRingHom.comp (v.place.extend f hf)
  have hg : Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r : ℚ_[p]) : g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r := by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes' := comm }, fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)
lemma ofHom_restrict (τ : v.place.Completion →ₐ[ℚ_[p]] F) :
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v := by
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy : ‖algebraMap K v.place.Completion x‖ < 1 := by simpa
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy
lemma norm_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) (y) : ‖τ y‖ = ‖y‖ := by
  refine v.place.denseRange_algebraMap.induction_on y ?_ ?_
  · exact isClosed_eq (v.continuous_algHom τ).norm continuous_norm
  · intro x
    rw [Place.norm_algebraMap]
    exact (ofHom_eq_iff _ _).mp (v.ofHom_restrict τ) x
lemma algHom_ext {τ₁ τ₂ : v.place.Completion →ₐ[ℚ_[p]] F}
    (h : ∀ x : K, τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)
def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose
@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x
variable (F) in
def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)
def embedding : K →+* PadicAlgCl p :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).val
@[simp] lemma ofHom_embedding : ofHom p v.embedding = v :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).property
@[simp] lemma ofEmb_embedding : ofEmb v.embedding = v := v.ofHom_embedding
@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.val.abv x :=
  (ofHom_eq_iff _ _).mp v.ofHom_embedding x
lemma ofHom_postcomp {F' : Type*} [NormedField F'] [NormedAlgebra ℚ_[p] F']
    [IsUltrametricDist F'] (σ : K →+* F) (f : F →ₐ[ℚ_[p]] F') :
    ofHom p (f.toRingHom.comp σ) = ofHom p σ := by
  let u := ofHom p σ
  let τ := f.comp (u.extension σ rfl)
  have : f.toRingHom.comp σ = τ.toRingHom.comp (algebraMap K _) := by
    ext x
    change f (σ x) = f (u.extension σ _ _)
    rw [extension_apply]
  rw [this]
  exact u.ofHom_restrict τ
lemma ofHom_eq_iff_exists_aut [Normal ℚ_[p] F] (σ τ : K →+* F) :
    ofHom p σ = ofHom p τ ↔ ∃ g : Gal(F/ℚ_[p]), ∀ x, g (σ x) = τ x := by
  refine ⟨fun h => ?_, ?_⟩
  · let u := ofHom p τ
    let a := u.extension σ h
    let b := u.extension τ rfl
    let : Algebra u.place.Completion F := a.toRingHom.toAlgebra
    let : IsScalarTower ℚ_[p] u.place.Completion F :=
      IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    let f := b.liftNormal F
    refine ⟨AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ _), fun x => ?_⟩
    have e := b.liftNormal_commutes F (algebraMap K _ x)
    change f (a _) = b _ at e
    rw [show a _ = σ x from u.extension_apply .., show b _ = τ x from u.extension_apply ..] at e
    exact e
  · rintro ⟨g,h⟩
    rw [show τ = g.toAlgHom.toRingHom.comp σ from (RingHom.ext h).symm,
      ofHom_postcomp]
end PPlace
namespace FinPlace
open scoped nonZeroDivisors
theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩
open IsDedekindDomain
lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]
lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))
end FinPlace
namespace PPlace
variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)
lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]
lemma finrank : Module.finrank ℚ_[p] v.place.Completion = v.val.deg := by
  rw [← v.card_fiber (PadicAlgCl p), Nat.card_congr (v.extensionEquiv _),
    Nat.card_eq_fintype_card, AlgHom.card]
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Product ===
section
section
noncomputable section
open NumberField
open scoped Classical BigOperators
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]
lemma finsum_split {M : Type*} [AddCommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteSupport f) :
    ∑ᶠ v, f v = (∑ w : InfinitePlace K, f (inf w)) + ∑ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ ⟨u, h⟩
    cases h
  rw [← finsum_mem_univ f, ← he, finsum_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finsum_mem_range inf_injective, finsum_mem_range fin_injective,
    finsum_eq_sum_of_fintype]
lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx
lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]
end Place
open Function
section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}
lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))
lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl
lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))
lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)
end
namespace Emb
noncomputable local instance _linst_56f5_primes_fact_1 : ∀ (p : Nat.Primes), Fact (Nat.Prime ↑p) := @_root_.OAI.NumberTheory.Transcendence.Arith.primes_fact
def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place
lemma place_none (σ : K →+* ℂ) : place ⟨none, σ⟩ = .inf (.mk σ) := rfl
lemma place_some (p : Nat.Primes) (σ : K →+* PadicAlgCl p.val) :
    place ⟨some p, σ⟩ = (PPlace.ofEmb σ).place := rfl
@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)
@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)
lemma place_comap (f : K →+* L) (σ : Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp)
lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff
lemma place_surjective : Surjective (place (K := K)) := by
  intro v
  have h := card_place_fiber v
  have : 0 < _ := h.symm ▸ v.deg_pos
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨_, σ.property⟩
lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim
variable {E : Type*} [Field E]
lemma light_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ : Emb E => f (σ.comap i).place := by
  have h : HasFiniteSupport fun v => |f v| :=
    hf.subset fun v hv h0 => hv (by simp [h0])
  refine ⟨_, (hasSum_fiber Place.base h).summable, fun σ => ?_⟩
  refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
  · simp
  · exact hf.subset fun v hv h0 => hv (by simp [h0])
  · intro v
    split <;> simp
lemma light_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ => f σ.place :=
  light_comp_place (RingHom.id K) f hf
variable [CharZero E] [Algebra.IsAlgebraic ℚ E]
lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)
lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)
lemma mean_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v, v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf
end Emb
namespace Place
lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v
lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm
lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (if_neg (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh
lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)
lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm
lemma base_surjective : Surjective (base (K := K)) := by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b
lemma hasFiniteSupport_base {M : Type*} [Zero M] {f : Option Nat.Primes → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun v : Place K => f v.base) :=
  hf.preimage' fun b _ => finite_base K b
lemma weighted_base (K : Type*) [Field K] [NumberField K]
    {f : Option Nat.Primes → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ v : Place K, v.weight * f v.base) = ∑ᶠ b, f b := by
  rw [← finsum_fiber (f := fun v : Place K => v.weight * f v.base) base
    ((hasFiniteSupport_base (K := K) hf).mul_right weight)]
  refine finsum_congr fun b => ?_
  calc _ = (∑ᶠ v : Place K, if v.base = b then v.weight else 0) * f b := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          change (if _ then v.weight * _ else _) = _
          split <;> simp_all
       _ = _ := by rw [sum_weight_base, one_mul]
lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (if_neg h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl
lemma inv_finrank_le_weight (v : Place K) : (Module.finrank ℚ K : ℝ)⁻¹ ≤ v.weight := by
  rw [weight, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast v.deg_pos) (by positivity)
lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one
@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos
@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]
lemma sum_weight_inf (K : Type*) [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, (inf v).weight) = 1 := by
  have hf : HasFiniteSupport (fun w : Place K => if w.base = none then w.weight else 0) :=
    (finite_base K none).subset fun w hw => of_not_not fun h => hw (if_neg h)
  rw [← sum_weight_base K none, finsum_split hf]
  simp
end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Logs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Emb
open Real
variable {K L ι : Type*} [Field K] [Field L] (v : Emb K)
section
variable {x y : K} {a b : ℝ}
lemma abv_mul_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp b) :
    v.abv (x * y) ≤ exp (a + b) := by
  rw [map_mul, exp_add]
  exact mul_le_mul hx hy (v.abv.nonneg _) (exp_pos _).le
lemma abv_pow_le (hx : v.abv x ≤ exp a) (n : ℕ) :
    v.abv (x ^ n) ≤ exp (n * a) := by
  rw [map_pow, exp_nat_mul]
  exact pow_le_pow_left₀ (v.abv.nonneg _) hx _
lemma abv_prod_le {s : Finset ι} {f : ι → K} {g : ι → ℝ}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp (g i)) :
    v.abv (∏ i ∈ s, f i) ≤ exp (∑ i ∈ s, g i) := by
  rw [map_prod, exp_sum]
  exact Finset.prod_le_prod (fun _ _ ↦ v.abv.nonneg _) h
lemma abv_prod_le_const {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∏ i ∈ s, f i) ≤ exp (s.card * a) := by
  simpa using v.abv_prod_le (g := fun _ ↦ a) h
lemma abv_div_le (hx : v.abv x ≤ exp a) (y : K) :
    v.abv (x / y) ≤ exp (a - log (v.abv y)) := by
  rw [map_div₀, div_eq_mul_inv, sub_eq_add_neg, ← log_inv, exp_add]
  exact mul_le_mul hx (le_exp_log _) (inv_nonneg.mpr (v.abv.nonneg _)) (exp_pos _).le
lemma abv_add_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp a) :
    v.abv (x + y) ≤ exp (v.arch (log 2) + a) := by
  unfold arch
  split
  · rw [exp_add, exp_log (by norm_num), two_mul]
    exact (v.abv.add_le ..).trans (add_le_add hx hy)
  · rename_i hv
    rw [zero_add]
    exact (v.isNonarchimedean hv x y).trans (max_le hx hy)
lemma abv_sub_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp a) :
    v.abv (x - y) ≤ exp (v.arch (log 2) + a) := by
  rw [sub_eq_add_neg]
  exact v.abv_add_le hx (by rwa [v.abv.map_neg])
lemma abv_sum_le_of_card {s : Finset ι} {f : ι → K} (hb : s.card ≤ exp b)
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∑ i ∈ s, f i) ≤ exp (v.arch b + a) := by
  unfold arch
  split
  · rw [exp_add]
    refine (v.abv.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hb (exp_pos _).le
  · rename_i hv
    rw [zero_add]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [Finset.sum_empty, map_zero]
      exact (exp_pos _).le
    · exact ((v.isNonarchimedean hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
lemma abv_sum_le {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∑ i ∈ s, f i) ≤ exp (v.arch (log s.card) + a) :=
  v.abv_sum_le_of_card (le_exp_log _) h
lemma abv_intCast_of_base (hv : v.base = none) (z : ℤ) : v.abv z = |(z : ℝ)| := by
  rcases v with ⟨_ | p, σ⟩
  · change ‖(σ z : ℂ)‖ = _
    rw [map_intCast]
    exact Complex.norm_intCast z
  · cases hv
lemma abv_intCast_le {z : ℤ} (hz : |(z : ℝ)| ≤ exp a) : v.abv z ≤ exp (v.arch a) := by
  unfold arch
  split <;> rename_i hv
  · rwa [v.abv_intCast_of_base hv]
  · rw [exp_zero]
    exact (v.isNonarchimedean hv).apply_intCast_le_one
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
private lemma log_pair (a : K) :
    light (fun v ↦ log (v.abv a)) ∧ mean K (fun v ↦ log (v.abv a)) = 0 := by
  let x : Unit → K := fun _ ↦ a
  let F := jointField x
  have : NumberField F := numberField_jointField (Set.finite_range x)
  let y : F := jointRep x ()
  let i := algebraMap F K
  have h : (fun v : Emb K ↦ log (v.abv a)) =
      (fun v ↦ log ((v.comap i).place.abv y)) := by
    funext v
    rw [place_abv]; rfl
  rw [h]
  have hf := Place.hasFiniteSupport_log y
  exact ⟨light_comp_place i _ hf, (mean_comp_place i _ hf).trans (Place.product_formula y)⟩
lemma light_log (x : K) : light (fun v ↦ log (v.abv x)) :=
  (log_pair x).1
lemma product_formula (x : K) : mean K (fun v ↦ log (v.abv x)) = 0 :=
  (log_pair x).2
lemma isIntegral_iff (a : K) :
    IsIntegral ℤ a ↔ ∀ v : Emb K, v.base ≠ none → v.abv a ≤ 1 := by
  refine ⟨fun ha v hv ↦ abv_le_one_of_isIntegral (v.isNonarchimedean hv) ha, fun h ↦ ?_⟩
  let x : Unit → K := fun _ ↦ a
  let F := jointField x
  have : NumberField F := numberField_jointField (Set.finite_range x)
  let y : F := jointRep x ()
  let i := algebraMap F K
  suffices hy : IsIntegral ℤ y from hy.map i.toIntAlgHom
  refine (FinPlace.isIntegral_iff y).mpr fun w ↦ ?_
  obtain ⟨v, hv⟩ := place_surjective (Place.fin w)
  obtain ⟨v, rfl⟩ := comap_surjective i v
  rw [← Place.abv_fin, ← hv, place_abv]
  apply h v
  rw [← base_comap i, ← base_place, hv]
  exact Option.some_ne_none _
end
def logs (x : ι → K) : ℝ := log (⨆ i, v.abv (x i))
def logsAff (x : ι → K) : ℝ := v.logs (fun o ↦ Option.elim o 1 x)
lemma logs_comap (w : Emb L) (f : K →+* L) (x : ι → K) :
    (w.comap f).logs x = w.logs (fun i ↦ f (x i)) := rfl
lemma logsAff_comap (w : Emb L) (f : K →+* L) (x : ι → K) :
    (w.comap f).logsAff x = w.logsAff (fun i ↦ f (x i)) := by
  rw [logsAff, logs_comap]
  refine congrArg w.logs (funext ?_)
  rintro (_ | i)
  · exact map_one _
  · rfl
variable {x : ι → K}
lemma abv_le_exp_logs (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (v.logs x) :=
  (le_ciSup (finiteRange_map hx v.abv).bddAbove i).trans (le_exp_log _)
lemma logs_le (hne : x ≠ 0) {a : ℝ} (h : ∀ i, v.abv (x i) ≤ exp a) :
    v.logs x ≤ a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have : Nonempty ι := ⟨i⟩
  have hbd : BddAbove (Set.range (fun j ↦ v.abv (x j))) :=
    ⟨_, Set.forall_mem_range.mpr h⟩
  exact (log_le_iff_le_exp ((v.abv.pos hi).trans_le (le_ciSup hbd i))).mpr (ciSup_le h)
@[simp] lemma logs_zero : v.logs (0 : ι → K) = 0 := by
  cases isEmpty_or_nonempty ι <;> simp [logs]
lemma abv_le_exp_logsAff (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (v.logsAff x) :=
  v.abv_le_exp_logs (finiteRange_option hx 1) (some i)
lemma logsAff_nonneg (hx : (Set.range x).Finite) : 0 ≤ v.logsAff x :=
  by simpa [logsAff] using v.abv_le_exp_logs (finiteRange_option hx 1) none
lemma logsAff_le {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, v.abv (x i) ≤ exp a) :
    v.logsAff x ≤ a := by
  refine v.logs_le (Function.ne_iff.mpr ⟨none, one_ne_zero⟩) ?_
  rintro (_ | i)
  · exact (map_one _).trans_le (one_le_exp_iff.mpr ha)
  · exact h i
@[simp] lemma logsAff_zero : v.logsAff (0 : ι → K) = 0 :=
  le_antisymm (v.logsAff_le le_rfl (by simp)) (v.logsAff_nonneg Set.finite_range_const)
lemma logs_const [Nonempty ι] (a : K) :
    v.logs (fun _ : ι ↦ a) = log (v.abv a) := by simp [logs]
end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Budget ===
section
section
noncomputable section
open NumberField Function Filter
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
namespace Place
variable (v : Place K)
def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)
lemma abvMax_nonneg (x : ι → K) : 0 ≤ v.abvMax x :=
  Real.iSup_nonneg (fun _ => v.abv.nonneg _)
@[simp] lemma abvMax_zero : v.abvMax (0 : ι → K) = 0 := by
  simp only [abvMax, Pi.zero_apply, map_zero, Real.iSup_const_zero]
variable {x : ι → K}
lemma le_abvMax (hx : (Set.range x).Finite) (i : ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i
lemma abvMax_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr
lemma abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)
lemma exists_eq_abvMax [Nonempty ι] (hx : (Set.range x).Finite) :
    ∃ i, v.abv (x i) = v.abvMax x := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i, (v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩
lemma eventually_abvMax_le_one (hx : (Set.range x).Finite) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))
lemma eventually_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx, eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))
lemma hasFiniteMulSupport_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)
lemma hasFiniteSupport_log_abvMax (hx : (Set.range x).Finite) :
    HasFiniteSupport fun v : Place K => Real.log (v.abvMax x) := by
  apply (eventually_cofinite (p := fun v : Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0 : x = 0
  · simp [hx0]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv, Real.log_one]
lemma abvMax_fin_pow [Nonempty ι] (w : FinPlace K) (hx : (Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i, w.mathlib (x i) := by
  obtain ⟨i, hi⟩ := (fin w).exists_eq_abvMax hx
  have h j : w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg := by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi, abv_fin, w.abv_pow_deg]
  exact le_ciSup (f := fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg, by rintro _ ⟨j,rfl⟩; exact h j⟩ i
lemma hasFiniteMulSupport_abvMax_pow (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x ^ v.deg := by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he : v.abvMax x = 1)
  exact hv (by simp [he])
lemma mulHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  have : Nonempty ι := (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0), NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin, abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm
lemma logHeight_eq_finsum (hx : (Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v : Place K, v.deg * Real.log (v.abvMax x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [Height.logHeight, mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]
lemma logHeight_eq (x : ι → K) (hx : (Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, v.weight * Real.log (⨆ i, v.abv (x i)) := by
  rw [logHeight_eq_finsum hx, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight, abvMax]
  ring
end Place
lemma dvd_finprod {M : Type*} [CommMonoid M] {f : ι → M}
    (hf : HasFiniteMulSupport f) (i : ι) : f i ∣ ∏ᶠ j, f j := by
  by_cases hi : f i = 1
  · rw [hi]; exact one_dvd _
  rw [finprod_eq_prod f hf]
  exact Finset.dvd_prod_of_mem f (hf.mem_toFinset.mpr hi)
namespace FinPlace
variable (w : FinPlace K)
lemma exists_nat_pow {x : K} (hx : 1 ≤ w.abv x) : ∃ n : ℕ, w.abv x = w.step ^ n := by
  have hx0 : x ≠ 0 := w.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  rw [w.abv_eq_step hx0] at hx ⊢
  have hn := (one_le_zpow_iff_right₀ w.one_lt_step).mp hx
  exact ⟨_, by rw [← zpow_natCast, Int.toNat_of_nonneg hn]⟩
lemma exists_nat_denom {r : ℝ} (hr : 1 ≤ r) (hx : ∃ x, w.abv x = r) :
    ∃ d : ℕ, (d:ℝ) = r ^ w.deg ∧ w.abv d * r ≤ 1 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨n, hn⟩ := w.exists_nat_pow hr
  have hd : w.abv x ^ w.deg = ((w.resPrime.val : ℝ) ^ w.f) ^ n := by
    rw [hn, ←pow_mul, Nat.mul_comm, pow_mul, step_pow_deg, absNorm_eq, Nat.cast_pow]
  refine ⟨(w.resPrime.val ^ w.f) ^ n, by rw [hd, Nat.cast_pow, Nat.cast_pow], ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, abv_resPrime,
    inv_pow, inv_pow, ← hd]
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _), mul_one]
  exact le_self_pow₀ hr w.deg_pos.ne'
lemma exists_nat_denom_all {R : FinPlace K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ w, 1 ≤ R w)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R w) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) = ∏ᶠ w, R w ^ w.deg ∧
      ∀ w : FinPlace K, w.abv D * R w ≤ 1 := by
  choose d hd hd' using fun w => exists_nat_denom w (hR w) (hx w)
  have hdF : HasFiniteMulSupport d := by
    refine hf.subset ?_
    intro w hw (he : R w = 1)
    exact hw (by simpa [he] using hd w)
  have e : ((∏ᶠ w, d w):ℕ) = (∏ᶠ w, R w ^ w.deg : ℝ) := by
    rw [Nat.cast_finprod']
    exact finprod_congr hd
  refine ⟨_, ?_, e, fun w => ?_⟩
  · have h : 1 ≤ ∏ᶠ w, R w ^ w.deg :=
      one_le_finprod (fun w => one_le_pow₀ (hR w))
    exact_mod_cast e.symm ▸ zero_lt_one.trans_le h
  · obtain ⟨n, hn⟩ := dvd_finprod hdF w
    rw [hn, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (hd' w)).trans
      (w.isNonarchimedean.apply_natCast_le_one)
end FinPlace
namespace Place
lemma exists_nat_denom {R : Place K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ v, 1 ≤ R v)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R (fin w)) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * R (inf z) ≤ ∏ᶠ v, R v ^ v.deg) ∧
      ∀ w : FinPlace K, w.abv D * R (fin w) ≤ 1 := by
  obtain ⟨D,hD,e,h⟩ := FinPlace.exists_nat_denom_all
    (hf.comp_of_injective fin_injective) (fun w => hR (fin w)) hx
  refine ⟨D, hD, fun z => ?_, h⟩
  have hfp : HasFiniteMulSupport fun v => R v ^ v.deg :=
    hf.subset fun v hv (he : R v = 1) => hv (by simp [he])
  change _ = ∏ᶠ w, R (fin w) ^ (fin w).deg at e
  rw [finprod_split hfp, ← e, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  exact (le_self_pow₀ (hR _) (inf z).deg_pos.ne').trans
    (le_mul_of_one_le_right ((one_le_pow₀ (hR _)).trans' zero_le_one)
      (Finset.one_le_prod fun _ _ => one_le_pow₀ (hR _)))
variable (v : Place K) {x : ι → K}
lemma log_abvMax_le_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x := by
  rw [logHeight_eq_finsum hx]
  have h' (w : Place K) := Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg : ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)
lemma abvMax_le_exp_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)
lemma exp_logHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Real.exp (Height.logHeight x) = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  rw [Height.logHeight, mulHeight_eq hx hx0, Real.exp_log]
  rw [finprod_eq_prod _ (hasFiniteMulSupport_abvMax_pow hx hx0)]
  exact Finset.prod_pos fun v _ => pow_pos (v.abvMax_pos hx hx0) _
lemma exists_denominator' [Nonempty ι] (hx : (Set.range x).Finite)
    (h : ∀ v : Place K, 1 ≤ v.abvMax x) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * (inf z).abvMax x ≤ Real.exp (Height.logHeight x)) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply not_le_of_gt (zero_lt_one (α := ℝ))
    simpa using h (inf (Classical.ofNonempty : InfinitePlace K))
  obtain ⟨D,hD,h₁,h₂⟩ := exists_nat_denom (hasFiniteMulSupport_abvMax hx hx0) h (by
    intro w
    obtain ⟨i,hi⟩ := (fin w).exists_eq_abvMax hx
    exact ⟨_,hi⟩)
  rw [exp_logHeight_eq hx hx0]
  refine ⟨D, hD, h₁, fun i => ?_⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left ((fin w).le_abvMax hx i) (w.abv.nonneg _)).trans (h₂ w)
omit [Field K] [NumberField K] in
lemma finite_range_elim (hx : (Set.range x).Finite) (a : K) :
    (Set.range fun o => Option.elim o a x).Finite := by
  apply (hx.insert a).subset
  rintro _ ⟨(_|i),rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩
lemma one_le_abvMax_elim (hx : (Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x := by
  simpa using v.le_abvMax (finite_range_elim hx 1) none
lemma abv_le_exp_logHeight (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))
lemma exists_denominator (x : ι → K) (hx : (Set.range x).Finite) :
    ∃ D : ℕ, 0 < D ∧
      (D:ℝ) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  obtain ⟨D,hD,h₁,h₂⟩ := exists_denominator' (finite_range_elim hx 1)
    (fun v => v.one_le_abvMax_elim hx)
  refine ⟨D, hD, ?_, fun i => h₂ (some i)⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (one_le_abvMax_elim _ hx)).trans
    (h₁ Classical.ofNonempty)
end Place
variable {x : ι → K}
namespace Emb
variable {E : Type*} [Field E]
lemma light_log_abvMax (i : K →+* E) (hx : (Set.range x).Finite) :
    light fun σ => Real.log (⨆ j, σ.abv (i (x j))) := by
  simpa only [Place.abvMax, place_abv, abv_comap] using
    light_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)
lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i : K →+* E) (hx : (Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j, σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax, place_abv, abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)
end Emb
lemma Place.normalized_logHeight_comp {L : Type*} [Field L] [NumberField L]
    (i : K →+* L) (hx : (Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x := i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real
variable {ι K L : Type*} [Field K] [Field L]
section
variable [CharZero K] {x : ι → K}
lemma projectiveHeight_joint [NumberField (jointField x)] (hx : (Set.range x).Finite) :
    projectiveHeight x =
      Height.logHeight (jointRep x) / Module.finrank ℚ (jointField x) := by
  have h : NumberField (IntermediateField.adjoin ℚ (Set.range x)) := ‹NumberField (jointField x)›
  simp only [projectiveHeight, dif_pos (And.intro hx h)]
  rfl
lemma projectiveHeight_junk (hx : ¬ ((Set.range x).Finite ∧ 0 < jointDegree x)) :
    projectiveHeight x = 0 := by
  rw [jointDegree_pos_iff] at hx
  unfold jointField at hx
  simp only [projectiveHeight, dif_neg hx]
variable [CharZero L] {F : Type*} [FunLike F K L] [RingHomClass F K L]
lemma projectiveHeight_map (f : F) (x : ι → K) :
    projectiveHeight (fun i ↦ f (x i)) = projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  case neg =>
    rw [projectiveHeight_junk hx, projectiveHeight_junk]
    have hf : Function.Injective f := (RingHomClass.toRingHom f).injective
    rwa [jointDegree_map, finiteRange_map_iff hf]
  let y i := f (x i)
  have hy : 0 < jointDegree y := (jointDegree_map f x).symm ▸ hx.2
  have := jointDegree_pos_iff.mp hx.2
  have := jointDegree_pos_iff.mp hy
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  have h : (jointField x).map g ≤ jointField y := (jointField_map g x).symm.le
  let i := (IntermediateField.inclusion h).comp ((jointField x).equivMap g).toAlgHom
  rw [projectiveHeight_joint hx.1, projectiveHeight_joint (show (Set.range y).Finite
    from finiteRange_map hx.1 f)]
  exact Place.normalized_logHeight_comp i.toRingHom (finiteRange_jointRep hx.1)
lemma affineHeight_map (f : F) (x : ι → K) :
    affineHeight (fun i ↦ f (x i)) = affineHeight x := by
  unfold affineHeight
  rw [← projectiveHeight_map f]
  refine congrArg projectiveHeight (funext ?_)
  rintro (_ | i)
  · exact (map_one f).symm
  · rfl
lemma height_map (f : F) (a : K) : height (f a) = height a :=
  affineHeight_map f (fun _ : Unit ↦ a)
end
section
variable [NumberField K] {x : ι → K}
lemma projectiveHeight_eq (hx : (Set.range x).Finite) :
    projectiveHeight x = Height.logHeight x / Module.finrank ℚ K := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  exact (Place.normalized_logHeight_comp (algebraMap (jointField x) K)
    (finiteRange_jointRep hx)).symm
lemma affineHeight_eq (hx : (Set.range x).Finite) :
    affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 x) / Module.finrank ℚ K :=
  projectiveHeight_eq (finiteRange_option hx 1)
lemma height_eq (a : K) : height a = Height.logHeight₁ a / Module.finrank ℚ K := by
  let e : Option Unit ≃ Fin 2 :=
    ⟨fun o ↦ o.elim 1 (fun _ ↦ 0), ![some (), none], by rintro (_|_) <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  rw [height, affineHeight_eq Set.finite_range_const, Height.logHeight₁_eq_logHeight,
    ← Height.logHeight_comp_equiv e]
  exact congrArg (fun x : Option Unit → K ↦ Height.logHeight x / Module.finrank ℚ K)
    (funext (by rintro (_|_) <;> rfl))
end
variable [CharZero K]
namespace Emb
variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}
lemma light_logs (hx : (Set.range x).Finite) : light (fun v ↦ v.logs x) := by
  have := numberField_jointField hx
  rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
  unfold logs
  exact light_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)
lemma light_logsAff (hx : (Set.range x).Finite) : light (fun v ↦ v.logsAff x) :=
  light_logs (finiteRange_option hx 1)
lemma mean_logs (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logs x) = projectiveHeight x := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  conv_lhs =>
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
    unfold logs
  exact mean_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)
lemma mean_logsAff (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logsAff x) = affineHeight x :=
  mean_logs (finiteRange_option hx 1)
lemma projectiveHeight_le (hx : (Set.range x).Finite) (hne : x ≠ 0)
    {f : Emb K → ℝ} (hf : light f)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    projectiveHeight x ≤ mean K f := by
  rw [← mean_logs hx]
  exact mean_mono (light_logs hx) hf fun v ↦ v.logs_le hne (h v)
lemma affineHeight_le (hx : (Set.range x).Finite)
    {f : Emb K → ℝ} (hf : light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ mean K f := by
  rw [← mean_logsAff hx]
  exact mean_mono (light_logsAff hx) hf fun v ↦ v.logsAff_le (hn v) (h v)
lemma height_le {a : K}
    {f : Emb K → ℝ} (hf : light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ v : Emb K, v.abv a ≤ exp (f v)) :
    height a ≤ mean K f :=
  affineHeight_le Set.finite_range_const hf hn (fun v _ ↦ h v)
private lemma nonneg (hx : (Set.range x).Finite) : 0 ≤ projectiveHeight x := by
  rw [← mean_logs hx]
  by_cases h : x = 0
  · subst x
    simp
    exact (map_zero (mean K)).ge
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [← product_formula (x i)]
    refine mean_mono (light_log _) (light_logs hx) fun v ↦ ?_
    exact (log_le_iff_le_exp (v.abv.pos hi)).mpr (v.abv_le_exp_logs hx i)
end Emb
lemma projectiveHeight_nonneg (x : ι → K) : 0 ≤ projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  · have := jointDegree_pos_iff.mp hx.2
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl,
      projectiveHeight_map]
    exact Emb.nonneg (finiteRange_jointRep hx.1)
  · exact (projectiveHeight_junk hx).ge
lemma affineHeight_nonneg (x : ι → K) : 0 ≤ affineHeight x := projectiveHeight_nonneg _
lemma height_nonneg (x : K) : 0 ≤ height x := affineHeight_nonneg _
lemma Emb.affineHeight_le' [Algebra.IsAlgebraic ℚ K] {x : ι → K}
    {f : Emb K → ℝ} (hf : Emb.light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ Emb.mean K f := by
  by_cases hx : (Set.range x).Finite
  · exact Emb.affineHeight_le hx hf hn h
  · rw [affineHeight, projectiveHeight_junk]
    · exact Emb.mean_nonneg hf hn
    · rw [Option.range_elim]
      exact fun h' ↦ hx (h'.1.subset (Set.subset_insert _ _))
variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}
private lemma rel_affineHeight (hx : (Set.range x).Finite) [NumberField (jointField x)] :
    jointDegree x * affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 (jointRep x)) := by
  have ha : affineHeight x = affineHeight (jointRep x) :=
    affineHeight_map (algebraMap (jointField x) K) (jointRep x)
  rw [ha, affineHeight_eq (finiteRange_jointRep hx), jointDegree_eq]
  exact mul_div_cancel₀ _ (by exact_mod_cast (jointDegree_pos hx).ne')
lemma Emb.abv_le_affineHeight (v : Emb K) (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (jointDegree x * affineHeight x) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  have h := (v.comap (algebraMap (jointField x) K)).place.abv_le_exp_logHeight
    (finiteRange_jointRep hx) i
  rw [Emb.place_abv] at h
  exact h
lemma Emb.abv_le (v : Emb K) (a : K) :
    v.abv a ≤ exp ((minpoly ℚ a).natDegree * height a) := by
  rw [← jointDegree_const (ι := Unit)]
  exact v.abv_le_affineHeight Set.finite_range_const ()
lemma norm_map_le (f : K →+* ℂ) (a : K) :
    ‖f a‖ ≤ exp ((minpoly ℚ a).natDegree * height a) :=
  Emb.abv_le ⟨none, f⟩ a
lemma exists_nat_denom (hx : (Set.range x).Finite) :
    ∃ d : ℕ, 0 < d ∧ d ≤ exp (jointDegree x * affineHeight x) ∧
      ∀ i, IsIntegral ℤ ((d : K) * x i) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  obtain ⟨d, hd, hd', hd''⟩ := Place.exists_denominator (jointRep x) (finiteRange_jointRep hx)
  refine ⟨d, hd, hd', fun i ↦ ?_⟩
  have h := (hd'' i).map (algebraMap (jointField x) K).toIntAlgHom
  rw [map_mul, map_natCast] at h
  exact h
lemma exists_nat_denom_single (a : K) :
    ∃ d : ℕ, 0 < d ∧ d ≤ exp ((minpoly ℚ a).natDegree * height a) ∧
      IsIntegral ℤ ((d : K) * a) := by
  obtain ⟨d, hd, hd', hd''⟩ := exists_nat_denom (Set.finite_range (fun _ : Unit ↦ a))
  rw [jointDegree_const] at hd'
  exact ⟨d, hd, hd', hd'' ()⟩
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
@[simp] lemma projectiveHeight_zero : projectiveHeight (0 : ι → K) = 0 := by
  rw [← mean_logs (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logs_zero]
  exact map_zero (mean K)
@[simp] lemma affineHeight_zero : affineHeight (0 : ι → K) = 0 := by
  rw [← mean_logsAff (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logsAff_zero]
  exact map_zero (mean K)
@[simp] lemma height_zero : height (0 : K) = 0 := affineHeight_zero
section Reindex
variable {x : ι → K} {y : κ → K}
lemma projectiveHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    projectiveHeight x ≤ projectiveHeight y := by
  by_cases h0 : x = 0
  · rw [h0, projectiveHeight_zero]
    exact projectiveHeight_nonneg _
  · rw [← mean_logs hy]
    refine projectiveHeight_le (hy.subset h) h0 (light_logs hy) fun v i ↦ ?_
    obtain ⟨j, e⟩ := h (Set.mem_range_self i)
    rw [← e]
    exact v.abv_le_exp_logs hy j
lemma projectiveHeight_congr (h : Set.range x = Set.range y) :
    projectiveHeight x = projectiveHeight y := by
  by_cases hx : (Set.range x).Finite
  · exact le_antisymm (projectiveHeight_mono (h ▸ hx) h.le) (projectiveHeight_mono hx h.ge)
  · rw [projectiveHeight_junk (fun hx' ↦ hx hx'.1),
      projectiveHeight_junk (fun hy ↦ hx (h.symm ▸ hy.1))]
lemma affineHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    affineHeight x ≤ affineHeight y := by
  apply projectiveHeight_mono (finiteRange_option hy 1)
  rw [Option.range_elim, Option.range_elim]
  exact Set.insert_subset_insert h
lemma affineHeight_congr (h : Set.range x = Set.range y) :
    affineHeight x = affineHeight y := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Option.range_elim, h]
lemma affineHeight_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    affineHeight (fun i ↦ x (f i)) ≤ affineHeight x :=
  affineHeight_mono hx (Set.range_comp_subset_range _ _)
lemma affineHeight_comp_surjective (x : ι → K) {f : κ → ι} (hf : Function.Surjective f) :
    affineHeight (fun i ↦ x (f i)) = affineHeight x := by
  apply affineHeight_congr
  rw [← Function.comp_def, Set.range_comp, hf.range_eq, Set.image_univ]
lemma affineHeight_const [Nonempty ι] (a : K) :
    affineHeight (fun _ : ι ↦ a) = height a := by
  unfold height
  exact affineHeight_congr (by simp)
lemma affineHeight_const_le (a : K) : affineHeight (fun _ : ι ↦ a) ≤ height a :=
  affineHeight_comp_le Set.finite_range_const (fun _ ↦ ())
lemma height_le_affineHeight (hx : (Set.range x).Finite) (i : ι) :
    height (x i) ≤ affineHeight x :=
  affineHeight_comp_le hx (fun _ ↦ i)
lemma projectiveHeight_le_affineHeight (x : ι → K) :
    projectiveHeight x ≤ affineHeight x := by
  by_cases hx : (Set.range x).Finite
  · exact projectiveHeight_mono (finiteRange_option hx 1)
      (by rw [Option.range_elim]; exact Set.subset_insert _ _)
  · rw [projectiveHeight_junk (fun h ↦ hx h.1)]
    exact affineHeight_nonneg _
lemma affineHeight_of_one (h : 1 ∈ Set.range x) :
    affineHeight x = projectiveHeight x := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Set.insert_eq_of_mem h]
lemma projectiveHeight_const (a : K) : projectiveHeight (fun _ : ι ↦ a) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [show (fun _ : ι ↦ a) = 0 from Subsingleton.elim _ _, projectiveHeight_zero]
  | inr _ =>
    rw [← mean_logs Set.finite_range_const]
    simp_rw [logs_const]
    exact product_formula a
@[simp] lemma height_one : height (1 : K) = 0 :=
  (affineHeight_of_one ⟨(), rfl⟩).trans (projectiveHeight_const 1)
@[simp] lemma affineHeight_one : affineHeight (1 : ι → K) = 0 :=
  le_antisymm ((affineHeight_const_le 1).trans_eq height_one) (affineHeight_nonneg _)
end Reindex
section Scaling
variable {x : ι → K}
lemma projectiveHeight_mul_le (hx : (Set.range x).Finite) (a : K) :
    projectiveHeight (fun i ↦ a * x i) ≤ projectiveHeight x := by
  by_cases h : (fun i ↦ a * x i) = 0
  · rw [h, projectiveHeight_zero]
    exact projectiveHeight_nonneg x
  have hb := projectiveHeight_le (finiteRange_map hx (a * ·)) h
    ((light_log a).add (light_logs hx))
    (fun v i ↦ v.abv_mul_le (le_exp_log _) (v.abv_le_exp_logs hx i))
  rwa [mean_add, product_formula, zero_add, mean_logs hx] at hb
lemma projectiveHeight_mul (hx : (Set.range x).Finite) {a : K} (ha : a ≠ 0) :
    projectiveHeight (fun i ↦ a * x i) = projectiveHeight x := by
  refine le_antisymm (projectiveHeight_mul_le hx a) ?_
  simpa only [inv_mul_cancel_left₀ ha] using projectiveHeight_mul_le
    (finiteRange_map hx (a * ·)) a⁻¹
lemma affineHeight_ratios (hx : (Set.range x).Finite) {i : ι} (h : x i ≠ 0) :
    affineHeight (fun j ↦ x j / x i) = projectiveHeight x := by
  rw [affineHeight_of_one ⟨i, div_self h⟩]
  simp_rw [div_eq_inv_mul]
  exact projectiveHeight_mul hx (inv_ne_zero h)
end Scaling
section Powers
@[simp] lemma height_inv (a : K) : height a⁻¹ = height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_inv₀,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_inv]
lemma height_pow (a : K) (n : ℕ) : height (a ^ n) = n * height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_pow,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_pow, mul_div_assoc]
lemma height_eq_zero_of_pow_eq_one {a : K} {n : ℕ} (hn : n ≠ 0) (ha : a ^ n = 1) :
    height a = 0 := by
  have h := height_pow a n
  rw [ha, height_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hn)
end Powers
namespace Emb
structure Budget (f : Emb K → ℝ) (a : ℝ) : Prop where
  light : Emb.light f
  nonneg (v) : 0 ≤ f v
  cost : mean K f ≤ a
namespace Budget
variable {f g : Emb K → ℝ} {a b : ℝ}
lemma mono (hf : Budget f a) (h : a ≤ b) : Budget f b :=
  ⟨hf.light, hf.nonneg, hf.cost.trans h⟩
lemma add (hf : Budget f a) (hg : Budget g b) :
    Budget (fun v ↦ f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, fun v ↦ add_nonneg (hf.nonneg v) (hg.nonneg v),
    (mean_add f g).trans_le (add_le_add hf.cost hg.cost)⟩
lemma mul (hf : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v ↦ b * f v) (b * a) :=
  ⟨hf.light.const_mul b, fun v ↦ mul_nonneg hb (hf.nonneg v),
    (mean_const_mul b f).trans_le (mul_le_mul_of_nonneg_left hf.cost hb)⟩
lemma sum {s : Finset ι} {f : ι → Emb K → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Budget (f i) (a i)) :
    Budget (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) :=
  ⟨light_sum (fun i hi ↦ (hf i hi).light), fun v ↦ Finset.sum_nonneg
    (fun i hi ↦ (hf i hi).nonneg v),
    (mean_sum s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).cost)⟩
lemma aff (hf : Budget f a) {x : ι → K}
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  (affineHeight_le' hf.light hf.nonneg h).trans hf.cost
end Budget
lemma budget_arch {a : ℝ} (ha : 0 ≤ a) : Budget (fun v : Emb K ↦ v.arch a) a :=
  ⟨light_arch _, fun v ↦ v.arch_nonneg ha, (mean_arch _).le⟩
lemma budget_logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v ↦ v.logsAff x) (affineHeight x) :=
  ⟨light_logsAff hx, fun v ↦ v.logsAff_nonneg hx, (mean_logsAff hx).le⟩
end Emb
section Arithmetic
variable {x y : ι → K}
lemma affineHeight_sumElim_le {y : κ → K} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (Sum.elim x y) ≤ affineHeight x + affineHeight y := by
  refine ((budget_logsAff hx).add (budget_logsAff hy)).aff ?_
  rintro v (i | i)
  · exact (v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy)))
  · exact (v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
      (v.logsAff_nonneg hx)))
lemma affineHeight_mul_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i * y i) ≤ affineHeight x + affineHeight y :=
  ((budget_logsAff hx).add (budget_logsAff hy)).aff fun v i ↦
    v.abv_mul_le (v.abv_le_exp_logsAff hx i) (v.abv_le_exp_logsAff hy i)
lemma affineHeight_add_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i + y i) ≤ log 2 + (affineHeight x + affineHeight y) :=
  ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hx).add (budget_logsAff hy))).aff fun v i ↦
    v.abv_add_le ((v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy))))
      ((v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
        (v.logsAff_nonneg hx))))
lemma affineHeight_neg (hx : (Set.range x).Finite) :
    affineHeight (fun i ↦ -x i) = affineHeight x := by
  have h {z : ι → K} (hz : (Set.range z).Finite) :
      affineHeight (fun i ↦ -z i) ≤ affineHeight z := by
    refine (budget_logsAff hz).aff fun v i ↦ ?_
    rw [v.abv.map_neg]
    exact v.abv_le_exp_logsAff hz i
  exact le_antisymm (h hx) (by simpa using h (finiteRange_map hx (- ·)))
lemma affineHeight_sub_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i - y i) ≤ log 2 + (affineHeight x + affineHeight y) := by
  simp_rw [sub_eq_add_neg]
  rw [← affineHeight_neg hy]
  exact affineHeight_add_le hx (finiteRange_map hy _)
lemma height_mul_le (a b : K) : height (a * b) ≤ height a + height b :=
  affineHeight_mul_le Set.finite_range_const Set.finite_range_const
lemma height_div_le (a b : K) : height (a / b) ≤ height a + height b := by
  rw [div_eq_mul_inv, ← height_inv b]
  exact height_mul_le a _
lemma height_add_le (a b : K) :
    height (a + b) ≤ log 2 + (height a + height b) :=
  affineHeight_add_le Set.finite_range_const Set.finite_range_const
@[simp] lemma height_neg (a : K) : height (-a) = height a :=
  affineHeight_neg Set.finite_range_const
lemma height_sub_le (a b : K) :
    height (a - b) ≤ log 2 + (height a + height b) :=
  affineHeight_sub_le Set.finite_range_const Set.finite_range_const
lemma affineHeight_pow_le (hx : (Set.range x).Finite) (n : ℕ) :
    affineHeight (fun i ↦ x i ^ n) ≤ n * affineHeight x :=
  ((budget_logsAff hx).mul (Nat.cast_nonneg n)).aff fun v i ↦
    v.abv_pow_le (v.abv_le_exp_logsAff hx i) _
lemma affineHeight_prod_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∏ j ∈ s, x j i) ≤ ∑ j ∈ s, affineHeight (x j) :=
  (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj))).aff fun v i ↦
    v.abv_prod_le fun j hj ↦ v.abv_le_exp_logsAff (hx j hj) i
lemma affineHeight_sum_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∑ j ∈ s, x j i) ≤ log s.card + ∑ j ∈ s, affineHeight (x j) :=
  ((budget_arch (log_natCast_nonneg s.card)).add
    (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj)))).aff fun v i ↦
    v.abv_sum_le fun j hj ↦
      (v.abv_le_exp_logsAff (hx j hj) i).trans (exp_le_exp.mpr (Finset.single_le_sum
        (f := fun k ↦ v.logsAff (x k)) (fun k hk ↦ v.logsAff_nonneg (hx k hk)) hj))
lemma height_prod_le (s : Finset ι) (x : ι → K) :
    height (∏ i ∈ s, x i) ≤ ∑ i ∈ s, height (x i) :=
  affineHeight_prod_le (fun _ _ ↦ Set.finite_range_const)
lemma height_sum_le (s : Finset ι) (x : ι → K) :
    height (∑ i ∈ s, x i) ≤ log s.card + ∑ i ∈ s, height (x i) :=
  affineHeight_sum_le (fun _ _ ↦ Set.finite_range_const)
lemma affineHeight_sum_le_joint {x : ι → κ → K}
    (hx : (Set.range (Function.uncurry x)).Finite) (s : Finset κ) :
    affineHeight (fun i ↦ ∑ j ∈ s, x i j) ≤ log s.card + affineHeight (Function.uncurry x) :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v i ↦
    v.abv_sum_le (fun j _ ↦ v.abv_le_exp_logsAff hx (i, j))
lemma height_sum_le_joint (hx : (Set.range x).Finite) (s : Finset ι) :
    height (∑ i ∈ s, x i) ≤ log s.card + affineHeight x :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v _ ↦
    v.abv_sum_le (fun i _ ↦ v.abv_le_exp_logsAff hx i)
lemma affineHeight_le_sum_of_cover {J : κ → Type*} {y : ∀ j, J j → K}
    {s : Finset κ} (hy : ∀ j ∈ s, (Set.range (y j)).Finite)
    (h : ∀ i, ∃ j ∈ s, x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s, affineHeight (y j) := by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j, hj, k, hk⟩ := h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f := fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))
lemma affineHeight_sigma_le [Fintype κ] {J : κ → Type*} {x : (Σ j, J j) → K}
    (hx : (Set.range x).Finite) :
    affineHeight x ≤ ∑ j, affineHeight (fun i ↦ x ⟨j, i⟩) :=
  affineHeight_le_sum_of_cover (fun j _ ↦ finiteRange_comp hx (Sigma.mk j))
    (fun i ↦ ⟨_, Finset.mem_univ _, i.2, rfl⟩)
lemma affineHeight_le_sum [Fintype ι] (x : ι → K) :
    affineHeight x ≤ ∑ i, height (x i) :=
  affineHeight_le_sum_of_cover (fun _ _ ↦ Set.finite_range_const)
    (fun i ↦ ⟨i, Finset.mem_univ _, (), rfl⟩)
end Arithmetic
section
variable (v : Emb K)
lemma Emb.le_abv {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ v.abv a := by
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (v.abv.pos ha), ← map_inv₀, ← height_inv a]
  refine (v.abv_le _).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (height_nonneg _)))
  rw [← jointDegree_const (ι := Unit), ← jointDegree_const (ι := Unit)]
  exact jointDegree_mono Set.finite_range_const fun i ↦ inv_mem (mem_jointField _ i)
lemma Emb.abs_log_abv_le (a : K) :
    |log (v.abv a)| ≤ (minpoly ℚ a).natDegree * height a := by
  by_cases h : a = 0
  · simp [h]
  · rw [abs_le, le_log_iff_exp_le (v.abv.pos h), log_le_iff_le_exp (v.abv.pos h)]
    exact ⟨v.le_abv h, v.abv_le a⟩
lemma Emb.le_abv_affineHeight {x : ι → K} (hx : (Set.range x).Finite) {i : ι} (hi : x i ≠ 0) :
    exp (-(jointDegree x * affineHeight x)) ≤ v.abv (x i) :=
  (exp_le_exp.mpr (neg_le_neg (mul_le_mul (Nat.cast_le.mpr
    (minpoly_degree_le_jointDegree hx i)) (height_le_affineHeight hx i)
      (height_nonneg _) (Nat.cast_nonneg _)))).trans (v.le_abv hi)
lemma le_norm_map (f : K →+* ℂ) {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ ‖f a‖ :=
  Emb.le_abv ⟨none, f⟩ ha
lemma abs_log_norm_map_le (f : K →+* ℂ) (a : K) :
    |log ‖f a‖| ≤ (minpoly ℚ a).natDegree * height a :=
  Emb.abs_log_abv_le ⟨none, f⟩ a
end
lemma affineHeight_le_of_integral {x : ι → K} {a : ℝ} (ha : 0 ≤ a)
    (hint : ∀ i, IsIntegral ℤ (x i))
    (h : ∀ (σ : K →+* ℂ) (i), ‖σ (x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  refine (budget_arch ha).aff ?_
  rintro ⟨_ | p, σ⟩ i
  · rw [arch, if_pos rfl]
    exact h σ i
  · have ne : (Emb.mk (some p) σ).base ≠ none := Option.some_ne_none _
    rw [arch, if_neg ne, exp_zero]
    exact (Emb.isIntegral_iff _).mp (hint i) _ ne
lemma affineHeight_le_of_denom {x : ι → K} (hx : (Set.range x).Finite) {a : ℝ} (ha : 0 ≤ a)
    {d : K} (hd : d ≠ 0) (hdint : IsIntegral ℤ d)
    (hdarch : ∀ σ : K →+* ℂ, ‖σ d‖ ≤ exp a)
    (hint : ∀ i, IsIntegral ℤ (d * x i))
    (h : ∀ (σ : K →+* ℂ) i, ‖σ (d * x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  rw [affineHeight, ← projectiveHeight_mul (finiteRange_option hx 1) hd]
  refine (projectiveHeight_le_affineHeight _).trans (affineHeight_le_of_integral ha ?_ ?_)
  · rintro (_|i)
    · simpa using hdint
    · exact hint i
  · rintro σ (_|i)
    · simpa using hdarch σ
    · exact h σ i
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.ExpScale ===
section
section
noncomputable section
open Asymptotics Filter Real
namespace OAI.NumberTheory.Transcendence
structure ExpScale (ι : Type*) where
  U : Ultrafilter ι
  B : ι → ℝ
  tendsto : Tendsto B U atTop
namespace ExpScale
variable {ι : Type*} (s : ExpScale ι) {E F : Type*}
section Norm
variable [Norm E] [Norm F]
def Mild (f : ι → E) : Prop :=
  ∃ c : ℝ, f =O[↑s.U] fun i => exp (c * s.B i)
def Tiny (f : ι → E) : Prop :=
  ∀ c : ℝ, f =O[↑s.U] fun i => exp (c * s.B i)
lemma little_exp {a b : ℝ} (h : a < b) :
    (fun i => exp (a * s.B i)) =o[↑s.U] fun i => exp (b * s.B i) := by
  apply isLittleO_exp_comp_exp_comp.mpr
  simp_rw [← sub_mul]
  exact s.tendsto.const_mul_atTop (by exact sub_pos.mpr h)
lemma big_exp {a b : ℝ} (h : a ≤ b) :
    (fun i => exp (a * s.B i)) =O[↑s.U] fun i => exp (b * s.B i) := by
  rcases h.eq_or_lt with rfl|h
  · exact isBigO_refl ..
  · exact (s.little_exp h).isBigO
lemma eventually_lt_exp {a b : ℝ} {f : ι → E}
    (hf : f =O[↑s.U] fun i => exp (a * s.B i)) (h : a < b) :
    ∀ᶠ i in s.U, ‖f i‖ < exp (b * s.B i) := by
  filter_upwards [(hf.trans_isLittleO (s.little_exp h)).bound (show (0:ℝ) < 1 / 2 by norm_num)]
    with i hi
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hi
  linarith [exp_pos (b * s.B i)]
lemma big_of_eventually {c : ℝ} {f : ι → E} (h : ∀ᶠ i in s.U, ‖f i‖ ≤ exp (c * s.B i)) :
    f =O[↑s.U] fun i => exp (c * s.B i) := by
  exact .of_bound' <| h.mono fun i hi => hi.trans (le_abs_self _)
lemma mild_iff {f : ι → E} :
    s.Mild f ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in s.U, ‖f i‖ ≤ exp (c * s.B i) := by
  refine ⟨?_, fun ⟨c, _, h⟩ => ⟨c, s.big_of_eventually h⟩⟩
  rintro ⟨a, h⟩
  obtain ⟨c, hc⟩ := exists_gt (max a 0)
  exact ⟨c, (le_max_right ..).trans_lt hc,
    (s.eventually_lt_exp h ((le_max_left ..).trans_lt hc)).mono fun _ => le_of_lt⟩
lemma tiny_iff {f : ι → E} :
    s.Tiny f ↔ ∀ c : ℝ, ∀ᶠ i in s.U, ‖f i‖ ≤ exp (-c * s.B i) := by
  constructor
  · intro h c
    obtain ⟨a, ha⟩ := exists_lt (-c)
    exact (s.eventually_lt_exp (h a) ha).mono fun _ => le_of_lt
  · intro h c
    simpa only [neg_neg] using s.big_of_eventually (h (-c))
lemma tiny_iff_pos {f : ι → E} :
    s.Tiny f ↔ ∀ c : ℝ, 0 < c → ∀ᶠ i in s.U, ‖f i‖ < exp (-c * s.B i) := by
  constructor
  · intro h c _
    obtain ⟨a, ha⟩ := exists_lt (-c)
    exact s.eventually_lt_exp (h a) ha
  · intro h c
    obtain ⟨a, ha, ha'⟩ := exists_gt (max (-c) 0) |>.imp fun _ => max_lt_iff.mp
    exact (s.big_of_eventually <| (h a ha').mono fun _ => le_of_lt).trans
      (s.big_exp (by linarith))
lemma not_tiny_iff {f : ι → E} :
    ¬ s.Tiny f ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in s.U, exp (-c * s.B i) ≤ ‖f i‖ := by
  rw [tiny_iff_pos]
  simp only [not_forall, ← Ultrafilter.eventually_not, not_lt, exists_prop]
variable {s} {f g : ι → E}
lemma Mild.congr' (h : s.Mild f) (he : f =ᶠ[↑s.U] g) : s.Mild g :=
  h.imp fun _ hc => hc.congr' he (EventuallyEq.refl ..)
lemma Tiny.congr' (h : s.Tiny f) (he : f =ᶠ[↑s.U] g) : s.Tiny g :=
  fun c => (h c).congr' he (EventuallyEq.refl ..)
lemma Mild.congr (h : s.Mild f) (he : ∀ i, f i = g i) : s.Mild g :=
  h.congr' (.of_forall he)
lemma Tiny.congr (h : s.Tiny f) (he : ∀ i, f i = g i) : s.Tiny g :=
  h.congr' (.of_forall he)
lemma Tiny.mild (h : s.Tiny f) : s.Mild f := ⟨0, h _⟩
lemma mild_const (s : ExpScale ι) (x : E) : s.Mild fun _ => x :=
  ⟨0, by simpa using isBigO_const_one ℝ x (s.U : Filter ι)⟩
end Norm
section Add
variable {s} [SeminormedAddCommGroup E] {f g : ι → E}
lemma Mild.mono [Norm F] (hf : s.Mild f) {g : ι → F} (hg : g =O[↑s.U] f) :
    s.Mild g :=
  hf.imp fun _ hc => hg.trans hc
lemma Tiny.mono [Norm F] (hf : s.Tiny f) {g : ι → F} (hg : g =O[↑s.U] f) :
    s.Tiny g :=
  fun c => hg.trans (hf c)
lemma mild_norm : (s.Mild fun i => ‖f i‖) ↔ s.Mild f := by simp [Mild]
lemma tiny_norm : (s.Tiny fun i => ‖f i‖) ↔ s.Tiny f := by simp [Tiny]
alias ⟨_, Mild.norm⟩ := mild_norm
alias ⟨_, Tiny.norm⟩ := tiny_norm
lemma tiny_zero (s : ExpScale ι) : s.Tiny fun _ => (0 : E) :=
  fun _ => isBigO_zero ..
lemma Mild.add (hf : s.Mild f) (hg : s.Mild g) : s.Mild fun i => f i + g i := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨max a b, (ha.trans (s.big_exp (le_max_left ..))).add
    (hb.trans (s.big_exp (le_max_right ..)))⟩
lemma Tiny.add (hf : s.Tiny f) (hg : s.Tiny g) : s.Tiny fun i => f i + g i :=
  fun c => (hf c).add (hg c)
lemma Mild.neg (hf : s.Mild f) : s.Mild fun i => -f i :=
  hf.imp fun _ h => h.neg_left
lemma Tiny.neg (hf : s.Tiny f) : s.Tiny fun i => -f i :=
  fun c => (hf c).neg_left
lemma Mild.sub (hf : s.Mild f) (hg : s.Mild g) : s.Mild fun i => f i - g i := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma Tiny.sub (hf : s.Tiny f) (hg : s.Tiny g) : s.Tiny fun i => f i - g i := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma mild_sum {J : Type*} {f : ι → J → E} {t : Finset J} (h : ∀ j ∈ t, s.Mild fun i => f i j) :
    s.Mild fun i => ∑ j ∈ t, f i j := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.mild_const (0:E)
  | @insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun j' hj' => h j' (Finset.mem_insert_of_mem hj')))
lemma tiny_sum {J : Type*} {f : ι → J → E} {t : Finset J} (h : ∀ j ∈ t, s.Tiny fun i => f i j) :
    s.Tiny fun i => ∑ j ∈ t, f i j := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact s.tiny_zero
  | @insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun j' hj' => h j' (Finset.mem_insert_of_mem hj')))
open Topology in
lemma Tiny.tendsto (hf : s.Tiny f) : Tendsto f s.U (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (hf.norm (-1)).trans_tendsto
  simpa only [neg_one_mul, Function.comp_def] using tendsto_exp_neg_atTop_nhds_zero.comp s.tendsto
end Add
lemma tiny_const [NormedAddCommGroup E] (x : E) :
    (s.Tiny fun _ => x) ↔ x = 0 :=
  ⟨fun h => tendsto_nhds_unique tendsto_const_nhds h.tendsto, fun h => h ▸ s.tiny_zero⟩
section Pi
variable {s} {J : Type*} [Fintype J] {G : J → Type*} [∀ j, SeminormedAddCommGroup (G j)]
variable {f : ι → ∀ j, G j}
lemma mild_pi : s.Mild f ↔ ∀ j, s.Mild fun i => f i j := by
  refine ⟨fun ⟨c, h⟩ j => ⟨c, isBigO_pi.mp h j⟩, ?_⟩
  intro h
  choose c hc using h
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, isBigO_pi.mpr fun j => (hc j).trans (s.big_exp (hd (Set.mem_range_self j)))⟩
lemma tiny_pi : s.Tiny f ↔ ∀ j, s.Tiny fun i => f i j :=
  ⟨fun h j c => isBigO_pi.mp (h c) j, fun h c => isBigO_pi.mpr fun j => h j c⟩
alias ⟨Mild.apply, _⟩ := mild_pi
alias ⟨Tiny.apply, _⟩ := tiny_pi
end Pi
section SMul
variable {s} [SeminormedRing E] [SeminormedAddCommGroup F] [Module E F] [IsBoundedSMul E F]
variable {f : ι → E} {g : ι → F}
lemma Mild.smul (hf : s.Mild f) (hg : s.Mild g) : s.Mild fun i => f i • g i := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, by simpa only [add_mul, exp_add, smul_eq_mul] using ha.smul hb⟩
lemma Tiny.smul_mild (hf : s.Tiny f) (hg : s.Mild g) : s.Tiny fun i => f i • g i := by
  obtain ⟨b, hb⟩ := hg
  intro c
  obtain ⟨a, rfl⟩ : ∃ a, c = a + b := ⟨_, (sub_add_cancel c b).symm⟩
  simpa only [add_mul, exp_add, smul_eq_mul] using (hf a).smul hb
lemma Mild.smul_tiny (hf : s.Mild f) (hg : s.Tiny g) : s.Tiny fun i => f i • g i := by
  obtain ⟨a, ha⟩ := hf
  intro c
  obtain ⟨b, rfl⟩ : ∃ b, c = a + b := ⟨_, (add_sub_cancel a c).symm⟩
  simpa only [add_mul, exp_add, smul_eq_mul] using ha.smul (hg b)
end SMul
section Mul
variable {s} [SeminormedRing E] {f g : ι → E}
lemma Mild.mul (hf : s.Mild f) (hg : s.Mild g) : s.Mild fun i => f i * g i :=
  hf.smul hg
lemma Tiny.mul_mild (hf : s.Tiny f) (hg : s.Mild g) : s.Tiny fun i => f i * g i :=
  hf.smul_mild hg
lemma Mild.mul_tiny (hf : s.Mild f) (hg : s.Tiny g) : s.Tiny fun i => f i * g i :=
  hf.smul_tiny hg
lemma Tiny.mul (hf : s.Tiny f) (hg : s.Tiny g) : s.Tiny fun i => f i * g i :=
  hf.mul_mild hg.mild
lemma Mild.pow (hf : s.Mild f) (n : ℕ) : s.Mild fun i => f i ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using s.mild_const (1 : E)
  | succ n ih => simpa only [pow_succ] using ih.mul hf
end Mul
variable {s} in
lemma mild_prod [SeminormedCommRing E] {J : Type*} {f : ι → J → E} {t : Finset J}
    (h : ∀ j ∈ t, s.Mild fun i => f i j) :
    s.Mild fun i => ∏ j ∈ t, f i j := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.mild_const (1:E)
  | @insert j t hj ih =>
    simp_rw [Finset.prod_insert hj]
    exact (h j (by simp)).mul (ih (fun j' hj' => h j' (Finset.mem_insert_of_mem hj')))
lemma ne_zero_of_not_tiny [SeminormedAddCommGroup E] {f : ι → E}
    (h : ¬s.Tiny f) : ∀ᶠ i in s.U, f i ≠ 0 := by
  rw [Ultrafilter.eventually_not]
  exact fun h' => h (s.tiny_zero.congr' (h'.mono fun _ => Eq.symm))
section Inv
variable [NormedDivisionRing E] {f g : ι → E}
lemma mild_inv (h : ¬s.Tiny f) : s.Mild fun i => (f i)⁻¹ := by
  obtain ⟨c, _, hc⟩ := s.not_tiny_iff.mp h
  refine ⟨c, s.big_of_eventually ?_⟩
  filter_upwards [hc] with i hi
  simpa only [norm_inv, neg_mul, exp_neg, inv_inv, one_div] using
    one_div_le_one_div_of_le (exp_pos _) hi
lemma not_tiny_iff_inv :
    ¬s.Tiny f ↔ (∀ᶠ i in s.U, f i ≠ 0) ∧ s.Mild (fun i => (f i)⁻¹) := by
  refine ⟨fun h => ⟨s.ne_zero_of_not_tiny h, s.mild_inv h⟩, ?_⟩
  rintro ⟨h1,h2⟩ h
  exact one_ne_zero ((s.tiny_const 1).mp <| (h.mul_mild h2).congr'
    (h1.mono fun _ => mul_inv_cancel₀))
lemma tiny_const_mul_iff (c : E) (hc : c ≠ 0) : (s.Tiny fun i => c * f i) ↔ s.Tiny f := by
  refine ⟨fun h => ?_, fun h => (s.mild_const c).mul_tiny h⟩
  exact ((s.mild_const c⁻¹).mul_tiny h).congr fun i => inv_mul_cancel_left₀ hc _
end Inv
lemma tiny_iff_superpolynomialDecay [SeminormedAddCommGroup E] {f : ι → E} :
    s.Tiny f ↔
      SuperpolynomialDecay s.U (fun i => exp (s.B i)) (fun i => ‖f i‖) := by
  have h (x : ℝ) (z : ℤ) : exp (z * x) = exp x ^ z := by
    apply Complex.ofReal_injective
    simp [Complex.exp_int_mul]
  have ht : Tendsto (fun i => exp (s.B i)) s.U atTop := tendsto_exp_atTop.comp s.tendsto
  rw [superpolynomialDecay_iff_isBigO _ ht]
  simp only [← h, isBigO_norm_left]
  refine ⟨fun hf z => hf z, fun hf c => ?_⟩
  obtain ⟨z, hz⟩ := exists_int_lt c
  exact (hf z).trans (s.big_exp hz.le)
end ExpScale
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Scale.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Real Filter
namespace ExpScale
variable {ι : Type*} (s : ExpScale ι)
def mildRing : Subalgebra qbar (ι → ℂ) where
  carrier := {x | s.Mild x}
  algebraMap_mem' a := s.mild_const (a : ℂ)
  add_mem' := Mild.add
  mul_mem' := Mild.mul
lemma mem_mildRing (x : ι → ℂ) : x ∈ s.mildRing ↔ s.Mild x := Iff.rfl
def mildSpec (i : ι) : s.mildRing →ₐ[qbar] ℂ :=
  (Pi.evalAlgHom _ _ i).comp s.mildRing.val
def mildConst : ℂ →ₐ[qbar] s.mildRing :=
  (Pi.constAlgHom _ _ _).codRestrict _ (fun a ↦ s.mild_const a)
@[simp] lemma mildSpec_const (i : ι) (a : ℂ) : s.mildSpec i (s.mildConst a) = a := rfl
lemma mildSpec_mild (x : s.mildRing) : s.Mild (fun i ↦ s.mildSpec i x) := x.2
lemma mildSpec_ext {x y : s.mildRing} (h : ∀ i, s.mildSpec i x = s.mildSpec i y) : x = y :=
  Subtype.ext (funext h)
variable {s}
lemma mild_star {x : ι → ℂ} : s.Mild (fun i ↦ star (x i)) ↔ s.Mild x := by
  simp only [mild_iff, norm_star]
lemma tiny_star {x : ι → ℂ} : s.Tiny (fun i ↦ star (x i)) ↔ s.Tiny x := by
  simp only [tiny_iff, norm_star]
alias ⟨_, Mild.star⟩ := mild_star
alias ⟨_, Tiny.star⟩ := tiny_star
lemma mild_map_inv {x y : s.mildRing}
    (h : ∀ i, s.mildSpec i y = (s.mildSpec i x)⁻¹)
    {L : Type*} [Field L] (f : s.mildRing →+* L) :
    f y = (f x)⁻¹ := by
  have hx : x * y * x = x := s.mildSpec_ext fun i ↦ by simp [h]
  have hy : y * x * y = y := s.mildSpec_ext fun i ↦ by
    by_cases hx : s.mildSpec i x = 0 <;> simp [h, hx]
  by_cases h : f x = 0
  · simpa only [map_mul, h, mul_zero, zero_mul, inv_zero] using congrArg f hy.symm
  · exact eq_inv_of_mul_eq_one_right <| mul_right_cancel₀ h <| by
      simpa only [map_mul, one_mul] using congrArg f hx
end ExpScale
namespace Arith
section Given
variable (u : Ultrafilter ℕ) {h : ℕ → ℕ} (t : Tendsto h u atTop)
def natScale (_t : Tendsto h u atTop) : ExpScale ℕ :=
  ⟨u, _, tendsto_natCast_atTop_atTop.comp _t⟩
lemma natScale_B (n) : (natScale u t).B n = h n := rfl
lemma mild_natScale {x : ℕ → ℂ} :
    (natScale u t).Mild x ↔ ScaleModerate h u x := by
  simp only [ExpScale.mild_iff, natScale_B, ScaleModerate,
    Real.rpow_def_of_pos (show (0:ℝ) < 2 by norm_num), ← mul_assoc]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨?_, fun ⟨c, hc, h⟩ ↦ ⟨_, mul_pos h2 hc, h⟩⟩
  rintro ⟨c, hc, h⟩
  exact ⟨c / log 2, div_pos hc h2, by rw [mul_div_cancel₀ _ h2.ne']; exact h⟩
lemma tiny_natScale {x : ℕ → ℂ} :
    (natScale u t).Tiny x ↔ ScaleNegligible h u x := by
  simp only [ExpScale.tiny_iff_pos, natScale_B, ScaleNegligible,
    Real.rpow_def_of_pos (show (0:ℝ) < 2 by norm_num), ← mul_assoc, mul_neg]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨fun h c hc ↦ h _ (mul_pos h2 hc), ?_⟩
  intro h c hc
  simpa only [mul_div_cancel₀ _ h2.ne'] using! h (c / log 2) (div_pos hc h2)
end Given
namespace Scale
variable (σ : Scale)
def s : ExpScale ℕ :=
  natScale σ.ultra (σ.tends.mono_left σ.ultra_free)
@[simp] lemma s_U : σ.s.U = σ.ultra := rfl
@[simp] lemma s_B (n) : σ.s.B n = σ.h n := rfl
variable {x y : ℕ → ℂ} {a b : ℂ}
lemma mild_iff : σ.s.Mild x ↔ σ.Moderate x := mild_natScale ..
lemma tiny_iff : σ.s.Tiny x ↔ σ.Negligible x := tiny_natScale ..
lemma exists_rep (a : ℂ) : ∃ x, σ.Rep x a := σ.valSeq_surj a
lemma rep_const (a : ℂ) : σ.Rep (fun _ ↦ a) (σ.ι a) :=
  ⟨σ.mild_iff.mp (σ.s.mild_const a), σ.valSeq_const a⟩
lemma ι_qbar (a : qbar) : σ.ι a = a := σ.ι.commutes a
lemma rep_qbar (a : qbar) : σ.Rep (fun _ ↦ a) a :=
  by simpa only [ι_qbar] using σ.rep_const a
lemma rep_zero : σ.Rep (fun _ ↦ 0) 0 := σ.rep_qbar 0
lemma rep_one : σ.Rep (fun _ ↦ 1) 1 := σ.rep_qbar 1
lemma moderate_const (a : ℂ) : σ.Moderate (fun _ ↦ a) := (σ.rep_const a).1
variable {σ}
lemma Moderate.mild (hx : σ.Moderate x) : σ.s.Mild x := σ.mild_iff.mpr hx
lemma Negligible.tiny (hx : σ.Negligible x) : σ.s.Tiny x := σ.tiny_iff.mpr hx
lemma Negligible.moderate (hx : σ.Negligible x) : σ.Moderate x :=
  σ.mild_iff.mp hx.tiny.mild
lemma Moderate.add (hx : σ.Moderate x) (hy : σ.Moderate y) :
    σ.Moderate (fun n ↦ x n + y n) :=
  σ.mild_iff.mp (hx.mild.add hy.mild)
lemma Moderate.neg (hx : σ.Moderate x) :
    σ.Moderate (fun n ↦ -x n) :=
  σ.mild_iff.mp hx.mild.neg
lemma Moderate.sub (hx : σ.Moderate x) (hy : σ.Moderate y) :
    σ.Moderate (fun n ↦ x n - y n) :=
  σ.mild_iff.mp (hx.mild.sub hy.mild)
lemma Moderate.mul (hx : σ.Moderate x) (hy : σ.Moderate y) :
    σ.Moderate (fun n ↦ x n * y n) :=
  σ.mild_iff.mp (hx.mild.mul hy.mild)
lemma Moderate.star (hx : σ.Moderate x) : σ.Moderate (fun n ↦ star (x n)) :=
  σ.mild_iff.mp hx.mild.star
lemma Moderate.congr' (hx : σ.Moderate x) (h : x =ᶠ[↑σ.ultra] y) : σ.Moderate y :=
  σ.mild_iff.mp (hx.mild.congr' h)
lemma Moderate.rep (hx : σ.Moderate x) : σ.Rep x (σ.valSeq x) := ⟨hx, rfl⟩
lemma Rep.moderate (hx : σ.Rep x a) : σ.Moderate x := hx.1
lemma Rep.mild (hx : σ.Rep x a) : σ.s.Mild x := hx.1.mild
lemma Rep.eq (hx : σ.Rep x a) (hy : σ.Rep x b) : a = b := hx.2.symm.trans hy.2
lemma Rep.add (hx : σ.Rep x a) (hy : σ.Rep y b) :
    σ.Rep (fun n ↦ x n + y n) (a + b) :=
  ⟨hx.1.add hy.1, (σ.valSeq_add hx.1 hy.1).trans (congrArg₂ _ hx.2 hy.2)⟩
lemma Rep.mul (hx : σ.Rep x a) (hy : σ.Rep y b) :
    σ.Rep (fun n ↦ x n * y n) (a * b) :=
  ⟨hx.1.mul hy.1, (σ.valSeq_mul hx.1 hy.1).trans (congrArg₂ _ hx.2 hy.2)⟩
lemma Rep.neg (hx : σ.Rep x a) :
    σ.Rep (fun n ↦ -x n) (-a) := by
  simpa only [map_neg, map_one, neg_one_mul] using (σ.rep_const (-1)).mul hx
lemma Rep.sub (hx : σ.Rep x a) (hy : σ.Rep y b) :
    σ.Rep (fun n ↦ x n - y n) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg
lemma Rep.pow (hx : σ.Rep x a) (k : ℕ) :
    σ.Rep (fun n ↦ x n ^ k) (a ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using σ.rep_one
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hx
lemma Rep.star (hx : σ.Rep x a) :
    σ.Rep (fun n ↦ star (x n)) (σ.conj a) :=
  ⟨hx.1.star, (σ.conj_spec hx.1).symm.trans (congrArg _ hx.2)⟩
lemma Rep.eq_zero (hx : σ.Rep x a) : a = 0 ↔ σ.Negligible x :=
  hx.2 ▸ σ.valSeq_eq_zero hx.1
lemma Rep.eq_zero_tiny (hx : σ.Rep x a) : a = 0 ↔ σ.s.Tiny x :=
  hx.eq_zero.trans σ.tiny_iff.symm
lemma Negligible.rep (hx : σ.Negligible x) : σ.Rep x 0 :=
  ⟨hx.moderate, (σ.valSeq_eq_zero hx.moderate).mpr hx⟩
lemma Rep.eq_iff (hx : σ.Rep x a) (hy : σ.Rep y b) :
    a = b ↔ σ.Negligible (fun n ↦ x n - y n) :=
  sub_eq_zero.symm.trans (hx.sub hy).eq_zero
lemma Rep.eq_iff_tiny (hx : σ.Rep x a) (hy : σ.Rep y b) :
    a = b ↔ σ.s.Tiny (fun n ↦ x n - y n) :=
  sub_eq_zero.symm.trans (hx.sub hy).eq_zero_tiny
lemma Rep.eq_of_eq (hx : σ.Rep x a) (hy : σ.Rep y b)
    (h : x =ᶠ[↑σ.ultra] y) : a = b :=
  (hx.eq_iff_tiny hy).mpr (σ.s.tiny_zero.congr' (h.mono fun _ he ↦ (sub_eq_zero.mpr he).symm))
lemma Rep.congr' (hx : σ.Rep x a) (h : x =ᶠ[↑σ.ultra] y) : σ.Rep y a :=
  let hy := hx.1.congr' h
  ⟨hy, (hx.eq_of_eq hy.rep h).symm⟩
lemma Rep.congr (hx : σ.Rep x a) (h : ∀ n, x n = y n) : σ.Rep y a :=
  hx.congr' (.of_forall h)
lemma Rep.ne_zero (hx : σ.Rep x a) (ha : a ≠ 0) :
    ∀ᶠ n in σ.ultra, x n ≠ 0 :=
  σ.s.ne_zero_of_not_tiny (mt hx.eq_zero_tiny.mpr ha)
lemma Rep.ne (hx : σ.Rep x a) (hy : σ.Rep y b) (h : a ≠ b) :
    ∀ᶠ n in σ.ultra, x n ≠ y n :=
  Ultrafilter.eventually_not.mpr fun h' ↦ h (hx.eq_of_eq hy h')
variable (σ)
def residue : σ.s.mildRing →ₐ[qbar] ℂ where
  toFun x := σ.valSeq x
  map_add' x y := σ.valSeq_add (σ.mild_iff.mp x.2) (σ.mild_iff.mp y.2)
  map_mul' x y := σ.valSeq_mul (σ.mild_iff.mp x.2) (σ.mild_iff.mp y.2)
  map_zero' := σ.rep_zero.2
  map_one' := σ.rep_one.2
  commutes' a := (σ.rep_qbar a).2
lemma rep_residue (x : σ.s.mildRing) :
    σ.Rep (fun i ↦ σ.s.mildSpec i x) (σ.residue x) :=
  ⟨σ.mild_iff.mp x.2, rfl⟩
lemma residue_surjective : Function.Surjective σ.residue := by
  intro a
  obtain ⟨x, hx⟩ := σ.exists_rep a
  exact ⟨⟨x, hx.mild⟩, hx.2⟩
lemma conj_ι (a : ℂ) : σ.conj (σ.ι a) = σ.ι (star a) :=
  (σ.rep_const a).star.eq (σ.rep_const _)
lemma conj_conj (a : ℂ) : σ.conj (σ.conj a) = a := by
  obtain ⟨x, hx⟩ := σ.exists_rep a
  exact (hx.star.star.congr (fun _ ↦ star_star _)).eq hx
variable {σ}
lemma Rep.inv' (hx : σ.Rep x a) (hi : σ.Moderate (fun n ↦ (x n)⁻¹)) :
    σ.Rep (fun n ↦ (x n)⁻¹) a⁻¹ := by
  refine ⟨hi, ?_⟩
  rw [← hx.2]
  exact ExpScale.mild_map_inv (x := ⟨x, hx.mild⟩) (y := ⟨_, hi.mild⟩)
    (fun _ ↦ rfl) σ.residue.toRingHom
lemma Rep.inv (hx : σ.Rep x a) (ha : a ≠ 0) :
    σ.Rep (fun n ↦ (x n)⁻¹) a⁻¹ :=
  hx.inv' (σ.mild_iff.mp (σ.s.mild_inv (mt hx.eq_zero_tiny.mpr ha)))
lemma Rep.div (hx : σ.Rep x a) (hy : σ.Rep y b) (hb : b ≠ 0) :
    σ.Rep (fun n ↦ x n / y n) (a / b) := by
  simpa only [div_eq_mul_inv] using hx.mul (hy.inv hb)
variable {ι : Type*} {x : ℕ → ι → ℂ} {a : ι → ℂ} {t : Finset ι}
lemma rep_sum (h : ∀ i ∈ t, σ.Rep (fun n ↦ x n i) (a i)) :
    σ.Rep (fun n ↦ ∑ i ∈ t, x n i) (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact σ.rep_zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
lemma rep_prod (h : ∀ i ∈ t, σ.Rep (fun n ↦ x n i) (a i)) :
    σ.Rep (fun n ↦ ∏ i ∈ t, x n i) (∏ i ∈ t, a i) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact σ.rep_one
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
open MvPolynomial
lemma rep_eval₂ {R : Type*} [CommSemiring R] {f : ℕ → R →+* ℂ} {g : R →+* ℂ}
    (hf : ∀ r, σ.Rep (fun n ↦ f n r) (g r)) (hx : ∀ i, σ.Rep (fun n ↦ x n i) (a i))
    (p : MvPolynomial ι R) :
    σ.Rep (fun n ↦ eval₂ (f n) (x n) p) (eval₂ g a p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [eval₂_C]
    exact hf r
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X]
    exact hp.mul (hx i)
lemma rep_aeval (hx : ∀ i, σ.Rep (fun n ↦ x n i) (a i)) (p : MvPolynomial ι qbar) :
    σ.Rep (fun n ↦ aeval (x n) p) (aeval a p) :=
  rep_eval₂ (f := fun _ ↦ algebraMap qbar ℂ) (g := algebraMap qbar ℂ)
    σ.rep_qbar hx p
end Scale
end Arith
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.HeightScale ===
section
section
noncomputable section
open Filter Asymptotics Real
namespace OAI.NumberTheory.Transcendence.ExpScale
open Arith
variable {ι K L F : Type*} (s : ExpScale ι)
variable [Field K] [CharZero K] [Field L] [CharZero L]
variable [FunLike F K L] [RingHomClass F K L]
def HeightO (x : ι → K) : Prop :=
  (fun i => height (x i)) =O[↑s.U] s.B
structure OfLight (E : IntermediateField ℚ K) (x : ι → K) : Prop where
  mem : ∀ i, x i ∈ E
  height : s.HeightO x
lemma isBigO_const {V : Type*} [Norm V] (v : V) : (fun _ => v) =O[↑s.U] s.B :=
  .of_bound' ((s.tendsto.eventually (eventually_ge_atTop ‖v‖)).mono fun _ hi =>
    hi.trans (le_abs_self _))
lemma isBigO_smaller {x y : ι → ℝ} (hy : y =O[↑s.U] s.B)
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : x =O[↑s.U] s.B :=
  (isBigO_of_le _ fun i => by
    rw [Real.norm_of_nonneg (hx i)]
    exact (hxy i).trans (le_abs_self _)).trans hy
lemma HeightO.bound {s : ExpScale ι} {x : ι → K} (hx : s.HeightO x) :
    (fun i => Arith.height (x i)) =O[↑s.U] s.B := hx
lemma isBigO_B_iff {V : Type*} [Norm V] {x : ι → V} :
    x =O[↑s.U] s.B ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in s.U, ‖x i‖ ≤ c * s.B i := by
  refine ⟨?_, fun ⟨c, hc, h⟩ => .of_bound c (h.mono fun _ hi =>
    hi.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le))⟩
  intro h
  obtain ⟨c, hc, h⟩ := h.exists_pos
  refine ⟨c, hc, ?_⟩
  filter_upwards [h.bound, s.tendsto.eventually (eventually_ge_atTop 0)] with i hi hi'
  rwa [Real.norm_of_nonneg hi'] at hi
lemma heightO_iff {x : ι → K} :
    s.HeightO x ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in s.U, height (x i) ≤ c * s.B i := by
  simp only [HeightO, isBigO_B_iff, Real.norm_of_nonneg (height_nonneg _)]
lemma heightO_const (a : K) : s.HeightO fun _ => a :=
  s.isBigO_const _
lemma ofLight_const {E : IntermediateField ℚ K} {a : K} (ha : a ∈ E) :
    s.OfLight E fun _ => a :=
  ⟨fun _ => ha, s.heightO_const a⟩
lemma heightO_map (f : F) (x : ι → K) : s.HeightO (fun i => f (x i)) ↔ s.HeightO x := by
  simp only [HeightO, height_map]
lemma ofLight_iff (E : IntermediateField ℚ K) (x : ι → K) :
    s.OfLight E x ↔ ∃ y : ι → E, s.HeightO y ∧ (fun i => (y i : K)) = x := by
  constructor
  · intro h
    exact ⟨fun i => ⟨_, h.mem i⟩, (s.heightO_map E.val _).mp h.height, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i => (y i).2, (s.heightO_map E.val _).mpr hy⟩
section Algebra
variable [Algebra.IsAlgebraic ℚ K] {s}
variable {x y : ι → K}
lemma HeightO.add (hx : s.HeightO x) (hy : s.HeightO y) :
    s.HeightO (fun i => x i + y i) :=
  s.isBigO_smaller ((s.isBigO_const (log 2)).add (hx.bound.add hy.bound))
    (fun _ => height_nonneg _) fun _ => height_add_le _ _
lemma HeightO.mul (hx : s.HeightO x) (hy : s.HeightO y) :
    s.HeightO (fun i => x i * y i) :=
  s.isBigO_smaller (hx.bound.add hy.bound) (fun _ => height_nonneg _) fun _ =>
    height_mul_le _ _
lemma HeightO.neg (hx : s.HeightO x) : s.HeightO (fun i => -x i) := by
  simpa only [HeightO, height_neg]
lemma HeightO.inv (hx : s.HeightO x) : s.HeightO (fun i => (x i)⁻¹) := by
  simpa only [HeightO, height_inv]
lemma affineHeightO {J : Type*} [Fintype J] {x : ι → J → K}
    (hx : ∀ j, s.HeightO fun i => x i j) :
    (fun i => affineHeight (x i)) =O[↑s.U] s.B := by
  refine s.isBigO_smaller (.sum (s := Finset.univ) (fun j _ => (hx j).bound))
    (fun _ => affineHeight_nonneg _) (fun i => ?_)
  simpa only [Finset.sum_apply] using affineHeight_le_sum (x i)
end Algebra
section Light
variable {s} {E : IntermediateField ℚ K} [Algebra.IsAlgebraic ℚ E] {x y : ι → K}
lemma OfLight.add (hx : s.OfLight E x) (hy : s.OfLight E y) :
    s.OfLight E (fun i => x i + y i) := by
  obtain ⟨_, hx', rfl⟩ := (s.ofLight_iff ..).mp hx
  obtain ⟨_, hy', rfl⟩ := (s.ofLight_iff ..).mp hy
  exact (s.ofLight_iff ..).mpr ⟨_, hx'.add hy', rfl⟩
lemma OfLight.mul (hx : s.OfLight E x) (hy : s.OfLight E y) :
    s.OfLight E (fun i => x i * y i) := by
  obtain ⟨_, hx', rfl⟩ := (s.ofLight_iff ..).mp hx
  obtain ⟨_, hy', rfl⟩ := (s.ofLight_iff ..).mp hy
  exact (s.ofLight_iff ..).mpr ⟨_, hx'.mul hy', rfl⟩
lemma OfLight.neg (hx : s.OfLight E x) :
    s.OfLight E (fun i => -x i) := by
  obtain ⟨_, hx', rfl⟩ := (s.ofLight_iff ..).mp hx
  exact (s.ofLight_iff ..).mpr ⟨_, hx'.neg, rfl⟩
lemma OfLight.inv (hx : s.OfLight E x) :
    s.OfLight E (fun i => (x i)⁻¹) := by
  obtain ⟨_, hx', rfl⟩ := (s.ofLight_iff ..).mp hx
  exact (s.ofLight_iff ..).mpr ⟨_, hx'.inv, rfl⟩
lemma OfLight.sub (hx : s.OfLight E x) (hy : s.OfLight E y) :
    s.OfLight E (fun i => x i - y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg
lemma ofLight_sum {J : Type*} {t : Finset J} {x : ι → J → K}
    (hx : ∀ j ∈ t, s.OfLight E fun i => x i j) :
    s.OfLight E fun i => ∑ j ∈ t, x i j := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.ofLight_const (zero_mem E)
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hx j (by simp)).add (ih (fun j' hj' => hx j' (Finset.mem_insert_of_mem hj')))
end Light
variable {s} in
lemma HeightO.mild [NumberField K] (f : K →+* ℂ) {x : ι → K} (hx : s.HeightO x) :
    s.Mild fun i => f (x i) := by
  obtain ⟨c, _, h⟩ := s.heightO_iff.mp hx
  refine ⟨(Module.finrank ℚ K : ℝ) * c, s.big_of_eventually (h.mono fun i hi =>
    (norm_map_le _ _).trans (exp_le_exp.mpr ?_))⟩
  rw [mul_assoc]
  refine mul_le_mul ?_ hi (height_nonneg _) (by positivity)
  rw [← jointDegree_const (ι := Unit)]
  exact_mod_cast jointDegree_le _
variable {s} {E : IntermediateField ℚ ℂ} [NumberField E] {x : ι → ℂ}
lemma OfLight.mild (hx : s.OfLight E x) : s.Mild x := by
  obtain ⟨y, hy, rfl⟩ := (s.ofLight_iff ..).mp hx
  exact hy.mild E.val.toRingHom
lemma OfLight.tiny_iff (hx : s.OfLight E x) :
    s.Tiny x ↔ ∀ᶠ i in s.U, x i = 0 := by
  rw [← not_iff_not, not_tiny_iff_inv, ← Ultrafilter.eventually_not]
  exact and_iff_left hx.inv.mild
end OAI.NumberTheory.Transcendence.ExpScale
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real Polynomial
section Normed
variable {K : Type*} [NormedField K] {P : K[X]} {x : K}
lemma norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) {a : ℝ}
    (h : ∀ i, ‖P.coeff i‖ ≤ a * ‖P.leadingCoeff‖) :
    ‖x‖ ≤ 2 * a := by
  have hl : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have ha : 1 ≤ a := (mul_le_mul_iff_left₀ hl).mp (by
    rw [one_mul]; exact h P.natDegree)
  have hc : ‖x‖ < (P.cauchyBound : ℝ) := hx.norm_lt_cauchyBound hp
  refine hc.le.trans ?_
  rw [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, two_mul]
  refine add_le_add ((div_le_iff₀ hl).mpr ?_) ha
  have hnn := mul_nonneg (zero_le_one.trans ha) hl.le
  exact (NNReal.coe_le_coe (r₂ := ⟨_, hnn⟩)).mpr
    (Finset.sup_le (fun i _ ↦ h i))
private lemma log_norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) (hx0 : x ≠ 0) {a : ℝ}
    (h : ∀ i, P.coeff i ≠ 0 → |log ‖P.coeff i‖| ≤ a) :
    log ‖x‖ ≤ 2 * a + log 2 := by
  rw [log_le_iff_le_exp (norm_pos_iff.mpr hx0), add_comm, exp_add, exp_log (by norm_num)]
  refine norm_root_le hp hx fun i ↦ ?_
  have hl := leadingCoeff_ne_zero.mpr hp
  rw [← exp_log (norm_pos_iff.mpr hl), ← exp_add]
  by_cases hi : P.coeff i = 0
  · simp [hi, (exp_pos _).le]
  · rw [← log_le_iff_le_exp (norm_pos_iff.mpr hi)]
    refine (abs_le.mp (h i hi)).2.trans ?_
    have h' : -a ≤ log ‖P.leadingCoeff‖ := (abs_le.mp (h _ hl)).1
    linarith
lemma abs_log_norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) (hx0 : x ≠ 0) {a : ℝ}
    (h : ∀ i, P.coeff i ≠ 0 → |log ‖P.coeff i‖| ≤ a) :
    |log ‖x‖| ≤ 2 * a + log 2 := by
  refine abs_le.mpr ⟨?_, log_norm_root_le hp hx hx0 h⟩
  rw [neg_le, ← log_inv, ← norm_inv]
  refine log_norm_root_le (mt reverse_eq_zero.mp hp) ?_ (inv_ne_zero hx0) ?_
  · let := invertibleOfNonzero hx0
    rw [← invOf_eq_inv]
    exact (eval₂_reverse_eq_zero_iff (RingHom.id K) x P).mpr hx
  · simp_rw [coeff_reverse]
    exact fun i ↦ h _
end Normed
variable {K ι : Type*} [Field K] {P : K[X]}
lemma abv_root_le (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) {a : ℝ}
    (h : ∀ i, v (P.coeff i) ≤ a * v P.leadingCoeff) :
    v x ≤ a := by
  have hl := v.pos (leadingCoeff_ne_zero.mpr hp)
  have ha : 1 ≤ a := (mul_le_mul_iff_left₀ hl).mp (by
    rw [one_mul]; exact h P.natDegree)
  by_contra! hxgt
  have hxone := ha.trans hxgt.le
  have hxpos := zero_lt_one.trans_le hxone
  have he : v (P.eval x) = v (P.leadingCoeff * x ^ P.natDegree) := by
    rw [eval_eq_sum_range]
    refine hv.apply_sum_eq_of_lt (fun a => (v.map_neg a).symm)
      (k := P.natDegree) (by simp) ?_
    intro i hi hne
    simp only [map_mul, map_pow]
    calc
      _ < (v x * v P.leadingCoeff) * v x ^ i :=
        (mul_lt_mul_iff_left₀ (pow_pos hxpos _)).mpr
          ((h i).trans_lt ((mul_lt_mul_iff_left₀ hl).mpr hxgt))
      _ = v P.leadingCoeff * v x ^ (i + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hxone (by rw [Finset.mem_range] at hi; omega)) hl.le
  rw [show P.eval x = 0 from hx, map_zero, map_mul, map_pow] at he
  exact (mul_pos hl (pow_pos hxpos _)).ne he
lemma Emb.abv_root_le (v : Emb K) (hp : P ≠ 0) {x : K} (hx : P.IsRoot x)
    {a : ℝ} (h : ∀ i, v.abv (P.coeff i) ≤ exp a * v.abv P.leadingCoeff) :
    v.abv x ≤ exp (v.arch (log 2) + a) := by
  unfold Emb.arch
  split
  · rw [exp_add, exp_log (by norm_num), ← v.norm_hom]
    refine norm_root_le (P := P.map v.hom) (by simpa using hp) hx.map (fun i ↦ ?_)
    rw [coeff_map, leadingCoeff_map]
    exact h i
  · rename_i hv
    rw [zero_add]
    exact Arith.abv_root_le _ (v.isNonarchimedean hv) hp hx h
variable [CharZero K]
section Height
open Emb
variable [Algebra.IsAlgebraic ℚ K]
lemma affineHeight_roots_le (hp : P ≠ 0) {x : ι → K} (hx : ∀ i, P.IsRoot (x i)) :
    affineHeight x ≤ log 2 + projectiveHeight P.coeff := by
  have hl := leadingCoeff_ne_zero.mpr hp
  have h := finiteRange_map P.finite_range_coeff (· / P.leadingCoeff)
  rw [← affineHeight_ratios P.finite_range_coeff (i := P.natDegree) hl]
  refine ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add (budget_logsAff h)).aff
    (fun v i ↦ v.abv_root_le hp (hx i) (fun j ↦ ?_))
  rw [← div_le_iff₀ (v.abv.pos hl), ← map_div₀]
  exact v.abv_le_exp_logsAff h j
lemma height_root_le (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) :
    height x ≤ log 2 + projectiveHeight P.coeff :=
  affineHeight_roots_le hp (fun _ ↦ hx)
end Height
open IntermediateField
private lemma via_field (E F : Type*) [Field E] [Field F] [CharZero E] [CharZero F]
    [Algebra E F] : Module.finrank ℚ E * Module.finrank E F = Module.finrank ℚ F :=
  Module.finrank_mul_finrank ℚ E F
lemma exists_numberField_root (E : IntermediateField ℚ K) [NumberField E]
    (h : ∀ i, P.coeff i ∈ E) (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) :
    ∃ F : IntermediateField ℚ K, NumberField F ∧ E ≤ F ∧ x ∈ F ∧
      Module.finrank ℚ F ≤ Module.finrank ℚ E * P.natDegree := by
  obtain ⟨Q, rfl⟩ : ∃ Q : Polynomial E, Q.map (algebraMap E K) = P :=
    (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
      fun i ↦ ⟨⟨_, h i⟩, rfl⟩)
  have hQ : Q ≠ 0 := by simpa using hp
  have hx' : aeval x Q = 0 := by rw [aeval_def, ← eval_map]; exact hx
  have hxalg : IsAlgebraic E x := ⟨Q, hQ, hx'⟩
  let F := E⟮x⟯
  have : FiniteDimensional E F := adjoin.finiteDimensional hxalg.isIntegral
  have : NumberField F := NumberField.of_module_finite E F
  refine ⟨F.restrictScalars ℚ, this,
    fun y hy ↦ F.algebraMap_mem (⟨y, hy⟩ : E), mem_adjoin_simple_self E x, ?_⟩
  change Module.finrank ℚ F ≤ _
  refine (via_field E F).ge.trans ?_
  rw [natDegree_map,
    show Module.finrank E F = _ from adjoin.finrank hxalg.isIntegral]
  exact Nat.mul_le_mul_left _ (natDegree_le_of_dvd (minpoly.dvd _ _ hx') hQ)
lemma root_bounds (hp : P ≠ 0) (h : ∀ i, IsAlgebraic ℚ (P.coeff i))
    {x : K} (hx : P.IsRoot x) :
    IsAlgebraic ℚ x ∧
      (minpoly ℚ x).natDegree ≤ jointDegree P.coeff * P.natDegree ∧
      height x ≤ log 2 + projectiveHeight P.coeff := by
  have hE := jointDegree_pos_iff.mp ((jointDegree_pos_iff_of_finite P.finite_range_coeff).mpr h)
  obtain ⟨F, _, hF, hxF, hd⟩ := exists_numberField_root _ (mem_jointField P.coeff) hp hx
  let y : F := ⟨x, hxF⟩
  have hy := (Algebra.IsAlgebraic.isAlgebraic y).algHom F.val
  refine ⟨hy, ?_, ?_⟩
  · rw [← jointDegree_const_of_isAlgebraic (ι := Unit) (show IsAlgebraic ℚ x from hy)]
    exact (jointDegree_le_of_mem F (fun _ ↦ hxF)).trans hd
  · obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial F, Q.map (algebraMap F K) = P :=
      (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
        fun i ↦ ⟨⟨_, hF (mem_jointField P.coeff i)⟩, rfl⟩)
    have he : Q.IsRoot y := by
      unfold Polynomial.IsRoot
      apply (algebraMap F K).injective
      rw [map_zero, ← eval_map_apply, hQ]
      exact hx
    have hc : P.coeff = fun i ↦ algebraMap F K (Q.coeff i) := by
      rw [← hQ]
      exact funext fun _ ↦ coeff_map ..
    have hQne : Q ≠ 0 := by
      rw [← hQ] at hp
      simpa using hp
    rw [show x = algebraMap F K y from rfl, height_map, hc, projectiveHeight_map]
    exact height_root_le hQne he
lemma minpoly_degree_root_le [Algebra.IsAlgebraic ℚ K] (hp : P ≠ 0)
    {x : K} (hx : P.IsRoot x) :
    (minpoly ℚ x).natDegree ≤ jointDegree P.coeff * P.natDegree :=
  (root_bounds hp (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) hx).2.1
section
variable [Algebra.IsAlgebraic ℚ K]
open Emb
lemma affineHeight_coeff_one : affineHeight (1 : K[X]).coeff = 0 := by
  refine le_antisymm ((budget_arch (le_refl (0 : ℝ))).aff ?_) (affineHeight_nonneg _)
  rintro v (_|n) <;> simp [coeff_one]
lemma affineHeight_coeff_mul_X_sub_C_le (P : K[X]) (x : K) :
    affineHeight (P * (X - C x)).coeff ≤ log 2 + (affineHeight P.coeff + height x) := by
  have hp := P.finite_range_coeff
  have hx := Set.finite_range (fun _ : Unit ↦ x)
  refine ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hp).add (budget_logsAff hx))).aff fun v i ↦ ?_
  rw [mul_sub, coeff_sub, coeff_mul_C]
  refine v.abv_sub_le ?_ (v.abv_mul_le (v.abv_le_exp_logsAff hp i) (v.abv_le_exp_logsAff hx ()))
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, map_zero]
    exact (exp_pos _).le
  | succ j =>
    rw [coeff_mul_X]
    exact (v.abv_le_exp_logsAff hp j).trans
      (exp_le_exp.mpr (le_add_of_nonneg_right (v.logsAff_nonneg hx)))
lemma affineHeight_coeff_prod_X_sub_C_le (s : Multiset K) :
    affineHeight ((s.map (fun x ↦ X - C x)).prod).coeff ≤
      s.card * log 2 + (s.map height).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [affineHeight_coeff_one]
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, mul_comm (X - C x)]
    exact (affineHeight_coeff_mul_X_sub_C_le _ x).trans (by linarith)
lemma affineHeight_coeff_le_of_splits (hs : P.Splits) (hm : P.Monic) :
    affineHeight P.coeff ≤ P.natDegree * log 2 + (P.roots.map height).sum := by
  rw [hs.natDegree_eq_card_roots]
  conv_lhs => rw [hs.eq_prod_roots_of_monic hm]
  exact affineHeight_coeff_prod_X_sub_C_le _
end
lemma affineHeight_coeff_map {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) (P : K[X]) :
    affineHeight (P.map f).coeff = affineHeight P.coeff := by
  rw [show (P.map f).coeff = fun i ↦ f (P.coeff i) from funext (fun _ ↦ coeff_map ..)]
  exact affineHeight_map ..
lemma affineHeight_minpoly_le [Normal ℚ K] (x : K) :
    affineHeight (minpoly ℚ x).coeff ≤
      (minpoly ℚ x).natDegree * (log 2 + height x) := by
  have hx := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  let P := (minpoly ℚ x).map (algebraMap ℚ K)
  have hs : P.Splits := Normal.splits' x
  have he : P.roots.map height = P.roots.map (fun _ ↦ height x) := by
    refine Multiset.map_congr rfl fun y hy ↦ ?_
    obtain ⟨g, hg⟩ := ((isConjRoot_iff_mem_minpoly_aroots hx).mpr hy).exists_algEquiv
    exact (height_map g y).symm.trans (congrArg height hg)
  rw [← affineHeight_coeff_map (algebraMap ℚ K), ← natDegree_map (algebraMap ℚ K)]
  refine (affineHeight_coeff_le_of_splits hs ((minpoly.monic hx).map _)).trans_eq ?_
  change _ = (P.natDegree : ℝ) * _
  rw [he, hs.natDegree_eq_card_roots, mul_add]
  simp
lemma finrank_iSup_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    (s : Finset ι) (f : ι → IntermediateField F L) :
    Module.finrank F ↥(⨆ i ∈ s, f i) ≤ ∏ i ∈ s, Module.finrank F (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have he : ⨆ i ∈ (∅ : Finset ι), f i = ⊥ :=
      bot_unique (iSup₂_le fun i hi ↦ (Finset.notMem_empty i hi).elim)
    rw [he]
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.iSup_insert]
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ih)
lemma jointDegree_le_prod_of_mem {κ : Type*} {x : κ → K} (s : Finset ι)
    (f : ι → IntermediateField ℚ K) (hf : ∀ i ∈ s, NumberField (f i))
    (h : ∀ j, x j ∈ ⨆ i ∈ s, f i) :
    jointDegree x ≤ ∏ i ∈ s, Module.finrank ℚ (f i) := by
  have : NumberField ↥(⨆ i ∈ s, f i) := by
    have : FiniteDimensional ℚ ↥(⨆ i ∈ s, f i) :=
      finiteDimensional_iSup_of_finset' (fun i hi ↦ by have := hf i hi; infer_instance)
    exact NumberField.of_module_finite ℚ _
  exact (jointDegree_le_of_mem _ h).trans (finrank_iSup_le _ _)
variable [Algebra.IsAlgebraic ℚ K]
lemma jointDegree_le_prod [Fintype ι] (x : ι → K) :
    jointDegree x ≤ ∏ i, (minpoly ℚ (x i)).natDegree := by
  simp_rw [← jointDegree_const (ι := Unit), jointDegree_eq]
  refine jointDegree_le_prod_of_mem _ _
    (fun _ _ ↦ numberField_jointField Set.finite_range_const) (fun j ↦ ?_)
  exact (le_iSup₂ (f := fun i _ ↦ jointField (fun _ : Unit ↦ x i))
    j (Finset.mem_univ j)) (mem_jointField _ ())
lemma jointDegree_sigma_le [Fintype ι] {J : ι → Type*} {x : (Σ i, J i) → K}
    (hx : (Set.range x).Finite) :
    jointDegree x ≤ ∏ i, jointDegree (fun j ↦ x ⟨i, j⟩) := by
  refine jointDegree_le_prod_of_mem _ (fun i ↦ jointField (fun j ↦ x ⟨i, j⟩))
    (fun i _ ↦ numberField_jointField (finiteRange_comp hx (Sigma.mk i))) ?_
  rintro ⟨i, j⟩
  exact (le_iSup₂ (f := fun i _ ↦ jointField (fun j ↦ x ⟨i, j⟩))
    i (Finset.mem_univ i)) (mem_jointField _ j)
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Scale.Portable ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Filter Real Asymptotics
namespace Arith
lemma degree_map {K L F : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    [FunLike F K L] [RingHomClass F K L]
    (f : F) (x : K) :
    (minpoly ℚ (f x)).natDegree = (minpoly ℚ x).natDegree :=
  congrArg _ (minpoly.algHom_eq (RingHomClass.toRingHom f).toRatAlgHom
    (RingHomClass.toRingHom f).injective x)
lemma degree_subfield {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (x y : K) {z : K}
    (h : ∀ F : IntermediateField ℚ K, x ∈ F → y ∈ F → z ∈ F) :
    (minpoly ℚ z).natDegree ≤ (minpoly ℚ x).natDegree * (minpoly ℚ y).natDegree := by
  simp only [← jointDegree_const (ι := Unit)]
  refine le_trans ?_ (jointDegree_sumElim_le _ _)
  refine jointDegree_mono (Set.finite_range _) fun _ ↦ h _ ?_ ?_
  · exact mem_jointField (Sum.elim (fun _ : Unit ↦ x) (fun _ : Unit ↦ y)) (.inl ())
  · exact mem_jointField (Sum.elim (fun _ : Unit ↦ x) (fun _ : Unit ↦ y)) (.inr ())
end Arith
namespace ExpScale
open Arith
variable {ι : Type*} (s : ExpScale ι)
structure Portable (x : ι → qbar) : Prop where
  height : s.HeightO x
  degree : ∃ d, ∀ i, (minpoly ℚ (x i)).natDegree ≤ d
lemma portable_const (a : qbar) : s.Portable (fun _ ↦ a) :=
  ⟨s.heightO_const a, _, fun _ ↦ le_rfl⟩
namespace Portable
variable {s} {x y z : ι → qbar}
private lemma binary (hx : s.Portable x) (hy : s.Portable y) (hz : s.HeightO z)
    (h : ∀ i (F : IntermediateField ℚ qbar), x i ∈ F → y i ∈ F → z i ∈ F) :
    s.Portable z := by
  obtain ⟨d, hd⟩ := hx.degree
  obtain ⟨e, he⟩ := hy.degree
  exact ⟨hz, d * e, fun i ↦ (degree_subfield _ _ (h i)).trans (Nat.mul_le_mul (hd i) (he i))⟩
lemma add (hx : s.Portable x) (hy : s.Portable y) : s.Portable (fun i ↦ x i + y i) :=
  hx.binary hy (hx.height.add hy.height) (fun _ _ ↦ add_mem)
lemma mul (hx : s.Portable x) (hy : s.Portable y) : s.Portable (fun i ↦ x i * y i) :=
  hx.binary hy (hx.height.mul hy.height) (fun _ _ ↦ mul_mem)
lemma neg (hx : s.Portable x) : s.Portable (fun i ↦ -x i) :=
  hx.binary hx hx.height.neg (fun _ _ h _ ↦ neg_mem h)
lemma inv (hx : s.Portable x) : s.Portable (fun i ↦ (x i)⁻¹) :=
  hx.binary hx hx.height.inv (fun _ _ h _ ↦ inv_mem h)
lemma map (hx : s.Portable x) (f : qbar →+* qbar) : s.Portable (fun i ↦ f (x i)) :=
  ⟨(s.heightO_map f x).mpr hx.height, by simpa only [degree_map] using hx.degree⟩
lemma mild (hx : s.Portable x) : s.Mild (fun i ↦ (x i : ℂ)) := by
  obtain ⟨d, hd⟩ := hx.degree
  obtain ⟨c, _, hc⟩ := s.heightO_iff.mp hx.height
  refine ⟨d * c, s.big_of_eventually ?_⟩
  filter_upwards [hc] with i hi
  refine (norm_map_le (algebraMap qbar ℂ) (x i)).trans (exp_le_exp.mpr ?_)
  rw [mul_assoc]
  exact mul_le_mul (by exact_mod_cast hd i) hi (height_nonneg _) (by positivity)
end Portable
def portableAlg : Subalgebra qbar (ι → qbar) where
  carrier := {x | s.Portable x}
  algebraMap_mem' := s.portable_const
  add_mem' := Portable.add
  mul_mem' := Portable.mul
lemma mem_portableAlg {x : ι → qbar} : x ∈ s.portableAlg ↔ s.Portable x := Iff.rfl
def portableSpec (i : ι) : s.portableAlg →ₐ[qbar] qbar :=
  (Pi.evalAlgHom _ _ i).comp s.portableAlg.val
lemma portableSpec_portable (x : s.portableAlg) :
    s.Portable (fun i ↦ s.portableSpec i x) := x.2
lemma portableSpec_ext {x y : s.portableAlg}
    (h : ∀ i, s.portableSpec i x = s.portableSpec i y) : x = y :=
  Subtype.ext (funext h)
def portableToMild : s.portableAlg →ₐ[qbar] s.mildRing where
  toFun x := ⟨_, (s.portableSpec_portable x).mild⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl
lemma mildSpec_portable (x : s.portableAlg) (i : ι) :
    s.mildSpec i (s.portableToMild x) = s.portableSpec i x := rfl
lemma portable_bounds_finite {κ : Type*} [Finite κ] (x : κ → s.portableAlg) :
    (∃ d, ∀ i, jointDegree (fun j ↦ s.portableSpec i (x j)) ≤ d) ∧
      (fun i ↦ affineHeight (fun j ↦ s.portableSpec i (x j))) =O[↑s.U] s.B := by
  let := Fintype.ofFinite κ
  refine ⟨?_, affineHeightO (fun j ↦ (s.portableSpec_portable (x j)).height)⟩
  choose d hd using fun j ↦ (s.portableSpec_portable (x j)).degree
  exact ⟨∏ j, d j, fun i ↦ (jointDegree_le_prod _).trans
    (Finset.prod_le_prod' (fun j _ ↦ hd j i))⟩
lemma portable_bounds {κ : Type*} {x : κ → s.portableAlg}
    (hx : (Set.range x).Finite) :
    (∃ d, ∀ i, jointDegree (fun j ↦ s.portableSpec i (x j)) ≤ d) ∧
      (fun i ↦ affineHeight (fun j ↦ s.portableSpec i (x j))) =O[↑s.U] s.B := by
  have := hx.to_subtype
  obtain ⟨⟨d, hd⟩, hh⟩ := s.portable_bounds_finite (fun j : Set.range x ↦ j.1)
  let f := Set.rangeFactorization x
  have hr (i) := Set.finite_range (fun j : Set.range x ↦ s.portableSpec i j.1)
  have e (i : ι) : (fun j ↦ s.portableSpec i (x j)) =
      (fun j : Set.range x ↦ s.portableSpec i j.1) ∘ f := rfl
  simp_rw [e, Function.comp_def]
  exact ⟨⟨d, fun i ↦ (jointDegree_comp_le (hr i) f).trans (hd i)⟩,
    s.isBigO_smaller hh (fun _ ↦ affineHeight_nonneg _)
      (fun i ↦ affineHeight_comp_le (hr i) f)⟩
open Polynomial
lemma portable_root {x : ι → qbar} {p : Polynomial s.portableAlg}
    (hp : p.Monic) (h : ∀ i, (p.map (s.portableSpec i).toRingHom).IsRoot (x i)) :
    s.Portable x := by
  let q (i : ι) := p.map (s.portableSpec i).toRingHom
  have hq (i) : q i ≠ 0 := (hp.map _).ne_zero
  have hc (i) : (q i).coeff = fun j ↦ s.portableSpec i (p.coeff j) :=
    funext fun _ ↦ coeff_map ..
  obtain ⟨⟨d, hd⟩, hh⟩ := s.portable_bounds p.finite_range_coeff
  constructor
  · refine s.isBigO_smaller ((s.isBigO_const (log 2)).add hh)
      (fun _ ↦ height_nonneg _) (fun i ↦ ?_)
    rw [← hc]
    exact (height_root_le (hq i) (h i)).trans
      (add_le_add le_rfl (projectiveHeight_le_affineHeight _))
  · refine ⟨d * p.natDegree, fun i ↦ ?_⟩
    refine (minpoly_degree_root_le (hq i) (h i)).trans ?_
    rw [hc]
    exact Nat.mul_le_mul (hd i) ((hp.natDegree_map _).le)
def Floating (x : ι → ℂ) : Prop :=
  s.HeightO x ∧ ∃ d, ∀ᶠ i in s.U, IsAlgebraic ℚ (x i) ∧ (minpoly ℚ (x i)).natDegree ≤ d
def Moored (x : ι → ℂ) : Prop :=
  s.HeightO x ∧ ∃ F : IntermediateField ℚ ℂ, NumberField F ∧ ∀ᶠ i in s.U, x i ∈ F
variable {s} {x y : ι → ℂ}
lemma HeightO.congr' {K : Type*} [Field K] [CharZero K] {x y : ι → K}
    (hx : s.HeightO x) (h : x =ᶠ[↑s.U] y) : s.HeightO y :=
  hx.bound.congr' (h.fun_comp height) (EventuallyEq.refl _ _)
lemma Floating.congr' (hx : s.Floating x) (h : x =ᶠ[↑s.U] y) : s.Floating y := by
  obtain ⟨hx, d, hd⟩ := hx
  exact ⟨hx.congr' h, d, (hd.and h).mono (fun _ ⟨hx, he⟩ ↦ he ▸ hx)⟩
lemma Moored.congr' (hx : s.Moored x) (h : x =ᶠ[↑s.U] y) : s.Moored y := by
  obtain ⟨hx, F, hF, hd⟩ := hx
  exact ⟨hx.congr' h, F, hF, (hd.and h).mono (fun _ ⟨hx, he⟩ ↦ he ▸ hx)⟩
lemma Portable.floating {x : ι → qbar} (hx : s.Portable x) :
    s.Floating (fun i ↦ (x i : ℂ)) := by
  obtain ⟨d, hd⟩ := hx.degree
  exact ⟨(s.heightO_map qbar.val x).mpr hx.height,
    d, .of_forall fun i ↦ ⟨mem_algebraicClosure_iff.mp (x i).2, (degree_map qbar.val _).le.trans (hd i)⟩⟩
lemma Floating.portable (hx : s.Floating x) :
    ∃ y : ι → qbar, s.Portable y ∧ (fun i ↦ (y i : ℂ)) =ᶠ[↑s.U] x := by
  classical
  obtain ⟨hh, d, hd⟩ := hx
  let y (i) : qbar := if h : IsAlgebraic ℚ (x i) ∧ (minpoly ℚ (x i)).natDegree ≤ d
    then ⟨_, mem_algebraicClosure_iff.mpr h.1⟩ else 0
  have he : (fun i ↦ (y i : ℂ)) =ᶠ[↑s.U] x := hd.mono fun i h ↦ by simp [y, h]
  refine ⟨y, ⟨(s.heightO_map qbar.val y).mp (hh.congr' he.symm),
    max d (minpoly ℚ (0 : qbar)).natDegree, fun i ↦ ?_⟩, he⟩
  unfold y
  split
  · rename_i h
    rw [← degree_map qbar.val]
    exact h.2.trans (le_max_left ..)
  · exact le_max_right ..
lemma Floating.mild (hx : s.Floating x) : s.Mild x :=
  let ⟨_, h, he⟩ := hx.portable
  h.mild.congr' he
namespace Floating
lemma add (hx : s.Floating x) (hy : s.Floating y) : s.Floating (fun i ↦ x i + y i) :=
  let ⟨_, hx, he⟩ := hx.portable
  let ⟨_, hy, he'⟩ := hy.portable
  (hx.add hy).floating.congr' (he.add he')
lemma mul (hx : s.Floating x) (hy : s.Floating y) : s.Floating (fun i ↦ x i * y i) :=
  let ⟨_, hx, he⟩ := hx.portable
  let ⟨_, hy, he'⟩ := hy.portable
  (hx.mul hy).floating.congr' (he.mul he')
lemma neg (hx : s.Floating x) : s.Floating (fun i ↦ -x i) :=
  let ⟨_, hx, he⟩ := hx.portable
  hx.neg.floating.congr' he.neg
lemma inv (hx : s.Floating x) : s.Floating (fun i ↦ (x i)⁻¹) :=
  let ⟨_, hx, he⟩ := hx.portable
  hx.inv.floating.congr' he.inv
lemma map (hx : s.Floating x) (f : ℂ →+* ℂ) : s.Floating (fun i ↦ f (x i)) :=
  let ⟨d, hd⟩ := hx.2
  ⟨(s.heightO_map f x).mpr hx.1, d, hd.mono fun _ h ↦
    ⟨h.1.algHom f.toRatAlgHom, (degree_map f _).le.trans h.2⟩⟩
lemma tiny_iff (hx : s.Floating x) :
    s.Tiny x ↔ ∀ᶠ i in s.U, x i = 0 := by
  rw [← not_iff_not, not_tiny_iff_inv, ← Ultrafilter.eventually_not]
  exact and_iff_left hx.inv.mild
end Floating
lemma OfLight.moored {F : IntermediateField ℚ ℂ} [NumberField F] (hx : s.OfLight F x) :
    s.Moored x :=
  ⟨hx.height, F, inferInstance, .of_forall hx.mem⟩
lemma HeightO.ofLight {F : IntermediateField ℚ ℂ} (hx : s.HeightO x)
    (h : ∀ᶠ i in s.U, x i ∈ F) :
    ∃ y, s.OfLight F y ∧ y =ᶠ[↑s.U] x := by
  classical
  let y (i) := if x i ∈ F then x i else 0
  have he : y =ᶠ[↑s.U] x := h.mono fun _ hi ↦ if_pos hi
  refine ⟨y, ⟨fun i ↦ ?_, hx.congr' he.symm⟩, he⟩
  unfold y
  split
  · assumption
  · exact zero_mem _
lemma moored_const (s : ExpScale ι) (a : qbar) : s.Moored (fun _ ↦ (a : ℂ)) := by
  let F := IntermediateField.adjoin ℚ {(a : ℂ)}
  have : FiniteDimensional ℚ F :=
    IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff'.mp a.2)
  have : NumberField F := NumberField.of_module_finite ℚ _
  exact (s.ofLight_const (E := F) (IntermediateField.mem_adjoin_simple_self ℚ (a : ℂ))).moored
namespace Moored
lemma floating (hx : s.Moored x) : s.Floating x := by
  obtain ⟨hx, F, hF, h⟩ := hx
  refine ⟨hx, Module.finrank ℚ F, h.mono fun i hi ↦ ?_⟩
  have ha := mem_algebraicClosure_iff.mp (nf_le_qbar F hi)
  rw [← jointDegree_const_of_isAlgebraic (ι := Unit) ha]
  exact ⟨ha, jointDegree_le_of_mem F (fun _ ↦ hi)⟩
private lemma binary (hx : s.Moored x) (hy : s.Moored y) {z : ι → ℂ}
    (hz : s.Floating z)
    (h : ∀ i (F : IntermediateField ℚ ℂ), x i ∈ F → y i ∈ F → z i ∈ F) :
    s.Moored z := by
  obtain ⟨F, hF, hx⟩ := hx.2
  obtain ⟨G, hG, hy⟩ := hy.2
  have hf : F ≤ F ⊔ G := le_sup_left
  have hg : G ≤ F ⊔ G := le_sup_right
  exact ⟨hz.1, F ⊔ G, inferInstance, (hx.and hy).mono fun _ hi ↦
    h _ _ (hf hi.1) (hg hi.2)⟩
lemma add (hx : s.Moored x) (hy : s.Moored y) : s.Moored (fun i ↦ x i + y i) :=
  hx.binary hy (hx.floating.add hy.floating) (fun _ _ ↦ add_mem)
lemma mul (hx : s.Moored x) (hy : s.Moored y) : s.Moored (fun i ↦ x i * y i) :=
  hx.binary hy (hx.floating.mul hy.floating) (fun _ _ ↦ mul_mem)
lemma neg (hx : s.Moored x) : s.Moored (fun i ↦ -x i) :=
  hx.binary hx hx.floating.neg (fun _ _ h _ ↦ neg_mem h)
lemma inv (hx : s.Moored x) : s.Moored (fun i ↦ (x i)⁻¹) :=
  hx.binary hx hx.floating.inv (fun _ _ h _ ↦ inv_mem h)
lemma map (hx : s.Moored x) (f : ℂ →+* ℂ) : s.Moored (fun i ↦ f (x i)) :=
  let ⟨F, _hF, h⟩ := hx.2
  ⟨(s.heightO_map f _).mpr hx.1, F.map f.toRatAlgHom, inferInstance,
    h.mono fun _ hi ↦ ⟨_, hi, rfl⟩⟩
end Moored
end ExpScale
namespace Arith
variable (u : Ultrafilter ℕ) {h : ℕ → ℕ} (t : Tendsto h u atTop) {x : ℕ → ℂ}
lemma floating_natScale :
    (natScale u t).Floating x ↔ ScaleLight' h u x := by
  rw [ExpScale.Floating, ExpScale.heightO_iff]
  constructor
  · rintro ⟨⟨c, hc, h⟩, d, hd⟩
    exact ⟨d, c, hc, (hd.and h).mono (fun _ ⟨⟨ha, hd⟩, hh⟩ ↦ ⟨ha, hd, hh⟩)⟩
  · rintro ⟨d, c, hc, h⟩
    exact ⟨⟨c, hc, h.mono fun _ h ↦ h.2.2⟩, d, h.mono fun _ h ↦ ⟨h.1, h.2.1⟩⟩
lemma moored_natScale :
    (natScale u t).Moored x ↔ ScaleLight h u x := by
  rw [ExpScale.Moored, ExpScale.heightO_iff]
  constructor
  · rintro ⟨⟨c, hc, h⟩, F, hF, hd⟩
    exact ⟨F, hF, c, hc, hd.and h⟩
  · rintro ⟨F, hF, c, hc, h⟩
    exact ⟨⟨c, hc, h.mono fun _ h ↦ h.2⟩, F, hF, h.mono fun _ h ↦ h.1⟩
end Arith
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real NumberField
variable {ι : Type*}
private theorem logHeight_intCast {F : Type*} [Field F] [NumberField F]
    (x : ι → ℤ) (i : ι) (hi : x i = 1) :
    Height.logHeight (fun j => (x j : F)) =
      Module.finrank ℚ F * log (⨆ j, ‖x j‖) := by
  have hx : (fun j => (x j : F)) ≠ 0 := by intro h; simpa [hi] using congrFun h i
  have : Nonempty ι := ⟨i⟩
  have hna (v : FinitePlace F) : (⨆ j, v (x j : F)) = 1 := by
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have hb (j : ι) : v (x j : F) ≤ 1 := hv.apply_intCast_le_one
    refine le_antisymm (ciSup_le hb) ?_
    have H : BddAbove (Set.range (fun j => v (x j : F))) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact hb j⟩
    simpa [hi] using le_ciSup H i
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rw [finprod_eq_one_of_forall_eq_one hna, mul_one]
  simp only [InfinitePlace.map_intCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, Real.log_pow]
variable (K : Type*) [Field K] [CharZero K]
private lemma adjoin_intCast (x : ι → ℤ) :
    IntermediateField.adjoin ℚ (Set.range fun j => (x j : K)) = ⊥ := by
  rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact IntermediateField.intCast_mem _ _
theorem jointDegree_intCast (x : ι → ℤ) : jointDegree (fun j => (x j : K)) = 1 := by
  rw [jointDegree, adjoin_intCast, IntermediateField.finrank_bot]
theorem projectiveHeight_intCast_of_one {x : ι → ℤ} (hx : (Set.range x).Finite)
    (i : ι) (hi : x i = 1) :
    projectiveHeight (fun j => (x j : K)) = log (⨆ j, ‖x j‖) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun j => (x j : K))
  have fd : FiniteDimensional ℚ F := by unfold F; rw [adjoin_intCast]; infer_instance
  have : NumberField F := @NumberField.mk _ _ _ fd
  rw [projectiveHeight]
  have hx' : (Set.range fun j => (x j : K)).Finite := by
    simpa [← Set.range_comp] using! hx.image (Int.cast : ℤ → K)
  rw [dif_pos ⟨hx', this⟩, jointDegree_intCast]
  change Height.logHeight (fun j => (x j : F)) / _ = _
  have hf : Module.finrank ℚ F = 1 := jointDegree_intCast K x
  rw [logHeight_intCast x i hi, hf, Nat.cast_one, div_one, one_mul]
theorem affineHeight_intCast {x : ι → ℤ} (hx : (Set.range x).Finite) :
    affineHeight (fun i => (x i : K)) = log (max 1 (⨆ i, ‖x i‖)) := by
  let y (i : Option ι) := i.elim 1 x
  have hy : (Set.range y).Finite :=
    (hx.insert 1).subset (by rintro _ ⟨(_|i), rfl⟩; exact .inl rfl; exact .inr ⟨_, rfl⟩)
  rw [affineHeight, show (fun i : Option ι => i.elim 1 (fun j => (x j : K))) =
    (fun i => (y i : K)) by ext (_|i) <;> simp [y]]
  rw [projectiveHeight_intCast_of_one K hy none rfl]
  congr 1
  have hx' : BddAbove (Set.range fun i => ‖x i‖) := by
    simpa only [← Set.range_comp] using! (hx.image norm).bddAbove
  have hy' : BddAbove (Set.range fun i => ‖y i‖) := by
    simpa only [← Set.range_comp] using! (hy.image norm).bddAbove
  have h1 : (1 : ℝ) ≤ ⨆ i, ‖y i‖ := by simpa [y] using le_ciSup hy' none
  refine le_antisymm (ciSup_le ?_)
    (max_le h1 (Real.iSup_le (fun i => le_ciSup hy' (some i)) (zero_le_one.trans h1)))
  rintro (_|i)
  · simp [y]
  exact (le_ciSup hx' i).trans (le_max_right ..)
theorem affineHeight_intCast_le {x : ι → ℤ} {H : ℝ} (hH : 0 ≤ H)
    (hx : ∀ i, ‖x i‖ ≤ exp H) : affineHeight (fun i => (x i : K)) ≤ H := by
  have hf : (Set.range x).Finite :=
    (isCompact_closedBall (0 : ℤ) (exp H)).finite_of_discrete.subset (by
      rintro _ ⟨i, rfl⟩; simpa using hx i)
  rw [affineHeight_intCast K hf, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hH) (Real.iSup_le hx (exp_pos _).le)
theorem height_intCast (x : ℤ) :
    height (x : K) = log (max 1 ‖x‖) := by
  simpa [height] using affineHeight_intCast K (Set.finite_range (fun _ : Unit => x))
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Scale.Light ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scale
open Real Filter
variable (σ : Scale) {x y : ℕ → ℂ}
lemma floating_iff : σ.s.Floating x ↔ σ.Light' x := floating_natScale ..
lemma moored_iff : σ.s.Moored x ↔ σ.Light x := moored_natScale ..
lemma light_qbar (a : qbar) : σ.Light (fun _ ↦ a) :=
  σ.moored_iff.mp (σ.s.moored_const a)
lemma light_zero : σ.Light (fun _ ↦ 0) := σ.light_qbar 0
lemma light_one : σ.Light (fun _ ↦ 1) := σ.light_qbar 1
variable {σ}
lemma Light'.floating (hx : σ.Light' x) : σ.s.Floating x := σ.floating_iff.mpr hx
lemma Light.moored (hx : σ.Light x) : σ.s.Moored x := σ.moored_iff.mpr hx
lemma Light.light' (hx : σ.Light x) : σ.Light' x := σ.floating_iff.mp hx.moored.floating
lemma Light'.moderate (hx : σ.Light' x) : σ.Moderate x := σ.mild_iff.mp hx.floating.mild
lemma Light.moderate (hx : σ.Light x) : σ.Moderate x := hx.light'.moderate
namespace Light
lemma height (hx : σ.Light x) : σ.s.HeightO x := hx.moored.1
lemma add (hx : σ.Light x) (hy : σ.Light y) : σ.Light (fun i ↦ x i + y i) :=
  σ.moored_iff.mp (hx.moored.add hy.moored)
lemma mul (hx : σ.Light x) (hy : σ.Light y) : σ.Light (fun i ↦ x i * y i) :=
  σ.moored_iff.mp (hx.moored.mul hy.moored)
lemma neg (hx : σ.Light x) : σ.Light (fun i ↦ -x i) :=
  σ.moored_iff.mp hx.moored.neg
lemma sub (hx : σ.Light x) (hy : σ.Light y) : σ.Light (fun i ↦ x i - y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg
lemma inv (hx : σ.Light x) : σ.Light (fun i ↦ (x i)⁻¹) :=
  σ.moored_iff.mp hx.moored.inv
lemma map (hx : σ.Light x) (f : ℂ →+* ℂ) : σ.Light (fun i ↦ f (x i)) :=
  σ.moored_iff.mp (hx.moored.map f)
lemma star (hx : σ.Light x) : σ.Light (fun i ↦ star (x i)) :=
  hx.map (starRingEnd ℂ)
lemma congr' (hx : σ.Light x) (h : x =ᶠ[↑σ.ultra] y) : σ.Light y :=
  σ.moored_iff.mp (hx.moored.congr' h)
end Light
namespace Light'
lemma height (hx : σ.Light' x) : σ.s.HeightO x := hx.floating.1
lemma add (hx : σ.Light' x) (hy : σ.Light' y) : σ.Light' (fun i ↦ x i + y i) :=
  σ.floating_iff.mp (hx.floating.add hy.floating)
lemma mul (hx : σ.Light' x) (hy : σ.Light' y) : σ.Light' (fun i ↦ x i * y i) :=
  σ.floating_iff.mp (hx.floating.mul hy.floating)
lemma neg (hx : σ.Light' x) : σ.Light' (fun i ↦ -x i) :=
  σ.floating_iff.mp hx.floating.neg
lemma sub (hx : σ.Light' x) (hy : σ.Light' y) : σ.Light' (fun i ↦ x i - y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg
lemma inv (hx : σ.Light' x) : σ.Light' (fun i ↦ (x i)⁻¹) :=
  σ.floating_iff.mp hx.floating.inv
lemma map (hx : σ.Light' x) (f : ℂ →+* ℂ) : σ.Light' (fun i ↦ f (x i)) :=
  σ.floating_iff.mp (hx.floating.map f)
lemma star (hx : σ.Light' x) : σ.Light' (fun i ↦ star (x i)) :=
  hx.map (starRingEnd ℂ)
lemma congr' (hx : σ.Light' x) (h : x =ᶠ[↑σ.ultra] y) : σ.Light' y :=
  σ.floating_iff.mp (hx.floating.congr' h)
end Light'
variable {a b : ℂ}
lemma Light'.negligible_iff (hx : σ.Light' x) :
    σ.Negligible x ↔ ∀ᶠ i in σ.ultra, x i = 0 :=
  σ.tiny_iff.symm.trans hx.floating.tiny_iff
lemma Rep.eq_light' (hx : σ.Rep x a) (hy : σ.Rep y b)
    (hx' : σ.Light' x) (hy' : σ.Light' y) :
    a = b ↔ x =ᶠ[↑σ.ultra] y := by
  rw [hx.eq_iff hy, (hx'.sub hy').negligible_iff]
  simp only [sub_eq_zero]
  rfl
lemma Rep.eq_light (hx : σ.Rep x a) (hy : σ.Rep y b)
    (hx' : σ.Light x) (hy' : σ.Light y) :
    a = b ↔ x =ᶠ[↑σ.ultra] y :=
  hx.eq_light' hy hx'.light' hy'.light'
lemma mem_S : a ∈ σ.S ↔ ∃ x, σ.Light x ∧ σ.Rep x a :=
  σ.S_spec _
lemma mem_S' : a ∈ σ.S' ↔ ∃ x, σ.Light' x ∧ σ.Rep x a :=
  σ.S'_spec _
lemma S_le (σ : Scale) : σ.S ≤ σ.S' := by
  intro a ha
  obtain ⟨x, hx, hxa⟩ := mem_S.mp ha
  exact mem_S'.mpr ⟨_, hx.light', hxa⟩
lemma conj_mem_S (h : a ∈ σ.S) : σ.conj a ∈ σ.S :=
  let ⟨_, hx, hxa⟩ := mem_S.mp h
  mem_S.mpr ⟨_, hx.star, hxa.star⟩
lemma conj_mem_S' (h : a ∈ σ.S') : σ.conj a ∈ σ.S' :=
  let ⟨_, hx, hxa⟩ := mem_S'.mp h
  mem_S'.mpr ⟨_, hx.star, hxa.star⟩
variable (σ)
lemma light'_portable (x : σ.s.portableAlg) :
    σ.Light' (fun i ↦ σ.s.portableSpec i x) :=
  σ.floating_iff.mp (σ.s.portableSpec_portable x).floating
def portableResidue : σ.s.portableAlg →ₐ[qbar] σ.S' :=
  (σ.residue.comp σ.s.portableToMild).codRestrict σ.S'.toSubalgebra fun x ↦
    mem_S'.mpr ⟨_, σ.light'_portable x, σ.rep_residue (σ.s.portableToMild x)⟩
lemma rep_portable (x : σ.s.portableAlg) :
    σ.Rep (fun i ↦ σ.s.portableSpec i x) (σ.portableResidue x) :=
  σ.rep_residue (σ.s.portableToMild x)
lemma portable_surjective : Function.Surjective σ.portableResidue := by
  intro a
  obtain ⟨x, hx, hxa⟩ := mem_S'.mp a.2
  obtain ⟨y, hy, he⟩ := hx.floating.portable
  exact ⟨⟨y, hy⟩, Subtype.ext ((σ.rep_portable ⟨y, hy⟩).eq_of_eq hxa he)⟩
lemma portable_zero (x : σ.s.portableAlg) :
    σ.portableResidue x = 0 ↔ ∀ᶠ i in σ.ultra, σ.s.portableSpec i x = 0 := by
  rw [Subtype.ext_iff, IntermediateField.coe_zero, (σ.rep_portable x).eq_zero,
    (σ.light'_portable x).negligible_iff]
  simp
variable (K : IntermediateField ℚ ℂ)
def Sover : IntermediateField ℚ ℂ where
  carrier := {a | ∃ x, σ.Light x ∧ σ.Rep x a ∧ ∀ᶠ i in σ.ultra, x i ∈ K}
  add_mem' := by
    rintro _ _ ⟨x, hx, hxa, h⟩ ⟨y, hy, hyb, h'⟩
    exact ⟨_, hx.add hy, hxa.add hyb, (h.and h').mono fun _ hi ↦ add_mem hi.1 hi.2⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, hxa, h⟩ ⟨y, hy, hyb, h'⟩
    exact ⟨_, hx.mul hy, hxa.mul hyb, (h.and h').mono fun _ hi ↦ mul_mem hi.1 hi.2⟩
  inv_mem' := by
    rintro _ ⟨x, hx, hxa, h⟩
    exact ⟨_, hx.inv, hxa.inv' hx.inv.moderate, h.mono fun _ ↦ inv_mem⟩
  algebraMap_mem' r :=
    ⟨_, σ.light_qbar ⟨_, qbar.algebraMap_mem r⟩, σ.rep_qbar _, .of_forall fun _ ↦ K.algebraMap_mem r⟩
variable {σ K}
lemma mem_Sover :
    a ∈ σ.Sover K ↔ ∃ x, σ.Light x ∧ σ.Rep x a ∧ ∀ᶠ i in σ.ultra, x i ∈ K :=
  Iff.rfl
lemma Sover_subset (h : a ∈ σ.Sover K) : a ∈ σ.S :=
  let ⟨_, hx, hxa, _⟩ := mem_Sover.mp h
  mem_S.mpr ⟨_, hx, hxa⟩
lemma Sover_mono (σ : Scale) : Monotone σ.Sover :=
  fun _ _ h _ ha ↦
    let ⟨_, hx, hxa, hK⟩ := mem_Sover.mp ha
    mem_Sover.mpr ⟨_, hx, hxa, hK.mono fun _ ha ↦ h ha⟩
lemma S_over (h : a ∈ σ.S) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ a ∈ σ.Sover K :=
  let ⟨_, hx, hxa⟩ := mem_S.mp h
  let ⟨K, hK, h⟩ := hx.moored.2
  ⟨K, hK, mem_Sover.mpr ⟨_, hx, hxa, h⟩⟩
lemma finite_over {t : Set ℂ} (ht : t.Finite) (h : ∀ a ∈ t, a ∈ σ.S) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ ∀ a ∈ t, a ∈ σ.Sover K := by
  induction t, ht using Set.Finite.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp⟩
  | @insert a t _ _ ih =>
    obtain ⟨K, _, hK⟩ := ih fun b hb ↦ h b (Set.mem_insert_of_mem a hb)
    obtain ⟨L, _, hL⟩ := S_over (h a (Set.mem_insert a t))
    refine ⟨K ⊔ L, inferInstance, ?_⟩
    rintro b (rfl | hb)
    · exact σ.Sover_mono le_sup_right hL
    · exact σ.Sover_mono le_sup_left (hK b hb)
lemma Rep.mem_Sover_iff (hx : σ.Rep x a) (hx' : σ.Light x) :
    a ∈ σ.Sover K ↔ ∀ᶠ i in σ.ultra, x i ∈ K := by
  refine ⟨?_, fun h ↦ mem_Sover.mpr ⟨_, hx', hx, h⟩⟩
  intro h
  obtain ⟨y, hy', hy, h⟩ := mem_Sover.mp h
  filter_upwards [h, (hx.eq_light hy hx' hy').mp rfl] with i hi he
  rwa [he]
lemma light_ofLight [NumberField K] (hx : σ.s.OfLight K x) : σ.Light x :=
  σ.moored_iff.mp hx.moored
lemma mem_Sover_ofLight [NumberField K] :
    a ∈ σ.Sover K ↔ ∃ x, σ.s.OfLight K x ∧ σ.Rep x a := by
  constructor
  · intro h
    obtain ⟨x, hx, hxa, h⟩ := mem_Sover.mp h
    obtain ⟨y, hy, he⟩ := hx.height.ofLight h
    exact ⟨_, hy, hxa.congr' he.symm⟩
  · rintro ⟨x, hx, hxa⟩
    exact mem_Sover.mpr ⟨_, light_ofLight hx, hxa, .of_forall hx.mem⟩
lemma ι_mem_Sover (σ : Scale) [NumberField K] (ha : a ∈ K) : σ.ι a ∈ σ.Sover K :=
  mem_Sover_ofLight.mpr ⟨_, σ.s.ofLight_const ha, σ.rep_const a⟩
variable (σ K)
lemma light_floor (t : ℝ) : σ.Light (fun i ↦ (⌊t * σ.h i⌋ : ℂ)) := by
  refine ⟨⊥, inferInstance, |t| + 1, by positivity, .of_forall fun i ↦ ⟨intCast_mem _ _, ?_⟩⟩
  rw [height_intCast, log_le_iff_le_exp (by positivity), Int.norm_eq_abs]
  refine le_trans (max_le (by simp only [le_add_iff_nonneg_left]; positivity) ?_)
    (add_one_le_exp _)
  have h : |t * σ.h i| = |t| * σ.h i := by simp
  rw [abs_le]
  constructor
  · linarith [Int.lt_floor_add_one (t * σ.h i), neg_le_abs (t * σ.h i)]
  · linarith [Int.floor_le (t * σ.h i), le_abs_self (t * σ.h i)]
instance : Uncountable (σ.Sover K) := by
  let f (t : ℝ) : σ.Sover K := ⟨_, mem_Sover.mpr
    ⟨_, σ.light_floor t, (σ.light_floor t).moderate.rep, .of_forall fun _ ↦ intCast_mem _ _⟩⟩
  suffices ∀ x y : ℝ, f x = f y → x ≤ y from
    Function.Injective.uncountable (f := f)
      fun x y h ↦ le_antisymm (this x y h) (this y x h.symm)
  intro x y h
  have he := ((σ.light_floor x).moderate.rep.eq_light (σ.light_floor y).moderate.rep
    (σ.light_floor x) (σ.light_floor y)).mp (congrArg Subtype.val h)
  by_contra! hlt
  have hl : ∀ᶠ i in σ.ultra, 1 ≤ (x - y) * σ.h i :=
    (σ.s.tendsto.const_mul_atTop (sub_pos.mpr hlt)).eventually (eventually_ge_atTop 1)
  obtain ⟨i, hi, hl⟩ := (he.and hl).exists
  have hx := Int.lt_floor_add_one (x * σ.h i)
  rw [Int.cast_injective hi] at hx
  linarith [Int.floor_le (y * σ.h i)]
instance : Uncountable σ.S :=
  Function.Injective.uncountable (f := fun x : σ.Sover ⊥ ↦
    (⟨x, Sover_subset x.2⟩ : σ.S)) fun _ _ h ↦ Subtype.ext (congrArg (fun y : σ.S ↦ y.1) h)
instance : Uncountable σ.S' :=
  (IntermediateField.inclusion σ.S_le).injective.uncountable
end OAI.NumberTheory.Transcendence.Arith.Scale
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.PBC.Kummer ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Deep.PBC
open Finset Polynomial
structure Kummer (p : ℕ) (R : Type*) [CommRing R] where
  ζ : R
  root : ∑ i ∈ range p, ζ ^ i = 0
theorem _root_.OAI.NumberTheory.Transcendence.Deep.PBC.Kummer.ext_iff.{_su0} {p : ℕ} {R : Type _su0} {inst : CommRing.{_su0} R} {x y : OAI.NumberTheory.Transcendence.Deep.PBC.Kummer.{_su0} p R} : Eq.{_su0 + 1} x y ↔ Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.Deep.PBC.Kummer.ζ.{_su0} x) (OAI.NumberTheory.Transcendence.Deep.PBC.Kummer.ζ.{_su0} y) := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.Deep.PBC.Kummer.ext.{_su0} {p : ℕ} {R : Type _su0} {inst : CommRing.{_su0} R} {x y : OAI.NumberTheory.Transcendence.Deep.PBC.Kummer.{_su0} p R} : Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.Deep.PBC.Kummer.ζ.{_su0} x) (OAI.NumberTheory.Transcendence.Deep.PBC.Kummer.ζ.{_su0} y) → Eq.{_su0 + 1} x y := by cases x; cases y; intros; simp_all
namespace Kummer
variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]
variable (K : Kummer p R)
def map (f : R →+* S) : Kummer p S :=
  ⟨f K.ζ, by simpa using congrArg f K.root⟩
@[simp] theorem ζ_map (f : R →+* S) : (K.map f).ζ = f K.ζ := rfl
theorem ζ_pow : K.ζ ^ p = 1 := by
  rw [← sub_eq_zero, ← mul_geom_sum, K.root, mul_zero]
theorem isUnit_ζ [NeZero p] : IsUnit K.ζ :=
  (isUnit_pow_iff (NeZero.ne p)).mp (K.ζ_pow ▸ isUnit_one)
def L : R := K.ζ - 1
theorem map_L (f : R →+* S) : f K.L = (K.map f).L := by simp [L]
def dir (x : R) : R := 1 + K.L * x
@[simp] theorem dir_zero : K.dir 0 = 1 := by simp [dir]
@[simp] theorem dir_one : K.dir 1 = K.ζ := by simp [dir, L]
theorem map_dir (f : R →+* S) (x : R) :
    f (K.dir x) = (K.map f).dir (f x) := by simp [dir, map_L]
def op (x y : R) : R := x + K.dir x * y
@[simp] theorem zero_op (x : R) : K.op 0 x = x := by simp [op]
@[simp] theorem op_zero (x : R) : K.op x 0 = x := by simp [op]
theorem dir_op (x y : R) : K.dir (K.op x y) = K.dir x * K.dir y := by
  unfold op dir
  ring
theorem op_comm (x y : R) : K.op x y = K.op y x := by
  unfold op dir
  ring
theorem op_assoc (x y z : R) : K.op (K.op x y) z = K.op x (K.op y z) := by
  unfold op dir
  ring
theorem cancel {x : R} (hx : IsUnit (K.dir x)) : Function.Injective (K.op x) :=
  fun _ _ eq => hx.mul_left_cancel (add_left_cancel eq)
theorem op_surjective {x : R} (hx : IsUnit (K.dir x)) : Function.Surjective (K.op x) := by
  intro y
  obtain ⟨z, hz⟩ := (hx.dvd : K.dir x ∣ y - x)
  exact ⟨z, by rw [op, ← hz, add_sub_cancel]⟩
theorem map_op (f : R →+* S) (x y : R) :
    f (K.op x y) = (K.map f).op (f x) (f y) := by simp [op, map_dir]
def step (n : ℕ) : R := ∑ i ∈ range n, K.ζ ^ i
@[simp] theorem dir_step (n : ℕ) : K.dir (K.step n) = K.ζ ^ n := by
  rw [dir, L, step, mul_geom_sum, add_sub_cancel]
theorem step_add (m n : ℕ) : K.step (m + n) = K.op (K.step m) (K.step n) := by
  rw [op, dir_step]
  simp [step, sum_range_add, pow_add, mul_sum]
def e (i : ZMod p) : R := K.step i.val
theorem map_e (f : R →+* S) (i : ZMod p) : f (K.e i) = (K.map f).e i := by
  simp [e, step]
theorem e_natCast (n : ℕ) : K.e n = K.step n := by
  have per : Function.Periodic K.step p := by
    intro m
    rw [step_add, show K.step p = 0 from K.root, op_zero]
  rw [e, ZMod.val_natCast, per.map_mod_nat]
@[simp] theorem e_zero : K.e 0 = 0 := by simp [e, step]
@[simp] theorem e_one : K.e 1 = 1 := by simpa [step] using K.e_natCast 1
theorem dir_e_pow (i : ZMod p) : K.dir (K.e i) ^ p = 1 := by
  rw [e, dir_step, pow_right_comm, ζ_pow, one_pow]
theorem isUnit_dir_e [NeZero p] (i : ZMod p) : IsUnit (K.dir (K.e i)) := by
  rw [e, dir_step]
  exact K.isUnit_ζ.pow _
theorem e_add [NeZero p] (i j : ZMod p) : K.e (i + j) = K.op (K.e i) (K.e j) := by
  rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j,
    ← Nat.cast_add, e_natCast, e_natCast, e_natCast, step_add]
theorem dvd_e_mul [NeZero p] (i j : ZMod p) : K.e i ∣ K.e (i * j) := by
  rw [← ZMod.natCast_zmod_val j]
  induction j.val with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, e_add, op]
    exact dvd_add ih (dvd_mul_left ..)
variable [Fact p.Prime]
theorem isUnit_e {i : ZMod p} (hi : i ≠ 0) : IsUnit (K.e i) := by
  rw [isUnit_iff_dvd_one]
  simpa only [mul_inv_cancel₀ hi, e_one] using K.dvd_e_mul i i⁻¹
theorem isUnit_e_sub {i j : ZMod p} (hne : i ≠ j) : IsUnit (K.e i - K.e j) := by
  rw [← add_sub_cancel j i, e_add, op, add_sub_cancel_left]
  exact (K.isUnit_dir_e j).mul (K.isUnit_e (sub_ne_zero.mpr hne))
theorem e_injective [Nontrivial R] : Function.Injective K.e := by
  intro i j h
  by_contra ne
  exact (K.isUnit_e_sub ne).ne_zero (sub_eq_zero.mpr h)
def poly : R[X] := ∏ i, (X - C (K.e i))
theorem monic : K.poly.Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
@[simp] theorem natDegree_poly [Nontrivial R] : K.poly.natDegree = p := by
  rw [poly, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp [ZMod.card]
theorem map_poly (f : R →+* S) : K.poly.map f = (K.map f).poly := by
  simp [poly, Polynomial.map_prod]
  simp only [map_e]
def P (x : R) : R := K.poly.eval x
theorem P_eq (x : R) : K.P x = ∏ i, (x - K.e i) := by simp [P, poly, eval_prod]
theorem map_P (f : R →+* S) (x : R) : f (K.P x) = (K.map f).P (f x) := by
  simp [P_eq, map_e]
@[simp] theorem P_e (i : ZMod p) : K.P (K.e i) = 0 := by
  rw [P_eq]
  exact prod_eq_zero (mem_univ i) (sub_self _)
@[simp] theorem P_zero : K.P 0 = 0 := by simpa using K.P_e 0
@[simp] theorem P_one : K.P 1 = 0 := by simpa using K.P_e 1
theorem P_eq_zero_iff [NoZeroDivisors R] (x : R) :
    K.P x = 0 ↔ ∃ i, x = K.e i := by
  nontriviality R
  simp [P_eq, prod_eq_zero_iff, sub_eq_zero]
theorem isUnit_coeff_one : IsUnit (K.poly.coeff 1) := by
  classical
  rw [poly, ← mul_prod_erase _ _ (mem_univ 0), e_zero, map_zero, sub_zero,
    coeff_X_mul _ 0, coeff_zero_eq_eval_zero, eval_prod, IsUnit.prod_iff]
  intro i hi
  rw [eval_sub, eval_X, eval_C, zero_sub]
  exact (K.isUnit_e (mem_erase.mp hi).1).neg
theorem poly_dvd {q : R[X]} (hq : ∀ i, q.eval (K.e i) = 0) : K.poly ∣ q :=
  Fintype.prod_dvd_of_coprime
    (fun _ _ hne => isCoprime_X_sub_C_of_isUnit_sub (K.isUnit_e_sub hne))
    (fun i => dvd_iff_isRoot.mpr (hq i))
theorem eq_of_eval_e_zero {q : R[X]} (hq : ∀ i, q.eval (K.e i) = 0)
    (hd : q.natDegree ≤ p) : q = C (q.coeff p) * K.poly := by
  nontriviality R
  have eqn := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le K.monic
    (K.poly_dvd hq) (by simpa using hd)
  have : q.coeff p = q.leadingCoeff := by
    calc
      _ = (C q.leadingCoeff * K.poly).coeff p := congrArg (fun f => f.coeff p) eqn
      _ = _ := by
        rw [coeff_C_mul, show K.poly.coeff p = 1 by simpa using K.monic.coeff_natDegree,
          mul_one]
  rwa [this]
private theorem interpolation (m : R) (b : ZMod p → R) (y : R)
    (h : ∀ j, ∏ i, (m * K.e j + b i) = y) (x : R) :
    ∏ i, (m * x + b i) = y + m ^ p * K.P x := by
  let l i : R[X] := C m * X + C (b i)
  let q := (∏ i, l i) - C y
  have he (z : R) : q.eval z = (∏ i, (m * z + b i)) - y := by
    simp [q, l, eval_prod]
  have hd : q.natDegree ≤ p := by
    refine (natDegree_sub_le ..).trans (max_le ?_ (by simp))
    calc
      _ ≤ ∑ i, (l i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i : ZMod p, 1 := sum_le_sum (fun _ _ => natDegree_linear_le)
      _ = _ := by simp [ZMod.card]
  have hc : q.coeff p = m ^ p := by
    rw [coeff_sub, coeff_C, if_neg (NeZero.ne p), sub_zero]
    simpa [l, coeff_C_mul_X, coeff_C, ZMod.card] using
      coeff_prod_of_natDegree_le univ l 1 (fun _ _ => natDegree_linear_le)
  rw [← sub_eq_iff_eq_add', ← he, K.eq_of_eval_e_zero (fun i => by rw [he, h, sub_self]) hd,
    hc, eval_mul, eval_C, P]
theorem dir_pow (x : R) : K.dir x ^ p = 1 + K.L ^ p * K.P x := by
  have aux (z : R) : ∏ _ : ZMod p, (K.L * z + 1) = K.dir z ^ p := by
    simp [ZMod.card, dir, add_comm]
  simpa only [aux] using K.interpolation K.L (fun _ => 1) 1
    (fun j => by rw [aux, dir_e_pow]) x
private theorem translation (x y : R)
    (h : ∀ i, K.P (K.op x (K.e i)) = y) (z : R) :
    K.P (K.op x z) = y + K.dir x ^ p * K.P z := by
  have aux (w : R) :
      ∏ i, (K.dir x * w + (x - K.e i)) = K.P (K.op x w) := by
    rw [P_eq, op]
    simp only [← add_sub_assoc, add_comm x]
  simpa only [aux] using K.interpolation (K.dir x) (fun i => x - K.e i) y
    (fun i => by rw [aux, h]) z
@[simp] theorem P_op_e (x : R) (i : ZMod p) : K.P (K.op x (K.e i)) = K.P x := by
  rw [op_comm, K.translation _ 0 (fun j => by rw [← e_add, P_e]),
    dir_e_pow, one_mul, zero_add]
theorem P_op (x y : R) : K.P (K.op x y) = K.P x + K.dir x ^ p * K.P y :=
  K.translation x _ (K.P_op_e x) y
theorem isUnit_dir_iff (x : R) : IsUnit (K.dir x) ↔ IsUnit (1 + K.L ^ p * K.P x) := by
  rw [← dir_pow, isUnit_pow_iff (NeZero.ne p)]
theorem isUnit_dir {x : R} (hx : K.P x = 0) : IsUnit (K.dir x) := by
  rw [isUnit_dir_iff, hx, mul_zero, add_zero]
  exact isUnit_one
theorem fiber {x y : R} (hx : IsUnit (K.dir x)) (h : K.P x = K.P y) :
    ∃ z, K.P z = 0 ∧ K.op x z = y := by
  obtain ⟨z, rfl⟩ := K.op_surjective hx y
  refine ⟨z, (hx.pow p).mul_left_cancel ?_, rfl⟩
  rw [mul_zero, ← add_right_inj (K.P x), ← P_op, add_zero, ← h]
theorem fiber_field {F : Type*} [Field F] (k : Kummer p F) {x y : F}
    (h : k.P x = k.P y) : ∃ i, k.op x (k.e i) = y := by
  by_cases hx : k.dir x = 0
  · have hy : k.dir y = 0 := by
      apply (pow_eq_zero_iff (NeZero.ne p)).mp
      rw [dir_pow, ← h, ← dir_pow, hx, zero_pow (NeZero.ne p)]
    refine ⟨0, ?_⟩
    rw [e_zero, op_zero]
    calc
      x = k.op x y := by rw [op, hx, zero_mul, add_zero]
      _ = y := by rw [op_comm, op, hy, zero_mul, add_zero]
  · obtain ⟨z, hz, hz'⟩ := k.fiber (isUnit_iff_ne_zero.mpr hx) h
    obtain ⟨i, rfl⟩ := (k.P_eq_zero_iff z).mp hz
    exact ⟨i, hz'⟩
theorem dvd_P (x : R) : x * (x - 1) ∣ K.P x := by
  have h : IsCoprime x (x - 1) := ⟨1, -1, by ring⟩
  apply h.mul_dvd
  · have : x - 0 ∣ K.P x - K.P 0 := sub_dvd_eval_sub x 0 _
    simpa using this
  · have : x - 1 ∣ K.P x - K.P 1 := sub_dvd_eval_sub x 1 _
    simpa using this
theorem P_idem {d : R} (hd : IsIdempotentElem d) : K.P d = 0 := by
  simpa [mul_sub, hd.eq] using K.dvd_P d
omit [Fact p.Prime] in
theorem op_mul_idem {d : R} (hd : IsIdempotentElem d) (x y : R) :
    K.op x y * d = K.op (x * d) (y * d) := by
  unfold op dir
  linear_combination - K.L * x * y * hd.eq
omit [Fact p.Prime] in
theorem isUnit_dir_mul_idem {d x : R} (hd : IsIdempotentElem d)
    (hx : IsUnit (K.dir x)) : IsUnit (K.dir (x * d)) := by
  have : K.dir x = K.dir (x * d) * K.dir (x * (1 - d)) := by
    unfold dir
    linear_combination K.L ^ 2 * x ^ 2 * hd.eq
  exact (IsUnit.mul_iff.mp (this ▸ hx)).1
private theorem isUnit_dir_sub {d r : R} (hr : r ^ p = K.P d) :
    IsUnit (K.dir (d - r)) := by
  have := sub_dvd_pow_sub_pow (K.dir d) (K.L * r) p
  rw [dir_pow, mul_pow, hr, add_sub_cancel_right] at this
  rwa [isUnit_iff_dvd_one, dir, mul_sub, ← add_sub_assoc]
theorem transition {x y : R} (h : IsCoprime x y)
    (hs : Function.Surjective (fun z : R => z ^ p)) :
    ∃ u v, y ∣ u ∧ x ∣ v ∧ IsUnit (K.dir u) ∧ IsUnit (K.dir v) ∧ u = K.op 1 v := by
  obtain ⟨a, b, hab⟩ := h.pow (m := p) (n := p)
  let d := b * y ^ p
  have hyd : y ^ p ∣ d := dvd_mul_left ..
  have hxd : x ^ p ∣ d - 1 := by
    refine ⟨-a, ?_⟩
    unfold d
    linear_combination hab
  obtain ⟨c, hc⟩ := (mul_dvd_mul hyd hxd).trans (K.dvd_P d)
  obtain ⟨w, hw⟩ := hs c
  change w ^ p = c at hw
  let u := d - y * x * w
  have hu : IsUnit (K.dir u) := K.isUnit_dir_sub (by rw [mul_pow, mul_pow, hw, hc])
  have h1 : IsUnit (K.dir 1) := by simpa using K.isUnit_ζ
  obtain ⟨v, hv⟩ := K.op_surjective h1 u
  refine ⟨u, v, ?_, ?_, hu, ?_, hv.symm⟩
  · exact dvd_sub ((dvd_pow dvd_rfl (NeZero.ne p)).trans hyd)
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  · apply h1.dvd_mul_left.mp
    rw [← add_sub_cancel_left 1 (K.dir 1 * v), ← op, hv,
      show u - 1 = d - 1 - y * x * w from sub_right_comm ..]
    exact dvd_sub ((dvd_pow dvd_rfl (NeZero.ne p)).trans hxd)
      (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  · rw [← hv, dir_op] at hu
    exact (IsUnit.mul_iff.mp hu).2
end Kummer
end OAI.NumberTheory.Transcendence.Deep.PBC
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.PBC.AIC ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Deep
open Polynomial PBC
def IsAIC (R : Type*) [CommRing R] : Prop :=
  ∀ p : R[X], p.Monic → p.natDegree ≠ 0 → ∃ x : R, p.eval x = 0
namespace IsAIC
variable {R S : Type*} [CommRing R] [CommRing S]
variable (h : IsAIC R)
section
include h
private theorem root_of_lifts {f : R →+* S} {p : S[X]} (hl : p ∈ lifts f)
    (hm : p.Monic) (hd : p.natDegree ≠ 0) : ∃ x : S, p.eval x = 0 := by
  obtain ⟨q, rfl, hqd, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  obtain ⟨x, hx⟩ := h q hqm (hqd.trans_ne hd)
  exact ⟨f x, by rw [eval_map_apply, hx, map_zero]⟩
theorem of_surjective (f : R →+* S) (hf : Function.Surjective f) : IsAIC S :=
  fun p => h.root_of_lifts (f := f) (map_surjective f hf p)
theorem localization (M : Submonoid R) (A : Type*) [CommRing A]
    [Algebra R A] [IsLocalization M A] : IsAIC A := by
  intro p hm hd
  have hl := IsLocalization.scaleRoots_commonDenom_mem_lifts M p (by simp [hm.leadingCoeff])
  obtain ⟨x, hx⟩ := h.root_of_lifts hl ((monic_scaleRoots_iff _).mpr hm)
    ((natDegree_scaleRoots ..).trans_ne hd)
  have hu := IsLocalization.map_units A (IsLocalization.commonDenom M p.support p.coeff)
  obtain ⟨y, rfl⟩ := hu.dvd (a := x)
  exact ⟨y, (hu.pow p.natDegree).mul_left_cancel (by rw [← scaleRoots_eval_mul, hx, mul_zero])⟩
theorem eval_surjective {q : R[X]} (hm : q.Monic) (hd : q.natDegree ≠ 0) :
    Function.Surjective (fun x => q.eval x) := by
  intro y
  have hd' := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
  simpa [sub_eq_zero] using h (q - C y) (hm.sub_of_left (degree_C_le.trans_lt hd'))
    (natDegree_sub_C.trans_ne hd)
theorem pow_surjective {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (fun x : R => x ^ n) := by
  intro y
  nontriviality R
  simpa using h.eval_surjective (monic_X_pow n) ((natDegree_X_pow ..).trans_ne hn) y
theorem exists_kummer (p : ℕ) [Fact p.Prime] : Nonempty (Kummer p R) := by
  cases subsingleton_or_nontrivial R
  · exact ⟨⟨0, Subsingleton.elim ..⟩⟩
  · obtain ⟨ζ, hζ⟩ := h _ (cyclotomic.monic p R) (natDegree_pos_iff_degree_pos.mpr
      (degree_cyclotomic_pos p R (NeZero.pos p))).ne'
    exact ⟨⟨ζ, by simpa [cyclotomic_prime, eval_finsetSum] using hζ⟩⟩
theorem kummer_surjective {p : ℕ} [Fact p.Prime] (K : Kummer p R) :
    Function.Surjective K.P := by
  intro y
  nontriviality R
  exact h.eval_surjective K.monic (K.natDegree_poly.trans_ne (NeZero.ne p)) y
theorem monic_induction (P : R[X] → Prop) (one : P 1)
    (mul : ∀ x q, q.Monic → P q → P ((X - C x) * q))
    (p : R[X]) (hp : p.Monic) : P p := by
  induction hd : p.natDegree generalizing p with
  | zero => rwa [eq_one_of_monic_natDegree_zero hp hd]
  | succ n ih =>
    cases subsingleton_or_nontrivial R
    · rwa [Subsingleton.elim p 1]
    obtain ⟨x, hx⟩ := h p hp (hd.trans_ne n.succ_ne_zero)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
    have hq := (monic_X_sub_C x).of_mul_monic_left hp
    rw [(monic_X_sub_C x).natDegree_mul hq, natDegree_X_sub_C] at hd
    exact mul x q hq (ih q hq (by omega))
theorem splits {p : R[X]} (hp : p.Monic) : p.Splits :=
  h.monic_induction Splits Splits.one (fun x _ _ => (Splits.X_sub_C x).mul) p hp
theorem lift_root {I : Ideal R} (hI : I.IsPrime) {p : R[X]} (hp : p.Monic) (x : R) :
    p.eval x ∈ I → ∃ y, p.eval y = 0 ∧ y - x ∈ I := by
  refine h.monic_induction (fun q => q.eval x ∈ I → ∃ y, q.eval y = 0 ∧ y - x ∈ I)
    ?_ ?_ p hp
  · simp [hI.one_notMem]
  · intro y q _ ih
    rw [eval_mul, eval_sub, eval_X, eval_C]
    intro hx
    rcases hI.mem_or_mem hx with hy | hq
    · exact ⟨y, by simp, neg_sub x y ▸ I.neg_mem hy⟩
    · obtain ⟨z, hz, hz'⟩ := ih hq
      exact ⟨z, by simp [hz], hz'⟩
theorem henselianLocalRing [IsLocalRing R] : HenselianLocalRing R where
  is_henselian _ hp x hx _ := h.lift_root inferInstance hp x hx
end
theorem iff_isAlgClosed (F : Type*) [Field F] : IsAIC F ↔ IsAlgClosed F :=
  ⟨fun hf => IsAlgClosed.of_exists_root F (fun p hm hi => hf p hm hi.natDegree_pos.ne'),
   fun _ p _ hd => IsAlgClosed.exists_root p
     (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)).ne'⟩
theorem residueField [IsLocalRing R] (h : IsAIC R) :
    IsAlgClosed (IsLocalRing.ResidueField R) :=
  (iff_isAlgClosed _).mp <| h.of_surjective _ IsLocalRing.residue_surjective
theorem of_isIntegrallyClosedIn [Algebra R S] [IsIntegrallyClosedIn R S]
    (hS : IsAIC S) : IsAIC R := by
  intro p hm hd
  nontriviality R
  have hinj := IsIntegralClosure.algebraMap_injective R R S
  have : Nontrivial S := hinj.nontrivial
  obtain ⟨x, hx⟩ := hS _ (hm.map (algebraMap R S)) ((hm.natDegree_map _).trans_ne hd)
  have : IsIntegral R x := ⟨p, hm, (eval_map_algebraMap p x).symm.trans hx⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral this
  exact ⟨y, hinj (by rw [map_zero, ← eval_map_apply]; exact hx)⟩
end IsAIC
namespace PBC
variable {R A B D : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing D]
def Decomposable (p : ℕ) (f : A →+* D) (g : B →+* D) : Prop :=
  ∀ h : LocallyConstant (PrimeSpectrum D) (ZMod p),
    ∃ a : LocallyConstant (PrimeSpectrum A) (ZMod p),
      ∃ b : LocallyConstant (PrimeSpectrum B) (ZMod p),
        ∀ P, h P = a (PrimeSpectrum.comap f P) + b (PrimeSpectrum.comap g P)
variable {p : ℕ} [Fact p.Prime]
namespace Kummer
theorem exists_lc (K : Kummer p R) {x : R} (hx : K.P x = 0) :
    ∃ h : LocallyConstant (PrimeSpectrum R) (ZMod p),
      ∀ Q, x - K.e (h Q) ∈ Q.asIdeal := by
  let q (Q : PrimeSpectrum R) := Ideal.Quotient.mk Q.asIdeal
  have (Q : PrimeSpectrum R) : ∃ i, q Q x = (K.map (q Q)).e i := by
    apply ((K.map (q Q)).P_eq_zero_iff _).mp
    rw [← map_P, hx, map_zero]
  choose h hh using this
  have spec Q i : h Q = i ↔ x - K.e i ∈ Q.asIdeal := by
    rw [← Ideal.Quotient.eq]
    change h Q = i ↔ q Q x = q Q (K.e i)
    rw [hh, map_e, (K.map _).e_injective.eq_iff]
  refine ⟨⟨h, ?_⟩, fun Q => (spec Q _).mp rfl⟩
  intro s
  have : (h ⁻¹' s)ᶜ = ⋃ i ∈ sᶜ, PrimeSpectrum.zeroLocus {x - K.e i} := by
    ext Q
    simp [PrimeSpectrum.mem_zeroLocus, ← spec Q]
  rw [← isClosed_compl_iff, this]
  exact (Set.toFinite _).isClosed_biUnion (fun _ _ => PrimeSpectrum.isClosed_zeroLocus _)
omit [Fact p.Prime] in
private theorem map_mem (f : A →+* D) {K : Kummer p A} {k : Kummer p D} (hf : K.map f = k)
    (Q : PrimeSpectrum D) {x : A} {i : ZMod p}
    (hx : x - K.e i ∈ (PrimeSpectrum.comap f Q).asIdeal) :
    Ideal.Quotient.mk Q.asIdeal (f x) = (k.map (Ideal.Quotient.mk Q.asIdeal)).e i := by
  rw [← map_e, Ideal.Quotient.eq, ← hf, ← map_e, ← map_sub]
  exact hx
private theorem lc_sum {X : Type*} [TopologicalSpace X] (x : X)
    (a : ZMod p → LocallyConstant X (ZMod p)) : (∑ i, a i) x = ∑ i, (a i) x :=
  map_sum (LocallyConstant.evalRingHom x) a Finset.univ
theorem decomposable (f : A →+* D) (g : B →+* D)
    (Ka : Kummer p A) (Kb : Kummer p B) (K : Kummer p D)
    (ha : Ka.map f = K) (hb : Kb.map g = K)
    (split : ∀ d : D, IsIdempotentElem d →
      ∃ x y, Ka.P x = 0 ∧ Kb.P y = 0 ∧ d = K.op (f x) (g y)) :
    Decomposable p f g := by
  intro h
  have hsplit (i : ZMod p) :
      ∃ (a : LocallyConstant (PrimeSpectrum A) (ZMod p))
        (b : LocallyConstant (PrimeSpectrum B) (ZMod p)), ∀ Q,
        a (PrimeSpectrum.comap f Q) + b (PrimeSpectrum.comap g Q) =
          if h Q = i then 1 else 0 := by
    obtain ⟨d, hd, hd'⟩ := PrimeSpectrum.isClopen_iff.mp (h.isLocallyConstant.isClopen_fiber i)
    obtain ⟨x, y, hx, hy, hxy⟩ := split d hd
    obtain ⟨a, ha'⟩ := Ka.exists_lc hx
    obtain ⟨b, hb'⟩ := Kb.exists_lc hy
    refine ⟨a, b, fun Q => (K.map (Ideal.Quotient.mk Q.asIdeal)).e_injective ?_⟩
    rw [e_add, ← map_mem f ha Q (ha' _), ← map_mem g hb Q (hb' _), ← map_op, ← hxy]
    have : h Q = i ↔ Ideal.Quotient.mk Q.asIdeal d ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← PrimeSpectrum.mem_basicOpen]
      exact Set.ext_iff.mp hd' Q
    split
    · rw [e_one]
      exact (IsIdempotentElem.iff_eq_zero_or_one.mp (hd.map _)).resolve_left (this.mp ‹_›)
    · rw [e_zero]
      exact not_not.mp (this.not.mp ‹_›)
  choose a b hab using hsplit
  refine ⟨∑ i, i • a i, ∑ i, i • b i, ?_⟩
  intro Q
  rw [lc_sum, lc_sum, ← Finset.sum_add_distrib]
  simp [LocallyConstant.smul_apply, ← mul_add, hab, mul_ite]
end Kummer
open IsLocalization
namespace Kummer
omit [Fact p.Prime] in
private theorem clearing [Algebra R D] (y : R) [Away y D]
    (K : Kummer p R) {d : D} (hd : IsIdempotentElem d) :
    ∃ n : ℕ, ∀ u : R, y ^ n ∣ u → IsUnit (K.dir u) →
      ∃ a : R, algebraMap R D a = algebraMap R D u * d ∧ IsUnit (K.dir a) := by
  obtain ⟨n, t, ht⟩ := Away.surj y d
  refine ⟨n + 1, ?_⟩
  rintro u ⟨v, hv⟩ hu
  let a := t * v * y
  have ha : algebraMap R D a = algebraMap R D u * d := by
    simp only [a, hv, pow_succ, map_mul, map_pow, ← ht]
    ring
  refine ⟨a, ha, ?_⟩
  have : IsUnit (algebraMap R D (K.dir a)) := by
    rw [map_dir, ha]
    exact isUnit_dir_mul_idem _ hd (K.map_dir (algebraMap R D) u ▸ hu.map (algebraMap R D))
  obtain ⟨k, hk⟩ := (Away.algebraMap_isUnit_iff y).mp this
  have hcop : IsCoprime (K.dir a) y :=
    ⟨1, - (K.L * (t * v)), by unfold a dir; ring⟩
  exact hcop.pow_right.isUnit_of_dvd hk
omit [Fact p.Prime] in
private theorem clearing_map (K : Kummer p R) (y : R) (T : Type*) [CommRing T]
    [Algebra R T] [Algebra R D] [Algebra T D] [IsScalarTower R T D]
    [Away (algebraMap R T y) D] {d : D} (hd : IsIdempotentElem d) :
    ∃ n : ℕ, ∀ u : R, y ^ n ∣ u → IsUnit (K.dir u) →
      ∃ a : T, algebraMap T D a = algebraMap R D u * d ∧
        IsUnit ((K.map (algebraMap R T)).dir a) := by
  obtain ⟨n, hn⟩ := (K.map (algebraMap R T)).clearing (algebraMap R T y) hd
  refine ⟨n, fun u hu hu' => ?_⟩
  rw [IsScalarTower.algebraMap_apply R T D]
  apply hn
  · rw [← map_pow]
    exact map_dvd _ hu
  · rw [← map_dir]
    exact hu'.map _
end Kummer
variable [Algebra R A] [Algebra R B] [Algebra R D]
  [Algebra A D] [Algebra B D] [IsScalarTower R A D] [IsScalarTower R B D]
private theorem glue_aux (x : R) [Away x A] [Away (algebraMap R B x) D]
    {a : A} {b : B} (hab : algebraMap A D a = algebraMap B D b) :
    ∃ (n : ℕ) (r : R), algebraMap R A r = algebraMap R A (x ^ n) * a ∧
      algebraMap R B r = algebraMap R B (x ^ n) * b := by
  obtain ⟨m, s, hs⟩ := Away.surj x a
  rw [mul_comm, ← map_pow] at hs
  have heq : algebraMap B D (algebraMap R B s) =
      algebraMap B D (algebraMap R B (x ^ m) * b) := by
    rw [map_mul, ← hab, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply R A D s,
      IsScalarTower.algebraMap_apply R A D (x ^ m), ← map_mul, hs]
  obtain ⟨k, hk⟩ := Away.exists_of_eq (algebraMap R B x) heq
  refine ⟨k + m, x ^ k * s, ?_, ?_⟩
  · rw [map_mul, pow_add, map_mul, mul_assoc, hs]
  · rw [map_mul, pow_add, map_mul, map_pow, mul_assoc, hk]
variable {x y : R} [Away x A] [Away y B]
  [Away (algebraMap R A y) D] [Away (algebraMap R B x) D]
private theorem glue (hxy : IsCoprime x y) {a : A} {b : B}
    (hab : algebraMap A D a = algebraMap B D b) :
    ∃ r : R, algebraMap R A r = a ∧ algebraMap R B r = b := by
  obtain ⟨m, r, hra, hrb⟩ := glue_aux x hab
  obtain ⟨n, s, hsb, hsa⟩ := glue_aux y hab.symm
  obtain ⟨u, v, huv⟩ := hxy.pow (m := m) (n := n)
  refine ⟨u * r + v * s, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, hra, hsa]
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add,
      huv, map_one, one_mul]
  · rw [map_add, map_mul, map_mul, hrb, hsb]
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add,
      huv, map_one, one_mul]
variable (p A B D)
open Kummer in
theorem _root_.OAI.NumberTheory.Transcendence.Deep.IsAIC.decompose
    (h : IsAIC R) (hxy : IsCoprime x y) :
    Decomposable p (algebraMap A D) (algebraMap B D) := by
  obtain ⟨K⟩ := h.exists_kummer p
  let Ka := K.map (algebraMap R A)
  let Kb := K.map (algebraMap R B)
  let k := K.map (algebraMap R D)
  have ha : Ka.map (algebraMap A D) = k :=
    Kummer.ext (IsScalarTower.algebraMap_apply R A D K.ζ).symm
  have hb : Kb.map (algebraMap B D) = k :=
    Kummer.ext (IsScalarTower.algebraMap_apply R B D K.ζ).symm
  refine decomposable _ _ Ka Kb k ha hb ?_
  intro d hd
  obtain ⟨n, hn⟩ := K.clearing_map y A hd
  obtain ⟨m, hm⟩ := K.clearing_map x B hd
  obtain ⟨u, v, hu, hv, hu', hv', huv⟩ :=
    K.transition (hxy.pow (m := m) (n := n)) (h.pow_surjective (NeZero.ne p))
  obtain ⟨a, ha₁, ha₂⟩ := hn u hu hu'
  obtain ⟨b, hb₁, hb₂⟩ := hm v hv hv'
  have hab : algebraMap A D a = k.op (algebraMap B D b) d := by
    rw [ha₁, hb₁, huv, map_op, op_mul_idem _ hd, map_one, one_mul, op_comm]
  have heq : algebraMap A D (Ka.P a) = algebraMap B D (Kb.P b) := by
    rw [map_P, map_P, ha, hb, hab, P_op, k.P_idem hd, mul_zero, add_zero]
  obtain ⟨r, hra, hrb⟩ := glue hxy heq
  obtain ⟨z, rfl⟩ := h.kummer_surjective K r
  have hza : Ka.P (algebraMap R A z) = Ka.P a :=
    (K.map_P _ z).symm.trans hra
  have hzb : Kb.P (algebraMap R B z) = Kb.P b :=
    (K.map_P _ z).symm.trans hrb
  have hz : IsUnit (Ka.dir (algebraMap R A z)) := by
    rw [isUnit_dir_iff, hza, ← isUnit_dir_iff]
    exact ha₂
  obtain ⟨s, hs, hsa⟩ := Ka.fiber hz hza
  obtain ⟨t, ht, htb⟩ := Kb.fiber hb₂ hzb.symm
  have hb' : IsUnit (k.dir (algebraMap B D b)) := by
    rw [← hb, ← map_dir]
    exact hb₂.map _
  refine ⟨s, t, hs, ht, ?_⟩
  rw [op_comm]
  apply k.cancel hb'
  rw [← hab, ← op_assoc, ← hsa, map_op, ha]
  congr 1
  rw [← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply R B D, ← htb, map_op, hb]
end PBC
end OAI.NumberTheory.Transcendence.Deep
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Scale.Quotient ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Deep Polynomial
private lemma aic_of_spec {ι R K : Type*} [CommRing R] [Field K] [IsAlgClosed K]
    (f : ι → R →+* K) (hext : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (hlift : ∀ (p : Polynomial R), p.Monic → ∀ x : ι → K,
      (∀ i, (p.map (f i)).IsRoot (x i)) → ∃ a, ∀ i, f i a = x i) :
    IsAIC R := by
  intro p hp hd
  choose x hx using fun i ↦ (IsAIC.iff_isAlgClosed K).mpr inferInstance _
    (hp.map (f i)) ((hp.natDegree_map _).trans_ne hd)
  obtain ⟨a, ha⟩ := hlift p hp x hx
  exact ⟨a, hext _ _ (fun i ↦ by rw [map_zero, ← eval_map_apply, ha]; exact hx i)⟩
namespace ExpScale
variable {ι : Type*} (s : ExpScale ι)
private lemma portableAIC : IsAIC s.portableAlg :=
  aic_of_spec (fun i ↦ (s.portableSpec i).toRingHom)
    (fun _ _ h ↦ s.portableSpec_ext h)
    (fun _ hp x hx ↦ ⟨⟨x, s.portable_root hp hx⟩, fun _ ↦ rfl⟩)
end ExpScale
instance (σ : Arith.Scale) : IsAlgClosed σ.S' :=
  (IsAIC.iff_isAlgClosed _).mp
    (σ.s.portableAIC.of_surjective σ.portableResidue.toRingHom σ.portable_surjective)
namespace ExpScale
variable {ι : Type*} (s : ExpScale ι)
lemma mild_root {p : Polynomial s.mildRing} (hp : p.Monic) {x : ι → ℂ}
    (h : ∀ i, (p.map (s.mildSpec i).toRingHom).IsRoot (x i)) :
    s.Mild x := by
  have := p.finite_range_coeff.to_subtype
  let := Fintype.ofFinite (Set.range p.coeff)
  let c (i) (a : Set.range p.coeff) := s.mildSpec i a
  have hc : s.Mild c := mild_pi.mpr fun _ ↦ s.mildSpec_mild _
  refine hc.mono (.of_bound 2 (.of_forall fun i ↦ ?_))
  refine Arith.norm_root_le (hp.map _ |>.ne_zero) (h i) (fun j ↦ ?_)
  rw [coeff_map, (hp.map _).leadingCoeff, norm_one, mul_one]
  exact norm_le_pi_norm (c i) ⟨_, Set.mem_range_self j⟩
private lemma mildAIC : IsAIC s.mildRing :=
  aic_of_spec (fun i ↦ (s.mildSpec i).toRingHom) (fun _ _ h ↦ s.mildSpec_ext h)
    (fun _ hp x hx ↦ ⟨⟨x, s.mild_root hp hx⟩, fun _ ↦ rfl⟩)
private def tinyIdeal : Ideal s.mildRing where
  carrier := {x | s.Tiny x.val}
  zero_mem' := s.tiny_zero
  add_mem' := Tiny.add
  smul_mem' x _ hy := (s.mildSpec_mild x).mul_tiny hy
private lemma tinyIdeal_maximal : s.tinyIdeal.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨mt (s.tiny_const (1 : ℂ)).mp one_ne_zero, ?_⟩
  intro J x h hx hx'
  obtain ⟨hne, hmi⟩ := s.not_tiny_iff_inv.mp (show ¬s.Tiny x.val from hx)
  let y : s.mildRing := ⟨_, hmi⟩
  have hxy : 1 - y * x ∈ s.tinyIdeal :=
    s.tiny_zero.congr' (hne.mono fun i hi ↦ by
      change 0 = 1 - (x.val i)⁻¹ * x.val i
      simp [hi])
  exact (J.sub_mem_iff_left (J.mul_mem_left _ hx')).mp (h hxy)
open Cardinal
private lemma trdeg {K : Type} [Field K] [IsAlgClosed K] [Algebra qbar K]
    (hc : #K = 𝔠) : Algebra.trdeg qbar K = 𝔠 := by
  have hq : #↥qbar ≤ ℵ₀ := by
    simpa only [Cardinal.mkRat, max_self] using Algebra.IsAlgebraic.cardinalMk_le_max ℚ qbar
  obtain ⟨_, h⟩ := exists_isTranscendenceBasis qbar K
  rw [← h.cardinalMk_eq_trdeg,
    ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ h hq
      (hc.symm ▸ aleph0_lt_continuum), hc]
private lemma exists_residue (s : ExpScale ℕ) :
    ∃ f : s.mildRing →ₐ[qbar] ℂ, Function.Surjective f ∧
      ∀ x, f x = 0 ↔ s.Tiny x.val := by
  have := s.tinyIdeal_maximal
  let K := ↥s.mildRing ⧸ s.tinyIdeal
  let : Field K := Ideal.Quotient.field _
  let q : s.mildRing →ₐ[qbar] K := Ideal.Quotient.mkₐ _ _
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective _ _
  have : IsAlgClosed K :=
    (IsAIC.iff_isAlgClosed _).mp (s.mildAIC.of_surjective q.toRingHom hq)
  have hc : #K = 𝔠 := by
    apply le_antisymm
    · calc
        _ ≤ #↥s.mildRing := mk_le_of_surjective hq
        _ ≤ #(ℕ → ℂ) := mk_le_of_injective Subtype.val_injective
        _ = 𝔠 := by rw [mk_arrow, lift_id, lift_id, mk_complex, mk_nat, continuum_power_aleph0]
    · rw [← mk_complex]
      exact mk_le_of_injective (q.comp s.mildConst).injective
  obtain ⟨e⟩ : Nonempty (K ≃ₐ[qbar] ℂ) :=
    Fields.equiv_trdeg (by rw [trdeg hc, trdeg mk_complex])
  exact ⟨e.toAlgHom.comp q, e.surjective.comp hq,
    fun x ↦ (show e (q x) = 0 ↔ _ from map_eq_zero e).trans Ideal.Quotient.eq_zero_iff_mem⟩
private def conjMild : s.mildRing →+* s.mildRing where
  toFun x := ⟨_, (s.mildSpec_mild x).star⟩
  map_zero' := s.mildSpec_ext (fun _ ↦ star_zero _)
  map_one' := s.mildSpec_ext (fun _ ↦ star_one _)
  map_add' x y := s.mildSpec_ext (fun i ↦ star_add (s.mildSpec i x) (s.mildSpec i y))
  map_mul' x y := s.mildSpec_ext (fun i ↦ star_mul' (s.mildSpec i x) (s.mildSpec i y))
private lemma conjResidue (f : s.mildRing →+* ℂ) (hf : Function.Surjective f)
    (h : ∀ x, f x = 0 ↔ s.Tiny x.val) :
    ∃ g : ℂ ≃+* ℂ, ∀ x, g (f x) = f (s.conjMild x) := by
  have hk : RingHom.ker f ≤ RingHom.ker (f.comp s.conjMild) := by
    intro x hx
    exact RingHom.mem_ker.mpr ((h (s.conjMild x)).mpr ((h x).mp hx).star)
  let g := f.liftOfSurjective hf ⟨_, hk⟩
  have hg (x) : g (f x) = f (s.conjMild x) :=
    f.liftOfSurjective_comp_apply hf ⟨_, hk⟩ _
  have hb : Function.Involutive g := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    rw [hg, hg]
    exact congrArg f (s.mildSpec_ext (fun i ↦ star_star (s.mildSpec i x)))
  exact ⟨RingEquiv.ofBijective g hb.bijective, hg⟩
private lemma imageField (f : s.mildRing →ₐ[qbar] ℂ) (p : (ι → ℂ) → Prop)
    (c : ∀ a : qbar, p (fun _ ↦ a))
    (add : ∀ {x y}, p x → p y → p (fun i ↦ x i + y i))
    (mul : ∀ {x y}, p x → p y → p (fun i ↦ x i * y i))
    (inv : ∀ {x}, p x → p (fun i ↦ (x i)⁻¹))
    (mild : ∀ {x}, p x → s.Mild x) :
    ∃ K : IntermediateField qbar ℂ, ∀ a, a ∈ K ↔ ∃ x : s.mildRing, p x ∧ f x = a := by
  exact ⟨{
    carrier := {a | ∃ x : s.mildRing, p x ∧ f x = a}
    algebraMap_mem' a := ⟨algebraMap _ _ a, c a, f.commutes a⟩
    add_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x+y, add hx hy, map_add f x y⟩
    mul_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x*y, mul hx hy, map_mul f x y⟩
    inv_mem' := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨_, mild (inv hx)⟩, inv hx, mild_map_inv (fun _ ↦ rfl) f.toRingHom⟩
    }, fun _ ↦ Iff.rfl⟩
end ExpScale
namespace Arith
open Filter ExpScale
theorem scaleExistence : ScaleExistence := by
  classical
  intro h hpos ht u hu
  let t := ht.mono_left hu
  let s := natScale u t
  obtain ⟨f, hf, hf0⟩ := s.exists_residue
  obtain ⟨g, hg⟩ := s.conjResidue f.toRingHom hf hf0
  obtain ⟨S, hS⟩ := s.imageField f s.Moored s.moored_const
    Moored.add Moored.mul Moored.inv (fun hx ↦ hx.floating.mild)
  obtain ⟨S', hS'⟩ := s.imageField f s.Floating (fun a ↦ (s.moored_const a).floating)
    Floating.add Floating.mul Floating.inv Floating.mild
  let val (x : ℕ → ℂ) := if hx : s.Mild x then f ⟨x, hx⟩ else 0
  have e (x : s.mildRing) : val x.val = f x := dif_pos x.2
  have hm (x : s.mildRing) : ScaleModerate h u x := (mild_natScale u t).mp x.2
  have lift {x} (hx : ScaleModerate h u x) : ∃ y : s.mildRing, y.val = x :=
    ⟨⟨x, (mild_natScale u t).mpr hx⟩, rfl⟩
  have transfer (p q : (ℕ → ℂ) → Prop) (hp : ∀ x, p x ↔ q x) (a) :
      (∃ x : s.mildRing, p x ∧ f x = a) ↔
        ∃ x, q x ∧ ScaleModerate h u x ∧ val x = a := by
    refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨_, (hp _).mp hx, hm x, (e x).trans h⟩, ?_⟩
    rintro ⟨x, hx, hm, h⟩
    obtain ⟨x, rfl⟩ := lift hm
    exact ⟨x, (hp _).mpr hx, (e x).symm.trans h⟩
  exact ⟨{
    h := h, pos := hpos, tends := ht, ultra := u, ultra_free := hu
    valSeq := val
    valSeq_add hx hy := by
      obtain ⟨x, rfl⟩ := lift hx
      obtain ⟨y, rfl⟩ := lift hy
      rw [e, e]
      exact (e (x + y)).trans (map_add f x y)
    valSeq_mul hx hy := by
      obtain ⟨x, rfl⟩ := lift hx
      obtain ⟨y, rfl⟩ := lift hy
      rw [e, e]
      exact (e (x * y)).trans (map_mul f x y)
    valSeq_surj a := by
      obtain ⟨x, rfl⟩ := hf a
      exact ⟨_, hm x, e x⟩
    valSeq_eq_zero hx := by
      obtain ⟨x, rfl⟩ := lift hx
      rw [e, hf0]
      exact tiny_natScale u t
    ι := f.comp s.mildConst
    valSeq_const a := e (s.mildConst a)
    conj := g
    conj_spec hx := by
      obtain ⟨x, rfl⟩ := lift hx
      rw [e]
      exact (hg x).trans (e (s.conjMild x)).symm
    S := S
    S' := S'
    S_spec a := (hS a).trans (transfer s.Moored (ScaleLight h u)
      (fun _ ↦ moored_natScale u t) a)
    S'_spec a := (hS' a).trans (transfer s.Floating (ScaleLight' h u)
      (fun _ ↦ floating_natScale u t) a)
    }, rfl, rfl⟩
theorem assemblyStepScaleExistence : ScaleExistence := scaleExistence
instance : Nonempty Scale :=
  (scaleExistence Nat.succ Nat.succ_pos (tendsto_atTop_mono Nat.le_succ tendsto_id)
    _ (Ultrafilter.of_le _)).nonempty
end Arith
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Scale.Algebraic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scale
open Polynomial Filter Real IntermediateField
variable (σ : Scale)
private lemma light_minpoly {x : ℕ → qbar} (hx : σ.s.Portable x) (j : ℕ) :
    σ.Light (fun i ↦ ((minpoly ℚ (x i)).coeff j : ℂ)) := by
  obtain ⟨d, hd⟩ := hx.degree
  refine σ.moored_iff.mp ⟨(σ.s.heightO_map (algebraMap ℚ ℂ)
    (fun i ↦ (minpoly ℚ (x i)).coeff j)).mpr ?_, ⊥, inferInstance,
    .of_forall fun _ ↦ (⊥ : IntermediateField ℚ ℂ).algebraMap_mem _⟩
  refine σ.s.isBigO_smaller (((σ.s.isBigO_const (log 2)).add hx.height.bound).const_mul_left
    (d : ℝ)) (fun _ ↦ height_nonneg _) fun i ↦ ?_
  exact ((height_le_affineHeight (minpoly ℚ (x i)).finite_range_coeff j).trans
    (affineHeight_minpoly_le _)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd i)
      (add_nonneg (log_nonneg (by norm_num)) (height_nonneg _)))
lemma S'_le_acl : σ.S' ≤ σ.S.acl := by
  intro a ha
  obtain ⟨x', hx', hxa'⟩ := mem_S'.mp ha
  obtain ⟨x, hx, he⟩ := hx'.floating.portable
  have hxa := hxa'.congr' he.symm
  obtain ⟨d, hd⟩ := hx.degree
  let t := Finset.range (d + 1)
  let c (j i : ℕ) : ℂ := (minpoly ℚ (x i)).coeff j
  have hc (j) : σ.Light (c j) := σ.light_minpoly hx j
  let b (j) : σ.S := ⟨_, mem_S.mpr ⟨_, hc j, (hc j).moderate.rep⟩⟩
  have hb (j) : σ.Rep (c j) (b j) := (hc j).moderate.rep
  refine mem_acl.mpr ⟨∑ j ∈ t, monomial j (b j), ?_, ?_⟩
  · intro h
    have hall : ∀ᶠ i in σ.ultra, ∀ j ∈ t, c j i = 0 := by
      refine (eventually_all_finset t).mpr fun j hj ↦
        (hc j).light'.negligible_iff.mp ((hb j).eq_zero.mp ?_)
      have h' : b j = 0 := by
        simpa only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', hj,
          ite_true, coeff_zero] using congrArg (·.coeff j) h
      exact congrArg (fun a : σ.S ↦ (a : ℂ)) h'
    obtain ⟨i, hi⟩ := hall.exists
    have h1 := hi (minpoly ℚ (x i)).natDegree (Finset.mem_range.mpr (Nat.lt_succ_of_le (hd i)))
    have hm := minpoly.monic
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x i)).isIntegral
    simp [c, hm.coeff_natDegree] at h1
  · rw [map_sum]
    simp only [aeval_monomial]
    have hr : σ.Rep (fun i ↦ ∑ j ∈ t, c j i * (x i : ℂ) ^ j)
        (∑ j ∈ t, (b j : ℂ) * a ^ j) :=
      rep_sum (fun j _ ↦ (hb j).mul (hxa.pow j))
    refine hr.eq_of_eq σ.rep_zero (.of_forall fun i ↦ ?_)
    have hp : aeval (x i : ℂ) (minpoly ℚ (x i)) = 0 := by
      have e : minpoly ℚ (x i : ℂ) = minpoly ℚ (x i) :=
        minpoly.algHom_eq qbar.val qbar.val.injective (x i)
      rw [← e]
      exact minpoly.aeval _ _
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (hd i))] at hp
    simp only [Algebra.smul_def] at hp
    exact hp
lemma acl_S : σ.S.acl = σ.S' :=
  le_antisymm ((acl_mono σ.S_le).trans_eq (acl_eq_self _)) σ.S'_le_acl
lemma transcendental_iff {a : ℂ} :
    Transcendental σ.S a ↔ a ∉ σ.S' := by
  rw [← acl_S, mem_acl]
  rfl
lemma transcendental_of_sep {z : ℂ}
    (hz : ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ κ : qbar, (minpoly ℚ κ).natDegree ≤ d →
      exp (-C * (1 + height κ)) ≤ ‖z - κ‖) :
    Transcendental σ.S (σ.ι z) := by
  rw [transcendental_iff]
  intro h
  obtain ⟨x', hx', hxz'⟩ := mem_S'.mp h
  obtain ⟨x, hx, he⟩ := hx'.floating.portable
  have ht := ((σ.rep_const z).eq_iff_tiny (hxz'.congr' he.symm)).mp rfl
  obtain ⟨d, hd⟩ := hx.degree
  obtain ⟨C, hC, hz⟩ := hz d
  obtain ⟨D, hD, hh⟩ := σ.s.heightO_iff.mp hx.height
  refine σ.s.not_tiny_iff.mpr ⟨C * (1 + D), by positivity, ?_⟩ ht
  filter_upwards [hh, σ.s.tendsto.eventually (eventually_ge_atTop 1)] with i hi hi'
  refine le_trans (exp_le_exp.mpr ?_) (hz _ (hd i))
  rw [neg_mul, neg_mul, mul_assoc, add_mul, one_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (add_le_add hi' hi) hC.le
end OAI.NumberTheory.Transcendence.Arith.Scale
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Exclude ===
section
section
namespace OAI.NumberTheory.Transcendence.Exponential
open Complex Arith ME
theorem _root_.Transcendental.zpow {K L : Type*} [Field K] [Field L] [Algebra K L] {x : L}
    (hx : Transcendental K x) {m : ℤ} (hm : m ≠ 0) : Transcendental K (x ^ m) := by
  obtain (m|m) := m
  · change (m : ℤ) ≠ 0 at hm
    change Transcendental K (x ^ (m : ℤ))
    rw [zpow_natCast]
    apply hx.pow
    omega
  intro h
  apply hx.pow (Nat.succ_pos m)
  rw [zpow_negSucc] at h
  simpa only [inv_inv] using h.inv
lemma excludes_mixed {x : ℂ} (hx : ∀ α : qbar, Separated (x * exp α)) (σ : Scale) (β : qbar)
    {m : ℤ} (hm : m ≠ 0) : Transcendental σ.S (σ.ι (x ^ m * exp β)) := by
  have eq : exp β = exp (β / m : qbar) ^ m := by
    rw [← exp_int_mul]
    congr 1
    push_cast
    field_simp
  rw [eq, ← mul_zpow, map_zpow₀]
  exact (σ.transcendental_of_sep (hx _)).zpow hm
theorem BasicExclusion.assemblyStep (te : TateSeparation) (ex : ExpSeparation) :
    BasicExclusion := by
  intro σ β hβ m
  by_cases hm : m = 0
  · rw [hm, zpow_zero, div_one]
    exact σ.transcendental_of_sep (ex β hβ)
  rw [div_eq_mul_inv, mul_comm, ← zpow_neg]
  exact excludes_mixed te σ β (neg_ne_zero.mpr hm)
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Lindemann ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME
theorem HeightInput.assemblyStep : HeightInput := by
  refine ⟨Arith.height_nonneg, fun a d hd b hb => ?_⟩
  have hn := Arith.height_nonneg a
  have hb0 := hn.trans hb
  have le : Real.exp ((minpoly ℚ a).natDegree * Arith.height a) ≤
      Real.exp ((d + 1 : ℝ) * b) := by
    gcongr
    exact (Nat.cast_le.mpr hd).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨m,h,hle,hi⟩ := Arith.exists_nat_denom_single a
  exact ⟨hd, Real.one_le_exp_iff.mpr (by positivity), fun σ =>
      (Arith.norm_map_le (qbar.val.toRingHom.comp σ.toAlgHom.toRingHom) a).trans le,
    m, h, hle.trans le, hi⟩
end OAI.NumberTheory.Transcendence.Exponential.ME
namespace OAI.NumberTheory.Transcendence.Exponential.ME.LW
open Polynomial Finset Module
open scoped Nat
variable (S : Finset qbar) (D L : ℕ)
def basePoly : qbar[X] := ∏ a ∈ S, (C (D:qbar) * (X - C a)) ^ L
def auxPoly (r : ℕ) : qbar[X] := basePoly S D L * (C (D:qbar) * X) ^ r
variable {S D L}
lemma basePoly_ne (hd : 0 < D) : basePoly S D L ≠ 0 :=
  prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (mul_ne_zero
    (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne')) (X_sub_C_ne_zero a))
lemma basePoly_degree : (basePoly S D L).natDegree ≤ S.card * L := by
  unfold basePoly
  apply (natDegree_prod_le _ _).trans
  apply le_trans _ (show ∑ _a ∈ S, L ≤ S.card * L from by simp)
  refine sum_le_sum fun a _ => ?_
  rw [natDegree_pow]
  refine (Nat.mul_le_mul_left L (natDegree_C_mul_le _ _)).trans ?_
  rw [natDegree_X_sub_C, mul_one]
lemma basePoly_dvd {a : qbar} (ha : a ∈ S) :
    (X - C a)^L ∣ basePoly S D L := by
  unfold basePoly
  apply dvd_trans _ (dvd_prod_of_mem _ ha)
  rw [mul_pow]
  exact dvd_mul_left _ _
lemma rank_bound {P : qbar[X]} (hp : P ≠ 0)
    (hm : ∀ a ∈ S, (X - C a)^L ∣ P)
    (hz : ∀ a ∈ S, (sumIDeriv P).eval a = 0) :
    S.card * (L+1) ≤ P.natDegree := by
  classical
  let U := sumIDeriv P
  have e : derivative U = U - P := by
    exact eq_sub_of_add_eq' (sumIDeriv_eq_self_add P).symm
  have hu : U ≠ 0 := by
    intro h
    rw [h, map_zero, zero_sub] at e
    exact hp (neg_eq_zero.mp e.symm)
  calc
    _ = ∑ _a ∈ S, (L+1) := by simp
    _ ≤ ∑ a ∈ S, U.roots.count a := by
      refine sum_le_sum fun a ha => ?_
      rw [count_roots]
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative hu
      intro n hn
      induction n with
      | zero => exact hz a ha
      | succ n ih =>
        rw [Function.iterate_succ_apply, e, iterate_derivative_sub, IsRoot, eval_sub]
        exact sub_eq_zero.mpr ((ih (Nat.le_of_succ_le hn)).trans
          (isRoot_iterate_derivative_of_lt_rootMultiplicity
            (Nat.lt_of_lt_of_le hn ((le_rootMultiplicity_iff hp).mpr (hm a ha)))).symm)
    _ ≤ U.roots.card := by
      rw [← Multiset.toFinset_sum_count_eq]
      apply sum_le_sum_of_subset
      intro a ha
      exact Multiset.mem_toFinset.mpr ((mem_roots hu).mpr (hz a ha))
    _ ≤ U.natDegree := card_roots' _
    _ ≤ _ := by
      unfold U
      rw [sumIDeriv_apply]
      exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_iterate_derivative _ _).trans (Nat.sub_le _ _)
lemma reach (hd : 0 < D) (v : S → qbar) (L : ℕ) :
    ∃ Q : degreeLT qbar S.card,
      ∀ a : S, (sumIDeriv (basePoly S D L * Q.val)).eval a.val = v a := by
  let f : (degreeLT qbar S.card) →ₗ[qbar] S → qbar :=
    { toFun := fun Q a => (sumIDeriv (basePoly S D L * Q.val)).eval a.val
      map_add' := fun _ _ => by ext; simp [mul_add]
      map_smul' := fun _ _ => by ext; simp }
  suffices Function.Surjective f by
    obtain ⟨Q,h⟩ := this v
    exact ⟨Q, congrFun h⟩
  let e := degreeLTEquiv qbar S.card
  let : FiniteDimensional qbar (degreeLT qbar S.card) :=
    FiniteDimensional.of_injective e.toLinearMap (fun x y h => e.injective h)
  have hdim : finrank qbar (degreeLT qbar S.card) = finrank qbar (S → qbar) := by
    rw [e.finrank_eq, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card,
      Fintype.card_fin, Fintype.card_coe]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    apply Subtype.ext
    change Q.val = 0
    by_contra ne
    have a := rank_bound (mul_ne_zero (basePoly_ne hd (L := L)) ne)
      (fun a ha => dvd_mul_of_dvd_left (basePoly_dvd ha) _)
      (S := S) (L := L) (fun a ha => congrFun hQ ⟨a,ha⟩)
    have deg : Q.val.natDegree < S.card := by
      have := mem_degreeLT.mp Q.2
      rwa [degree_eq_natDegree ne, Nat.cast_lt] at this
    rw [mul_add, mul_one] at a
    exact (add_lt_add_of_le_of_lt basePoly_degree deg).not_ge (a.trans natDegree_mul_le)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := qbar) (V := degreeLT qbar S.card) (V₂ := S → qbar) hdim (f := f)).mp hinj
variable {J : Type} [Fintype J]
lemma nonvanish {μ t : J → qbar} (hs : ∀ j, μ j ∈ S)
    (uniq : ∃ j, t j ≠ 0 ∧ ∀ k, t k ≠ 0 → μ k = μ j → k = j)
    (hd : 0 < D) (L : ℕ) :
    ∃ r < S.card, ∑ j, t j * (sumIDeriv (auxPoly S D L r)).eval (μ j) ≠ 0 := by
  classical
  by_contra! hall
  obtain ⟨j,hj,uniq⟩ := uniq
  obtain ⟨Q,hQ⟩ := reach hd (fun a : S => if a.val = μ j then 1 else 0) L
  have ne : ∑ k, t k * (sumIDeriv (basePoly S D L * Q.val)).eval (μ k) ≠ 0 := by
    rw [sum_eq_single j]
    · rw [hQ ⟨_, hs j⟩]
      simpa
    · intro k _ hk
      rw [hQ ⟨_, hs k⟩]
      by_cases h : t k = 0
      · rw [h, zero_mul]
      · rw [if_neg (mt (uniq k h) hk), mul_zero]
    · simp
  apply ne
  by_cases qz : Q.val = 0
  · simp [qz]
  have deg := mem_degreeLT.mp Q.2
  rw [degree_eq_natDegree qz, Nat.cast_lt] at deg
  rw [Q.val.as_sum_range_C_mul_X_pow' deg, Finset.mul_sum, map_sum]
  simp_rw [eval_finsetSum, Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro r hr
  let c := Q.val.coeff r / D^r
  have e : basePoly S D L * (C (Q.val.coeff r) * X^r) = c • auxPoly S D L r := by
    rw [auxPoly, ← mul_smul_comm, smul_eq_C_mul, mul_pow,
      ← mul_assoc (C c), ← map_pow, ← map_mul, div_mul_cancel₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')
  rw [e, map_smul]
  simp_rw [eval_smul, smul_eq_mul, mul_left_comm (t _) c]
  rw [← Finset.mul_sum, hall r (mem_range.mp hr), mul_zero]
lemma integral_coeff (h : ∀ a ∈ S, IsIntegral ℤ ((D:qbar) * a))
    {a : qbar} (ha : a ∈ S) (L r n : ℕ) :
    IsIntegral ℤ ((taylor a (auxPoly S D L r)).coeff n) := by
  let f := (integralClosure ℤ qbar).val.toRingHom
  suffices taylorAlgHom a (auxPoly S D L r) ∈ lifts f by
    obtain ⟨x,hx⟩ := (lifts_iff_coeff_lifts _).mp this n
    change x.val = (taylor a _).coeff n at hx
    rw [← hx]
    exact x.property
  have int {x : qbar} (hx : IsIntegral ℤ x) : C x ∈ lifts f :=
    C'_mem_lifts ⟨⟨x,hx⟩,rfl⟩
  have intx : C (D:qbar) * X ∈ lifts f :=
    mul_mem (int (isIntegral_natCast D)) (X_mem_lifts f)
  rw [auxPoly, basePoly, map_mul, map_pow, map_prod]
  apply mul_mem
  · refine prod_mem fun b hb => ?_
    rw [map_pow]
    apply pow_mem
    change taylor a _ ∈ _
    rw [taylor_mul, taylor_C, map_sub, taylor_X, taylor_C, add_sub_assoc,
      mul_add, mul_sub, ← map_mul, ← map_mul, ← map_sub]
    exact add_mem intx (int ((h _ ha).sub (h _ hb)))
  · apply pow_mem
    change taylor a _ ∈ _
    rw [taylor_mul, taylor_C, taylor_X, mul_add, ← map_mul]
    exact add_mem intx (int (h _ ha))
lemma integral_entry (h : ∀ a ∈ S, IsIntegral ℤ ((D:qbar) * a))
    {a : qbar} (ha : a ∈ S) (L r : ℕ) :
    IsIntegral ℤ ((sumIDeriv (auxPoly S D L r)).eval a / L !) := by
  by_cases hz : auxPoly S D L r = 0
  · rw [hz, map_zero, eval_zero, zero_div]
    exact isIntegral_zero
  rw [sumIDeriv_apply, eval_finsetSum, Finset.sum_div]
  apply IsIntegral.sum
  intro n _
  rcases lt_or_ge n L with hn|hn
  · have hmul : L ≤ rootMultiplicity a (auxPoly S D L r) :=
      (le_rootMultiplicity_iff hz).mpr (dvd_mul_of_dvd_left (basePoly_dvd ha) _)
    have := isRoot_iterate_derivative_of_lt_rootMultiplicity (hn.trans_le hmul)
    unfold IsRoot at this
    rw [this, zero_div]
    exact isIntegral_zero
  · obtain ⟨m,hm⟩ := Nat.factorial_dvd_factorial hn
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, ← taylor_coeff,
      nsmul_eq_mul, hm, Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))]
    exact (isIntegral_natCast _).mul (integral_coeff h ha L r n)
lemma norm_at_zero {P : ℂ[X]} {R H : ℝ} (hr : 1 ≤ R)
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {M : ℕ} (hM : P.natDegree < M) :
    ‖(sumIDeriv P).eval 0‖ ≤ M * ((M:ℝ)^M * H) := by
  rw [sumIDeriv_apply_of_lt hM, eval_finsetSum]
  apply le_trans (norm_sum_le_of_le _ (n := fun _ => (M:ℝ)^M * H) _) (by simp)
  intro n hn
  have e (k : ℕ) : iteratedDeriv k (fun z => P.eval z) =
      fun z => (derivative^[k] P).eval z := by
    induction k with
    | zero => rw [iteratedDeriv_zero, Function.iterate_zero_apply]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext z
      exact (Polynomial.hasDerivAt _ _).deriv
  rw [← congrFun (e n)]
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos
    (f := fun z => P.eval z) P.differentiable.diffContOnCl
    (fun z hz => hp z ((show ‖z‖ = 1 from by simpa using hz).le.trans hr))).trans
  rw [one_pow, div_one]
  exact mul_le_mul_of_nonneg_right (by
    exact_mod_cast (Nat.factorial_le (mem_range.mp hn).le).trans (Nat.factorial_le_pow M))
    ((norm_nonneg _).trans (hp 0 (by rw [norm_zero]; exact zero_le_one.trans hr)))
lemma err_at {P : ℂ[X]} {R H : ℝ}
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(sumIDeriv P).eval z - Complex.exp z * (sumIDeriv P).eval 0‖ ≤
      Real.exp R * R * (Real.exp R * H) := by
  have e : Complex.exp z * (sumIDeriv P).eval 0 - (sumIDeriv P).eval z =
      Complex.exp z * z *
        ∫ x in 0..1, Complex.exp (-(x • z)) * P.eval (x • z) := by
    rw [mul_assoc, _root_.LindemannWeierstrass.integral_exp_mul_eval,
      mul_add, mul_neg, ← mul_assoc, ← Complex.exp_add]
    simp [sub_eq_add_neg, add_comm]
  rw [norm_sub_rev, e, norm_mul, norm_mul, Complex.norm_exp]
  have : 0 ≤ R := (norm_nonneg _).trans hz
  gcongr
  · exact (Complex.re_le_norm _).trans hz
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp R * H) _) (by simp)
  intro x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have h : ‖x • z‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg hx.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans hz
  rw [norm_mul, Complex.norm_exp]
  gcongr
  · exact (Complex.re_le_norm _).trans (by rwa [norm_neg])
  · exact hp _ h
def cost (j M : ℕ) (H R T tiny : ℝ) : ℝ :=
  tiny * (M * ((M:ℝ)^M * H)) +
    j * (T * (Real.exp R * R * (Real.exp R * H)))
lemma weighted {P : ℂ[X]} {R H T tiny : ℝ} (hr : 1 ≤ R)
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {M : ℕ} (hM : P.natDegree < M) {z t : J → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ R) (ht : ∀ j, ‖t j‖ ≤ T)
    (bad : ‖∑ j, t j * Complex.exp (z j)‖ ≤ tiny) :
    ‖∑ j, t j * (sumIDeriv P).eval (z j)‖ ≤ cost (Fintype.card J) M H R T tiny := by
  apply le_trans (norm_le_insert' _ ((∑ j, t j * Complex.exp (z j)) * (sumIDeriv P).eval 0))
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_mul bad (norm_at_zero hr hp hM) (norm_nonneg _) ((norm_nonneg _).trans bad)
  · rw [Finset.sum_mul, ← sum_sub_distrib, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [mul_assoc, ← mul_sub, norm_mul]
    exact mul_le_mul (ht j) (err_at hp (hz j)) (norm_nonneg _) ((norm_nonneg _).trans (ht j))
lemma auxPoly_norm {R : ℝ} (hr : 1 ≤ R) (hd : 0 < D)
    (f : qbar →+* ℂ) (h : ∀ a ∈ S, ‖f a‖ ≤ R)
    {r M : ℕ} (hm : S.card * L + r ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖((auxPoly S D L r).map f).eval z‖ ≤ (D * (2*R)) ^ M := by
  apply le_trans _ (pow_le_pow_right₀ (by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd)
      (by linarith)) hm)
  rw [pow_add, mul_comm S.card, pow_mul, ← prod_const]
  unfold auxPoly basePoly
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, map_C,
    Polynomial.map_sub, map_X, eval_mul, eval_prod, eval_pow, eval_C, eval_sub, eval_X,
    norm_mul, norm_prod, norm_pow]
  simp only [map_natCast, Complex.norm_natCast]
  gcongr with a ha
  · exact (norm_sub_le _ _).trans (by linarith [h a ha])
  · linarith
lemma auxPoly_degree (r : ℕ) :
    (auxPoly S D L r).natDegree ≤ S.card * L + r := by
  apply natDegree_mul_le.trans
  apply add_le_add basePoly_degree
  rw [natDegree_pow]
  refine (Nat.mul_le_mul_left r (natDegree_C_mul_le _ _)).trans ?_
  rw [natDegree_X, mul_one]
def Small (j D L : ℕ) (R T tiny : ℝ) : Prop :=
  let M := (j+1)*(L+1)
  cost j M ((D * (2*R))^M) R T tiny < L !
lemma absurd_small {R T tiny : ℝ} (hr : 1 ≤ R) (hd : 0 < D)
    (small : Small (Fintype.card J) D L R T tiny)
    (μ t : J → qbar)
    (uniq : ∃ j, t j ≠ 0 ∧ ∀ k, t k ≠ 0 → μ k = μ j → k = j)
    (intμ : ∀ j, IsIntegral ℤ ((D:qbar) * μ j))
    (intt : ∀ j, IsIntegral ℤ (t j))
    (refμ : ∀ σ : GQ, ∀ j, ‖σ (μ j)‖ ≤ R)
    (reft : ∀ σ : GQ, ∀ j, ‖σ (t j)‖ ≤ T)
    (bad : ∀ σ : GQ, ‖∑ j, (σ (t j) : ℂ) * Complex.exp (σ (μ j))‖ ≤ tiny) :
    False := by
  classical
  let S := univ.image μ
  have mem j : μ j ∈ S := mem_image_of_mem _ (mem_univ j)
  have hs : S.card ≤ Fintype.card J := card_image_le.trans card_univ.le
  obtain ⟨r,hrr,ne⟩ := nonvanish mem uniq hd L
  apply div_ne_zero ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))
  apply Shared.zero_of_conjugates_small
  · rw [Finset.sum_div]
    apply IsIntegral.sum
    intro j _
    rw [mul_div_assoc]
    apply (intt j).mul
    refine integral_entry ?_ (mem j) _ _
    simpa [S] using intμ
  intro σ
  let f := qbar.val.toRingHom.comp σ.toAlgHom.toRingHom
  have hm : S.card * L + r < (Fintype.card J + 1) * (L+1) := by
    rw [mul_add, mul_one]
    exact add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ_of_le hs))
      (hrr.trans_le (Nat.le_succ_of_le hs))
  change ‖f _‖ < 1
  rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast, div_lt_one
    (Nat.cast_pos.mpr (Nat.factorial_pos L)), map_sum]
  simp_rw [map_mul, ← eval_map_apply, ← sumIDeriv_map]
  refine lt_of_le_of_lt (weighted hr (auxPoly_norm hr hd f ?_ hm.le)
    (lt_of_le_of_lt (natDegree_map_le.trans (auxPoly_degree r)) hm)
    (refμ σ) (reft σ) (bad σ)) small
  intro a ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  exact refμ σ j
end OAI.NumberTheory.Transcendence.Exponential.ME.LW
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Finset Filter
def LWSeparation : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → qbar), Function.Injective a → ∀ d : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → ∀ c : I → qbar,
      (∀ i, (minpoly ℚ (c i)).natDegree ≤ d) →
      (∀ i, Arith.height (c i) ≤ h) →
      (∃ i, c i ≠ 0) →
      Real.exp (-C * (1 + h)) ≤ ‖∑ i, (c i : ℂ) * Complex.exp (a i)‖
namespace LW
variable {I : Type} [Fintype I] {K : ℕ}
def node (g : Fin K → GQ) (a : I → qbar) (j : Fin K → I) : qbar :=
  ∑ l, g l (a (j l))
def weight (g : Fin K → GQ) (c : I → qbar) (j : Fin K → I) : qbar :=
  ∏ l, g l (c (j l))
def form (a c : I → qbar) (σ : GQ) : ℂ :=
  ∑ i, (σ (c i) : ℂ) * Complex.exp (σ (a i))
lemma expand (g : Fin K → GQ) (a c : I → qbar) (σ : GQ) :
    form (node g a) (weight g c) σ = ∏ l, form a c (σ * g l) := by
  unfold form
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [weight, node, map_prod, map_sum, IntermediateField.coe_sum,
    IntermediateField.coe_prod, Complex.exp_sum, prod_mul_distrib]
  rfl
lemma unique (g : Fin K → GQ) {a c : I → qbar} (ha : Function.Injective a)
    (hc : ∃ i, c i ≠ 0) :
    ∃ j, weight g c j ≠ 0 ∧
      ∀ k, weight g c k ≠ 0 → node g a k = node g a j → k = j := by
  classical
  let S := univ.filter fun i => c i ≠ 0
  have hs : S.Nonempty := by simpa [S, Finset.Nonempty]
  have wt j : weight g c j ≠ 0 ↔ ∀ l, j l ∈ S := by
    simp [weight, prod_ne_zero_iff, S]
  let f : qbar →+ Lex (ℝ × ℝ) :=
    { toFun := fun z => toLex ((z:ℂ).re, (z:ℂ).im)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Complex.ext (congrArg (Prod.fst ∘ ofLex) h)
      (congrArg (Prod.snd ∘ ofLex) h))
  choose j hj best using fun l => exists_max_image S (fun i => f (g l (a i))) hs
  refine ⟨j, (wt j).mpr hj, fun k hk e => ?_⟩
  replace e := congrArg f e
  rw [node, node, map_sum, map_sum, sum_eq_sum_iff_of_le
    (fun l _ => best l _ ((wt k).mp hk l))] at e
  exact funext fun l => ha ((g l).injective (inj (e l (mem_univ _))))
def crude (i : ℕ) (B T : ℝ) : ℝ := 1 + i * (T * Real.exp B)
lemma symm_bound (g : Fin K → GQ) {a c : I → qbar} {B T ε : ℝ} {D L : ℕ}
    (hb : 1 ≤ B) (ht : 0 ≤ T) (hd : 0 < D)
    (ha : Function.Injective a)
    (inta : ∀ i, IsIntegral ℤ ((D:qbar) * a i))
    (refa : ∀ i, ∀ σ : GQ, ‖σ (a i)‖ ≤ B)
    (intc : ∀ i, IsIntegral ℤ (c i))
    (refc : ∀ i, ∀ σ : GQ, ‖σ (c i)‖ ≤ T)
    (hc : ∃ i, c i ≠ 0)
    (hit : ∀ σ : GQ, ∃ l, ‖form a c (σ * g l)‖ ≤ ε)
    (small : Small ((Fintype.card I)^K) D L (1 + K*B) (T^K)
      (ε * (crude (Fintype.card I) B T)^K)) :
    False := by
  have card : Fintype.card (Fin K → I) = (Fintype.card I)^K := by
    simp
  apply absurd_small (le_add_of_nonneg_right (by positivity)) hd (card.symm ▸ small)
    (node g a) (weight g c) (unique g ha hc)
  · intro j
    rw [node, Finset.mul_sum]
    apply IsIntegral.sum
    intro l _
    exact (by simpa only [map_mul, map_natCast] using (inta (j l)).map (g l))
  · intro j
    exact IsIntegral.prod _ fun l _ => (intc _).map (g l)
  · intro σ j
    rw [node, map_sum]
    apply le_trans (norm_sum_le_of_le _ (n := fun _ => B) _)
    · simp
    · exact fun l _ => refa _ (σ * g l)
  · intro σ j
    rw [weight, map_prod, norm_prod]
    apply le_trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun l _ => refc (j l) (σ * g l)))
    simp
  · intro σ
    change ‖form _ _ _‖ ≤ _
    obtain ⟨l,hl⟩ := hit σ
    rw [expand, norm_prod, ← mul_prod_erase _ _ (mem_univ l)]
    refine mul_le_mul hl ?_ (by positivity) ((norm_nonneg _).trans hl)
    apply le_trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (g := fun _ => crude (Fintype.card I) B T) _)
    · rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (Nat.sub_le _ _)
    · intro k _
      unfold form crude
      apply le_trans (norm_sum_le_of_le _ (n := fun _ => T * Real.exp B) _)
      · simp
      · intro i _
        rw [norm_mul, Complex.norm_exp]
        exact mul_le_mul (refc i _) (Real.exp_le_exp.mpr
          ((Complex.re_le_norm _).trans (refa i _))) (Real.exp_pos _).le ht
lemma joint_den {d : ℕ} {A : ℝ} {a : I → qbar} (h : ∀ i, HouseDen (a i) d A) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) ≤ A^(Fintype.card I) ∧ ∀ i, IsIntegral ℤ ((D:qbar) * a i) := by
  choose m hm hm' hi using fun i => (h i).den
  refine ⟨∏ i, m i, prod_pos (fun i _ => hm i), ?_, fun i => ?_⟩
  · rw [Nat.cast_prod]
    simpa using Finset.prod_le_prod (fun i _ => by positivity) (fun i (_ : i ∈ univ) => hm' i)
  · obtain ⟨n,e⟩ := dvd_prod_of_mem m (mem_univ i)
    rw [e, mul_comm (m i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul (hi i)
def Inequality (i K D L : ℕ) (B A ε : ℝ) : Prop :=
  Small (i^K) D L (1 + K*B) ((A^i * A)^K)
    (A^i * ε * (crude i B (A^i * A))^K)
lemma fixed_bound {a c : I → qbar} {d D L : ℕ} {B A ε : ℝ}
    (hb : 1 ≤ B) (hd : 0 < D)
    (ha : Function.Injective a)
    (ba : ∀ i, HouseDen (a i) d B)
    (inta : ∀ i, IsIntegral ℤ ((D:qbar) * a i))
    (bc : ∀ i, HouseDen (c i) d A)
    (hc : ∃ i, c i ≠ 0)
    (small : Inequality (Fintype.card I)
      (d^(Fintype.card (I ⊕ I))) D L B A ε) :
    ε ≤ ‖∑ i, (c i : ℂ) * Complex.exp (a i)‖ := by
  obtain ⟨g,hg⟩ := Shared.exists_galois_list (Sum.elim a c)
    (d^(Fintype.card (I ⊕ I))) (by
      rw [← card_univ, ← prod_const]
      apply Finset.prod_le_prod'
      rintro (i|i) _
      · exact (ba i).degree
      · exact (bc i).degree)
  obtain ⟨m,hm,bm,int⟩ := joint_den bc
  obtain ⟨i,hi⟩ := hc
  have : 1 ≤ A := (bc i).one_le
  by_contra! bad
  refine symm_bound g hb ?_ hd ha inta (fun i => (ba i).house)
    (c := fun i => m * c i) int ?_ ?_ ?_ small
  · positivity
  · intro j σ
    rw [map_mul, map_natCast, norm_mul, Param.norm_qbar_natCast]
    exact mul_le_mul bm ((bc j).house σ) (norm_nonneg _) (by positivity)
  · exact ⟨i, mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hi⟩
  · intro σ
    obtain ⟨l,hl⟩ := hg σ.symm
    refine ⟨l, ?_⟩
    have fix j : (σ * g l) (Sum.elim a c j) = Sum.elim a c j :=
      (congrArg σ (hl j).symm).trans (σ.apply_symm_apply _)
    have fixa j : (σ * g l) (a j) = a j := fix (.inl j)
    have fixc j : (σ * g l) (c j) = c j := fix (.inr j)
    simp only [form, fixa, map_mul, map_natCast, fixc, IntermediateField.coe_mul,
      show ((m:qbar):ℂ) = m from map_natCast qbar.val _, mul_assoc,
      ← Finset.mul_sum, norm_mul, Complex.norm_natCast]
    exact mul_le_mul bm bad.le (norm_nonneg _) (by positivity)
lemma finite_bounds (a : I → qbar) :
    ∃ d : ℕ, ∃ H : ℝ, 0 ≤ H ∧
      (∀ i, (minpoly ℚ (a i)).natDegree ≤ d) ∧ (∀ i, Arith.height (a i) ≤ H) := by
  obtain ⟨d,hd⟩ := (Set.finite_range fun i => (minpoly ℚ (a i)).natDegree).bddAbove
  obtain ⟨H,hH⟩ := (Set.finite_range fun i => Arith.height (a i)).bddAbove
  exact ⟨d, max H 0, le_max_right .., fun i => hd (Set.mem_range_self i),
    fun i => le_max_of_le_left (hH (Set.mem_range_self i))⟩
end LW
def LWEstimates : Prop :=
  ∀ i K D d : ℕ, 0 < i → 0 < K → 0 < D → 0 < d → ∀ B : ℝ, 1 ≤ B →
    ∀ᶠ p : Param in large, LW.Inequality i K D p.L B
      (Real.exp ((d+1 : ℝ) * p.budget)) p.precision
theorem LWSeparation.assemblyStep (height : HeightInput) (est : LWEstimates) :
    LWSeparation := by
  intro I _ a ha n
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨1, one_pos, fun _ _ _ _ _ ⟨i,_⟩ => isEmptyElim i⟩
  | inr _ =>
    obtain ⟨d', H, hH, deg, lev⟩ := LW.finite_bounds a
    let d := d' + n + 1
    have hd : 0 < d := Nat.succ_pos _
    let B := Real.exp ((d+1 : ℝ) * H)
    have hb : 1 ≤ B := Real.one_le_exp_iff.mpr (by positivity)
    have ba i : HouseDen (a i) d B := height.bound _ _ ((deg i).trans (by omega)) _ (lev i)
    obtain ⟨D,hD,_,int⟩ := LW.joint_den ba
    obtain ⟨C,hC,h⟩ := Param.select
      (est (Fintype.card I) (d^(Fintype.card (I ⊕ I))) D d Fintype.card_pos
        (pow_pos hd _) hD hd B hb) 1
    refine ⟨C, hC, fun h' hh c hdeg hlev hc => ?_⟩
    obtain ⟨p, small, lev', le⟩ := h h' hh
    rw [mul_one] at le
    exact le.trans (LW.fixed_bound hb hD ha ba int (fun i =>
      height.bound _ _ ((hdeg i).trans (by omega)) _ ((hlev i).trans lev')) hc small)
theorem LindemannWeierstrass.assemblyStep (sep : LWSeparation) :
    LindemannWeierstrass := by
  apply linearIndependent_iff'.mpr
  intro s g h i hi
  by_contra ne
  obtain ⟨d,H,hH,deg,lev⟩ := LW.finite_bounds (fun j : s => g j)
  obtain ⟨C,_,bound⟩ := sep s Subtype.val Subtype.val_injective d
  have le := bound H hH _ deg lev ⟨⟨i,hi⟩,ne⟩
  rw [← s.sum_attach] at h
  change _ ≤ ‖∑ j ∈ s.attach, g j • Complex.exp (j : qbar)‖ at le
  rw [h, norm_zero] at le
  exact (Real.exp_pos _).not_ge le
theorem ExpSeparation.assemblyStep (height : HeightInput) (sep : LWSeparation) :
    ExpSeparation := by
  intro α hα d
  let a : Bool → qbar := fun b => cond b α 0
  obtain ⟨C,hC,bound⟩ := sep Bool a
    (by rintro (_|_) (_|_) <;> simp [a,hα,Ne.symm hα])
    (max d (minpoly ℚ (-1:qbar)).natDegree)
  have hn := height.nonneg (-1)
  refine ⟨C * (1 + Arith.height (-1:qbar)), by positivity, fun κ hκ => ?_⟩
  have hk := height.nonneg κ
  have le := bound (Arith.height (-1:qbar) + Arith.height κ) (by positivity)
    (fun b => cond b (-1) κ)
    (by rintro (_|_); exact le_max_of_le_left hκ; exact le_max_right ..)
    (by rintro (_|_) <;> simp [hn,hk])
    ⟨true, by simp⟩
  refine le_trans ?_ (le.trans ?_)
  · apply Real.exp_le_exp.mpr
    linear_combination C * Arith.height κ * hn
  · rw [norm_sub_rev]
    simp [a, sub_eq_add_neg, add_comm]
end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Estimates ===
section
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Filter Param
private lemma iterated {P : Param → Prop}
    (h : ∀ᶠ z : ℕ in atTop, ∀ᶠ m : ℕ in atTop, P (z, m)) :
    ∀ᶠ p in large, P p := h
private lemma ev_nat_ge (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)
private lemma self_le_exp (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]
private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]
private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
private lemma exp_neg_one_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := by
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by norm_num) two_lt_exp_one
private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _)).mp h
private lemma pow_le_exp_mul {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ Real.exp ((n : ℝ) * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx (self_le_exp x) n
private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two_le_exp_one n
  rwa [← Real.exp_nat_mul, mul_one] at h
private lemma exp_half_mul_le_two_pow (m : ℕ) :
    Real.exp ((m : ℝ) / 2) ≤ (2 : ℝ) ^ m := by
  rw [show (m : ℝ) / 2 = (m : ℝ) * (1 / 2 : ℝ) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two m
private lemma outer_const_le_exp : (10 ^ 6 / (1 - 1 / 2 : ℝ) ^ 7) ≤ Real.exp 27 := by
  calc
    (10 ^ 6 / (1 - 1 / 2 : ℝ) ^ 7) ≤ (2 : ℝ) ^ 27 := by norm_num
    _ ≤ Real.exp 27 := by simpa using two_pow_le_exp 27
private lemma outer_le_size (V : ℕ → ℝ) (hv : ∀ z, 1 ≤ V z) :
    ∀ᶠ z : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      0 < outer (z, m) (V z) ∧ outer (z, m) (V z) ≤ size (z, m) := by
  filter_upwards [eventually_ge_atTop 325] with z hz
  let pD : ℕ := D (z, 0)
  filter_upwards [ev_nat_ge ((27 + V z) * (pD : ℝ)), eventually_ge_atTop 1] with m hm hm1
  let p : Param := (z, m)
  have hV : 1 ≤ V z := hv z
  have hL : (1 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hk_ge : (27 + V z) * (p.D : ℝ) ≤ (p.k : ℝ) := by
    have hD : p.D = pD := rfl
    rw [hD]
    calc
      (27 + V z) * (pD : ℝ) ≤ (m : ℝ) := hm
      _ ≤ (m : ℝ) * (p.L : ℝ) := le_mul_of_one_le_right (by positivity) hL
      _ = (p.k : ℝ) := by simp [p, k]
  refine ⟨by unfold outer; positivity, ?_⟩
  change outer p (V z) ≤ size p
  unfold outer size
  calc
    (10 ^ 6 / (1 - 1 / 2 : ℝ) ^ 7) ^ (12 * p.k + p.D) * V z ^ p.D
        ≤ Real.exp 27 ^ (12 * p.k + p.D) * Real.exp (V z) ^ p.D := by
          gcongr
          · exact outer_const_le_exp
          · exact self_le_exp (V z)
    _ = Real.exp (27 * ((12 * p.k + p.D : ℕ) : ℝ) + (p.D : ℝ) * V z) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          ring_nf
    _ ≤ Real.exp ((z : ℝ) * (p.k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hz' : (325 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
          have hk0 : (0 : ℝ) ≤ (p.k : ℝ) := by positivity
          have h325 : 325 * (p.k : ℝ) ≤ (z : ℝ) * (p.k : ℝ) :=
            mul_le_mul_of_nonneg_right hz' hk0
          push_cast
          linarith
private lemma nvar_le_size :
    ∀ᶠ z : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      0 < nvar (z, m) ∧ (nvar (z, m) : ℝ) ≤ size (z, m) := by
  filter_upwards [eventually_ge_atTop 3] with z hz
  filter_upwards [eventually_ge_atTop (106 * z), eventually_ge_atTop 1] with m hm hm1
  let p : Param := (z, m)
  have hz1 : 0 < z := by omega
  have hLpos : 0 < p.L := pow_pos (by decide) m
  have hkpos : 0 < p.k := Nat.mul_pos (show 0 < m by omega) hLpos
  have hdpos : 0 < p.d := pow_pos hz1 _
  have hnv : 0 < p.nvar := Nat.mul_pos (Nat.mul_pos hdpos (Nat.mul_pos hdpos hkpos)) hLpos
  refine ⟨hnv, ?_⟩
  have hL_le_k : (p.L : ℝ) ≤ (p.k : ℝ) := by
    have : p.L ≤ p.k := Nat.le_mul_of_pos_left _ (show 0 < m by omega)
    exact_mod_cast this
  have h106 : (106 * z : ℝ) ≤ (p.k : ℝ) := by
    have h2 : m ≤ p.k := Nat.le_mul_of_pos_right _ hLpos
    exact_mod_cast hm.trans h2
  have hnv_eq : (p.nvar : ℝ) = (z : ℝ) ^ 106 * (p.k : ℝ) * (p.L : ℝ) := by
    simp only [p, nvar, ncol, d]
    push_cast
    ring
  change (p.nvar : ℝ) ≤ p.size
  rw [hnv_eq, size]
  calc
    (z : ℝ) ^ 106 * (p.k : ℝ) * (p.L : ℝ)
        ≤ Real.exp ((106 : ℝ) * (z : ℝ)) * Real.exp (p.k : ℝ) * Real.exp (p.L : ℝ) := by
          gcongr
          · exact pow_le_exp_mul (by positivity) 106
          · exact self_le_exp _
          · exact self_le_exp _
    _ = Real.exp (106 * (z : ℝ) + (p.k : ℝ) + (p.L : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp ((z : ℝ) * (p.k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hz' : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
          have h3k : 3 * (p.k : ℝ) ≤ (z : ℝ) * (p.k : ℝ) :=
            mul_le_mul_of_nonneg_right hz' (by positivity)
          linarith
theorem ArcEstimates.assemblyStep : ArcEstimates := by
  apply iterated
  filter_upwards [eventually_ge_atTop 10000] with z hz
  filter_upwards [eventually_ge_atTop (8 * z ^ 53), eventually_ge_atTop 1] with m hm hm1
  let p : Param := (z, m)
  refine ⟨2 * (z : ℝ) ^ 2 * (p.k : ℝ), ?_⟩
  have hz' : (10000 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by linarith
  have hLpos : 0 < p.L := pow_pos (by decide) m
  have hkpos : 0 < p.k := Nat.mul_pos (show 0 < m by omega) hLpos
  have hk1 : (1 : ℝ) ≤ (p.k : ℝ) := by exact_mod_cast hkpos
  have hdepth_pos : (0 : ℝ) < (p.depth : ℝ) := by
    dsimp only [p, depth]; positivity
  have hpy : p.y = ((z : ℝ) ^ 40)⁻¹ := by
    simp [p, y, depth]
  have hy_pos : 0 < p.y := by rw [hpy]; positivity
  have hy_le : p.y ≤ 1 / 8 := by
    rw [hpy, inv_le_comm₀ (by positivity) (by norm_num)]
    have h2 : (2 : ℝ) ^ 40 ≤ (z : ℝ) ^ 40 := pow_le_pow_left₀ (by norm_num) (by linarith) 40
    linarith [show (8 : ℝ) ≤ (2 : ℝ) ^ 40 by norm_num]
  have h8d : (total p.d : ℝ) ≤ (p.k : ℝ) := by
    have h1 : total p.d = 8 * z ^ 53 := rfl
    have h2 : m ≤ p.k := Nat.le_mul_of_pos_right _ hLpos
    exact_mod_cast (h1 ▸ hm.trans h2)
  refine ⟨hy_pos, hy_le, by positivity, ?_, ?_, ?_⟩
  · push_cast
    rw [y]
    have hne : (p.depth : ℝ) ≠ 0 := hdepth_pos.ne'
    have heq : (p.depth : ℝ) ^ 2 * (p.k : ℝ) * ((p.depth : ℝ)⁻¹) ^ 2 = (p.k : ℝ) := by
      field_simp
    rw [heq]
    have h2z2 : (1 : ℝ) ≤ 2 * (z : ℝ) ^ 2 := by nlinarith
    exact le_mul_of_one_le_left (by positivity) h2z2
  · have hbase : (10 ^ 6 / (p.y ^ 2) ^ 7) ≤ Real.exp (562 * (z : ℝ)) := by
      have heq : (10 ^ 6 / (p.y ^ 2) ^ 7) = 10 ^ 6 * (z : ℝ) ^ 560 := by
        rw [hpy, inv_pow, inv_pow, div_inv_eq_mul, ← pow_mul, ← pow_mul]
      rw [heq]
      have h10 : (10 : ℝ) ^ 6 ≤ (z : ℝ) ^ 2 := by nlinarith
      calc
        (10 : ℝ) ^ 6 * (z : ℝ) ^ 560 ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 560 := by gcongr
        _ = (z : ℝ) ^ 562 := by ring
        _ ≤ Real.exp (562 * (z : ℝ)) := by simpa using pow_le_exp_mul (by positivity) 562
    have hddk : (p.d : ℝ) * ((p.d : ℝ) * (p.k : ℝ)) ≤ Real.exp (106 * (z : ℝ) + (p.k : ℝ)) := by
      have heq : (p.d : ℝ) * ((p.d : ℝ) * (p.k : ℝ)) = (z : ℝ) ^ 106 * (p.k : ℝ) := by
        simp only [p, d]; push_cast; ring
      rw [heq, Real.exp_add]
      gcongr
      · simpa using pow_le_exp_mul (by positivity) 106
      · exact self_le_exp _
    calc
      (p.d : ℝ) * ((p.d : ℝ) * (p.k : ℝ)) *
          (Real.exp ((z : ℝ) ^ 2 * (p.k : ℝ)) *
            (10 ^ 6 / (p.y ^ 2) ^ 7) ^ (12 * p.k + total p.d))
          ≤ Real.exp (106 * (z : ℝ) + (p.k : ℝ)) *
            (Real.exp ((z : ℝ) ^ 2 * (p.k : ℝ)) *
              Real.exp (562 * (z : ℝ)) ^ (12 * p.k + total p.d)) := by
            gcongr
      _ = Real.exp (106 * (z : ℝ) + (p.k : ℝ) + (z : ℝ) ^ 2 * (p.k : ℝ) +
            ((12 * p.k + total p.d : ℕ) : ℝ) * (562 * (z : ℝ))) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
            ring_nf
      _ ≤ Real.exp (2 * (z : ℝ) ^ 2 * (p.k : ℝ)) := by
            apply Real.exp_le_exp.mpr
            push_cast
            have h1 : 106 * (z : ℝ) ≤ 106 * (z : ℝ) * (p.k : ℝ) :=
              le_mul_of_one_le_right (by positivity) hk1
            have h2 : (p.k : ℝ) ≤ (z : ℝ) * (p.k : ℝ) :=
              le_mul_of_one_le_left (by positivity) hz1
            have h3 : (12 * (p.k : ℝ) + (total p.d : ℝ)) * (562 * (z : ℝ)) ≤
                7306 * (z : ℝ) * (p.k : ℝ) := by
              have := mul_le_mul_of_nonneg_right (show 12 * (p.k : ℝ) + (total p.d : ℝ) ≤ 13 * (p.k : ℝ) by linarith)
                (show (0 : ℝ) ≤ 562 * (z : ℝ) by positivity)
              linarith
            have h4 : 7413 * (z : ℝ) * (p.k : ℝ) ≤ (z : ℝ) ^ 2 * (p.k : ℝ) := by
              have hzz : 7413 * (z : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_right hzz (by positivity)
            linarith
  · have h20 : 20 / p.y ≤ Real.exp (41 * (z : ℝ)) := by
      rw [hpy, div_inv_eq_mul]
      calc
        20 * (z : ℝ) ^ 40 ≤ (z : ℝ) * (z : ℝ) ^ 40 := by gcongr; linarith
        _ = (z : ℝ) ^ 41 := by ring
        _ ≤ Real.exp (41 * (z : ℝ)) := by simpa using pow_le_exp_mul (by positivity) 41
    calc
      (20 / p.y) ^ (12 * p.k) * Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ)))
          ≤ Real.exp (41 * (z : ℝ)) ^ (12 * p.k) * Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ))) := by
            gcongr
      _ = Real.exp (((12 * p.k : ℕ) : ℝ) * (41 * (z : ℝ)) - (z : ℝ) ^ 43 * (p.k : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-32 * (2 * (z : ℝ) ^ 2 * (p.k : ℝ)) / p.y) := by
            apply Real.exp_le_exp.mpr
            rw [hpy, div_inv_eq_mul]
            have hz42 : (z : ℝ) ≤ (z : ℝ) ^ 42 := le_self_pow₀ hz1 (by norm_num)
            have hcmp : 492 * (z : ℝ) + 64 * (z : ℝ) ^ 42 ≤ (z : ℝ) ^ 43 := by
              have h556 : 556 * (z : ℝ) ^ 42 ≤ (z : ℝ) * (z : ℝ) ^ 42 :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              have hz43 : (z : ℝ) ^ 43 = (z : ℝ) * (z : ℝ) ^ 42 := by ring
              linarith
            have hmul := mul_le_mul_of_nonneg_right hcmp (by positivity : (0 : ℝ) ≤ (p.k : ℝ))
            have h40 : -32 * (2 * (z : ℝ) ^ 2 * (p.k : ℝ)) * (z : ℝ) ^ 40 =
                -(64 * (z : ℝ) ^ 42 * (p.k : ℝ)) := by ring
            push_cast
            linarith
private theorem counts (da dk : ℕ) (ha : 0 < da) (hk : 0 < dk) (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ p : Param in large, p.CountCondition da dk A (Real.exp ((dk + 1 : ℝ) * p.budget)) := by
  apply iterated
  have hout := outer_le_size (fun z => (D (z, 0) : ℝ) + 1) (fun z => by
    have : (0 : ℝ) ≤ (D (z, 0) : ℝ) := by positivity
    linarith)
  filter_upwards [eventually_ge_atTop (max 10 (max (8 * (dk + 1)) (400 * (da * dk) + 1))),
    hout, nvar_le_size] with z hz hout_z hnv_z
  let C1 : ℝ := 2 + 3 * (z : ℝ) ^ 44 + (8 * (z : ℝ) ^ 53 + 1) * ((z : ℝ) ^ 40 + (z : ℝ) ^ 44) + A
  filter_upwards [hout_z, hnv_z, ev_nat_ge C1, ev_nat_ge A, eventually_ge_atTop 1]
    with m hout_m hnv_m hmC1 hmA hm1
  let p : Param := (z, m)
  let K : ℝ := Real.exp ((dk + 1 : ℝ) * p.budget)
  have hz10 : (10 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_trans (le_max_left ..) hz
  have hzdk : (8 * (dk + 1) : ℝ) ≤ (z : ℝ) := by
    exact_mod_cast le_trans (le_trans (le_max_left ..) (le_max_right ..)) hz
  have hzdadk : (400 * (da * dk) : ℝ) < (z : ℝ) := by
    have : 400 * (da * dk) + 1 ≤ z := le_trans (le_trans (le_max_right ..) (le_max_right ..)) hz
    exact_mod_cast Nat.lt_of_succ_le this
  have hLpos : 0 < p.L := pow_pos (by decide) m
  have hkpos : 0 < p.k := Nat.mul_pos (show 0 < m by omega) hLpos
  have hk1 : (1 : ℝ) ≤ (p.k : ℝ) := by exact_mod_cast hkpos
  have hL1 : (1 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hLpos
  have hsz_pos : 0 < p.size := Real.exp_pos _
  have hjet : 0 < p.jetBound A ∧ p.jetBound A ≤ p.size := by
    refine ⟨by unfold jetBound; positivity, ?_⟩
    have hsrc_eq : (p.src : ℝ) = ((z : ℝ) ^ 40 + (z : ℝ) ^ 44) * (p.L : ℝ) := by
      simp only [p, src, tests, H, depth]; push_cast; ring
    have hsrc1 : (p.src : ℝ) + 1 ≤ Real.exp (3 * (z : ℝ) ^ 44 + (m : ℝ)) := by
      have hz40 : (z : ℝ) ^ 40 ≤ (z : ℝ) ^ 44 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have h1 : (p.src : ℝ) + 1 ≤ (3 * (z : ℝ) ^ 44) * (2 : ℝ) ^ m := by
        rw [hsrc_eq]
        have hL2 : (p.L : ℝ) = (2 : ℝ) ^ m := by simp [p, L]
        rw [hL2]
        have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.one_le_two_pow
        have hz44 : (1 : ℝ) ≤ (z : ℝ) ^ 44 := one_le_pow₀ (by linarith)
        have h1' : (1 : ℝ) ≤ (z : ℝ) ^ 44 * (2 : ℝ) ^ m :=
          one_le_mul_of_one_le_of_one_le hz44 h2m
        have h2' : (z : ℝ) ^ 40 * (2 : ℝ) ^ m ≤ (z : ℝ) ^ 44 * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hz40 (by positivity)
        linarith
      calc
        (p.src : ℝ) + 1 ≤ (3 * (z : ℝ) ^ 44) * (2 : ℝ) ^ m := h1
        _ ≤ Real.exp (3 * (z : ℝ) ^ 44) * Real.exp (m : ℝ) := by
          gcongr
          · exact self_le_exp _
          · exact two_pow_le_exp m
        _ = Real.exp (3 * (z : ℝ) ^ 44 + (m : ℝ)) := (Real.exp_add ..).symm
    have hD1 : (p.D : ℝ) + 1 ≤ Real.exp (8 * (z : ℝ) ^ 53 + 1) := by
      have hDeq : (p.D : ℝ) = 8 * (z : ℝ) ^ 53 := by simp [p, D, total, d]
      rw [hDeq]
      exact self_le_exp _
    unfold jetBound size
    calc
      (p.L : ℝ) * (2 ^ p.L * (((p.src : ℝ) + 1) ^ p.L * ((p.D : ℝ) + 1) ^ p.src) * A ^ p.L)
          ≤ Real.exp (p.L : ℝ) * (Real.exp (p.L : ℝ) *
            (Real.exp (3 * (z : ℝ) ^ 44 + (m : ℝ)) ^ p.L *
              Real.exp (8 * (z : ℝ) ^ 53 + 1) ^ p.src) * Real.exp A ^ p.L) := by
            gcongr
            · exact self_le_exp _
            · exact two_pow_le_exp p.L
            · exact self_le_exp A
      _ = Real.exp ((p.L : ℝ) + (p.L : ℝ) + (p.L : ℝ) * (3 * (z : ℝ) ^ 44 + (m : ℝ)) +
            (p.src : ℝ) * (8 * (z : ℝ) ^ 53 + 1) + (p.L : ℝ) * A) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
            simp only [← Real.exp_add]
            ring_nf
      _ ≤ Real.exp ((z : ℝ) * (p.k : ℝ)) := by
            apply Real.exp_le_exp.mpr
            rw [hsrc_eq]
            have hkeq : (p.k : ℝ) = (m : ℝ) * (p.L : ℝ) := by simp [p, k]
            have hC1L : C1 * (p.L : ℝ) ≤ (p.k : ℝ) := by
              rw [hkeq]
              exact mul_le_mul_of_nonneg_right hmC1 (by positivity)
            have h2k : 2 * (p.k : ℝ) ≤ (z : ℝ) * (p.k : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            dsimp only [C1] at hC1L
            linarith
  have hKD : K ^ p.D ≤ Real.exp (p.k : ℝ) := by
    dsimp only [K]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hD_eq : (p.D : ℝ) = 8 * (z : ℝ) ^ 53 := by simp [p, D, total, d]
    have hbud : p.budget = (p.k : ℝ) / (z : ℝ) ^ 54 := rfl
    rw [hD_eq, hbud]
    have hzpos : (0 : ℝ) < (z : ℝ) := by linarith
    have heq : 8 * (z : ℝ) ^ 53 * (((dk : ℝ) + 1) * ((p.k : ℝ) / (z : ℝ) ^ 54)) =
        (8 * ((dk : ℝ) + 1) / (z : ℝ)) * (p.k : ℝ) := by
      field_simp
    rw [heq]
    have hfrac : 8 * ((dk : ℝ) + 1) / (z : ℝ) ≤ 1 := by
      rw [div_le_one hzpos]
      linarith
    exact mul_le_of_le_one_left (by positivity) hfrac
  have hz4 : (10000 : ℝ) ≤ (z : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hz10 4
    norm_num at this
    exact this
  have he : 0 < p.entryBound A K ∧ p.entryBound A K ≤ Real.exp ((z : ℝ) ^ 5 * (p.k : ℝ)) := by
    refine ⟨by unfold entryBound outer; have := hjet.1; positivity, ?_⟩
    have hAL : A ^ p.L ≤ Real.exp (p.k : ℝ) := by
      calc
        A ^ p.L ≤ Real.exp A ^ p.L := pow_le_pow_left₀ (by positivity) (self_le_exp A) _
        _ = Real.exp ((p.L : ℝ) * A) := (Real.exp_nat_mul ..).symm
        _ ≤ Real.exp (p.k : ℝ) := by
          apply Real.exp_le_exp.mpr
          have hkeq : (p.k : ℝ) = (m : ℝ) * (p.L : ℝ) := by simp [p, k]
          rw [hkeq]
          exact mul_le_mul_of_nonneg_left hmA (by positivity) |>.trans_eq (mul_comm _ _)
    have hout_pos : 0 < p.outer ((p.D : ℝ) + 1) := hout_m.1
    have hout' : p.outer ((p.D : ℝ) + 1) ≤ p.size := hout_m.2
    unfold entryBound
    calc
      (K ^ p.D * A ^ p.L) * (K ^ p.D * p.jetBound A * (p.outer ((p.D : ℝ) + 1) * 2 ^ p.M))
          ≤ (Real.exp (p.k : ℝ) * Real.exp (p.k : ℝ)) *
            (Real.exp (p.k : ℝ) * p.size * (p.size * Real.exp (p.M : ℝ))) := by
            have hjet0 : 0 ≤ p.jetBound A := hjet.1.le
            have hout0 : 0 ≤ p.outer ((p.D : ℝ) + 1) := hout_pos.le
            have hsz0 : 0 ≤ p.size := hsz_pos.le
            gcongr
            · exact hjet.2
            · exact two_pow_le_exp p.M
      _ = Real.exp (3 * (p.k : ℝ) + 2 * ((z : ℝ) * (p.k : ℝ)) + (z : ℝ) ^ 4 * (p.k : ℝ)) := by
            dsimp only [p, size, M]
            simp only [← Real.exp_add]
            push_cast
            ring_nf
      _ ≤ Real.exp ((z : ℝ) ^ 5 * (p.k : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hcmp : 3 + 2 * (z : ℝ) + (z : ℝ) ^ 4 ≤ (z : ℝ) ^ 5 := by
              have h2z4 : (z : ℝ) ^ 4 * 10 ≤ (z : ℝ) ^ 4 * (z : ℝ) :=
                mul_le_mul_of_nonneg_left hz10 (by positivity)
              have hz_le : (z : ℝ) ≤ (z : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
              have hz5 : (z : ℝ) ^ 5 = (z : ℝ) ^ 4 * (z : ℝ) := by ring
              linarith
            have := mul_le_mul_of_nonneg_right hcmp (by positivity : (0 : ℝ) ≤ (p.k : ℝ))
            linarith
  have hratio : (p.nrow : ℝ) * (z : ℝ) ^ 5 ≤ 100 * (p.nvar : ℝ) := by
    have hnrow : (p.nrow : ℝ) =
        ((z : ℝ) ^ 40 + (z : ℝ) ^ 44) * (p.L : ℝ) * ((z : ℝ) ^ 4 * (p.k : ℝ) * (8 * (z : ℝ) ^ 53 + 1)) := by
      simp only [p, nrow, src, tests, H, depth, M, D, total, d]
      push_cast
      ring
    have hnvar : (p.nvar : ℝ) = (z : ℝ) ^ 106 * (p.k : ℝ) * (p.L : ℝ) := by
      simp only [p, nvar, ncol, d]
      push_cast
      ring
    rw [hnrow, hnvar]
    have hz40 : (z : ℝ) ^ 40 ≤ (z : ℝ) ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hz53 : (1 : ℝ) ≤ (z : ℝ) ^ 53 := one_le_pow₀ (by linarith)
    have h1 : ((z : ℝ) ^ 40 + (z : ℝ) ^ 44) * (8 * (z : ℝ) ^ 53 + 1) ≤
        2 * (z : ℝ) ^ 44 * (9 * (z : ℝ) ^ 53) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1
      (show (0 : ℝ) ≤ (z : ℝ) ^ 4 * (z : ℝ) ^ 5 * ((p.k : ℝ) * (p.L : ℝ)) by positivity)
    have h3 : (2 * (z : ℝ) ^ 44 * (9 * (z : ℝ) ^ 53)) *
        ((z : ℝ) ^ 4 * (z : ℝ) ^ 5 * ((p.k : ℝ) * (p.L : ℝ))) =
        18 * ((z : ℝ) ^ 106 * (p.k : ℝ) * (p.L : ℝ)) := by ring
    have h4 : ((z : ℝ) ^ 40 + (z : ℝ) ^ 44) * (p.L : ℝ) *
        ((z : ℝ) ^ 4 * (p.k : ℝ) * (8 * (z : ℝ) ^ 53 + 1)) * (z : ℝ) ^ 5 =
        ((z : ℝ) ^ 40 + (z : ℝ) ^ 44) * (8 * (z : ℝ) ^ 53 + 1) *
          ((z : ℝ) ^ 4 * (z : ℝ) ^ 5 * ((p.k : ℝ) * (p.L : ℝ))) := by ring
    have hpos : (0 : ℝ) ≤ (z : ℝ) ^ 106 * (p.k : ℝ) * (p.L : ℝ) := by positivity
    linarith
  have hbase :
      0 ≤ 4 * ((p.nvar : ℝ) * (p.entryBound A K * p.size)) + 1 ∧
      4 * ((p.nvar : ℝ) * (p.entryBound A K * p.size)) + 1 ≤
        Real.exp (2 * (z : ℝ) ^ 5 * (p.k : ℝ)) := by
    have h1 : 0 ≤ 4 * ((p.nvar : ℝ) * (p.entryBound A K * p.size)) + 1 := by
      have := he.1; positivity
    refine ⟨h1, ?_⟩
    have hprod : (p.nvar : ℝ) * (p.entryBound A K * p.size) ≤
        Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := by
      calc
        (p.nvar : ℝ) * (p.entryBound A K * p.size)
            ≤ p.size * (Real.exp ((z : ℝ) ^ 5 * (p.k : ℝ)) * p.size) := by
              have he0 : 0 ≤ p.entryBound A K := he.1.le
              have hsz0 : 0 ≤ p.size := hsz_pos.le
              gcongr
              · exact hnv_m.2
              · exact he.2
        _ = Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := by
              dsimp only [p, size]; simp only [← Real.exp_add]; ring_nf
    have hexp1 : 1 ≤ Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) :=
      Real.one_le_exp (by positivity)
    calc
      4 * ((p.nvar : ℝ) * (p.entryBound A K * p.size)) + 1
          ≤ 5 * Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := by linarith
      _ ≤ Real.exp 5 * Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := by
          gcongr; exact self_le_exp 5
      _ = Real.exp (5 + ((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := (Real.exp_add ..).symm
      _ ≤ Real.exp (2 * (z : ℝ) ^ 5 * (p.k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h5k : (5 : ℝ) ≤ 5 * (p.k : ℝ) := by linarith
          have hz5 : 5 + 2 * (z : ℝ) ≤ (z : ℝ) ^ 5 := by
            have h1 : (10000 : ℝ) * (z : ℝ) ≤ (z : ℝ) ^ 4 * (z : ℝ) :=
              mul_le_mul_of_nonneg_right hz4 (by positivity)
            have hz5_eq : (z : ℝ) ^ 5 = (z : ℝ) ^ 4 * (z : ℝ) := by ring
            linarith
          have hmul := mul_le_mul_of_nonneg_right hz5 (by positivity : (0 : ℝ) ≤ (p.k : ℝ))
          linarith
  unfold CountCondition
  refine lt_of_le_of_lt (pow_le_pow_left₀ hbase.1 hbase.2 _) ?_
  dsimp only [p, size]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_lt_exp]
  have hnv_pos : (0 : ℝ) < (p.nvar : ℝ) := by exact_mod_cast hnv_m.1
  have hk_pos : (0 : ℝ) < (p.k : ℝ) := by exact_mod_cast hkpos
  push_cast
  have hmul : (2 * ((p.nrow : ℝ) * ((da : ℝ) * (dk : ℝ)))) * (2 * (z : ℝ) ^ 5) ≤
      400 * ((da : ℝ) * (dk : ℝ)) * (p.nvar : ℝ) := by
    have hdadk0 : (0 : ℝ) ≤ (da : ℝ) * (dk : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hratio hdadk0
    linarith
  have hstrict : 400 * ((da : ℝ) * (dk : ℝ)) * (p.nvar : ℝ) < (p.nvar : ℝ) * (z : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hzdadk hnv_pos
    linarith
  have hlt : (2 * ((p.nrow : ℝ) * ((da : ℝ) * (dk : ℝ)))) * (2 * (z : ℝ) ^ 5) <
      (p.nvar : ℝ) * (z : ℝ) := lt_of_le_of_lt hmul hstrict
  have hlt_k := mul_lt_mul_of_pos_right hlt hk_pos
  linarith
private theorem jet_est (a0 : ℝ) (ha : 1 ≤ a0) :
    ∀ᶠ p : Param in large,
      let E := jetErr (a0 * (p.D + 1 : ℝ)) p.precision p.H p.D p.tests p.L
      0 < E ∧ E ≤ p.goal ^ 2 := by
  apply iterated
  filter_upwards [eventually_ge_atTop 20] with z hz
  let pD : ℕ := D (z, 0)
  let A : ℝ := a0 * ((pD : ℝ) + 1)
  let C_m : ℝ := max (4 * (A * Real.exp 1)) (max (A + 2) (max ((pD : ℝ) + 1) (((pD : ℝ) + 1) * (z : ℝ) ^ 40)))
  filter_upwards [ev_nat_ge C_m, eventually_ge_atTop 1] with m hm hm1
  let p : Param := (z, m)
  have hDeq : p.D = pD := rfl
  have hz' : (20 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hLpos : 0 < p.L := pow_pos (by decide) m
  have hkpos : 0 < p.k := Nat.mul_pos (show 0 < m by omega) hLpos
  have hL1 : (1 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hLpos
  have hk1 : (1 : ℝ) ≤ (p.k : ℝ) := by exact_mod_cast hkpos
  have hm_le_k : (m : ℝ) ≤ (p.k : ℝ) := by
    have : m ≤ p.k := Nat.le_mul_of_pos_right _ hLpos
    exact_mod_cast this
  have hApos : 0 < A := by dsimp only [A]; positivity
  have hHpos : (0 : ℝ) < (p.H : ℝ) := by dsimp only [p, H, L]; positivity
  let err := Real.exp A * (A ^ p.H * (Real.exp (p.H : ℝ) / (p.H : ℝ) ^ p.H) * 2)
  have he : 0 < err ∧ err ≤ p.goal ^ 4 := by
    refine ⟨by dsimp only [err]; positivity, ?_⟩
    have hfrac : A * Real.exp 1 / (p.H : ℝ) ≤ Real.exp (-((m : ℝ) / 4)) := by
      have h1 : A * Real.exp 1 ≤ Real.exp ((m : ℝ) / 4) := by
        have h4 : A * Real.exp 1 ≤ (m : ℝ) / 4 := by
          have : 4 * (A * Real.exp 1) ≤ (m : ℝ) := le_trans (le_max_left ..) hm
          linarith
        exact h4.trans (self_le_exp _)
      have h2 : Real.exp ((m : ℝ) / 4) * Real.exp ((m : ℝ) / 4) ≤ (p.H : ℝ) := by
        rw [← Real.exp_add, show (m : ℝ) / 4 + (m : ℝ) / 4 = (m : ℝ) / 2 by ring]
        have hz44 : (1 : ℝ) ≤ (z : ℝ) ^ 44 := one_le_pow₀ (by linarith)
        have hH_eq : (p.H : ℝ) = (z : ℝ) ^ 44 * (2 : ℝ) ^ m := by simp [p, H, L]
        rw [hH_eq]
        calc
          Real.exp ((m : ℝ) / 2) ≤ (2 : ℝ) ^ m := exp_half_mul_le_two_pow m
          _ ≤ (z : ℝ) ^ 44 * (2 : ℝ) ^ m := le_mul_of_one_le_left (by positivity) hz44
      rw [div_le_iff₀ hHpos, Real.exp_neg]
      calc
        A * Real.exp 1 = (A * Real.exp 1 * Real.exp ((m : ℝ) / 4)) * (Real.exp ((m : ℝ) / 4))⁻¹ := by
          field_simp
        _ ≤ (Real.exp ((m : ℝ) / 4) * Real.exp ((m : ℝ) / 4)) * (Real.exp ((m : ℝ) / 4))⁻¹ := by
          gcongr
        _ ≤ (p.H : ℝ) * (Real.exp ((m : ℝ) / 4))⁻¹ := by gcongr
        _ = (Real.exp ((m : ℝ) / 4))⁻¹ * (p.H : ℝ) := mul_comm _ _
    have hpow : A ^ p.H * (Real.exp (p.H : ℝ) / (p.H : ℝ) ^ p.H) ≤
        Real.exp (-((z : ℝ) ^ 44 * (p.k : ℝ) / 4)) := by
      have heq : A ^ p.H * (Real.exp (p.H : ℝ) / (p.H : ℝ) ^ p.H) =
          (A * Real.exp 1 / (p.H : ℝ)) ^ p.H := by
        rw [div_pow, mul_pow A (Real.exp 1), ← Real.exp_nat_mul, mul_one]
        ring
      rw [heq]
      calc
        (A * Real.exp 1 / (p.H : ℝ)) ^ p.H ≤ Real.exp (-((m : ℝ) / 4)) ^ p.H :=
          pow_le_pow_left₀ (by positivity) hfrac _
        _ = Real.exp (-((z : ℝ) ^ 44 * (p.k : ℝ) / 4)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          simp only [p, H, k]
          push_cast
          ring
    dsimp only [err]
    rw [goal, ← Real.exp_nat_mul]
    calc
      Real.exp A * (A ^ p.H * (Real.exp (p.H : ℝ) / (p.H : ℝ) ^ p.H) * 2)
          ≤ Real.exp A * (Real.exp (-((z : ℝ) ^ 44 * (p.k : ℝ) / 4)) * Real.exp 2) := by
            gcongr
            exact self_le_exp 2
      _ = Real.exp (A + 2 - (z : ℝ) ^ 44 * (p.k : ℝ) / 4) := by
            simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((4 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have hA2 : A + 2 ≤ (p.k : ℝ) :=
              (le_trans (le_trans (le_max_left ..) (le_max_right ..)) hm).trans hm_le_k
            have hz43 : (1 : ℝ) ≤ (z : ℝ) ^ 43 := one_le_pow₀ (by linarith)
            have hA2' : (p.k : ℝ) ≤ (z : ℝ) ^ 43 * (p.k : ℝ) :=
              le_mul_of_one_le_left (by positivity) hz43
            have hz44 : 20 * ((z : ℝ) ^ 43 * (p.k : ℝ)) ≤ (z : ℝ) ^ 44 * (p.k : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_right hz' (by positivity : (0 : ℝ) ≤ (z : ℝ) ^ 43 * (p.k : ℝ))
              have h2 : (z : ℝ) * ((z : ℝ) ^ 43 * (p.k : ℝ)) = (z : ℝ) ^ 44 * (p.k : ℝ) := by ring
              linarith
            push_cast
            linarith
  let core := (2 : ℝ) ^ p.D * (p.precision + err)
  have hc : 0 < core ∧ core ≤ p.goal ^ 3 := by
    refine ⟨by dsimp only [core]; unfold precision; have := he.1; positivity, ?_⟩
    have hprec : p.precision ≤ p.goal ^ 4 := by
      dsimp only [p, precision, goal]
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hz44 : 4 * ((z : ℝ) ^ 43 * (p.k : ℝ)) ≤ (z : ℝ) ^ 44 * (p.k : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ (z : ℝ) by linarith)
          (by positivity : (0 : ℝ) ≤ (z : ℝ) ^ 43 * (p.k : ℝ))
        have h2 : (z : ℝ) * ((z : ℝ) ^ 43 * (p.k : ℝ)) = (z : ℝ) ^ 44 * (p.k : ℝ) := by ring
        linarith
      push_cast
      linarith
    dsimp only [core]
    rw [goal, ← Real.exp_nat_mul]
    calc
      (2 : ℝ) ^ p.D * (p.precision + err)
          ≤ (2 : ℝ) ^ p.D * (2 * p.goal ^ 4) := by
            gcongr; linarith [he.2]
      _ = (2 : ℝ) ^ (p.D + 1) * Real.exp ((4 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
            dsimp only [p, goal]; rw [← Real.exp_nat_mul, pow_succ]; ring
      _ ≤ Real.exp ((p.D + 1 : ℕ) : ℝ) * Real.exp ((4 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
            gcongr; exact two_pow_le_exp (p.D + 1)
      _ = Real.exp (((p.D : ℝ) + 1) + (4 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
            rw [← Real.exp_add]; push_cast; ring_nf
      _ ≤ Real.exp ((3 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have hDk : (p.D : ℝ) + 1 ≤ (p.k : ℝ) := by
              rw [hDeq]
              exact (le_trans (le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))) hm).trans hm_le_k
            have hz43 : (1 : ℝ) ≤ (z : ℝ) ^ 43 := one_le_pow₀ (by linarith)
            have hDk' : (p.k : ℝ) ≤ (z : ℝ) ^ 43 * (p.k : ℝ) :=
              le_mul_of_one_le_left (by positivity) hz43
            push_cast
            linarith
  change 0 < jetErr A p.precision p.H p.D p.tests p.L ∧
      jetErr A p.precision p.H p.D p.tests p.L ≤ p.goal ^ 2
  unfold jetErr
  refine ⟨by have := hc.1; dsimp only [core] at this; positivity, ?_⟩
  have hL1_le : (p.L : ℝ) + 1 ≤ Real.exp ((m : ℝ) + 1) := by
    have hL2 : (p.L : ℝ) = (2 : ℝ) ^ m := by simp [p, L]
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.one_le_two_pow
    calc
      (p.L : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by rw [hL2, pow_succ]; linarith
      _ ≤ Real.exp ((m + 1 : ℕ) : ℝ) := two_pow_le_exp (m + 1)
      _ = Real.exp ((m : ℝ) + 1) := by push_cast; rfl
  have hD_tests : ((p.D : ℝ) + 1) ^ p.tests ≤ Real.exp (p.k : ℝ) := by
    calc
      ((p.D : ℝ) + 1) ^ p.tests ≤ Real.exp ((p.D : ℝ) + 1) ^ p.tests :=
        pow_le_pow_left₀ (by positivity) (self_le_exp _) _
      _ = Real.exp ((p.tests : ℝ) * ((p.D : ℝ) + 1)) := (Real.exp_nat_mul ..).symm
      _ ≤ Real.exp (p.k : ℝ) := by
        apply Real.exp_le_exp.mpr
        have hteq : (p.tests : ℝ) = (z : ℝ) ^ 40 * (p.L : ℝ) := by simp [p, tests, depth]
        have hkeq : (p.k : ℝ) = (m : ℝ) * (p.L : ℝ) := by simp [p, k]
        have hmD : ((p.D : ℝ) + 1) * (z : ℝ) ^ 40 ≤ (m : ℝ) := by
          rw [hDeq]
          exact le_trans (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))) hm
        rw [hteq, hkeq]
        have := mul_le_mul_of_nonneg_right hmD (by positivity : (0 : ℝ) ≤ (p.L : ℝ))
        linarith
  calc
    ((p.L : ℝ) + 1) ^ p.L * (((p.D : ℝ) + 1) ^ p.tests * core)
        ≤ Real.exp ((m : ℝ) + 1) ^ p.L * (Real.exp (p.k : ℝ) * p.goal ^ 3) := by
          have := hc.1
          gcongr
          exact hc.2
    _ = Real.exp ((p.L : ℝ) * ((m : ℝ) + 1) + (p.k : ℝ) + (3 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
          dsimp only [p, goal]
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          ring_nf
    _ ≤ Real.exp ((2 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hkeq : (p.k : ℝ) = (m : ℝ) * (p.L : ℝ) := by simp [p, k]
          have hL_le_k : (p.L : ℝ) ≤ (p.k : ℝ) := by
            have : p.L ≤ p.k := Nat.le_mul_of_pos_left _ (show 0 < m by omega)
            exact_mod_cast this
          have hz43 : (3 : ℝ) ≤ (z : ℝ) ^ 43 :=
            le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
          have h3k : 3 * (p.k : ℝ) ≤ (z : ℝ) ^ 43 * (p.k : ℝ) :=
            mul_le_mul_of_nonneg_right hz43 (by positivity)
          push_cast
          linarith
    _ = p.goal ^ 2 := by dsimp only [p, goal]; rw [← Real.exp_nat_mul]
theorem AuxEstimates.assemblyStep : AuxEstimates where
  count := counts
  transfer c hc V hv a := by
    obtain ⟨a0, ha, h0⟩ : ∃ a0 : ℝ, 1 ≤ a0 ∧ ‖a‖ ≤ a0 := ⟨_, le_max_left .., le_max_right ..⟩
    refine (jet_est a0 ha).mp (iterated ?_)
    filter_upwards [eventually_ge_atTop 10, ev_nat_ge (10 / c),
      outer_le_size V hv, nvar_le_size] with z hz10 hzc hout_z hnv_z
    let pD : ℕ := D (z, 0)
    let C_m : ℝ := max (2 * (a0 * ((pD : ℝ) + 1)))
      ((z : ℝ) ^ 40 + 1 + ((pD : ℝ) + 1) * (z : ℝ) ^ 40)
    filter_upwards [hout_z, hnv_z, ev_nat_ge C_m, eventually_ge_atTop 1]
      with m hout_m hnv_m hmC hm1
    let p : Param := (z, m)
    intro he
    refine ⟨a0 * (p.D + 1 : ℝ),
      mul_le_mul_of_nonneg_right h0 (by positivity), ?_⟩
    have hz' : (10 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz10
    have hcz : (10 : ℝ) ≤ c * (z : ℝ) := by
      have := (div_le_iff₀ hc).mp hzc
      linarith
    have hLpos : 0 < p.L := pow_pos (by decide) m
    have hkpos : 0 < p.k := Nat.mul_pos (show 0 < m by omega) hLpos
    have hk1 : (1 : ℝ) ≤ (p.k : ℝ) := by exact_mod_cast hkpos
    have hL_le_k : (p.L : ℝ) ≤ (p.k : ℝ) := by
      have : p.L ≤ p.k := Nat.le_mul_of_pos_left _ (show 0 < m by omega)
      exact_mod_cast this
    have hkeq : (p.k : ℝ) = (m : ℝ) * (p.L : ℝ) := by simp [p, k]
    have hDeq : p.D = pD := rfl
    have hsz_pos : 0 < p.size := Real.exp_pos _
    have htsz_pos : 0 < p.testSize := Real.exp_pos _
    have hout_pos : 0 < p.outer (V z) := hout_m.1
    have hout_le : p.outer (V z) ≤ p.size := hout_m.2
    have hnv_le : (p.nvar : ℝ) ≤ p.size := hnv_m.2
    constructor
    · have htests1 : (p.tests : ℝ) + 1 ≤ Real.exp ((z : ℝ) ^ 40 + 1 + (m : ℝ)) := by
        have hteq : (p.tests : ℝ) = (z : ℝ) ^ 40 * (2 : ℝ) ^ m := by simp [p, tests, depth, L]
        have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.one_le_two_pow
        have h1 : (p.tests : ℝ) + 1 ≤ ((z : ℝ) ^ 40 + 1) * (2 : ℝ) ^ m := by
          rw [hteq]; nlinarith
        calc
          (p.tests : ℝ) + 1 ≤ ((z : ℝ) ^ 40 + 1) * (2 : ℝ) ^ m := h1
          _ ≤ Real.exp ((z : ℝ) ^ 40 + 1) * Real.exp (m : ℝ) := by
            gcongr
            · exact self_le_exp _
            · exact two_pow_le_exp m
          _ = Real.exp ((z : ℝ) ^ 40 + 1 + (m : ℝ)) := (Real.exp_add ..).symm
      dsimp only [p, size, testSize]
      calc
        (p.L : ℝ) * (Real.exp ((z : ℝ) * (p.k : ℝ)) *
            (((p.tests : ℝ) + 1) ^ p.L * ((p.D : ℝ) + 1) ^ p.tests))
            ≤ Real.exp (p.L : ℝ) * (Real.exp ((z : ℝ) * (p.k : ℝ)) *
              (Real.exp ((z : ℝ) ^ 40 + 1 + (m : ℝ)) ^ p.L *
                Real.exp ((p.D : ℝ) + 1) ^ p.tests)) := by
              gcongr
              · exact self_le_exp _
              · exact self_le_exp _
        _ = Real.exp ((p.L : ℝ) + (z : ℝ) * (p.k : ℝ) +
              (p.L : ℝ) * ((z : ℝ) ^ 40 + 1 + (m : ℝ)) + (p.tests : ℝ) * ((p.D : ℝ) + 1)) := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
              simp only [← Real.exp_add]
              ring_nf
        _ ≤ Real.exp ((z : ℝ) ^ 2 * (p.k : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hteq : (p.tests : ℝ) = (z : ℝ) ^ 40 * (p.L : ℝ) := by simp [p, tests, depth]
              have hm2 : (z : ℝ) ^ 40 + 1 + ((p.D : ℝ) + 1) * (z : ℝ) ^ 40 ≤ (m : ℝ) := by
                rw [hDeq]; exact le_trans (le_max_right ..) hmC
              rw [hteq]
              have hprod : ((z : ℝ) ^ 40 + 1 + ((p.D : ℝ) + 1) * (z : ℝ) ^ 40) * (p.L : ℝ) ≤ (p.k : ℝ) := by
                rw [hkeq]; exact mul_le_mul_of_nonneg_right hm2 (by positivity)
              have hz2 : ((z : ℝ) + 3) * (p.k : ℝ) ≤ (z : ℝ) ^ 2 * (p.k : ℝ) :=
                mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
              linarith
    · dsimp only [p, H, L]; positivity
    · have hm_le_L : (m : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
      have h1 : 2 * (a0 * ((p.D : ℝ) + 1)) ≤ (m : ℝ) := by
        rw [hDeq]; exact le_trans (le_max_left ..) hmC
      have hz44 : (1 : ℝ) ≤ (z : ℝ) ^ 44 := one_le_pow₀ (by linarith)
      have hHeq : (p.H : ℝ) = (z : ℝ) ^ 44 * (p.L : ℝ) := by simp [p, H]
      rw [hHeq]
      exact (h1.trans hm_le_L).trans (le_mul_of_one_le_left (by positivity) hz44)
    · have hhalf : Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ)) - 1) ≤ p.goal / 2 := by
        dsimp only [p, goal]
        rw [sub_eq_add_neg, Real.exp_add, div_eq_mul_inv]
        gcongr
        simpa [one_div] using exp_neg_one_lt_half.le
      have hncol_L : ((p.ncol * p.L : ℕ) : ℝ) ≤ p.size := hnv_le
      calc
        ((p.ncol * p.L : ℕ) : ℝ) *
            (p.size * jetErr (a0 * ((p.D : ℝ) + 1)) p.precision p.H p.D p.tests p.L * p.outer (V z))
            ≤ p.size * (p.size * p.goal ^ 2 * p.size) := by
              have he0 : 0 ≤ jetErr (a0 * ((p.D : ℝ) + 1)) p.precision p.H p.D p.tests p.L := he.1.le
              have hout0 : 0 ≤ p.outer (V z) := hout_pos.le
              have hsz0 : 0 ≤ p.size := hsz_pos.le
              gcongr
              exact he.2
        _ = Real.exp (3 * ((z : ℝ) * (p.k : ℝ)) + (2 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
              dsimp only [p, size, goal]
              rw [← Real.exp_nat_mul]
              simp only [← Real.exp_add]
              ring_nf
        _ ≤ Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ)) - 1) := by
              apply Real.exp_le_exp.mpr
              have hz43_gt : 3 * (z : ℝ) + 1 ≤ (z : ℝ) ^ 43 := by
                have h42 : (10 : ℝ) ≤ (z : ℝ) ^ 42 :=
                  le_trans hz' (le_self_pow₀ (by linarith) (by norm_num))
                have h43 : (z : ℝ) ^ 43 = (z : ℝ) * (z : ℝ) ^ 42 := by ring
                nlinarith
              have hmul := mul_le_mul_of_nonneg_right hz43_gt (by positivity : (0 : ℝ) ≤ (p.k : ℝ))
              push_cast
              linarith
        _ ≤ p.goal / 2 := hhalf
    · refine le_trans (Real.exp_le_exp.mpr ?_) exp_neg_one_lt_half.le
      have hz40 : (z : ℝ) ≤ (p.depth : ℝ) := by
        simp only [p, depth]; push_cast; exact le_self_pow₀ (by linarith) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hz40 hc.le
      linarith
    · have hhalf : Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ)) - 1) ≤ p.goal / 2 := by
        dsimp only [p, goal]
        rw [sub_eq_add_neg, Real.exp_add, div_eq_mul_inv]
        gcongr
        simpa [one_div] using exp_neg_one_lt_half.le
      have hncol : (p.ncol : ℝ) ≤ p.size := by
        have h1 : p.ncol ≤ p.nvar := Nat.le_mul_of_pos_right _ hLpos
        exact (Nat.cast_le.mpr h1).trans hnv_le
      have hfac1 : (p.ncol : ℝ) * (p.testSize * p.outer (V z)) + 1 ≤
          Real.exp (1 + (2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) := by
        have hp1 : (p.ncol : ℝ) * (p.testSize * p.outer (V z)) ≤
            Real.exp ((2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) := by
          calc
            (p.ncol : ℝ) * (p.testSize * p.outer (V z))
                ≤ p.size * (p.testSize * p.size) := by
                  have hout0 : 0 ≤ p.outer (V z) := hout_pos.le
                  have hsz0 : 0 ≤ p.size := hsz_pos.le
                  have htsz0 : 0 ≤ p.testSize := htsz_pos.le
                  gcongr
            _ = Real.exp ((2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) := by
                  dsimp only [p, size, testSize]; simp only [← Real.exp_add]; ring_nf
        have hexp1 : 1 ≤ Real.exp ((2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) :=
          Real.one_le_exp (by positivity)
        calc
          (p.ncol : ℝ) * (p.testSize * p.outer (V z)) + 1
              ≤ 2 * Real.exp ((2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) := by linarith
          _ ≤ Real.exp 1 * Real.exp ((2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) := by
              gcongr; exact two_le_exp_one
          _ = Real.exp (1 + (2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) := (Real.exp_add ..).symm
      have hfac2 : (Real.exp (-c * (p.depth : ℝ)) / (1 / 2)) ^ p.M ≤
          Real.exp (((z : ℝ) ^ 4 - c * (z : ℝ) ^ 44) * (p.k : ℝ)) := by
        have hstep : Real.exp (-c * (p.depth : ℝ)) / (1 / 2) ≤
            Real.exp (1 - c * (z : ℝ) ^ 40) := by
          rw [div_div_eq_mul_div, div_one, mul_comm, show (p.depth : ℝ) = (z : ℝ) ^ 40 by simp [p, depth]]
          calc
            2 * Real.exp (-c * (z : ℝ) ^ 40) ≤ Real.exp 1 * Real.exp (-c * (z : ℝ) ^ 40) := by
              gcongr; exact two_le_exp_one
            _ = Real.exp (1 - c * (z : ℝ) ^ 40) := by rw [← Real.exp_add]; ring_nf
        calc
          (Real.exp (-c * (p.depth : ℝ)) / (1 / 2)) ^ p.M
              ≤ Real.exp (1 - c * (z : ℝ) ^ 40) ^ p.M := pow_le_pow_left₀ (by positivity) hstep _
          _ = Real.exp (((z : ℝ) ^ 4 - c * (z : ℝ) ^ 44) * (p.k : ℝ)) := by
              rw [← Real.exp_nat_mul]
              congr 1
              simp only [p, M]; push_cast; ring
      calc
        ((p.ncol : ℝ) * (p.testSize * p.outer (V z)) + 1) *
            (Real.exp (-c * (p.depth : ℝ)) / (1 / 2)) ^ p.M
            ≤ Real.exp (1 + (2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) *
              Real.exp (((z : ℝ) ^ 4 - c * (z : ℝ) ^ 44) * (p.k : ℝ)) := by gcongr
        _ = Real.exp (1 + (2 * (z : ℝ) + (z : ℝ) ^ 2 + (z : ℝ) ^ 4 - c * (z : ℝ) ^ 44) * (p.k : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ)) - 1) := by
            apply Real.exp_le_exp.mpr
            have hz1_43 : (z : ℝ) ≤ (z : ℝ) ^ 43 := le_self_pow₀ (by linarith) (by norm_num)
            have hz2_43 : (z : ℝ) ^ 2 ≤ (z : ℝ) ^ 43 := pow_le_pow_right₀ (by linarith) (by norm_num)
            have hz4_43 : (z : ℝ) ^ 4 ≤ (z : ℝ) ^ 43 := pow_le_pow_right₀ (by linarith) (by norm_num)
            have hcz44 : 10 * (z : ℝ) ^ 43 ≤ c * (z : ℝ) ^ 44 := by
              have heq : c * (z : ℝ) ^ 44 = (c * (z : ℝ)) * (z : ℝ) ^ 43 := by ring
              rw [heq]
              exact mul_le_mul_of_nonneg_right hcz (by positivity)
            have hsum : 2 * (z : ℝ) + (z : ℝ) ^ 2 + (z : ℝ) ^ 4 + 3 * (z : ℝ) ^ 43 ≤ c * (z : ℝ) ^ 44 := by
              linarith
            have hmul := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ (p.k : ℝ))
            have h2k : (2 : ℝ) ≤ 2 * (z : ℝ) ^ 43 * (p.k : ℝ) := by
              have hz43_1 : (1 : ℝ) ≤ (z : ℝ) ^ 43 := one_le_pow₀ (by linarith)
              have h1 := one_le_mul_of_one_le_of_one_le hz43_1 hk1
              linarith
            linarith
        _ ≤ p.goal / 2 := hhalf
private theorem lw_small (j D : ℕ) (hj : 0 < j) (hd : 0 < D) (R : ℝ) (hr : 1 ≤ R) :
    ∀ᶠ p : Param in large, ∀ T tiny : ℝ, 1 ≤ T → T ≤ Real.exp ((p.k : ℝ) / p.1) →
      0 < tiny → tiny ≤ p.goal →
      LW.Small j D p.L R T tiny := by
  apply iterated
  filter_upwards [eventually_ge_atTop (max 8 (2 * (j + 1) + 2))] with z hz
  let CH : ℝ := 2 * ((j : ℝ) + 1) * ((D : ℝ) * (2 * R))
  let C1 : ℝ := 4 * ((j : ℝ) + 1) ^ 2 + 2 * ((j : ℝ) + 1) + CH
  let C2 : ℝ := 8 * ((j : ℝ) + 3 * R + 1 + CH)
  filter_upwards [eventually_ge_atTop 4, ev_nat_ge C1, ev_nat_ge C2] with m hm4 hm1 hm2
  let p : Param := (z, m)
  have hLpos : 0 < p.L := pow_pos (by decide) m
  have hkpos : 0 < p.k := Nat.mul_pos (show 0 < m by omega) hLpos
  have hL1 : (1 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hLpos
  have hk4 : (4 : ℝ) ≤ (p.k : ℝ) := by
    have : 4 ≤ p.k := hm4.trans (Nat.le_mul_of_pos_right _ hLpos)
    exact_mod_cast this
  have hkeq : (p.k : ℝ) = (m : ℝ) * (p.L : ℝ) := by simp [p, k]
  have hf : Real.exp ((p.k : ℝ) / 4) ≤ (p.L.factorial : ℝ) := by
    have he := Real.pow_div_factorial_le_exp (p.L : ℝ) (by positivity) p.L
    have hp : (0 : ℝ) < (p.L.factorial : ℝ) := by exact_mod_cast p.L.factorial_pos
    have hdiv : Real.exp ((m : ℝ) / 4) ≤ (p.L : ℝ) / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1), ← Real.exp_add]
      calc
        Real.exp ((m : ℝ) / 4 + 1) ≤ Real.exp ((m : ℝ) / 2) := by
          apply Real.exp_le_exp.mpr
          have hm4' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
          linarith
        _ ≤ (2 : ℝ) ^ m := exp_half_mul_le_two_pow m
        _ = (p.L : ℝ) := by simp [p, L]
    have hpow : Real.exp ((p.k : ℝ) / 4) ≤ ((p.L : ℝ) / Real.exp 1) ^ p.L := by
      calc
        Real.exp ((p.k : ℝ) / 4) = Real.exp ((m : ℝ) / 4) ^ p.L := by
          rw [← Real.exp_nat_mul, hkeq]; congr 1; ring
        _ ≤ ((p.L : ℝ) / Real.exp 1) ^ p.L := pow_le_pow_left₀ (Real.exp_pos _).le hdiv _
    rw [div_pow, ← Real.exp_nat_mul, mul_one, le_div_iff₀ (Real.exp_pos _)] at hpow
    have hmul : (p.L : ℝ) ^ p.L ≤ (p.L.factorial : ℝ) * Real.exp (p.L : ℝ) := by
      rwa [div_le_iff₀ hp, mul_comm] at he
    exact (mul_le_mul_iff_left₀ (Real.exp_pos (p.L : ℝ))).mp (hpow.trans hmul)
  intro T tiny hT hT' ht ht'
  dsimp only [LW.Small, LW.cost]
  apply lt_of_lt_of_le _ hf
  rw [← add_halves (Real.exp ((p.k : ℝ) / 4))]
  let M : ℕ := (j + 1) * (p.L + 1)
  have hM_le : (M : ℝ) ≤ 2 * ((j : ℝ) + 1) * (p.L : ℝ) := by
    have : M ≤ 2 * (j + 1) * p.L := by
      dsimp only [M]
      have h1 : p.L + 1 ≤ 2 * p.L := by omega
      nlinarith
    exact_mod_cast this
  have hM_exp : (M : ℝ) ≤ Real.exp (2 * ((j : ℝ) + 1) + (m : ℝ)) := by
    have hL2 : (p.L : ℝ) = (2 : ℝ) ^ m := by simp [p, L]
    calc
      (M : ℝ) ≤ (2 * ((j : ℝ) + 1)) * (2 : ℝ) ^ m := by rwa [← hL2]
      _ ≤ Real.exp (2 * ((j : ℝ) + 1)) * Real.exp (m : ℝ) := by
        gcongr
        · exact self_le_exp _
        · exact two_pow_le_exp m
      _ = Real.exp (2 * ((j : ℝ) + 1) + (m : ℝ)) := (Real.exp_add ..).symm
  have hH_le : ((D : ℝ) * (2 * R)) ^ M ≤ Real.exp (CH * (p.L : ℝ)) := by
    calc
      ((D : ℝ) * (2 * R)) ^ M ≤ Real.exp ((D : ℝ) * (2 * R)) ^ M :=
        pow_le_pow_left₀ (by positivity) (self_le_exp _) _
      _ = Real.exp ((M : ℝ) * ((D : ℝ) * (2 * R))) := (Real.exp_nat_mul ..).symm
      _ ≤ Real.exp (CH * (p.L : ℝ)) := by
        apply Real.exp_le_exp.mpr
        dsimp only [CH]
        have := mul_le_mul_of_nonneg_right hM_le (by positivity : (0 : ℝ) ≤ (D : ℝ) * (2 * R))
        linarith
  have hlt_half : Real.exp ((p.k : ℝ) / 4 - 1) < Real.exp ((p.k : ℝ) / 4) / 2 := by
    rw [sub_eq_add_neg, Real.exp_add, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left (by simpa [one_div] using exp_neg_one_lt_half) (Real.exp_pos _)
  apply add_lt_add
  · refine lt_of_le_of_lt ?_ hlt_half
    have hgoal0 : 0 ≤ p.goal := (Real.exp_pos _).le
    calc
      tiny * ((M : ℝ) * ((M : ℝ) ^ M * ((D : ℝ) * (2 * R)) ^ M))
          ≤ p.goal * (Real.exp (M : ℝ) * (Real.exp (2 * ((j : ℝ) + 1) + (m : ℝ)) ^ M *
              Real.exp (CH * (p.L : ℝ)))) := by
            gcongr
            exact self_le_exp _
      _ = Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ)) + (M : ℝ) +
            (M : ℝ) * (2 * ((j : ℝ) + 1) + (m : ℝ)) + CH * (p.L : ℝ)) := by
            dsimp only [p, goal]
            rw [← Real.exp_nat_mul]
            simp only [← Real.exp_add]
            ring_nf
      _ ≤ Real.exp ((p.k : ℝ) / 4 - 1) := by
            apply Real.exp_le_exp.mpr
            have hM1 : (M : ℝ) * (2 * ((j : ℝ) + 1) + (m : ℝ)) ≤
                4 * ((j : ℝ) + 1) ^ 2 * (p.L : ℝ) + 2 * ((j : ℝ) + 1) * (p.k : ℝ) := by
              have hpos : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1) + (m : ℝ) := by positivity
              have := mul_le_mul_of_nonneg_right hM_le hpos
              have heq : 2 * ((j : ℝ) + 1) * (p.L : ℝ) * (2 * ((j : ℝ) + 1) + (m : ℝ)) =
                  4 * ((j : ℝ) + 1) ^ 2 * (p.L : ℝ) + 2 * ((j : ℝ) + 1) * (p.k : ℝ) := by
                rw [hkeq]; ring
              linarith
            have hC1k : C1 * (p.L : ℝ) ≤ (p.k : ℝ) := by
              rw [hkeq]; exact mul_le_mul_of_nonneg_right hm1 (by positivity)
            have hz43 : 2 * ((j : ℝ) + 1) + 2 ≤ (z : ℝ) ^ 43 := by
              have h1 : 2 * ((j : ℝ) + 1) + 2 ≤ (z : ℝ) := by
                exact_mod_cast le_trans (le_max_right ..) hz
              have h2 : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_trans (le_max_left ..) hz
              exact h1.trans (le_self_pow₀ (by linarith) (by norm_num))
            have hzk := mul_le_mul_of_nonneg_right hz43 (by positivity : (0 : ℝ) ≤ (p.k : ℝ))
            dsimp only [C1] at hC1k
            linarith
  · refine lt_of_le_of_lt ?_ hlt_half
    calc
      (j : ℝ) * (T * (Real.exp R * R * (Real.exp R * ((D : ℝ) * (2 * R)) ^ M)))
          ≤ Real.exp (j : ℝ) * (Real.exp ((p.k : ℝ) / (z : ℝ)) *
              (Real.exp R * Real.exp R * (Real.exp R * Real.exp (CH * (p.L : ℝ))))) := by
            gcongr
            · exact self_le_exp _
            · exact self_le_exp R
      _ = Real.exp ((j : ℝ) + 3 * R + CH * (p.L : ℝ) + (p.k : ℝ) / (z : ℝ)) := by
            simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((p.k : ℝ) / 4 - 1) := by
            apply Real.exp_le_exp.mpr
            have hz8 : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_trans (le_max_left ..) hz
            have hkz : (p.k : ℝ) / (z : ℝ) ≤ (p.k : ℝ) / 8 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hz8
            have hC2k : ((j : ℝ) + 3 * R + 1 + CH) * (p.L : ℝ) ≤ (p.k : ℝ) / 8 := by
              rw [hkeq]
              have := mul_le_mul_of_nonneg_right hm2 (by positivity : (0 : ℝ) ≤ (p.L : ℝ))
              dsimp only [C2] at this
              linarith
            have h1 : (j : ℝ) + 3 * R + 1 ≤ ((j : ℝ) + 3 * R + 1) * (p.L : ℝ) :=
              le_mul_of_one_le_right (by positivity) hL1
            linarith
theorem LWEstimates.assemblyStep : LWEstimates := by
  intro i K D d hi hk hD hd B hb
  have hr : 1 ≤ 1 + K * B := le_add_of_nonneg_right (by positivity)
  refine (lw_small (i ^ K) D (by positivity) hD _ hr).mp (iterated ?_)
  filter_upwards [eventually_ge_atTop (max 4 (K * (i + 1) * (d + 1)))] with z hz
  filter_upwards [ev_nat_ge ((K : ℝ) * (1 + (i : ℝ) + B)), eventually_ge_atTop 1] with m hm hm1
  let p : Param := (z, m)
  intro h
  unfold LW.Inequality
  let A : ℝ := Real.exp (((d : ℝ) + 1) * p.budget)
  have hz4 : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_trans (le_max_left ..) hz
  have hzK : ((K * (i + 1) * (d + 1) : ℕ) : ℝ) ≤ (z : ℝ) := by
    exact_mod_cast le_trans (le_max_right ..) hz
  have hLpos : 0 < p.L := pow_pos (by decide) m
  have hkpos : 0 < p.k := Nat.mul_pos (show 0 < m by omega) hLpos
  have hk_ge_m : (m : ℝ) ≤ (p.k : ℝ) := by
    have : m ≤ p.k := Nat.le_mul_of_pos_right _ hLpos
    exact_mod_cast this
  have hAiA : A ^ i * A = Real.exp (((i : ℝ) + 1) * ((d : ℝ) + 1) * p.budget) := by
    dsimp only [A]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hbud_pos : 0 ≤ p.budget := by unfold budget; positivity
  have hAiA_ge : 1 ≤ A ^ i * A := by
    rw [hAiA]; exact Real.one_le_exp (by positivity)
  apply h
  · exact one_le_pow₀ hAiA_ge
  · rw [hAiA, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hbud : p.budget = (p.k : ℝ) / (z : ℝ) ^ 54 := rfl
    rw [hbud]
    have hzpos : (0 : ℝ) < (z : ℝ) := by linarith
    have heq : (K : ℝ) * (((i : ℝ) + 1) * ((d : ℝ) + 1) * ((p.k : ℝ) / (z : ℝ) ^ 54)) =
        ((K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) / (z : ℝ) ^ 53) * ((p.k : ℝ) / (z : ℝ)) := by
      field_simp
    rw [heq]
    have hfrac : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) / (z : ℝ) ^ 53 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) ≤ (z : ℝ) := by
        push_cast at hzK; linarith
      exact h1.trans (le_self_pow₀ (by linarith) (by norm_num))
    exact mul_le_of_le_one_left (by positivity) hfrac
  · unfold precision LW.crude
    positivity
  · have hA_i : A ^ i ≤ Real.exp (p.k : ℝ) := by
      dsimp only [A]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hbud : p.budget = (p.k : ℝ) / (z : ℝ) ^ 54 := rfl
      rw [hbud]
      have h1 : (i : ℝ) * ((d : ℝ) + 1) ≤ (z : ℝ) ^ 54 := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
        have h2 : (i : ℝ) * ((d : ℝ) + 1) ≤ (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) := by
          have hi1 : (i : ℝ) ≤ (K : ℝ) * ((i : ℝ) + 1) := by
            have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1) hK1
            linarith
          exact mul_le_mul_of_nonneg_right hi1 (by positivity)
        have h3 : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) ≤ (z : ℝ) := by
          push_cast at hzK; linarith
        exact (h2.trans h3).trans (le_self_pow₀ (by linarith) (by norm_num))
      have hdiv : (i : ℝ) * ((d : ℝ) + 1) / (z : ℝ) ^ 54 ≤ 1 :=
        (div_le_one (by positivity)).mpr h1
      have heq : (i : ℝ) * (((d : ℝ) + 1) * ((p.k : ℝ) / (z : ℝ) ^ 54)) =
          ((i : ℝ) * ((d : ℝ) + 1) / (z : ℝ) ^ 54) * (p.k : ℝ) := by ring
      rw [heq]
      exact mul_le_of_le_one_left (by positivity) hdiv
    have hcrude : LW.crude i B (A ^ i * A) ^ K ≤ Real.exp (2 * (p.k : ℝ)) := by
      have h1 : LW.crude i B (A ^ i * A) ≤
          Real.exp (1 + (i : ℝ) + B + ((i : ℝ) + 1) * ((d : ℝ) + 1) * p.budget) := by
        unfold LW.crude
        have hprod1 : 1 ≤ (A ^ i * A) * Real.exp B :=
          one_le_mul_of_one_le_of_one_le hAiA_ge (Real.one_le_exp (by linarith))
        have h2 : 1 + (i : ℝ) * ((A ^ i * A) * Real.exp B) ≤
            (1 + (i : ℝ)) * ((A ^ i * A) * Real.exp B) := by nlinarith
        calc
          1 + (i : ℝ) * ((A ^ i * A) * Real.exp B)
              ≤ (1 + (i : ℝ)) * ((A ^ i * A) * Real.exp B) := h2
          _ ≤ Real.exp (1 + (i : ℝ)) * (Real.exp (((i : ℝ) + 1) * ((d : ℝ) + 1) * p.budget) *
                Real.exp B) := by
              rw [hAiA]
              gcongr
              exact self_le_exp _
          _ = Real.exp (1 + (i : ℝ) + B + ((i : ℝ) + 1) * ((d : ℝ) + 1) * p.budget) := by
              simp only [← Real.exp_add]; ring_nf
      calc
        LW.crude i B (A ^ i * A) ^ K
            ≤ Real.exp (1 + (i : ℝ) + B + ((i : ℝ) + 1) * ((d : ℝ) + 1) * p.budget) ^ K :=
              pow_le_pow_left₀ (by unfold LW.crude; positivity) h1 _
        _ = Real.exp ((K : ℝ) * (1 + (i : ℝ) + B) +
              (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) * p.budget) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (2 * (p.k : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hterm1 : (K : ℝ) * (1 + (i : ℝ) + B) ≤ (p.k : ℝ) := hm.trans hk_ge_m
              have hterm2 : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) * p.budget ≤ (p.k : ℝ) := by
                have hbud : p.budget = (p.k : ℝ) / (z : ℝ) ^ 54 := rfl
                rw [hbud]
                have h1 : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) ≤ (z : ℝ) ^ 54 := by
                  have h2 : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) ≤ (z : ℝ) := by
                    push_cast at hzK; linarith
                  exact h2.trans (le_self_pow₀ (by linarith) (by norm_num))
                have hdiv : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) / (z : ℝ) ^ 54 ≤ 1 :=
                  (div_le_one (by positivity)).mpr h1
                have heq : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) * ((p.k : ℝ) / (z : ℝ) ^ 54) =
                    ((K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) / (z : ℝ) ^ 54) * (p.k : ℝ) := by ring
                rw [heq]
                exact mul_le_of_le_one_left (by positivity) hdiv
              linarith
    calc
      A ^ i * p.precision * LW.crude i B (A ^ i * A) ^ K
          ≤ Real.exp (p.k : ℝ) * p.precision * Real.exp (2 * (p.k : ℝ)) := by
            unfold precision LW.crude at *; gcongr
      _ = Real.exp (3 * (p.k : ℝ) - (z : ℝ) ^ 44 * (p.k : ℝ)) := by
            dsimp only [p, precision]; simp only [← Real.exp_add]; ring_nf
      _ ≤ p.goal := by
            dsimp only [p, goal]
            apply Real.exp_le_exp.mpr
            have hz43 : (1 : ℝ) ≤ (z : ℝ) ^ 43 := one_le_pow₀ (by linarith)
            have hz44 : 4 * (z : ℝ) ^ 43 ≤ (z : ℝ) ^ 44 := by
              have h1 := mul_le_mul_of_nonneg_right hz4 (by positivity : (0 : ℝ) ≤ (z : ℝ) ^ 43)
              have h2 : (z : ℝ) * (z : ℝ) ^ 43 = (z : ℝ) ^ 44 := by ring
              linarith
            have hcmp : 3 + (z : ℝ) ^ 43 ≤ (z : ℝ) ^ 44 := by linarith
            have hmul := mul_le_mul_of_nonneg_right hcmp (by positivity : (0 : ℝ) ≤ (p.k : ℝ))
            linarith
end OAI.NumberTheory.Transcendence.Exponential.ME
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Ramanujan ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology
def qmap : ℂ → ℂ := Function.Periodic.qParam 1
lemma qmap_apply (z : ℂ) : qmap z = exp ((2 * π * I) * z) := by
  simp [qmap, Function.Periodic.qParam]
lemma norm_qmap_lt (z : ℍ) : ‖qmap z‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
lemma exists_qmap {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) : ∃ z : ℍ, qmap z = q :=
  ⟨⟨_, Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩,
    Function.Periodic.qParam_right_inv one_ne_zero hq0⟩
lemma hasDerivAt_qmap (z : ℂ) : HasDerivAt qmap ((2 * π * I) * qmap z) z := by
  rw [funext qmap_apply]
  simpa [mul_comm ((2 * π * I))] using ((hasDerivAt_id' z).const_mul ((2 * π * I))).cexp
lemma tendsto_qmap : Tendsto (fun z : ℍ => qmap z) atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty one_pos
structure InQ (f : ℍ → ℂ) (g : ℂ → ℂ) : Prop where
  an {q : ℂ} : ‖q‖ < 1 → AnalyticAt ℂ g q
  eq (z : ℍ) : f z = g (qmap z)
namespace InQ
variable {f : ℍ → ℂ} {g : ℂ → ℂ}
lemma tendsto (h : InQ f g) : Tendsto f atImInfty (𝓝 (g 0)) := by
  rw [funext h.eq]
  exact (h.an (by simp)).continuousAt.tendsto.comp tendsto_qmap
lemma diff (h : InQ f g) : InQ (D f) (fun q => q * deriv g q) := by
  refine ⟨fun hq => analyticAt_id.mul (h.an hq).deriv, fun z => ?_⟩
  have he : f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] g ∘ qmap := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, h.eq, ofComplex_apply_of_im_pos hw]
    rfl
  rw [normalizedDerivOfComplex, he.deriv_eq,
    ((h.an (norm_qmap_lt z)).differentiableAt.hasDerivAt.comp _ (hasDerivAt_qmap z)).deriv]
  rw [← div_eq_inv_mul, div_eq_iff two_pi_I_ne_zero]
  ring
lemma tendsto_diff (h : InQ f g) : Tendsto (D f) atImInfty (𝓝 0) := by
  simpa only [zero_mul] using h.diff.tendsto
end InQ
lemma inQ_ofHasSum {f : ℍ → ℂ} {a : ℕ → ℂ}
    (h : ∀ z : ℍ, HasSum (fun n => a n * qmap z ^ n) (f z)) :
    InQ f (fun q => ∑' n, a n * q ^ n) := by
  refine ⟨?_, fun z => (h z).tsum_eq.symm⟩
  intro q hq
  simp only [← smul_eq_mul, ← FormalMultilinearSeries.ofScalars_sum_eq]
  apply FormalMultilinearSeries.analyticOnNhd
  obtain ⟨r,hqr,hr⟩ := exists_between hq
  have hr0 : 0 < r := (norm_nonneg q).trans_lt hqr
  obtain ⟨z,hz⟩ := exists_qmap (q := (r : ℂ)) (by simpa [abs_of_pos hr0]) (by exact_mod_cast hr0.ne')
  have hed : edist q 0 < (r.toNNReal : ENNReal) := by
    change edist q 0 < ENNReal.ofReal r
    rwa [edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff hr0]
  refine lt_of_lt_of_le hed (FormalMultilinearSeries.le_radius_of_summable _ ?_)
  simpa [hz, norm_mul, abs_of_pos hr0, hr0.le, FormalMultilinearSeries.ofScalars_norm]
    using (h z).summable.norm
lemma sum_E2 (z : ℍ) :
    HasSum (fun n => (eisCoeff 1 (-24) n : ℂ) * qmap z ^ n) (E2 z) := by
  simpa [qmap_apply, eisCoeff] using hasSum_qExpansion_E2 z
lemma sum_modular {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    HasSum (fun n => (qExpansion 1 f).coeff n * qmap z ^ n) (f z) :=
  UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) z
lemma qexp_E4 (n : ℕ) :
    (qExpansion 1 E₄).coeff n = (eisCoeff 3 240 n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨2,rfl⟩]
  norm_num [eisCoeff, show bernoulli 4 = -1 / 30 by decide +kernel]
lemma qexp_E6 (n : ℕ) :
    (qExpansion 1 E₆).coeff n = (eisCoeff 5 (-504) n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨3,rfl⟩]
  norm_num [eisCoeff, show bernoulli 6 = 1 / 42 by decide +kernel]
lemma sum_E4 (z : ℍ) :
    HasSum (fun n => (eisCoeff 3 240 n : ℂ) * qmap z ^ n) (E₄ z) := by
  simpa only [qexp_E4] using sum_modular E₄ z
lemma sum_E6 (z : ℍ) :
    HasSum (fun n => (eisCoeff 5 (-504) n : ℂ) * qmap z ^ n) (E₆ z) := by
  simpa only [qexp_E6] using sum_modular E₆ z
lemma eis_zero (p : ℕ) (c : ℤ) : eis p c 0 = 1 := by
  rw [eis, tsum_eq_single 0 (by intros; rw [zero_pow (by assumption), mul_zero])]
  simp [eisCoeff]
lemma inQ_E2 : InQ E2 eq2 := inQ_ofHasSum sum_E2
lemma tendsto_E2 : Tendsto E2 atImInfty (𝓝 1) := by
  simpa only [eq2, eis_zero] using inQ_E2.tendsto
lemma inQ_E4 : InQ E₄ eq4 := inQ_ofHasSum sum_E4
lemma tendsto_E4 : Tendsto E₄ atImInfty (𝓝 1) := by
  simpa only [eq4, eis_zero] using inQ_E4.tendsto
lemma inQ_E6 : InQ E₆ eq6 := inQ_ofHasSum sum_E6
lemma tendsto_E6 : Tendsto E₆ atImInfty (𝓝 1) := by
  simpa only [eq6, eis_zero] using inQ_E6.tendsto
lemma modular_slash {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2,ℤ)) :
    ⇑f ∣[k] γ = ⇑f :=
  SlashInvariantForm.slash_action_eqn f _ ⟨γ,rfl⟩
lemma sub_slash (k : ℤ) (γ : SL(2,ℤ)) (f g : ℍ → ℂ) :
    (f - g) ∣[k] γ = f ∣[k] γ - g ∣[k] γ := by
  ext z
  simp [SL_slash_apply, sub_mul]
private lemma low {k : ℤ} (hk : k < 12) {f : ℍ → ℂ} {a : ℂ}
    (g : ModularForm 𝒮ℒ k) (hg : Tendsto g atImInfty (𝓝 1))
    (hf : MDiff f) (hs : ∀ γ : SL(2,ℤ), f ∣[k] γ = f)
    (ha : Tendsto f atImInfty (𝓝 a)) (z : ℍ) : f z = a * g z := by
  have s (γ : SL(2,ℤ)) : (f - a • ⇑g) ∣[k] γ = f - a • ⇑g := by
    rw [sub_slash, hs, SL_smul_slash, modular_slash]
  let F : CuspForm 𝒮ℒ k :=
    { toFun := f - a • ⇑g
      slash_action_eq' := fun _ ⟨γ,hγ⟩ => hγ ▸ s γ
      holo' := hf.sub ((ModularFormClass.holo g).const_smul _)
      zero_at_cusps' := by
        intro _ hc
        apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr
        intro γ _
        rw [s]
        change Tendsto _ atImInfty (𝓝 (0 : ℂ))
        simpa using! ha.sub (hg.const_mul a) }
  apply sub_eq_zero.mp
  change F z = 0
  rw [rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) F]
  rfl
private lemma low_serre {k : ℤ} (hk : k + 2 < 12)
    (f : ModularForm 𝒮ℒ k) (hf : Tendsto f atImInfty (𝓝 1))
    (hf' : Tendsto (D f) atImInfty (𝓝 0))
    (g : ModularForm 𝒮ℒ (k + 2)) (hg : Tendsto g atImInfty (𝓝 1))
    (z : ℍ) :
    serreDerivative k f z = (-(k : ℂ) * 12⁻¹) * g z := by
  have hd := ModularFormClass.holo f
  refine low hk g hg (serreDerivative_mdifferentiable _ hd)
    (fun γ => serreDerivative_slash_invariant hd (modular_slash f γ)) ?_ z
  rw [serreDerivative_eq]
  simpa using hf'.sub ((tendsto_E2.const_mul ((k : ℂ) * 12⁻¹)).mul hf)
theorem diff_E4 (z : ℍ) : D E₄ z = (E2 z * E₄ z - E₆ z) / 3 := by
  have h := low_serre (k := 4) (by decide) E₄ tendsto_E4 inQ_E4.tendsto_diff E₆ tendsto_E6 z
  rw [serreDerivative_apply] at h
  push_cast at h
  linear_combination h
theorem diff_E6 (z : ℍ) : D E₆ z = (E2 z * E₆ z - E₄ z ^ 2) / 2 := by
  have hg : Tendsto (fun z => E₄ z * E₄ z) atImInfty (𝓝 1) := by simpa using tendsto_E4.mul tendsto_E4
  have h := low_serre (k := 6) (by decide) E₆ tendsto_E6 inQ_E6.tendsto_diff (E₄.mul E₄) hg z
  change _ = _ * (E₄ z * E₄ z) at h
  rw [serreDerivative_apply] at h
  push_cast at h
  linear_combination h
lemma denom_SL (γ : SL(2,ℤ)) (z : ℂ) :
    denom γ z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by
  simp [denom]
lemma E2_slash (γ : SL(2,ℤ)) (z : ℍ) :
    (E2 ∣[(2 : ℤ)] γ) z = E2 z + 12 * ((2 * π * I))⁻¹ * ((γ 1 0 : ℂ) / denom γ z) := by
  rw [E2_slash_action, riemannZeta_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [denom_ne_zero, hπ, I_ne_zero]
  ring_nf
  rw [I_sq]
  ring
private lemma diff_E2_slash (γ : SL(2,ℤ)) (z : ℍ) :
    D (E2 ∣[(2 : ℤ)] γ) z = D E2 z - 12 * (((2 * π * I))⁻¹ * ((γ 1 0 : ℂ) / denom γ z)) ^ 2 := by
  have he : (E2 ∣[(2 : ℤ)] γ) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)]
      fun w => (E2 ∘ ofComplex) w + 12 * ((2 * π * I))⁻¹ * ((γ 1 0 : ℂ) / denom γ w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, E2_slash, Function.comp_apply, ofComplex_apply_of_im_pos hw]
  have hd : HasDerivAt (denom γ) (γ 1 0 : ℂ) z := by
    rw [funext (denom_SL γ)]
    simpa using ((hasDerivAt_id' (z : ℂ)).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
  have he2 := (mdifferentiableAt_iff.mp (E2_mdifferentiable z)).hasDerivAt
  rw [normalizedDerivOfComplex, normalizedDerivOfComplex, he.deriv_eq,
    (he2.fun_add (((hasDerivAt_const _ (γ 1 0 : ℂ)).fun_div hd (denom_ne_zero γ z)).const_mul _)).deriv]
  ring
theorem diff_E2 (z : ℍ) : D E2 z = (E2 z ^ 2 - E₄ z) / 12 := by
  have hd := E2_mdifferentiable
  let f := D E2 - ((12 : ℂ)⁻¹) • (E2 * E2)
  have hfd : MDiff f :=
    (normalizedDerivOfComplex_mdifferentiable hd).sub ((hd.mul hd).const_smul _)
  have hs (γ : SL(2,ℤ)) : f ∣[(4 : ℤ)] γ = f := by
    funext w
    have h := diff_E2_slash γ w
    rw [normalizedDerivOfComplex_SL_slash hd, Pi.sub_apply, E2_slash] at h
    push_cast at h
    change (f ∣[(2 + 2 : ℤ)] γ) w = f w
    dsimp only [f]
    rw [sub_slash, SL_smul_slash, mul_slash_SL2]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, E2_slash]
    rw [show (2 + 2 : ℤ) = 4 by decide]
    linear_combination h
  have ht : Tendsto f atImInfty (𝓝 (-(12 : ℂ)⁻¹)) := by
    simpa using! inQ_E2.tendsto_diff.sub ((tendsto_E2.mul tendsto_E2).const_mul (12 : ℂ)⁻¹)
  have h := low (by decide) E₄ tendsto_E4 hfd hs ht z
  change D E2 z - 12⁻¹ * (E2 z * E2 z) = _ at h
  linear_combination h
lemma hasDerivAt_normalized {f : ℍ → ℂ} (hf : MDiff f) (z : ℍ) :
    HasDerivAt (f ∘ ofComplex) ((2 * π * I) * D f z) z := by
  rw [normalizedDerivOfComplex, mul_inv_cancel_left₀ two_pi_I_ne_zero]
  exact (mdifferentiableAt_iff.mp (hf z)).hasDerivAt
theorem hasDerivAt_E2 (z : ℍ) :
    HasDerivAt (E2 ∘ ofComplex) ((2 * π * I) * ((E2 z ^ 2 - E₄ z) / 12)) z := by
  rw [← diff_E2]
  exact hasDerivAt_normalized E2_mdifferentiable _
theorem hasDerivAt_E4 (z : ℍ) :
    HasDerivAt (E₄ ∘ ofComplex) ((2 * π * I) * ((E2 z * E₄ z - E₆ z) / 3)) z := by
  rw [← diff_E4]
  exact hasDerivAt_normalized (ModularFormClass.holo _) _
theorem hasDerivAt_E6 (z : ℍ) :
    HasDerivAt (E₆ ∘ ofComplex) ((2 * π * I) * ((E2 z * E₆ z - E₄ z ^ 2) / 2)) z := by
  rw [← diff_E6]
  exact hasDerivAt_normalized (ModularFormClass.holo _) _
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Order ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology
def ord (z : ℍ) (f : ℍ → ℂ) : ℕ∞ := analyticOrderAt (f ∘ ofComplex) z
section
variable {f g : ℍ → ℂ}
lemma anOn (hf : MDiff f) : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet
lemma an (hf : MDiff f) (z : ℍ) : AnalyticAt ℂ (f ∘ ofComplex) (z : ℂ) := anOn hf _ z.im_pos
variable {z : ℍ}
lemma ord_eq_zero (hf : MDiff f) : ord z f = 0 ↔ f z ≠ 0 := by
  rw [ord, (an hf z).analyticOrderAt_eq_zero, Function.comp_apply, ofComplex_apply]
lemma ord_zero (z : ℍ) : ord z 0 = ⊤ := analyticOrderAt_eq_top.mpr (.of_forall fun _ => rfl)
lemma ord_eq_top (hf : MDiff f) : ord z f = ⊤ ↔ f = 0 := by
  constructor
  · intro h
    have he := (anOn hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_im_gt 0).isPreconnected z.im_pos (analyticOrderAt_eq_top.mp h)
    funext w
    simpa only [Function.comp_apply, ofComplex_apply, Pi.zero_apply] using he w.im_pos
  · rintro rfl
    exact ord_zero z
lemma le_ord_add : min (ord z f) (ord z g) ≤ ord z (f + g) :=
  le_analyticOrderAt_add
lemma ord_add_of_lt (h : ord z f < ord z g) : ord z (f + g) = ord z f :=
  analyticOrderAt_add_eq_left_of_lt h
lemma ord_mul (hf : MDiff f) (hg : MDiff g) :
    ord z (f * g) = ord z f + ord z g :=
  analyticOrderAt_mul (an hf z) (an hg z)
lemma ord_pow (hf : MDiff f) (n : ℕ) : ord z (f ^ n) = n • ord z f :=
  analyticOrderAt_pow (an hf z) n
lemma D_germ (f : ℍ → ℂ) (z : ℍ) :
    D f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] (fun _ => ((2 * π * I))⁻¹) * deriv (f ∘ ofComplex) := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  rw [Function.comp_apply, normalizedDerivOfComplex, ofComplex_apply_of_im_pos hw]
  rfl
lemma ord_D (hf : MDiff f) (hz : f z = 0) : ord z (D f) + 1 = ord z f := by
  have h₀ : (f ∘ ofComplex) z = 0 := by rw [Function.comp_apply, ofComplex_apply, hz]
  unfold ord
  rw [analyticOrderAt_congr (D_germ f z),
    analyticOrderAt_mul analyticAt_const (an hf z).deriv,
    analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero two_pi_I_ne_zero), zero_add]
  simpa only [h₀, sub_zero] using (an hf z).analyticOrderAt_deriv_add_one
lemma serre_zero (k : ℂ) : serreDerivative k 0 = 0 := by
  rw [serreDerivative_eq,
    show D 0 = 0 from normalizedDerivOfComplex_const 0]
  ext
  simp
lemma serre_as_add (k : ℂ) (f : ℍ → ℂ) :
    serreDerivative k f = D f + ((fun _ => -(k * 12⁻¹)) * E2) * f := by
  ext
  simp [sub_eq_add_neg]
lemma ord_serre (k : ℂ) (hf : MDiff f) (hz : f z = 0) :
    ord z (serreDerivative k f) + 1 = ord z f := by
  have h := ord_D hf hz
  by_cases htop : ord z (D f) = ⊤
  · have h0 : f = 0 := (ord_eq_top (z := z) hf).mp (by rw [← h, htop]; rfl)
    rw [h0, serre_zero, ord_zero]
    rfl
  rw [serre_as_add, ord_add_of_lt, h]
  rw [ord_mul (mdifferentiable_const.mul E2_mdifferentiable) hf, ← h]
  exact ((ENat.lt_add_one_iff htop).mpr le_rfl).trans_le le_add_self
end
namespace InQ
variable {f f' : ℍ → ℂ} {g g' : ℂ → ℂ}
lemma holo (h : InQ f g) : MDiff f := by
  intro z
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have he : f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] g ∘ qmap := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, h.eq, ofComplex_apply_of_im_pos hw]
    rfl
  exact ((h.an (norm_qmap_lt z)).differentiableAt.comp _
    (hasDerivAt_qmap z).differentiableAt).congr_of_eventuallyEq he
lemma const (c : ℂ) : InQ (fun _ => c) (fun _ => c) :=
  ⟨fun _ => analyticAt_const, fun _ => rfl⟩
lemma add (h : InQ f g) (h' : InQ f' g') : InQ (f + f') (g + g') :=
  ⟨fun hq => (h.an hq).add (h'.an hq), fun z => congrArg₂ (· + ·) (h.eq z) (h'.eq z)⟩
lemma mul (h : InQ f g) (h' : InQ f' g') : InQ (f * f') (g * g') :=
  ⟨fun hq => (h.an hq).mul (h'.an hq), fun z => congrArg₂ (· * ·) (h.eq z) (h'.eq z)⟩
lemma pow (h : InQ f g) (n : ℕ) : InQ (f ^ n) (g ^ n) :=
  ⟨fun hq => (h.an hq).pow n, fun z => congrArg (· ^ n) (h.eq z)⟩
end InQ
lemma D_coe : D (UpperHalfPlane.coe) = fun _ => ((2 * π * I))⁻¹ := by
  ext z
  have he : (UpperHalfPlane.coe) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] id := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    rfl
  rw [normalizedDerivOfComplex, he.deriv_eq, deriv_id, mul_one]
inductive LogQ (n : ℕ) : (ℍ → ℂ) → Prop
| base {f : ℍ → ℂ} {g : ℂ → ℂ} (h : InQ f g) (ho : n ≤ analyticOrderAt g 0) : LogQ n f
| add {f g : ℍ → ℂ} (hf : LogQ n f) (hg : LogQ n g) : LogQ n (f + g)
| logMul {f : ℍ → ℂ} (hf : LogQ n f) : LogQ n ((UpperHalfPlane.coe) * f)
namespace LogQ
variable {f g : ℍ → ℂ} {m n : ℕ}
lemma holo (h : LogQ n f) : MDiff f := by
  induction h with
  | base h _ => exact h.holo
  | add _ _ ih ih' => exact ih.add ih'
  | logMul _ ih => exact mdifferentiable_coe.mul ih
lemma of_le (hmn : m ≤ n) (h : LogQ n f) : LogQ m f := by
  induction h with
  | base h ho => exact .base h (le_trans (by exact_mod_cast hmn) ho)
  | add _ _ ih ih' => exact ih.add ih'
  | logMul _ ih => exact ih.logMul
lemma of_inQ {a : ℂ → ℂ} (h : InQ f a) : LogQ 0 f := .base h (by simp)
lemma const (c : ℂ) : LogQ 0 (fun _ => c) := of_inQ (.const c)
lemma coe : LogQ 0 (UpperHalfPlane.coe) := by
  simpa only [mul_one] using (show LogQ 0 ((UpperHalfPlane.coe) * 1) from (const 1).logMul)
lemma zero : LogQ n 0 :=
  .base (.const 0) (by rw [analyticOrderAt_eq_top.mpr (.of_forall fun _ => rfl)]; exact le_top)
lemma mul (h : LogQ m f) (h' : LogQ n g) : LogQ (m + n) (f * g) := by
  induction h with
  | base h ho =>
    induction h' with
    | base h' ho' =>
      refine .base (h.mul h') ?_
      rw [analyticOrderAt_mul (h.an (by simp)) (h'.an (by simp)), Nat.cast_add]
      exact add_le_add ho ho'
    | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'
    | logMul _ ih => rw [mul_left_comm]; exact ih.logMul
  | add _ _ ih ih' => rw [add_mul]; exact ih.add ih'
  | logMul _ ih => rw [mul_assoc]; exact ih.logMul
lemma mul' (h : LogQ 0 f) (h' : LogQ n g) : LogQ n (f * g) := by
  simpa only [zero_add] using h.mul h'
lemma diff (h : LogQ n f) : LogQ n (D f) := by
  induction h with
  | @base f a h ho =>
    refine .base h.diff ?_
    change _ ≤ analyticOrderAt (id * deriv a) 0
    have ha := h.an (by simp : ‖(0 : ℂ)‖ < 1)
    rw [analyticOrderAt_mul analyticAt_id ha.deriv, analyticOrderAt_id]
    apply le_trans ho
    by_cases haz : a 0 = 0
    · rw [add_comm, ha.analyticOrderAt_deriv_add_one]
      simp [haz]
    · rw [ha.analyticOrderAt_eq_zero.mpr haz]
      exact zero_le
  | add hf hg ih ih' =>
    rw [normalizedDerivOfComplex_add _ _ hf.holo hg.holo]
    exact ih.add ih'
  | logMul hf ih =>
    rw [normalizedDerivOfComplex_mul _ _ mdifferentiable_coe hf.holo, D_coe]
    exact ((const _).mul' hf).add ih.logMul
lemma serre (k : ℂ) (h : LogQ n f) : LogQ n (serreDerivative k f) := by
  rw [serre_as_add]
  exact h.diff.add (((const _).mul (of_inQ inQ_E2)).mul' h)
open Polynomial
private lemma fiber (h : LogQ n f) :
    ∃ a : ℂ → ℂ, (∀ {q}, ‖q‖ < 1 → AnalyticAt ℂ a q) ∧ n ≤ analyticOrderAt a 0 ∧
      ∀ q, ∃ p : Polynomial ℂ, p.eval 0 = a q ∧ ∀ z : ℍ, qmap z = q → f z = p.eval (z : ℂ) := by
  induction h with
  | @base f a h ho =>
    refine ⟨a, fun hq => h.an hq, ho, fun q =>
      ⟨C (a q), eval_C, fun z hz => ?_⟩⟩
    rw [h.eq, hz, eval_C]
  | add _ _ ih ih' =>
    obtain ⟨a, ha, hao, hh⟩ := ih
    obtain ⟨b, hb, hbo, hh'⟩ := ih'
    refine ⟨a + b, fun hq => (ha hq).add (hb hq),
      (le_min hao hbo).trans le_analyticOrderAt_add, fun q => ?_⟩
    obtain ⟨p, hp, hpz⟩ := hh q
    obtain ⟨r, hr, hrz⟩ := hh' q
    exact ⟨p + r, by rw [eval_add, hp, hr, Pi.add_apply],
      fun z hz => by rw [eval_add, Pi.add_apply, hpz z hz, hrz z hz]⟩
  | logMul _ ih =>
    obtain ⟨_, _, _, hh⟩ := ih
    refine ⟨fun _ => 0, fun _ => analyticAt_const, ?_, fun q => ?_⟩
    · rw [analyticOrderAt_eq_top.mpr (.of_forall fun _ => rfl)]
      exact le_top
    · obtain ⟨p, _, hp⟩ := hh q
      exact ⟨X * p, by simp, fun z hz => by rw [Pi.mul_apply, hp z hz, eval_mul, eval_X]⟩
lemma descend (h : LogQ n f) (hp : Function.Periodic (f ∘ ofComplex) 1) :
    ∃ a, InQ f a ∧ n ≤ analyticOrderAt a 0 := by
  have hq : Function.Periodic qmap 1 := by
    intro z
    rw [qmap_apply, qmap_apply, mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
  obtain ⟨a, ha, hao, hh⟩ := h.fiber
  refine ⟨a, ⟨fun hq => ha hq, fun z => ?_⟩, hao⟩
  obtain ⟨p, hp0, he⟩ := hh (qmap z)
  suffices p = C (f z) by rw [← hp0, this, eval_C]
  refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
    (f := fun k : ℕ => (z : ℂ) + k)
    (fun _ _ he => by exact_mod_cast add_left_cancel he)).mono ?_)
  rintro _ ⟨k, rfl⟩
  change p.eval _ = (C _).eval _
  let w : ℍ := ⟨(z : ℂ) + k, by simpa using z.im_pos⟩
  have hw : qmap w = qmap z := by simpa using hq.nat_mul k z
  change p.eval (w : ℂ) = _
  rw [eval_C, ← he w hw]
  have hpe : (f ∘ ofComplex) w = (f ∘ ofComplex) z := by
    simpa only [mul_one] using hp.nat_mul k z
  simpa only [Function.comp_apply, ofComplex_apply] using hpe
end LogQ
def Vanish (v : Option ℍ) (n : ℕ) (f : ℍ → ℂ) : Prop :=
  match v with
  | none => LogQ n f
  | some z => MDiff f ∧ n ≤ ord z f
namespace Vanish
variable {v : Option ℍ} {m n : ℕ} {f g : ℍ → ℂ}
lemma of_le (hmn : m ≤ n) (h : Vanish v n f) : Vanish v m f := by
  cases v with
  | none => exact LogQ.of_le hmn h
  | some _ => exact ⟨h.1, le_trans (by exact_mod_cast hmn) h.2⟩
lemma of_log (v : Option ℍ) (h : LogQ 0 f) : Vanish v 0 f := by
  cases v
  · exact h
  · exact ⟨h.holo, by simp⟩
lemma const (c : ℂ) : Vanish v 0 (fun _ => c) := of_log _ (.const _)
lemma zero : Vanish v n 0 := by
  cases v
  · exact LogQ.zero
  · exact ⟨mdifferentiable_const, by rw [ord_zero]; exact le_top⟩
lemma add (h : Vanish v n f) (h' : Vanish v n g) : Vanish v n (f + g) := by
  cases v
  · exact LogQ.add h h'
  · exact ⟨h.1.add h'.1, (le_min h.2 h'.2).trans le_ord_add⟩
lemma mul (h : Vanish v m f) (h' : Vanish v n g) : Vanish v (m + n) (f * g) := by
  cases v
  · exact LogQ.mul h h'
  · refine ⟨h.1.mul h'.1, ?_⟩
    rw [ord_mul h.1 h'.1, Nat.cast_add]
    exact add_le_add h.2 h'.2
lemma smul (c : ℂ) (h : Vanish v n f) : Vanish v n (c • f) := by
  simpa only [zero_add] using! (const c).mul h
lemma pow (h : Vanish v n f) (k : ℕ) : Vanish v (n * k) (f ^ k) := by
  induction k with
  | zero => rw [mul_zero, pow_zero]; exact const 1
  | succ k ih => rw [Nat.mul_succ, pow_succ]; exact ih.mul h
lemma serre (k : ℂ) (h : Vanish v n f) : Vanish v (n - 1) (serreDerivative k f) := by
  cases v with
  | none => exact LogQ.of_le (Nat.sub_le ..) (LogQ.serre k h)
  | some z =>
    refine ⟨serreDerivative_mdifferentiable _ h.1, ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      have hpos : 0 < ord z f := lt_of_lt_of_le (by simp) h.2
      have h0 : f z = 0 := by
        by_contra he
        exact hpos.ne' ((ord_eq_zero h.1).mpr he)
      have hh := h.2
      rw [← ord_serre k h.1 h0, Nat.cast_add, Nat.cast_one] at hh
      exact (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hh
variable {α : Type*}
lemma sum (s : Finset α) (F : α → ℍ → ℂ) (h : ∀ i, Vanish v n (F i)) :
    Vanish v n (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (v := v) (n := n))
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih
lemma prod (s : Finset α) (F : α → ℍ → ℂ) (N : α → ℕ)
    (h : ∀ i, Vanish v (N i) (F i)) :
    Vanish v (∑ i ∈ s, N i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact const 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih
lemma det [DecidableEq α] [Fintype α] (M : Matrix α α (ℍ → ℂ)) (N : α → ℕ)
    (h : ∀ i j, Vanish v (N j) (M i j)) :
    Vanish v (∑ j, N j) M.det := by
  rw [Matrix.det_apply']
  refine sum _ _ fun σ => ?_
  have hp := prod Finset.univ (fun j => M (σ j) j) N (fun j => h _ j)
  let a : ℤ := (Equiv.Perm.sign σ : ℤ)
  have ha : Vanish v 0 (a : ℍ → ℂ) := by
    simpa only [Pi.intCast_def] using (const (v := v) (a : ℂ))
  simpa only [zero_add] using ha.mul hp
end Vanish
section LevelOne
lemma periodic_one {f : ℍ → ℂ} {k : ℤ} (hs : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    Function.Periodic (f ∘ ofComplex) 1 := by
  let F : SlashInvariantForm 𝒮ℒ k := ⟨f, fun _ ⟨γ, hγ⟩ => hγ ▸ hs γ⟩
  simpa only [ofReal_one] using!
    SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL
def ofBounded (f : ℍ → ℂ) {k : ℤ} (hf : MDiff f) (hb : IsBoundedAtImInfty f)
    (hs : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) : ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ hs γ
  holo' := hf
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ => by rwa [hs]
def ofLogQ (f : ℍ → ℂ) {k : ℤ} (h : LogQ 0 f)
    (hs : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) : ModularForm 𝒮ℒ k :=
  ofBounded f h.holo
    (by
      obtain ⟨_, ha, _⟩ := h.descend (periodic_one hs)
      exact ha.tendsto.isBigO_one ℝ)
    hs
lemma InQ.an_zero {f : ℍ → ℂ} {g : ℂ → ℂ} (h : InQ f g) :
    AnalyticAt ℂ g 0 := h.an (by simp)
lemma InQ.unique {f : ℍ → ℂ} {g g' : ℂ → ℂ}
    (h : InQ f g) (h' : InQ f g') : g =ᶠ[𝓝 0] g' := by
  apply (h.an_zero.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    h'.an_zero.continuousAt).mp
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hq'
  obtain ⟨z, rfl⟩ := exists_qmap (mem_ball_zero_iff.mp hq') hq
  rw [← h.eq, ← h'.eq]
lemma inQ_cuspFunction {k : ℤ} (F : ModularForm 𝒮ℒ k) :
    InQ F (cuspFunction 1 F) := by
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL
  exact
    { an := fun hq =>
        (differentiableOn_cuspFunction_ball one_pos hp
            (ModularFormClass.holo F) (ModularFormClass.bdd_at_infty F)).analyticOnNhd
          Metric.isOpen_ball _ (mem_ball_zero_iff.mpr hq)
      eq := fun z => (eq_cuspFunction z one_ne_zero hp).symm }
lemma order_le {k : ℤ} (F : ModularForm 𝒮ℒ k) (hne : F ≠ 0)
    {n : ℕ} (h : LogQ n F) : n ≤ k.toNat / 12 := by
  obtain ⟨a, ha, hao⟩ := h.descend (periodic_one (modular_slash F))
  have hc := inQ_cuspFunction F
  rw [analyticOrderAt_congr (ha.unique hc),
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hc.an_zero] at hao
  have ho : n ≤ (qExpansion 1 F).order := by
    refine PowerSeries.le_order _ _ fun i hi => ?_
    rw [qExpansion_coeff, hao i (by exact_mod_cast hi), mul_zero]
  by_contra! hn
  exact hne (sturm_bound_levelOne (lt_of_lt_of_le (by exact_mod_cast hn) ho))
end LevelOne
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Test ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology
abbrev Frame := ℂ × ℂ
def xFn (v : Frame) (z : ℍ) := v.1 + (2 * π * I) * z * v.2
def bFn (v : Frame) (z : ℍ) := E2 z * xFn v z + 12 * v.2
variable {k d L : ℕ}
def column (c : Col k d) (v : Frame) : ℍ → ℂ :=
  c.val (E₄ : ℍ → ℂ) E₆ (xFn v) (bFn v)
lemma column_apply (c : Col k d) (v : Frame) (z : ℍ) :
    column c v z = c.val (E₄ z) (E₆ z) (xFn v z) (bFn v z) := rfl
lemma log_xFn (v : Frame) : LogQ 0 (xFn v) :=
  (LogQ.const _).add (((LogQ.const _).mul LogQ.coe).mul (LogQ.const _))
lemma log_bFn (v : Frame) : LogQ 0 (bFn v) :=
  ((LogQ.of_inQ inQ_E2).mul (log_xFn v)).add (LogQ.const _)
lemma LogQ.pow {f : ℍ → ℂ} (hf : LogQ 0 f) (n : ℕ) : LogQ 0 (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .const 1
  | succ n ih => rw [pow_succ]; exact ih.mul hf
lemma log_column (c : Col k d) (v : Frame) : LogQ 0 (column c v) :=
  ((((LogQ.of_inQ inQ_E4).pow _).mul ((LogQ.of_inQ inQ_E6).pow _)).mul ((log_xFn v).pow _)).mul
    ((log_bFn v).pow _)
abbrev Coeff (k d : ℕ) := Col k d → ℂ
def columns (v : Frame) : Coeff k d →ₗ[ℂ] ℍ → ℂ where
  toFun a := ∑ c, a c • column c v
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, smul_smul]
lemma columns_eq (v : Frame) (a : Coeff k d) :
    columns v a = ∑ c, a c • column c v := rfl
lemma columns_apply (v : Frame) (a : Coeff k d) (z : ℍ) :
    columns v a z = ∑ c, a c * column c v z := by
  rw [columns_eq, Finset.sum_apply]; rfl
lemma log_columns (v : Frame) (a : Coeff k d) : LogQ 0 (columns v a) := by
  change Vanish none 0 _
  rw [columns_eq]
  exact Vanish.sum _ _ (fun c => Vanish.smul _ (log_column c v))
def testVec (P : ArrayCoeff k d L) (r : ℕ) : Coeff k d := fun c => (P.test r c : ℂ)
def testFn (P : ArrayCoeff k d L) (r : ℕ) (v : Frame) : ℍ → ℂ :=
  columns v (testVec P r)
lemma testFn_apply (P : ArrayCoeff k d L) (r : ℕ) (v : Frame) (z : ℍ) :
    testFn P r v z = P.testCusp r (qmap z) (xFn v z) v.2 := by
  rw [testFn, columns_apply]
  simp only [column_apply, bFn, inQ_E2.eq, inQ_E4.eq, inQ_E6.eq]
  rfl
lemma inQ_testFn (P : ArrayCoeff k d L) (r : ℕ) :
    InQ (testFn P r (1, 0)) (fun q => P.testCusp r q 1 0) where
  an hq := by
    unfold ArrayCoeff.testCusp Col.cusp Col.val
    refine Finset.analyticAt_fun_sum _ (fun c _ => analyticAt_const.mul ?_)
    exact ((((inQ_E4.an hq).pow _).mul ((inQ_E6.an hq).pow _)).mul analyticAt_const).mul
      ((((inQ_E2.an hq).mul analyticAt_const).add analyticAt_const).pow _)
  eq z := by rw [testFn_apply]; simp [xFn]
lemma slash_eq_iff {w : ℤ} (γ : SL(2, ℤ)) (f g : ℍ → ℂ) :
    (f ∣[w] γ = g) ↔ (∀ z, f (γ • z) = denom γ z ^ w * g z) := by
  simp only [funext_iff, SL_slash_apply, zpow_neg, ← div_eq_mul_inv,
    div_eq_iff (zpow_ne_zero _ (denom_ne_zero γ _)), mul_comm _ (denom γ _ ^ w)]
lemma modular_transform {w : ℕ} (f : ModularForm 𝒮ℒ (w : ℤ)) (γ : SL(2, ℤ)) (z : ℍ) :
    f (γ • z) = denom γ z ^ w * f z := by
  rw [(slash_eq_iff γ _ _).mp (modular_slash f γ) z, zpow_natCast]
lemma transform_E4 (γ : SL(2, ℤ)) (z : ℍ) : E₄ (γ • z) = denom γ z ^ 4 * E₄ z :=
  modular_transform E₄ γ z
lemma transform_E6 (γ : SL(2, ℤ)) (z : ℍ) : E₆ (γ • z) = denom γ z ^ 6 * E₆ z :=
  modular_transform E₆ γ z
lemma transform_E2 (γ : SL(2, ℤ)) (z : ℍ) :
    E2 (γ • z) = denom γ z ^ 2 * E2 z + 12 * ((2 * π * I))⁻¹ * (γ 1 0 : ℂ) * denom γ z := by
  have h := E2_slash γ z
  rw [SL_slash_apply, zpow_neg, zpow_ofNat, ← div_eq_mul_inv,
    div_eq_iff (pow_ne_zero _ (denom_ne_zero γ z))] at h
  rw [h]
  field_simp [two_pi_I_ne_zero, denom_ne_zero]
lemma coe_smul_SL (γ : SL(2, ℤ)) (z : ℍ) :
    ↑(γ • z) = ((γ 0 0 : ℂ) * z + γ 0 1) / denom γ z := by
  change (↑((γ : GL (Fin 2) ℝ) • z) : ℂ) = _
  rw [coe_smul_of_det_pos (by simp)]
  simp [num]
lemma det_SL (γ : SL(2, ℤ)) :
    (γ 0 0 : ℂ) * γ 1 1 - (γ 0 1 : ℂ) * γ 1 0 = 1 := by
  have := γ.det_coe
  rw [Matrix.det_fin_two] at this
  exact_mod_cast this
def twist (γ : SL(2, ℤ)) (v : Frame) : Frame :=
  ((γ 1 1 : ℂ) * v.1 + γ 0 1 * ((2 * π * I)) * v.2, (γ 1 0 : ℂ) / ((2 * π * I)) * v.1 + γ 0 0 * v.2)
lemma transform_x (γ : SL(2, ℤ)) (v : Frame) (z : ℍ) :
    xFn v (γ • z) = (denom γ z)⁻¹ * xFn (twist γ v) z := by
  simp only [xFn, twist, coe_smul_SL]
  field_simp [denom_ne_zero, two_pi_I_ne_zero]
  rw [denom_SL]
  ring
lemma transform_b (γ : SL(2, ℤ)) (v : Frame) (z : ℍ) :
    bFn v (γ • z) = denom γ z * bFn (twist γ v) z := by
  have h : v.2 = denom γ z * (twist γ v).2 - ((2 * π * I))⁻¹ * (γ 1 0 : ℂ) * xFn (twist γ v) z := by
    rw [denom_SL]
    simp only [xFn, twist]
    generalize hξ : (2 * π * I) = ξ
    have hξn : ξ ≠ 0 := hξ ▸ two_pi_I_ne_zero
    field_simp
    linear_combination -v.2 * ξ * det_SL γ
  unfold bFn
  rw [transform_E2, transform_x, h]
  field_simp [denom_ne_zero, two_pi_I_ne_zero]
  ring
lemma val_scale (c : Col k d) (E4 E6 X B t : ℂ) (ht : t ≠ 0) :
    c.val (t ^ 4 * E4) (t ^ 6 * E6) (t⁻¹ * X) (t * B) = t ^ (12*k) * c.val E4 E6 X B := by
  have h : t ^ (12*k) = t ^ (4 * c.b + 6 * c.a + c.e) * (t ^ c.x)⁻¹ := by
    rw [c.weight, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ ht)]
  simp only [Col.val, mul_pow, ← pow_mul, inv_pow, h, pow_add]
  ring
lemma transform_columns (γ : SL(2, ℤ)) (v : Frame) (a : Coeff k d) (z : ℍ) :
    columns v a (γ • z) = denom γ z ^ (12*k) * columns (twist γ v) a z := by
  rw [columns_apply, columns_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [column_apply, column_apply, transform_E4, transform_E6, transform_x, transform_b,
    val_scale _ _ _ _ _ _ (denom_ne_zero γ z), mul_left_comm]
lemma slash_columns (γ : SL(2, ℤ)) (v : Frame) (a : Coeff k d) :
    (columns v a) ∣[(12 * k : ℤ)] γ = columns (twist γ v) a := by
  rw [slash_eq_iff]
  intro z
  rw [transform_columns, show (12 * k : ℤ) = ↑(12*k : ℕ) by push_cast; rfl, zpow_natCast]
open ModularGroup in
lemma inversion_test (P : ArrayCoeff k d L) (r : ℕ) (z : ℍ) :
    P.testCusp r (qmap (-1 / z)) 1 0 =
      z ^ (12 * k) * P.testCusp r (qmap z) z (1 / ((2 * π * I))) := by
  have hS : (↑(S • z) : ℂ) = -1 / z := by rw [coe_smul_SL, denom_SL]; simp [S]
  rw [← hS, ← (inQ_testFn P r).eq (S • z)]
  have hv : twist S (1, 0) = (0, 1/((2 * π * I))) := by simp [twist, S]
  have hx : xFn (0, 1/((2 * π * I))) z = z := by
    simp only [xFn, zero_add]
    field_simp [two_pi_I_ne_zero]
  rw [testFn, transform_columns, hv, ← testFn, testFn_apply, hx, denom_SL]
  simp [S]
lemma exists_frame (z : ℍ) (X B : ℂ) : ∃ v : Frame, xFn v z = X ∧ bFn v z = B := by
  let t := (B - E2 z * X) / 12
  exact ⟨(X - (2 * π * I) * z * t, t), by dsimp [xFn]; ring, by dsimp [bFn, xFn, t]; ring⟩
lemma x_line (v w : Frame) (t : ℂ) (z : ℍ) :
    xFn (v + t • w) z = xFn v z + t * xFn w z := by
  simp [xFn]; ring
lemma b_line (v w : Frame) (t : ℂ) (z : ℍ) :
    bFn (v + t • w) z = bFn v z + t * bFn w z := by
  simp [bFn, x_line]; ring
lemma x_zero (z : ℍ) : xFn 0 z = 0 := by simp [xFn]
lemma b_zero (z : ℍ) : bFn 0 z = 0 := by simp [bFn, x_zero]
lemma column_scale (c : Col k d) (v : Frame) (t : ℂ) (z : ℍ) :
    column c (t • v) z = t ^ fiberDegree c.1 * column c v z := by
  rw [column_apply, ← zero_add (t • v), x_line, b_line, x_zero, b_zero, column_apply,
    ← c.fiber_degree, pow_add]
  simp only [Col.val, zero_add, mul_pow]
  ring
open Polynomial
lemma column_poly (c : Col k d) (v w : Frame) (z : ℍ) :
    ∃ p : ℂ[X], p.natDegree < total d ∧ ∀ t : ℂ, column c (v + t • w) z = p.eval t := by
  let l (a b : ℂ) := C a + X * C b
  refine ⟨C (E₄ z ^ c.b * E₆ z ^ c.a) *
    l (xFn v z) (xFn w z) ^ c.x * l (bFn v z) (bFn w z) ^ c.e, ?_, fun t => ?_⟩
  · apply lt_of_le_of_lt (b := 0 + c.x * 1 + c.e * 1)
    · unfold l
      compute_degree!
    · rw [zero_add, mul_one, mul_one, c.fiber_degree]
      unfold total fiberDegree
      omega
  · simp only [column_apply, Col.val, x_line, b_line, l, eval_mul, eval_C, eval_pow, eval_add, eval_X]
lemma columns_poly (a : Coeff k d) (v w : Frame) (z : ℍ) :
    ∃ p : ℂ[X], p.degree < total d ∧ ∀ t : ℂ, columns (v + t • w) a z = p.eval t := by
  choose p hp he using fun c : Col k d => column_poly c v w z
  refine ⟨∑ c, C (a c) * p c, ?_, fun t => ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro n hn
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun c _ => by
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((hp c).trans_le hn), mul_zero]
  · simp only [columns_apply, he, eval_finsetSum, eval_mul, eval_C]
section Density
variable (a : Coeff k d)
private lemma zero_twist {v : Frame} (h : columns v a = 0) (γ : SL(2, ℤ)) :
    columns (twist γ v) a = 0 := by
  rw [← slash_columns, h]; ext; simp [SL_slash_apply]
private lemma zero_line (v w : Frame)
    (h : Set.Infinite {t : ℂ | columns (v + t • w) a = 0}) (t : ℂ) :
    columns (v + t • w) a = 0 := by
  ext z
  obtain ⟨p, -, he⟩ := columns_poly a v w z
  have hp := p.eq_zero_of_infinite_isRoot (h.mono fun t ht => (he t).symm.trans (congrFun ht z))
  rw [he, hp, eval_zero, Pi.zero_apply]
private lemma zero_swap {x y : ℂ} (h : columns (x, y) a = 0) :
    columns (-((2 * π * I)) * y, x / ((2 * π * I))) a = 0 := by
  have he : twist ModularGroup.S (x, y) = (-((2 * π * I)) * y, x / ((2 * π * I))) := by
    simp [twist, ModularGroup.S, div_eq_mul_inv]; ring
  rw [← he]; exact zero_twist a h _
private lemma zero_shear {x y : ℂ} (hy : y ≠ 0) (h : columns (x, y) a = 0) (u : ℂ) :
    columns (u, y) a = 0 := by
  have hh : Set.Infinite {t : ℂ | columns ((x, y) + t • ((2 * π * I) * y, 0)) a = 0} := by
    refine (Set.infinite_range_of_injective (Int.cast_injective (α := ℂ))).mono ?_
    rintro _ ⟨n, rfl⟩
    let γ : SL(2, ℤ) := ⟨!![1, n; 0, 1], by simp [Matrix.det_fin_two]⟩
    have he : (x, y) + (n : ℂ) • ((2 * π * I) * y, 0) = twist γ (x, y) := by
      ext <;> simp [twist, γ, mul_assoc]
    exact show columns _ a = 0 by rw [he]; exact zero_twist a h _
  have he : (u, y) = (x, y) + ((u-x)/((2 * π * I) * y)) • ((2 * π * I) * y, 0) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        div_mul_cancel₀ _ (mul_ne_zero two_pi_I_ne_zero hy)]
      abel
    · simp
  rw [he]
  exact zero_line a _ _ hh _
lemma zero_all_frames {v : Frame} (hv : v ≠ 0) (h : columns v a = 0) (w : Frame) :
    columns w a = 0 := by
  obtain ⟨x, y, hy, hxy⟩ : ∃ x y, y ≠ 0 ∧ columns (x, y) a = 0 := by
    rcases v with ⟨x, y⟩
    by_cases hy : y = 0
    · have hx : x ≠ 0 := fun he => hv (Prod.ext he hy)
      exact ⟨_, _, div_ne_zero hx two_pi_I_ne_zero, zero_swap a h⟩
    · exact ⟨x, y, hy, h⟩
  rcases w with ⟨s, t⟩
  have he (u : ℂ) : (s, (0 : ℂ)) + u • ((0 : ℂ), (1 : ℂ)) = (s, u) := by ext <;> simp
  rw [← he]
  apply zero_line
  refine (Set.finite_singleton (0 : ℂ)).infinite_compl.mono ?_
  intro u hu
  change columns _ a = 0
  rw [he]
  have hh := zero_swap a (zero_shear a hy hxy (u * ((2 * π * I))))
  rw [mul_div_cancel_right₀ _ two_pi_I_ne_zero] at hh
  exact zero_shear a hu hh s
end Density
section Extraction
private lemma extract {ι : Type} [Fintype ι] (n : ι → ℕ) (hinj : Function.Injective n)
    (b : ι → ℂ) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∑ i, b i * x ^ n i = 0) (i : ι) :
    b i = 0 := by
  classical
  have he : ∑ j, C (b j) * X ^ n j = 0 := by
    apply eq_zero_of_infinite_isRoot
    exact hs.mono fun x hx => by
      simpa only [Set.mem_ofPred_eq, IsRoot, eval_finsetSum, eval_mul, eval_C,
        eval_pow, eval_X] using h x hx
  have hz := congrArg (fun p => coeff p (n i)) he
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, hinj.eq_iff] using hz
private lemma extract_modular_part (a : Coeff k d) (h : ∀ v, columns v a = 0)
    (z : ℍ) (j e : Fin d) :
    ∑ n : Fin k, a (j, e, n) * (E₄ z ^ Col.b (j, e, n) * E₆ z ^ Col.a (j, e, n)) = 0 := by
  let b (c : Col k d) := a c * (E₄ z ^ c.b * E₆ z ^ c.a)
  apply extract (fun e : Fin d => 2 * e.val) _ (fun e => ∑ n, b (j, e, n)) _ Set.infinite_univ _ e
  · intro e e' he
    dsimp at he
    exact Fin.ext (by omega)
  intro u _
  apply extract fiberDegree _ (fun j => ∑ e, (∑ n, b (j, e, n)) * u ^ (2 * e.val))
    _ Set.infinite_univ _ j
  · intro i i' he
    unfold fiberDegree at he
    exact Fin.ext (by omega)
  intro t _
  obtain ⟨v, hx, hb⟩ := exists_frame z t (t*u)
  have hv : columns v a z = 0 := congrFun (h v) z
  rw [← hv, columns_apply, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun n _ => ?_
  let c : Col k d := (j, e, n)
  change b c * u ^ c.e * t ^ fiberDegree c.1 = a c * column c v z
  rw [column_apply, hx, hb, ← c.fiber_degree, pow_add, Col.val, mul_pow]
  dsimp only [b]
  ring
lemma infinite_values :
    ((fun z => E₆ z ^ 2 / E₄ z ^ 3) '' {z | E₄ z ≠ 0}).Infinite := by
  have ht : Tendsto (fun z => E₆ z ^ 2 / E₄ z ^ 3) atImInfty (𝓝 1) := by
    simpa using! (tendsto_E6.pow 2).div (tendsto_E4.pow 3) (by simp)
  intro h
  obtain ⟨z, hz, he⟩ := h.isClosed.mem_of_tendsto ht ((tendsto_E4.eventually_ne one_ne_zero).mono
    fun z hz => ⟨z, hz, rfl⟩)
  change E₆ z ^ 2 / E₄ z ^ 3 = 1 at he
  rw [div_eq_one_iff_eq (pow_ne_zero _ hz)] at he
  exact discriminant_ne_zero z (by rw [discriminant_eq_E₄_cube_sub_E₆_sq, he, sub_self, zero_div])
end Extraction
theorem columns_injective {v : Frame} (hv : v ≠ 0) :
    Function.Injective (columns (k := k) (d := d) v) := by
  rw [injective_iff_map_eq_zero]
  intro a h
  funext ⟨j, e, n⟩
  refine extract Fin.val Fin.val_injective (fun n => a (j, e, n)) _ infinite_values ?_ n
  rintro _ ⟨z, hz, rfl⟩
  change E₄ z ≠ 0 at hz
  let m := 3 * k + (d + j.val - e.val)
  apply (mul_eq_zero.mp (show _ * E₄ z ^ m = 0 from ?_)).resolve_right (pow_ne_zero _ hz)
  rw [Finset.sum_mul, ← extract_modular_part a (zero_all_frames a hv h) z j e]
  refine Finset.sum_congr rfl fun n _ => ?_
  let c : Col k d := (j, e, n)
  have hm : m = c.b + 3 * n.val := by dsimp [c, m, Col.b]; omega
  change a c * (E₆ z ^ 2 / E₄ z ^ 3) ^ n.val * E₄ z ^ m =
    a c * (E₄ z ^ c.b * E₆ z ^ (2 * n.val))
  rw [hm, pow_add, pow_mul, pow_mul, div_pow]
  field_simp
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Hermite ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Hermite
open Polynomial
variable {K ι : Type*} [Field K] [Fintype ι]
theorem sum_multiplicity_le (p : K[X]) {x : ι → K} (hx : Function.Injective x) :
    ∑ i, p.rootMultiplicity (x i) ≤ p.natDegree := by
  classical
  rw [← Finset.sum_image (f := fun a => p.rootMultiplicity a) hx.injOn]
  let s := Finset.univ.image x
  calc
    _ ≤ ∑ a ∈ s ∪ p.roots.toFinset, p.rootMultiplicity a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Nat.zero_le _)
    _ = Multiset.card p.roots := by
      simp_rw [← count_roots]
      exact Multiset.sum_count_eq_card
        (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' _
variable {x : ι → K} {m : ι → ℕ}
theorem zero_of_high_multiplicity [CharZero K] (hx : Function.Injective x)
    (p : K[X]) (hd : p.degree < ↑(∑ i, m i : ℕ))
    (h : ∀ i n, n < m i → (derivative^[n] p).eval (x i) = 0) :
    p = 0 := by
  by_contra hp
  rw [degree_eq_natDegree hp, Nat.cast_lt] at hd
  refine (lt_of_le_of_lt (sum_multiplicity_le p hx) hd).not_ge
    (Finset.sum_le_sum fun i _ => ?_)
  by_contra! hi
  exact (lt_rootMultiplicity_of_isRoot_iterate_derivative hp
    (fun n hn => h i n (hn.trans_lt hi))).false
variable (x m) (N : ℕ)
def jets : (Fin N → K) →ₗ[K] (i : ι) → Fin (m i) → K where
  toFun a i n := ∑ r : Fin N, a r *
    (r.val.descFactorial n.val * x i ^ (r.val - n.val))
  map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum]
variable {x m N} [CharZero K]
theorem jets_injective (hx : Function.Injective x) (hm : N ≤ ∑ i, m i) :
    Function.Injective (jets x m N) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h : ∑ r : Fin N, C (a r) * X ^ r.val = 0 := by
    refine zero_of_high_multiplicity (m := m) hx _ ?_ ?_
    · rw [degree_lt_iff_coeff_zero]
      intro n hn
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [coeff_C_mul, coeff_X_pow, if_neg (r.isLt.trans_le (hm.trans hn)).ne', mul_zero]
    · intro i n hn
      simp only [iterate_derivative_sum, iterate_derivative_C_mul,
        iterate_derivative_X_pow_eq_C_mul, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      exact congrFun (congrFun ha i) ⟨n, hn⟩
  funext r
  have := congrArg (fun p => coeff p r.val) h
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_injective.eq_iff] using this
theorem jets_bijective (hx : Function.Injective x) (hm : N = ∑ i, m i) :
    Function.Bijective (jets x m N) := by
  have h := jets_injective hx hm.le
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, hm])).mp h⟩
end OAI.NumberTheory.Transcendence.Hermite
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Dimension ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology
open Module
variable {p : Param} (P : p.ArrayCoeff)
def testSpace : Submodule ℂ (Coeff p.k p.d) :=
  Submodule.span ℂ (Set.range (fun r : Fin p.tests => testVec P r))
def testRank := finrank ℂ (testSpace P)
def testHull : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ (Set.range (fun i : Frame × Fin p.tests => testFn P i.2 i.1))
lemma test_mem (r : Fin p.tests) : testVec P r ∈ testSpace P :=
  Submodule.subset_span ⟨r, rfl⟩
lemma testRank_le : testRank P ≤ p.tests :=
  (finrank_range_le_card (fun r : Fin p.tests => testVec P r)).trans (by simp)
lemma columns_mem (v : Frame) {a : Coeff p.k p.d} (ha : a ∈ testSpace P) :
    columns v a ∈ testHull P := by
  have h : testSpace P ≤ (testHull P).comap (columns v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨(v, r), rfl⟩
  exact h ha
lemma log_testHull (f : ℍ → ℂ) (hf : f ∈ testHull P) : LogQ 0 f := by
  change Vanish none 0 f
  induction hf using Submodule.span_induction with
  | mem _ h => obtain ⟨⟨v, r⟩, rfl⟩ := h; exact log_columns v _
  | zero => exact .zero
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul _ _ _ hx => exact hx.smul _
lemma slash_testHull (f : ℍ → ℂ) (hf : f ∈ testHull P) (γ : SL(2, ℤ)) :
    f ∣[(12 * p.k : ℤ)] γ ∈ testHull P := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨v, r⟩, rfl⟩ := h
    change (testFn P r v) ∣[_] _ ∈ _
    rw [testFn, slash_columns]
    exact columns_mem P _ (test_mem P r)
  | zero => rw [SlashAction.zero_slash]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [SlashAction.add_slash]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [SL_smul_slash]; exact Submodule.smul_mem _ _ hx
def blocks (p : Param) := p.1 ^ 13
private def splitBlocks (p : Param) : Fin p.d ≃ Fin (blocks p) × Fin p.depth :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact pow_add p.1 13 40)
private def block (j : Fin p.d) := (splitBlocks p j).1
private lemma realize (b : Fin (blocks p)) (data : Fin p.d → Fin p.L → ℂ) :
    ∃ a ∈ testSpace P, ∀ c : Col p.k p.d, block c.1 = b →
      a c = ∑ i, (P (c, i) : ℂ) * data c.1 i := by
  let e (j : Fin p.depth) := (splitBlocks p).symm (b, j)
  let x (j : Fin p.depth) : ℂ := frequency (e j)
  have hinj : Function.Injective x := by
    intro i j hij
    have he := frequency_injective (Nat.cast_injective hij)
    exact congrArg Prod.snd ((splitBlocks p).symm.injective he)
  obtain ⟨u, hu⟩ := (Hermite.jets_bijective hinj (m := fun _ => p.L) (N := p.tests)
    (by simp [Param.tests])).surjective (fun j => data (e j))
  refine ⟨∑ r : Fin p.tests, u r • testVec P r,
    Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (test_mem P r)), ?_⟩
  intro c hc
  obtain ⟨j, hj⟩ : ∃ j, e j = c.1 := by
    refine ⟨(splitBlocks p c.1).2, (splitBlocks p).symm_apply_eq.mpr ?_⟩
    exact Prod.ext hc.symm rfl
  have hd (i : Fin p.L) :
      data c.1 i = ∑ r : Fin p.tests, u r * (jet r (frequency c.1) i : ℂ) := by
    rw [← hj]
    unfold jet
    push_cast
    exact (congrFun (congrFun hu j) i).symm
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, testVec, ArrayCoeff.test,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
lemma testRank_pos (hP : P ≠ 0) : 0 < testRank P := by
  obtain ⟨⟨c, i⟩, hi⟩ := Function.ne_iff.mp hP
  obtain ⟨a, ha, he⟩ := realize P (block c.1) fun _ j => if j = i then 1 else 0
  have h : Nontrivial (testSpace P) := by
    refine ⟨⟨⟨a, ha⟩, 0, fun e => hi ?_⟩⟩
    have hz : a c = 0 := congrFun (congrArg Subtype.val e) c
    simpa [he c rfl] using hz
  exact finrank_pos
private def cut (b : Fin (blocks p)) : Coeff p.k p.d →ₗ[ℂ] Coeff p.k p.d where
  toFun a c := if block c.1 = b then a c else 0
  map_add' := by intros; funext c; simp; split <;> simp
  map_smul' := by intros; funext c; simp
private lemma decompose (v : Frame) (t : ℂ) (r : ℕ) :
    ∃ a : Fin (blocks p) → Coeff p.k p.d, (∀ b, a b ∈ testSpace P) ∧
      testFn P r (t • v) = ∑ b, columns v (cut b (a b)) := by
  choose a ha he using fun b => realize P b (fun j i =>
    (jet r (frequency j) i : ℂ) * t ^ fiberDegree j)
  refine ⟨a, ha, ?_⟩
  rw [testFn, ← map_sum]
  ext z
  rw [columns_apply, columns_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc : (∑ b, cut b (a b)) c = a (block c.1) c := by
    simp [Finset.sum_apply, cut]
  rw [hc, he _ c rfl, column_scale]
  simp only [testVec, ArrayCoeff.test, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ← mul_assoc, ← Finset.sum_mul]
private def sample {n : ℕ} : Option (Fin n) → Frame
| none => (0, 1)
| some i => (1, (i.val : ℂ))
open Polynomial in
private lemma interpolate {k d : ℕ} (W : Submodule ℂ (ℍ → ℂ)) (a : Coeff k d)
    (h : ∀ i : Option (Fin (total d)), columns (sample i) a ∈ W)
    (v : Frame) (hv : v = (0, 1) ∨ v.1 = 1) : columns v a ∈ W := by
  rcases hv with rfl|hv
  · exact h none
  rcases v with ⟨s, t⟩
  change s = 1 at hv
  subst s
  let x (i : Fin (total d)) : ℂ := i.val
  have hx : Function.Injective x := fun _ _ he => Fin.ext (Nat.cast_injective he)
  suffices columns (1, t) a = ∑ i, (Lagrange.basis Finset.univ x i).eval t • columns (1, x i) a by
    rw [this]
    exact W.sum_mem (fun i _ => W.smul_mem _ (h (some i)))
  ext z
  obtain ⟨f, hd, he⟩ := columns_poly a (1, 0) (0, 1) z
  have he' (u : ℂ) : columns (1, u) a z = f.eval u := by
    have hpair : ((1, 0):Frame) + u • ((0, 1):Frame) = (1, u) := by ext <;> simp
    rw [← he, hpair]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he']
  have hf := Lagrange.eq_interpolate (f := f) (s := Finset.univ) hx.injOn (by simpa)
  rw [Lagrange.interpolate_apply] at hf
  nth_rw 1 [hf]
  simp only [eval_finsetSum, eval_mul, eval_C]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..
private lemma normalize (v : Frame) :
    ∃ (t : ℂ) (w : Frame), (w = (0, 1) ∨ w.1 = 1) ∧ v = t • w := by
  rcases v with ⟨x, y⟩
  by_cases hx : x = 0
  · exact ⟨y, (0, 1), Or.inl rfl, by ext <;> simp [hx]⟩
  · exact ⟨x, (1, y/x), Or.inr rfl, by ext <;> simp; field_simp⟩
private def generators
    (g : Fin (blocks p) × Option (Fin (total p.d)) × Fin (testRank P)) : ℍ → ℂ :=
  columns (sample g.2.1) (cut g.1 (finBasis ℂ (testSpace P) g.2.2))
private lemma hull_le :
    testHull P ≤ Submodule.span ℂ (Set.range (generators P)) := by
  let W := Submodule.span ℂ (Set.range (generators P))
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨v, r⟩, rfl⟩
  obtain ⟨t, w, hw, rfl⟩ := normalize v
  change testFn P r (t • w) ∈ W
  obtain ⟨a, ha, he⟩ := decompose P w t r
  rw [he]
  refine W.sum_mem fun b _ => interpolate W _ (fun i => ?_) _ hw
  let g := (columns (sample i)).comp ((cut b).comp (testSpace P).subtype)
  change g ⟨a b, ha b⟩ ∈ W
  rw [← (finBasis ℂ (testSpace P)).sum_repr ⟨a b, ha b⟩, map_sum]
  refine W.sum_mem fun j _ => ?_
  rw [map_smul]
  exact W.smul_mem _ (Submodule.subset_span ⟨(b, i, j), rfl⟩)
instance finiteDimensional_testHull : FiniteDimensional ℂ (testHull P) :=
  letI := FiniteDimensional.span_of_finite ℂ (Set.finite_range (generators P))
  Submodule.finiteDimensional_of_le (hull_le P)
theorem finrank_testHull :
    finrank ℂ (testHull P) ≤ blocks p * (total p.d + 1) * testRank P :=
  letI := FiniteDimensional.span_of_finite ℂ (Set.finite_range (generators P))
  (Submodule.finrank_mono (hull_le P)).trans
    ((finrank_range_le_card _).trans (by simp [mul_assoc]))
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Wronskian ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology
open Module
section Iteration
variable (k : ℤ)
def iterWeight (i : ℕ) : ℤ := k + 2 * i
def iter : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
| 0 => id
| i+1 => fun f => serreDerivative (iterWeight k i) (iter i f)
lemma iter_zero (f : ℍ → ℂ) : iter k 0 f = f := rfl
lemma iter_succ (i : ℕ) (f : ℍ → ℂ) :
    iter k (i+1) f = serreDerivative (iterWeight k i) (iter k i f) := rfl
variable {f g : ℍ → ℂ}
lemma holo_iter (hf : MDiff f) (i : ℕ) : MDiff (iter k i f) := by
  induction i with
  | zero => exact hf
  | succ i ih => exact serreDerivative_mdifferentiable _ ih
lemma iter_add (hf : MDiff f) (hg : MDiff g) (i : ℕ) :
    iter k i (f + g) = iter k i f + iter k i g := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iter_succ, ih, serreDerivative_add _ _ _ (holo_iter k hf i) (holo_iter k hg i)]
    rfl
lemma iter_smul (c : ℂ) (hf : MDiff f) (i : ℕ) :
    iter k i (c • f) = c • iter k i f := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iter_succ, ih, serreDerivative_smul _ _ _ (holo_iter k hf i)]
    rfl
lemma vanish_iter {v : Option ℍ} {N : ℕ} (hf : Vanish v N f) (i : ℕ) :
    Vanish v (N-i) (iter k i f) := by
  induction i with
  | zero => exact hf
  | succ i ih => rw [iter_succ, ← Nat.sub_sub]; exact ih.serre _
lemma iter_sum {ι : Type} (s : Finset ι) (F : ι → ℍ → ℂ) (hF : ∀ j, MDiff (F j)) (i : ℕ) :
    iter k i (∑ j ∈ s, F j) = ∑ j ∈ s, iter k i (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using iter_smul k 0 (f := 0) mdifferentiable_const i
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, iter_add _ (hF a) (.sum (fun j _ => hF j)), ih, Finset.sum_insert ha]
lemma iter_sum_smul {ι : Type} [Fintype ι] (F : ι → ℍ → ℂ) (hF : ∀ j, MDiff (F j)) (x : ι → ℂ) (i : ℕ) :
    iter k i (∑ j, x j • F j) = ∑ j, x j • iter k i (F j) := by
  rw [iter_sum _ _ _ (fun j => (hF j).const_smul _)]
  exact Finset.sum_congr rfl fun j _ => iter_smul _ _ (hF j) _
lemma slash_iter (hf : MDiff f) (γ : SL(2, ℤ)) (i : ℕ) :
    iter k i f ∣[iterWeight k i] γ = iter k i (f ∣[k] γ) := by
  induction i with
  | zero => simp only [iter_zero, iterWeight, Nat.cast_zero, mul_zero, add_zero]
  | succ i ih =>
    rw [iter_succ, show iterWeight k (i+1) = iterWeight k i + 2 by simp [iterWeight]; ring,
      serreDerivative_slash_equivariant (holo_iter k hf i), ih, iter_succ]
end Iteration
section Nonvanishing
variable (k : ℤ) {n : ℕ}
private lemma ode_zero (a : Fin (n + 1) → ℍ → ℂ) (ha : ∀ i, MDiff (a i)) (z : ℍ)
    (hz : a (Fin.last n) z ≠ 0) (f : ℍ → ℂ) (hf : MDiff f)
    (he : ∑ i : Fin (n + 1), a i * iter k i f = 0)
    (hini : ∀ i : Fin n, iter k i.castSucc f z = 0) :
    f = 0 := by
  suffices hh : ∀ r : ℕ, ∀ i : Fin (n + 1), r ≤ ord z (iter k i f) from
    (ord_eq_top hf).mp (ENat.eq_top_iff_forall_ge.mpr fun r => hh r 0)
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have hlo (j : Fin n) : (r.succ : ℕ∞) ≤ ord z (iter k j.castSucc f) := by
      rw [← ord_serre (iterWeight k j.castSucc) (holo_iter k hf _) (hini _), Nat.cast_succ]
      exact add_le_add (ih j.succ) le_rfl
    have hsum : Vanish (some z) r.succ (∑ j : Fin n, a j.castSucc * iter k j.castSucc f) := by
      refine .sum _ _ (fun j => ⟨(ha _).mul (holo_iter k hf _), ?_⟩)
      rw [ord_mul (ha _) (holo_iter k hf _)]
      exact (hlo j).trans le_add_self
    intro i
    refine Fin.lastCases ?_ hlo i
    rw [Fin.sum_univ_castSucc, ← neg_eq_iff_add_eq_zero] at he
    have hv := hsum.smul (-1)
    rw [neg_one_smul, he] at hv
    have hv' := hv.2
    rw [ord_mul (ha _) (holo_iter k hf _), (ord_eq_zero (ha _)).mpr hz, zero_add] at hv'
    exact hv'
def wrMat (f : Fin n → ℍ → ℂ) : Matrix (Fin n) (Fin n) (ℍ → ℂ) :=
  Matrix.of fun i j => iter k i (f j)
def wr (f : Fin n → ℍ → ℂ) : ℍ → ℂ := (wrMat k f).det
lemma wr_apply (f : Fin n → ℍ → ℂ) (z : ℍ) :
    wr k f z = (Matrix.of fun i j : Fin n => iter k i (f j) z).det :=
  (Pi.evalRingHom (fun _ => ℂ) z).map_det (wrMat k f)
private lemma wr_adjugate_holo (f : Fin (n + 1) → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (i j : Fin (n + 1)) : MDiff ((wrMat k f).adjugate i j) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  let M := (wrMat k f).submatrix j.succAbove i.succAbove
  have hM (i j : Fin n) : Vanish (some UpperHalfPlane.I) 0 (M i j) :=
    ⟨holo_iter k (hf _) _, by simp⟩
  have hneg : MDiff (-1 : ℍ → ℂ) := (show MDiff (1 : ℍ → ℂ) from mdifferentiable_const).neg
  exact (hneg.pow _).mul (Vanish.det M (fun _ => 0) hM).1
private lemma wr_adjugate_eq (f : Fin n → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (hw : wr k f = 0) (x : Fin n → ℂ) (j : Fin n) :
    ∑ i : Fin n, (wrMat k f).adjugate j i * iter k i (∑ a, x a • f a) = 0 := by
  let M := wrMat k f
  let y : Fin n → ℍ → ℂ := fun a _ => x a
  have hcomb (i : Fin n) : iter k i (∑ a, x a • f a) = M.mulVec y i := by
    rw [iter_sum_smul k f hf]
    exact Finset.sum_congr rfl (fun a _ => mul_comm (y a) (M i a))
  simp_rw [hcomb]
  change M.adjugate.mulVec (M.mulVec y) j = 0
  change M.det = 0 at hw
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hw, zero_smul, Matrix.zero_mulVec]
  rfl
theorem wr_ne_zero (f : Fin n → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (hli : LinearIndependent ℂ f) : wr k f ≠ 0 := by
  induction n with
  | zero => simp [wr]
  | succ n ih =>
    intro hw
    let a := (wrMat k f).adjugate (Fin.last n)
    have ha : a (Fin.last n) ≠ 0 := by
      dsimp only [a]
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last,
        (show Even (_ + _) from ⟨_, rfl⟩).neg_one_pow, one_mul]
      exact ih (f ∘ Fin.castSucc) (fun i => hf _) (hli.comp _ (Fin.castSucc_injective n))
    obtain ⟨z, hz⟩ : ∃ z, a (Fin.last n) z ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    have hwz : wr k f z = 0 := congrFun hw z
    rw [wr_apply] at hwz
    obtain ⟨x, hx, hxz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hwz
    apply hx
    refine funext (Fintype.linearIndependent_iff.mp hli x ?_)
    refine ode_zero k a (wr_adjugate_holo k f hf _) z hz _
      (.sum (fun j _ => (hf j).const_smul _)) (wr_adjugate_eq k f hf hw _ _) (fun i => ?_)
    rw [iter_sum_smul _ _ hf, Finset.sum_apply]
    refine Eq.trans ?_ (congrFun hxz i.castSucc)
    exact Finset.sum_congr rfl (fun j _ => mul_comm (x j) _)
end Nonvanishing
section Covariance
variable (k : ℤ) {n : ℕ}
def wrWeight (n : ℕ) : ℤ := ∑ i : Fin n, iterWeight k i
lemma wrWeight_eq (n : ℕ) : wrWeight k n = (k + n - 1) * n := by
  induction n with
  | zero => simp [wrWeight]
  | succ n ih =>
    rw [wrWeight, Fin.sum_univ_castSucc]
    change wrWeight k n + iterWeight k n = _
    rw [ih, iterWeight, Nat.cast_succ]
    ring
lemma slash_wr (f : Fin n → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (γ : SL(2, ℤ)) :
    wr k f ∣[wrWeight k n] γ = wr k (fun j => f j ∣[k] γ) := by
  ext z
  let v (i : Fin n) := denom γ z ^ (-iterWeight k i)
  have hp (s : Finset (Fin n)) :
      ∏ i ∈ s, v i = denom γ z ^ (-∑ i ∈ s, iterWeight k i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, neg_add, zpow_add₀ (denom_ne_zero γ z), ih]
  rw [SL_slash_apply, wrWeight, ← hp, wr_apply, wr_apply, mul_comm, ← Matrix.det_mul_column]
  congr 1
  ext i j
  change denom γ z ^ (-iterWeight k i) * iter k i (f j) (γ • z) = iter k i (f j ∣[k] γ) z
  rw [mul_comm, ← SL_slash_apply, slash_iter _ (hf j)]
variable {H : Submodule ℂ (ℍ → ℂ)}
lemma wr_basis (b : Basis (Fin n) ℂ H) (hb : ∀ i, MDiff (b i).val)
    (f : Fin n → ℍ → ℂ) (hf : ∀ i, f i ∈ H) :
    ∃ c : ℂ, wr k f = c • wr k (fun j => b j) := by
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => b.repr ⟨f j, hf j⟩ i
  have hj (j : Fin n) : f j = ∑ a, M a j • (b a).val := by
    have hh := congrArg H.subtype (b.sum_repr ⟨f j, hf j⟩)
    rw [map_sum] at hh
    exact hh.symm
  refine ⟨M.det, ?_⟩
  ext z
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, wr_apply, wr_apply, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply, hj j, iter_sum_smul _ _ hb, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm (M a j) _
end Covariance
section Character
lemma slash_pow (f : ℍ → ℂ) (w : ℤ) (n : ℕ) (γ : SL(2, ℤ)) :
    (f ^ n) ∣[(n : ℤ) * w] γ = (f ∣[w] γ) ^ n := by
  ext z
  rw [SL_slash_apply, Pi.pow_apply, Pi.pow_apply, SL_slash_apply, mul_pow,
    mul_comm (n : ℤ), ← neg_mul, zpow_mul, zpow_natCast]
open ModularGroup
lemma kill_character (f : ℍ → ℂ) (w : ℤ) (hf : f ≠ 0)
    (he : ∀ γ : SL(2, ℤ), ∃ c : ℂ, f ∣[w] γ = c • f) :
    ∀ γ : SL(2, ℤ), (f ^ 12) ∣[12 * w] γ = f ^ 12 := by
  have aux (γ : SL(2, ℤ)) (hγ : γ ^ 12 = 1) :
      (f ^ 12) ∣[12 * w] γ = f ^ 12 := by
    obtain ⟨c, hc⟩ := he γ
    have hc' (i : ℕ) : f ∣[w] (γ ^ i) = (c ^ i) • f := by
      induction i with
      | zero => rw [pow_zero, pow_zero, SlashAction.slash_one, one_smul]
      | succ i ih => rw [pow_succ, SlashAction.slash_mul, ih, SL_smul_slash, hc,
                          pow_succ, smul_smul]
    have hc12 : c ^ 12 = 1 :=
      smul_left_injective ℂ hf (by
        change (c ^ 12) • f = (1 : ℂ) • f
        rw [← hc', hγ, SlashAction.slash_one, one_smul])
    change (f ^ 12) ∣[((12 : ℕ) : ℤ) * w] γ = _
    rw [slash_pow, hc]
    ext z
    rw [Pi.pow_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow, hc12, one_mul]
  have hs := aux S (by
    rw [show 12 = 4 * 3 from rfl, pow_mul, show S ^ 4 = 1 by decide +kernel, one_pow])
  have hst := aux (S*T) (by
    rw [show 12 = 6 * 2 from rfl, pow_mul, show (S*T)^6 = 1 by decide +kernel, one_pow])
  rw [SlashAction.slash_mul, hs] at hst
  exact SlashInvariantForm.slash_action_generators_SL2Z hs hst
end Character
section Multiplicity
private lemma adapted_basis {V α β : Type} [AddCommGroup V] [Module ℂ V]
    (b : Basis α ℂ V) (x : β → V) (hli : LinearIndependent ℂ x) :
    ∃ (b' : Basis α ℂ V) (j : β ↪ α), ∀ i, b' (j i) = x i := by
  let ext := Basis.extend hli.linearIndepOn_id
  let e := ext.indexEquiv b
  let J (i : β) : ↥(hli.linearIndepOn_id.extend (Set.subset_univ _)) :=
    ⟨x i, hli.linearIndepOn_id.subset_extend _ ⟨i, rfl⟩⟩
  have hinj : Function.Injective J := fun _ _ h => hli.injective (congrArg Subtype.val h)
  refine ⟨ext.reindex e, ⟨e ∘ J, e.injective.comp hinj⟩, fun i => ?_⟩
  change (ext.reindex e) (e (J i)) = _
  rw [Basis.reindex_apply, e.symm_apply_apply]
  exact Basis.extend_apply_self _ _
variable {H : Submodule ℂ (ℍ → ℂ)}
lemma LogQ.wr (k : ℤ) {n : ℕ} (f : Fin n → ℍ → ℂ) (h : ∀ j, LogQ 0 (f j)) :
    LogQ 0 (wr k f) := by
  have he := Vanish.det (v := none) (wrMat k f) (fun _ => 0) (fun i j => by
    have h0 : Vanish none 0 (f j) := h j
    simpa only [Nat.zero_sub] using! vanish_iter k h0 i)
  rw [Finset.sum_const_zero] at he
  exact he
lemma vanish_wr (k : ℤ) (h : ∀ f ∈ H, LogQ 0 f)
    {n : ℕ} (b : Basis (Fin n) ℂ H)
    (v : Option ℍ) (N r : ℕ) (x : Fin r → H) (hli : LinearIndependent ℂ x)
    (hv : ∀ i, Vanish v N (x i)) :
    Vanish v (r * (N - n)) (wr k (fun i => b i)) := by
  obtain ⟨b', j, he⟩ := adapted_basis b x hli
  obtain ⟨c, hc⟩ := wr_basis k b' (fun i => (h _ (b' i).property).holo)
    (fun i => b i) (fun i => (b i).property)
  rw [hc]
  apply Vanish.smul
  let s := Finset.univ.map j
  let d (a : Fin n) := if a ∈ s then N - n else 0
  have hs : s.card = r := by rw [show s = Finset.univ.map j from rfl, Finset.card_map]; simp
  have hd : ∑ a, d a = r * (N - n) := by simp [d, hs]
  rw [← hd]
  refine Vanish.det (wrMat k (fun i => b' i)) d ?_
  intro i a
  change Vanish v (if a ∈ s then N - n else 0) (iter k i (b' a))
  split
  · rename_i ha
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp ha
    rw [he]
    exact (vanish_iter k (hv u) i).of_le (Nat.sub_le_sub_left i.isLt.le _)
  · exact (vanish_iter k (.of_log v (h _ (b' a).property)) i).of_le (Nat.zero_le _)
end Multiplicity
theorem exists_automorphic_wronskian (k : ℤ)
    (H : Submodule ℂ (ℍ → ℂ)) [FiniteDimensional ℂ H]
    (h : ∀ f ∈ H, LogQ 0 f)
    (hs : ∀ f ∈ H, ∀ γ : SL(2, ℤ), f ∣[k] γ ∈ H) :
    ∃ F : ModularForm 𝒮ℒ (12 * wrWeight k (finrank ℂ H)), F ≠ 0 ∧
      ∀ (v : Option ℍ) (N r : ℕ) (x : Fin r → H), LinearIndependent ℂ x →
        (∀ i, Vanish v N (x i)) → Vanish v (12 * (r * (N - finrank ℂ H))) F := by
  let b := finBasis ℂ H
  let f := fun i => (b i).val
  have hf (i) : MDiff (f i) := (h _ (b i).property).holo
  have hn := wr_ne_zero k f hf (b.linearIndependent.map' H.subtype H.ker_subtype)
  have hslash := kill_character (wr k f) (wrWeight k (finrank ℂ H)) hn (fun γ => by
    rw [slash_wr k f hf]
    exact wr_basis k b hf _ (fun i => hs _ (b i).property γ))
  have hlog : Vanish none 0 (wr k f) := LogQ.wr k f (fun i => h _ (b i).property)
  refine ⟨ofLogQ ((wr k f) ^ 12) (hlog.pow 12) hslash, ?_, ?_⟩
  · intro he
    exact (pow_ne_zero_iff (by decide : (12 : ℕ) ≠ 0)).mpr hn (congrArg DFunLike.coe he)
  · intro v N r x hli hv
    rw [mul_comm]
    exact (vanish_wr k h b v N r x hli hv).pow 12
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.RankProof ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology
open Module
variable {p : Param}
private lemma system (P : p.ArrayCoeff) (v : Frame) (hv : v ≠ 0)
    (z : Option ℍ) (N : ℕ)
    (ht : ∀ r : ℕ, r < p.tests → Vanish z N (testFn P r v)) :
    ∃ x : Fin (testRank P) → testHull P, LinearIndependent ℂ x ∧
      ∀ i, Vanish z N (x i) := by
  let g : testSpace P →ₗ[ℂ] testHull P := (columns v).restrict (fun _ => columns_mem P v)
  have hg : Function.Injective g := fun _ _ he =>
    Subtype.ext (columns_injective hv (congrArg Subtype.val he))
  have hw (a) (ha : a ∈ testSpace P) : Vanish z N (columns v a) := by
    induction ha using Submodule.span_induction with
    | mem _ h => obtain ⟨r, rfl⟩ := h; exact ht r r.isLt
    | zero => rw [map_zero]; exact .zero
    | add _ _ _ _ hx hy => rw [map_add]; exact hx.add hy
    | smul _ _ _ hx => rw [map_smul]; exact hx.smul _
  let b := finBasis ℂ (testSpace P)
  exact ⟨g ∘ b, b.linearIndependent.map' g (LinearMap.ker_eq_bot.mpr hg),
    fun i => hw _ (b i).property⟩
lemma large_depth : ∀ᶠ p : Param in large, 0 < p.depth := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop 0] with n hn using
    Eventually.of_forall fun _ => pow_pos hn _
private lemma large_weight :
    ∀ᶠ p : Param in large,
      0 < p.k ∧
      2 * (blocks p * (total p.d + 1) * p.tests) * p.depth ^ 2 ≤ p.k ∧
      13 * (blocks p * (total p.d + 1)) < p.depth ^ 2 := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop 117] with n hn
  have hn0 : 0 < n := by omega
  filter_upwards [eventually_gt_atTop (2 * (n ^ 13 * (8 * n ^ 53 + 1)) * (n ^ 40)^3)] with m hm
  dsimp [blocks, Param.k, Param.tests, total, Param.d, Param.depth, Param.L]
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm
  refine ⟨by positivity, ?_, ?_⟩
  · apply le_trans _ (Nat.mul_le_mul_right _ hm.le)
    exact le_of_eq (by ring)
  · have h : 8 * n ^ 53 + 1 ≤ 9 * n ^ 53 := by
      have := pow_pos hn0 53
      omega
    calc
      _ ≤ 13 * (n ^ 13 * (9 * n ^ 53)) := by gcongr
      _ = 117 * n ^ 66 := by ring
      _ < n * n ^ 66 := by gcongr
      _ ≤ _ := by rw [← pow_mul, ← pow_succ']; exact Nat.pow_le_pow_right hn0 (by decide)
theorem order_certificate :
    ∀ᶠ p : Param in large, ∀ P : p.ArrayCoeff, P ≠ 0 →
      ∃ (R w : ℕ) (F : ModularForm 𝒮ℒ (12 * w)),
        w < R * (p.depth ^ 2 * p.k) ∧ F ≠ 0 ∧
        ∀ (v : Frame), v ≠ 0 → ∀ (z : Option ℍ) (N : ℕ), p.k ≤ N * p.depth ^ 2 →
          (∀ r : ℕ, r < p.tests → Vanish z N (testFn P r v)) → Vanish z (R * N) F := by
  filter_upwards [large_depth, large_weight] with p hy hp
  obtain ⟨hk, hsmall, hbound⟩ := hp
  intro P hP
  let n := finrank ℂ (testHull P)
  let R := testRank P
  have hR : 0 < R := testRank_pos P hP
  have hns : 2 * n * p.depth ^ 2 ≤ p.k := by
    apply le_trans _ hsmall
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      ((finrank_testHull P).trans (Nat.mul_le_mul_left _ (testRank_le P))))
  have hnk : n ≤ p.k := by
    exact le_trans (by
      simpa using Nat.mul_le_mul (show n ≤ 2 * n by omega)
        (show 1 ≤ p.depth ^ 2 from pow_pos hy _)) hns
  let w := (12 * p.k + n - 1) * n
  have he : wrWeight (12 * p.k) (finrank ℂ (testHull P)) = w := by
    unfold w
    rw [wrWeight_eq, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hj := exists_automorphic_wronskian (12 * p.k) (testHull P) (log_testHull P)
    (slash_testHull P)
  rw [he] at hj
  obtain ⟨F, hF, ho⟩ := hj
  refine ⟨R, w, F, ?_, hF, ?_⟩
  · calc
      w ≤ (13 * p.k) * (blocks p * (total p.d + 1) * R) :=
        Nat.mul_le_mul (by omega) (finrank_testHull P)
      _ = R * ((13 * (blocks p * (total p.d + 1))) * p.k) := by ring
      _ < _ := by gcongr
  · intro v hv z N hN ht
    obtain ⟨x, hx, hxv⟩ := system P v hv z N ht
    apply (ho z N R x hx hxv).of_le
    rw [mul_left_comm 12]
    apply Nat.mul_le_mul_left
    have : 2 * n ≤ N := Nat.le_of_mul_le_mul_right (hns.trans hN) (pow_pos hy _)
    change N ≤ 12 * (N - n)
    omega
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open _root_.OAI.NumberTheory.Transcendence.Exponential.ME.Modular
theorem Rank.assemblyStep : Rank where
  vanishing := by
    filter_upwards [order_certificate, large_depth] with p hp hy
    intro P ht
    by_contra hP
    obtain ⟨R, w, F, hw, hF, ho⟩ := hp P hP
    have hv : ((1, 0) : Frame) ≠ 0 := fun he => one_ne_zero (congrArg Prod.fst he)
    have hN : p.k ≤ p.depth ^ 2 * p.k * p.depth ^ 2 := by
      have hs : 1 ≤ p.depth ^ 2 := pow_pos hy _
      simpa using Nat.mul_le_mul (Nat.mul_le_mul_right p.k hs) hs
    have h := ho _ hv none _ hN fun r hr => LogQ.base (inQ_testFn P r) (ht r hr)
    have hle := order_le F hF h
    omega
  inversion P r z hz := by
    simpa only [qmap_apply] using! inversion_test P r ⟨z, hz⟩
end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end


section
open OAI.NumberTheory.Transcendence.Exponential
open OAI.NumberTheory.Transcendence.Exponential.ME
theorem OMA.solution : OMA.R_Transcendental_exp_add_pi_transcendental_R1_H1_R2.H2 := by
  have hH := HeightInput.assemblyStep
  have hAux := Auxiliary.assemblyStep hH AuxEstimates.assemblyStep
  have hTate := TateSeparation.assemblyStep Rank.assemblyStep ArcEstimates.assemblyStep hAux
  have hExp := ExpSeparation.assemblyStep hH (LWSeparation.assemblyStep hH LWEstimates.assemblyStep)
  exact BasicExclusion.assemblyStep hTate hExp
end
