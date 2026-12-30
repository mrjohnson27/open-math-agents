import OMAStatements.S_mo_297958_c2

open OMA.S_mo_297958_c2
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Opposite

namespace OMA.P_mo_297958_c2

universe u

section Algebra

abbrev G0 : Type := ℚˣ

noncomputable def H0 : Subgroup G0 := (powMonoidHom 2 : G0 →* G0).range

abbrev Q0 : Type := G0 ⧸ H0

lemma q0_mul_self (q : Q0) : q * q = 1 := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    change QuotientGroup.mk (x * x) = 1
    rw [QuotientGroup.eq_one_iff]
    refine ⟨x, ?_⟩
    simp [sq]

noncomputable def primeUnit (i : ℕ) : G0 :=
  Units.mk0 (Nat.nth Nat.Prime i : ℚ)
    (Nat.cast_ne_zero.mpr (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i).ne_zero)

lemma prod_primeUnit_injOn (n : ℕ) :
    Set.InjOn
      (fun s : Finset (Fin n) =>
        ∏ i ∈ s, QuotientGroup.mk' H0 (primeUnit i.1))
      Set.univ := by
  intro s _ t _ hst
  have hmem : (∏ i ∈ s, primeUnit i.1) * (∏ i ∈ t, primeUnit i.1)⁻¹ ∈ H0 := by
    rw [← QuotientGroup.eq_one_iff]
    simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_prod,
      mul_inv_eq_one] using hst
  obtain ⟨x, hx⟩ := hmem
  have hx' : (∏ i ∈ s, (primeUnit i.1 : ℚ)) =
      (∏ i ∈ t, (primeUnit i.1 : ℚ)) * ((x : ℚ) * (x : ℚ)) := by
    have hcoe := congr_arg (fun z : G0 => (z : ℚ)) hx
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, powMonoidHom_apply, sq] at hcoe
    rw [show ((∏ i ∈ s, primeUnit i.1 : G0) : ℚ) = ∏ i ∈ s, (primeUnit i.1 : ℚ) from
        map_prod (Units.coeHom ℚ) _ s,
      show ((∏ i ∈ t, primeUnit i.1 : G0) : ℚ) = ∏ i ∈ t, (primeUnit i.1 : ℚ) from
        map_prod (Units.coeHom ℚ) _ t] at hcoe
    rw [hcoe, mul_left_comm, mul_inv_cancel₀, _root_.mul_one]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Units.ne_zero _
  have hxd : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
  have hxq : (x : ℚ) = (x.1.num : ℚ) / (x.1.den : ℚ) := (Rat.num_div_den x.1).symm
  have hrat : ((x.1.den ^ 2 : ℕ) : ℚ) * ∏ i ∈ s, (Nat.nth Nat.Prime i.1 : ℚ) =
      ((x.1.num.natAbs ^ 2 : ℕ) : ℚ) * ∏ i ∈ t, (Nat.nth Nat.Prime i.1 : ℚ) := by
    have h1 : ∀ u : Finset (Fin n),
        (∏ i ∈ u, (primeUnit i.1 : ℚ)) = ∏ i ∈ u, (Nat.nth Nat.Prime i.1 : ℚ) :=
      fun u => Finset.prod_congr rfl fun _ _ => rfl
    rw [h1 s, h1 t] at hx'
    have hx'' : (∏ i ∈ s, (Nat.nth Nat.Prime i.1 : ℚ)) =
        (∏ i ∈ t, (Nat.nth Nat.Prime i.1 : ℚ)) *
          (((x.1.num : ℚ) / (x.1.den : ℚ)) * ((x.1.num : ℚ) / (x.1.den : ℚ))) := by
      rw [← hxq]
      exact hx'
    rw [hx'']
    push_cast
    have hnum : (x.1.num.natAbs : ℚ) ^ 2 = (x.1.num : ℚ) ^ 2 := by
      simpa using congr_arg (Int.cast (R := ℚ)) (Int.natAbs_sq x.1.num)
    rw [hnum]
    field_simp [hxd]
  have hnat : x.1.den ^ 2 * ∏ i ∈ s, Nat.nth Nat.Prime i.1 =
      x.1.num.natAbs ^ 2 * ∏ i ∈ t, Nat.nth Nat.Prime i.1 := by
    exact_mod_cast hrat
  have hxnum : x.1.num.natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    intro hz
    apply x.ne_zero
    rw [hxq, hz]
    simp
  have hprod_ne : ∀ u : Finset (Fin n), ∏ i ∈ u, Nat.nth Nat.Prime i.1 ≠ 0 := fun u =>
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i.1).ne_zero
  ext j
  have hfac := congr_arg (fun m : ℕ => m.factorization (Nat.nth Nat.Prime j.1)) hnat
  have hfac_lhs : (x.1.den ^ 2 * ∏ i ∈ s, Nat.nth Nat.Prime i.1).factorization
      (Nat.nth Nat.Prime j.1) =
      2 * x.1.den.factorization (Nat.nth Nat.Prime j.1) +
        (∏ i ∈ s, Nat.nth Nat.Prime i.1).factorization (Nat.nth Nat.Prime j.1) := by
    rw [Nat.factorization_mul (pow_ne_zero 2 x.1.den_nz) (hprod_ne s), Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hfac_rhs : (x.1.num.natAbs ^ 2 * ∏ i ∈ t, Nat.nth Nat.Prime i.1).factorization
      (Nat.nth Nat.Prime j.1) =
      2 * x.1.num.natAbs.factorization (Nat.nth Nat.Prime j.1) +
        (∏ i ∈ t, Nat.nth Nat.Prime i.1).factorization (Nat.nth Nat.Prime j.1) := by
    rw [Nat.factorization_mul (pow_ne_zero 2 hxnum) (hprod_ne t), Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hfac_prod : ∀ u : Finset (Fin n),
      (∏ i ∈ u, Nat.nth Nat.Prime i.1).factorization (Nat.nth Nat.Prime j.1) =
        if j ∈ u then 1 else 0 := by
    intro u
    rw [Nat.factorization_prod (fun i _ =>
      (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i.1).ne_zero)]
    simp only [Finset.sum_apply']
    by_cases hju : j ∈ u
    · rw [if_pos hju, Finset.sum_eq_single j]
      · have hp : (Nat.nth Nat.Prime j.1).Prime :=
          Nat.nth_mem_of_infinite Nat.infinite_setOf_prime j.1
        rw [hp.factorization, Finsupp.single_eq_same]
      · intro i _ hij
        have hp : (Nat.nth Nat.Prime i.1).Prime :=
          Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i.1
        rw [hp.factorization, Finsupp.single_apply, if_neg]
        intro heq
        apply hij
        exact Fin.ext ((Nat.nth_strictMono Nat.infinite_setOf_prime).injective heq)
      · intro h
        exact absurd hju h
    · rw [if_neg hju, Finset.sum_eq_zero]
      intro i hi
      have hp : (Nat.nth Nat.Prime i.1).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i.1
      rw [hp.factorization, Finsupp.single_apply, if_neg]
      intro heq
      apply hju
      rwa [← Fin.ext ((Nat.nth_strictMono Nat.infinite_setOf_prime).injective heq)]
  rw [hfac_lhs, hfac_rhs, hfac_prod s, hfac_prod t] at hfac
  have hmod := congr_arg (· % 2) hfac
  simp only [Nat.mul_add_mod_self_left] at hmod
  by_cases hjs : j ∈ s <;> by_cases hjt : j ∈ t <;> simp [hjs, hjt] at hmod ⊢

lemma card_comm_involutions_le {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ∀ (d : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [Module.Finite K V],
      Module.finrank K V = d →
      ∀ (F : Finset (Module.End K V)),
        (∀ f ∈ F, f * f = 1) →
        (∀ f ∈ F, ∀ g ∈ F, f * g = g * f) →
        F.card ≤ 2 ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ hd F hsq hcomm
    classical
    by_cases hall : ∀ f ∈ F, f = 1 ∨ f = -1
    · by_cases hd0 : d = 0
      · subst hd0
        have : Subsingleton V := Module.finrank_zero_iff.mp hd
        have : Subsingleton (Module.End K V) := inferInstance
        calc F.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
          _ = 2 ^ 0 := by norm_num
      · have hsub : F ⊆ {1, -1} := by
          intro f hf
          rcases hall f hf with rfl | rfl <;> simp
        calc F.card ≤ ({1, -1} : Finset (Module.End K V)).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
          _ ≤ 2 ^ d := Nat.le_self_pow hd0 2
    · push_neg at hall
      obtain ⟨g, hgF, hg1, hgm1⟩ := hall
      let V1 : Submodule K V := LinearMap.ker (g - 1)
      let V2 : Submodule K V := LinearMap.ker (g + 1)
      have hdisj : V1 ⊓ V2 = ⊥ := by
        rw [eq_bot_iff]
        intro v ⟨hv1, hv2⟩
        change v ∈ LinearMap.ker (g - 1) at hv1
        change v ∈ LinearMap.ker (g + 1) at hv2
        rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv1
        rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply,
          add_eq_zero_iff_eq_neg] at hv2
        have hv : (2 : K) • v = 0 := by
          rw [two_smul]
          calc v + v = v + -v := congrArg (v + ·) (hv1.symm.trans hv2)
            _ = 0 := add_neg_cancel v
        exact (smul_eq_zero.mp hv).resolve_left h2
      have hsup : V1 ⊔ V2 = ⊤ := by
        rw [eq_top_iff]
        intro v _
        have hgsq : g (g v) = v := by
          have := LinearMap.congr_fun (hsq g hgF) v
          simpa [Module.End.mul_apply] using this
        have hv1 : (2 : K)⁻¹ • (v + g v) ∈ V1 := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
            map_smul, map_add, hgsq, add_comm]
        have hv2 : (2 : K)⁻¹ • (v - g v) ∈ V2 := by
          rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, map_smul, map_sub,
            hgsq, ← smul_add]
          convert smul_zero ((2 : K)⁻¹) using 2
          abel
        have hv : v = (2 : K)⁻¹ • (v + g v) + (2 : K)⁻¹ • (v - g v) := by
          rw [← smul_add, add_add_sub_cancel, ← two_smul K v, smul_smul, inv_mul_cancel₀ h2,
            one_smul]
        rw [hv]
        exact Submodule.add_mem_sup hv1 hv2
      have hrank_sum : Module.finrank K V1 + Module.finrank K V2 = d := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq V1 V2
        rw [hsup, hdisj, _root_.finrank_top, _root_.finrank_bot, add_zero, hd] at h
        exact h.symm
      have hV1_lt : Module.finrank K V1 < d := by
        rw [← hd, ← _root_.finrank_top K V]
        apply Submodule.finrank_lt_finrank_of_lt
        rw [lt_top_iff_ne_top]
        intro htop
        apply hg1
        ext v
        have hv : v ∈ V1 := htop.symm ▸ Submodule.mem_top
        change v ∈ LinearMap.ker (g - 1) at hv
        rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv
        exact hv
      have hV2_lt : Module.finrank K V2 < d := by
        rw [← hd, ← _root_.finrank_top K V]
        apply Submodule.finrank_lt_finrank_of_lt
        rw [lt_top_iff_ne_top]
        intro htop
        apply hgm1
        ext v
        have hv : v ∈ V2 := htop.symm ▸ Submodule.mem_top
        change v ∈ LinearMap.ker (g + 1) at hv
        rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply,
          add_eq_zero_iff_eq_neg] at hv
        exact hv
      have hinv1 : ∀ f ∈ F, ∀ v ∈ V1, f v ∈ V1 := by
        intro f hf v hv
        rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv ⊢
        have hfg := LinearMap.congr_fun (hcomm f hf g hgF) v
        simp only [Module.End.mul_apply] at hfg
        rw [← hfg, hv]
      have hinv2 : ∀ f ∈ F, ∀ v ∈ V2, f v ∈ V2 := by
        intro f hf v hv
        rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply,
          add_eq_zero_iff_eq_neg] at hv ⊢
        have hfg := LinearMap.congr_fun (hcomm f hf g hgF) v
        simp only [Module.End.mul_apply] at hfg
        rw [← hfg, hv, map_neg]
      classical
      let r1 (f : Module.End K V) : Module.End K V1 :=
        if hf : f ∈ F then f.restrict (hinv1 f hf) else 1
      let r2 (f : Module.End K V) : Module.End K V2 :=
        if hf : f ∈ F then f.restrict (hinv2 f hf) else 1
      let F1 : Finset (Module.End K V1) := F.image r1
      let F2 : Finset (Module.End K V2) := F.image r2
      have hF1_card : F1.card ≤ 2 ^ Module.finrank K V1 := by
        refine ih (Module.finrank K V1) hV1_lt V1 rfl F1 ?_ ?_
        · intro f1 hf1
          rcases Finset.mem_image.mp hf1 with ⟨f, hf, rfl⟩
          simp only [r1, dif_pos hf]
          ext ⟨v, hv⟩
          have := LinearMap.congr_fun (hsq f hf) v
          simpa [Module.End.mul_apply] using this
        · intro f1 hf1 g1 hg1'
          rcases Finset.mem_image.mp hf1 with ⟨f, hf, rfl⟩
          rcases Finset.mem_image.mp hg1' with ⟨f', hf', rfl⟩
          simp only [r1, dif_pos hf, dif_pos hf']
          ext ⟨v, hv⟩
          have := LinearMap.congr_fun (hcomm f hf f' hf') v
          simpa [Module.End.mul_apply] using this
      have hF2_card : F2.card ≤ 2 ^ Module.finrank K V2 := by
        refine ih (Module.finrank K V2) hV2_lt V2 rfl F2 ?_ ?_
        · intro f2 hf2
          rcases Finset.mem_image.mp hf2 with ⟨f, hf, rfl⟩
          simp only [r2, dif_pos hf]
          ext ⟨v, hv⟩
          have := LinearMap.congr_fun (hsq f hf) v
          simpa [Module.End.mul_apply] using this
        · intro f2 hf2 g2 hg2'
          rcases Finset.mem_image.mp hf2 with ⟨f, hf, rfl⟩
          rcases Finset.mem_image.mp hg2' with ⟨f', hf', rfl⟩
          simp only [r2, dif_pos hf, dif_pos hf']
          ext ⟨v, hv⟩
          have := LinearMap.congr_fun (hcomm f hf f' hf') v
          simpa [Module.End.mul_apply] using this
      have hinj : Set.InjOn (fun f => (r1 f, r2 f)) (F : Set (Module.End K V)) := by
        intro f hf f' hf' heq
        have heq1 : r1 f = r1 f' := congr_arg Prod.fst heq
        have heq2 : r2 f = r2 f' := congr_arg Prod.snd heq
        have hfF : f ∈ F := hf
        have hf'F : f' ∈ F := hf'
        dsimp only [r1] at heq1
        dsimp only [r2] at heq2
        rw [dif_pos hfF, dif_pos hf'F] at heq1 heq2
        ext v
        have hv : v ∈ V1 ⊔ V2 := hsup.symm ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hv with ⟨v1, hv1, v2, hv2, rfl⟩
        have h1 : f v1 = f' v1 :=
          congr_arg Subtype.val (LinearMap.congr_fun heq1 ⟨v1, hv1⟩)
        have h2' : f v2 = f' v2 :=
          congr_arg Subtype.val (LinearMap.congr_fun heq2 ⟨v2, hv2⟩)
        simp only [map_add, h1, h2']
      have hsub : F.image (fun f => (r1 f, r2 f)) ⊆ F1 ×ˢ F2 := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem r1 hf, Finset.mem_image_of_mem r2 hf⟩
      calc F.card = (F.image (fun f => (r1 f, r2 f))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (F1 ×ˢ F2).card := Finset.card_le_card hsub
        _ = F1.card * F2.card := Finset.card_product F1 F2
        _ ≤ 2 ^ Module.finrank K V1 * 2 ^ Module.finrank K V2 := Nat.mul_le_mul hF1_card hF2_card
        _ = 2 ^ (Module.finrank K V1 + Module.finrank K V2) := (pow_add 2 _ _).symm
        _ = 2 ^ d := by rw [hrank_sum]

end Algebra

section ConstScheme

local instance (α : Type) : Small.{u} α := ⟨⟨ULift.{u} α, ⟨Equiv.ulift.symm⟩⟩⟩

noncomputable def constScheme (S : Scheme.{u}) (A : Type) : Scheme.{u} :=
  ∐ fun (_ : A) => S

noncomputable def constHom (S : Scheme.{u}) (A : Type) : constScheme S A ⟶ S :=
  Sigma.desc fun _ => 𝟙 S

noncomputable def constOver (S : Scheme.{u}) (A : Type) : Over S :=
  Over.mk (constHom S A)

noncomputable def constι (S : Scheme.{u}) (A : Type) (a : A) :
    Over.mk (𝟙 S) ⟶ constOver S A :=
  Over.homMk (Sigma.ι (fun _ : A => S) a)
    (by dsimp [constOver, constHom]; exact Sigma.ι_desc _ _)

lemma sigmaι_isOpenImmersion (S : Scheme.{u}) (A : Type) (a : A) :
    IsOpenImmersion (Sigma.ι (fun _ : A => S) a) :=
  (sigmaOpenCover (fun _ : A => S)).map_prop a

lemma exists_sigmaι_eq {S : Scheme.{u}} {A : Type} (x : constScheme S A) :
    ∃ (a : A) (y : S), Sigma.ι (fun _ : A => S) a y = x := by
  let 𝒰 := sigmaOpenCover (fun _ : A => S)
  exact ⟨𝒰.idx x, 𝒰.covers x⟩

lemma constOver_ext {S : Scheme.{u}} {A : Type} {Z : Over S}
    (f g : constOver S A ⟶ Z)
    (h : ∀ a : A, constι S A a ≫ f = constι S A a ≫ g) : f = g := by
  ext1
  refine Sigma.hom_ext _ _ fun a => ?_
  exact congr_arg CommaMorphism.left (h a)

lemma factor_through_sigmaι {S : Scheme.{u}} {A : Type} {Z : Scheme.{u}}
    (f : Z ⟶ constScheme S A) (a : A)
    (hf : Set.range f ⊆ Set.range (Sigma.ι (fun _ : A => S) a)) :
    f = (f ≫ constHom S A) ≫ Sigma.ι (fun _ : A => S) a := by
  have := sigmaι_isOpenImmersion S A a
  let h : Z ⟶ S := IsOpenImmersion.lift (Sigma.ι (fun _ : A => S) a) f hf
  have hfac : h ≫ Sigma.ι (fun _ : A => S) a = f := IsOpenImmersion.lift_fac _ _ _
  have hhom : h = f ≫ constHom S A := by
    rw [← hfac]
    change h = (h ≫ Sigma.ι (fun _ : A => S) a) ≫ Sigma.desc fun _ => 𝟙 S
    rw [Category.assoc, Sigma.ι_desc, Category.comp_id]
  rw [← hhom, hfac]

noncomputable def pairι (S : Scheme.{u}) (A B : Type) (p : A × B) :
    S ⟶ (constOver S A ⊗ constOver S B).left :=
  pullback.lift (Sigma.ι (fun _ : A => S) p.1) (Sigma.ι (fun _ : B => S) p.2)
    (by
      change (Sigma.ι (fun _ : A => S) p.1 ≫ Sigma.desc fun _ => 𝟙 S) =
        Sigma.ι (fun _ : B => S) p.2 ≫ Sigma.desc fun _ => 𝟙 S
      rw [Sigma.ι_desc, Sigma.ι_desc])

lemma pairι_isOpenImmersion (S : Scheme.{u}) (A B : Type) (p : A × B) :
    IsOpenImmersion (pairι S A B p) := by
  let pA := constHom S A
  let pB := constHom S B
  let fst := pullback.fst pA pB
  let snd := pullback.snd pA pB
  have := sigmaι_isOpenImmersion S A p.1
  have := sigmaι_isOpenImmersion S B p.2
  let W : (pullback pA pB).Opens :=
    fst ⁻¹ᵁ (Sigma.ι (fun _ : A => S) p.1).opensRange ⊓
    snd ⁻¹ᵁ (Sigma.ι (fun _ : B => S) p.2).opensRange
  have hrange : Set.range (pairι S A B p) ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    erw [Scheme.Opens.range_ι]
    refine ⟨?_, ?_⟩
    · show (pairι S A B p ≫ fst) x ∈ (Sigma.ι (fun _ : A => S) p.1).opensRange
      have hf : pairι S A B p ≫ fst = Sigma.ι (fun _ : A => S) p.1 := pullback.lift_fst _ _ _
      rw [hf]
      exact ⟨x, rfl⟩
    · show (pairι S A B p ≫ snd) x ∈ (Sigma.ι (fun _ : B => S) p.2).opensRange
      have hs : pairι S A B p ≫ snd = Sigma.ι (fun _ : B => S) p.2 := pullback.lift_snd _ _ _
      rw [hs]
      exact ⟨x, rfl⟩
  let s : S ⟶ (W : Scheme.{u}) := IsOpenImmersion.lift W.ι (pairι S A B p) hrange
  have hs : s ≫ W.ι = pairι S A B p := IsOpenImmersion.lift_fac _ _ _
  let r : (W : Scheme.{u}) ⟶ S := W.ι ≫ fst ≫ pA
  have hsr : s ≫ r = 𝟙 S := by
    dsimp [r]
    have hf : pairι S A B p ≫ fst = Sigma.ι (fun _ : A => S) p.1 := pullback.lift_fst _ _ _
    rw [← Category.assoc, hs]
    change (pairι S A B p ≫ fst) ≫ pA = 𝟙 S
    rw [hf]
    dsimp [pA, constHom]
    exact Sigma.ι_desc _ _
  have hrs : r ≫ s = 𝟙 (W : Scheme.{u}) := by
    rw [← cancel_mono W.ι, Category.assoc, hs, Category.id_comp]
    apply pullback.hom_ext
    · change r ≫ (pairι S A B p ≫ fst) = W.ι ≫ fst
      have hf : pairι S A B p ≫ fst = Sigma.ι (fun _ : A => S) p.1 := pullback.lift_fst _ _ _
      rw [hf]
      symm
      refine factor_through_sigmaι (W.ι ≫ fst) p.1 ?_
      rintro _ ⟨y, rfl⟩
      exact y.2.1
    · change r ≫ (pairι S A B p ≫ snd) = W.ι ≫ snd
      have hs' : pairι S A B p ≫ snd = Sigma.ι (fun _ : B => S) p.2 := pullback.lift_snd _ _ _
      rw [hs']
      have hr : r = W.ι ≫ snd ≫ pB := by
        dsimp [r]
        rw [pullback.condition]
      rw [hr]
      symm
      refine factor_through_sigmaι (W.ι ≫ snd) p.2 ?_
      rintro _ ⟨y, rfl⟩
      exact y.2.2
  rw [← hs]
  exact @IsOpenImmersion.comp _ _ _ s W.ι (@IsOpenImmersion.of_isIso _ _ s ⟨r, hsr, hrs⟩)
    inferInstance

lemma range_pairι (S : Scheme.{u}) (A B : Type) (p : A × B) :
    Set.range (pairι S A B p) =
      (pullback.fst (constHom S A) (constHom S B)) ⁻¹' Set.range (Sigma.ι (fun _ : A => S) p.1) ∩
      (pullback.snd (constHom S A) (constHom S B)) ⁻¹' Set.range (Sigma.ι (fun _ : B => S) p.2) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨?_, ?_⟩
    · change (pairι S A B p ≫ pullback.fst (constHom S A) (constHom S B)) y ∈
          Set.range (Sigma.ι (fun _ : A => S) p.1)
      have hf : pairι S A B p ≫ pullback.fst (constHom S A) (constHom S B) =
          Sigma.ι (fun _ : A => S) p.1 := pullback.lift_fst _ _ _
      rw [hf]
      exact ⟨y, rfl⟩
    · change (pairι S A B p ≫ pullback.snd (constHom S A) (constHom S B)) y ∈
          Set.range (Sigma.ι (fun _ : B => S) p.2)
      have hs : pairι S A B p ≫ pullback.snd (constHom S A) (constHom S B) =
          Sigma.ι (fun _ : B => S) p.2 := pullback.lift_snd _ _ _
      rw [hs]
      exact ⟨y, rfl⟩
  · rintro ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩
    have := sigmaι_isOpenImmersion S A p.1
    have := sigmaι_isOpenImmersion S B p.2
    let W := (pullback.fst (constHom S A) (constHom S B)) ⁻¹ᵁ (Sigma.ι (fun _ : A => S) p.1).opensRange ⊓
      (pullback.snd (constHom S A) (constHom S B)) ⁻¹ᵁ (Sigma.ι (fun _ : B => S) p.2).opensRange
    have hxW : x ∈ W := ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩
    let y := ((W.ι ≫ pullback.fst (constHom S A) (constHom S B) ≫ constHom S A)) ⟨x, hxW⟩
    refine ⟨y, ?_⟩
    have h1 : W.ι ≫ pullback.fst (constHom S A) (constHom S B) =
        (W.ι ≫ pullback.fst (constHom S A) (constHom S B) ≫ constHom S A) ≫
          Sigma.ι (fun _ : A => S) p.1 := by
      refine factor_through_sigmaι _ p.1 ?_
      rintro _ ⟨z, rfl⟩
      exact z.2.1
    have h2 : W.ι ≫ pullback.snd (constHom S A) (constHom S B) =
        (W.ι ≫ pullback.fst (constHom S A) (constHom S B) ≫ constHom S A) ≫
          Sigma.ι (fun _ : B => S) p.2 := by
      rw [pullback.condition]
      refine factor_through_sigmaι _ p.2 ?_
      rintro _ ⟨z, rfl⟩
      exact z.2.2
    have hW : (W.ι ≫ pullback.fst (constHom S A) (constHom S B) ≫ constHom S A) ≫
        pairι S A B p = W.ι := by
      apply pullback.hom_ext
      · erw [Category.assoc]
        have hf : pairι S A B p ≫ pullback.fst (constHom S A) (constHom S B) =
            Sigma.ι (fun _ : A => S) p.1 := pullback.lift_fst _ _ _
        erw [hf, ← h1]
        rfl
      · erw [Category.assoc]
        have hs : pairι S A B p ≫ pullback.snd (constHom S A) (constHom S B) =
            Sigma.ι (fun _ : B => S) p.2 := pullback.lift_snd _ _ _
        erw [hs, ← h2]
        rfl
    have hW' := congr_arg (fun f : (W : Scheme.{u}) ⟶ _ => f.base ⟨x, hxW⟩) hW
    simp only [Scheme.Hom.comp_base, TopCat.coe_comp] at hW'
    exact hW'

noncomputable def constOverTensorIso (S : Scheme.{u}) (A B : Type) :
    constOver S (A × B) ≅ constOver S A ⊗ constOver S B := by
  haveI : ∀ p : A × B, IsOpenImmersion (pairι S A B p) := pairι_isOpenImmersion S A B
  have hcov : ⨆ p : A × B, (pairι S A B p).opensRange = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, ya, ha⟩ := exists_sigmaι_eq
      ((pullback.fst (constHom S A) (constHom S B)) x)
    obtain ⟨b, yb, hb⟩ := exists_sigmaι_eq
      ((pullback.snd (constHom S A) (constHom S B)) x)
    rw [TopologicalSpace.Opens.mem_iSup]
    refine ⟨(a, b), ?_⟩
    change x ∈ Set.range (pairι S A B (a, b))
    rw [range_pairι]
    exact ⟨⟨ya, ha⟩, ⟨yb, hb⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun p : A × B => (pairι S A B p).opensRange) := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ hne
    rw [Function.onFun_apply, ← TopologicalSpace.Opens.coe_disjoint]
    change Disjoint (Set.range (pairι S A B (a1, b1))) (Set.range (pairι S A B (a2, b2)))
    rw [range_pairι, range_pairι]
    intro s hs1 hs2 x hx
    rcases hs1 hx with ⟨hx1a, hx1b⟩
    rcases hs2 hx with ⟨hx2a, hx2b⟩
    by_cases ha : a1 = a2
    · have hb : b1 ≠ b2 := fun h => hne (Prod.ext ha h)
      have hd := TopologicalSpace.Opens.coe_disjoint.mpr
        (disjoint_opensRange_sigmaι (fun _ : B => S) b1 b2 hb)
      exact Set.disjoint_left.mp hd hx1b hx2b
    · have hd := TopologicalSpace.Opens.coe_disjoint.mpr
        (disjoint_opensRange_sigmaι (fun _ : A => S) a1 a2 ha)
      exact Set.disjoint_left.mp hd hx1a hx2a
  let hc := (nonempty_isColimit_cofanMk_of (pairι S A B) hcov hdisj).some
  let hiso : constScheme S (A × B) ≅ (constOver S A ⊗ constOver S B).left :=
    colimit.isoColimitCocone ⟨_, hc⟩
  refine Over.isoMk hiso ?_
  refine Sigma.hom_ext _ _ fun p => ?_
  have hi : Sigma.ι (fun _ : A × B => S) p ≫ hiso.hom = pairι S A B p := by
    dsimp [hiso, constScheme]
    exact colimit.isoColimitCocone_ι_hom ⟨_, hc⟩ ⟨p⟩
  change (Sigma.ι (fun _ : A × B => S) p ≫ hiso.hom) ≫
      pullback.fst (constHom S A) (constHom S B) ≫ constHom S A =
    Sigma.ι (fun _ : A × B => S) p ≫ constHom S (A × B)
  have hpf : pairι S A B p ≫ pullback.fst (constHom S A) (constHom S B) =
      Sigma.ι (fun _ : A => S) p.1 := pullback.lift_fst _ _ _
  rw [hi]
  change (pairι S A B p ≫ pullback.fst (constHom S A) (constHom S B)) ≫ constHom S A =
    Sigma.ι (fun _ : A × B => S) p ≫ constHom S (A × B)
  rw [hpf]
  change (Sigma.ι (fun _ : A => S) p.1 ≫ Sigma.desc fun _ => 𝟙 S) =
    Sigma.ι (fun _ : A × B => S) p ≫ Sigma.desc fun _ => 𝟙 S
  rw [Sigma.ι_desc, Sigma.ι_desc]

@[simp]
lemma constι_constOverTensorIso_hom (S : Scheme.{u}) (A B : Type) (a : A) (b : B) :
    constι S (A × B) (a, b) ≫ (constOverTensorIso S A B).hom =
      lift (constι S A a) (constι S B b) := by
  apply Over.OverMorphism.ext
  change Sigma.ι (fun _ : A × B => S) (a, b) ≫ (constOverTensorIso S A B).hom.left =
    pairι S A B (a, b)
  dsimp [constOverTensorIso, constScheme]
  exact colimit.isoColimitCocone_ι_hom _ (Discrete.mk (a, b))

lemma constOver_tensor_ext {S : Scheme.{u}} {A B : Type} {Z : Over S}
    (f g : constOver S A ⊗ constOver S B ⟶ Z)
    (h : ∀ (a : A) (b : B),
      lift (constι S A a) (constι S B b) ≫ f = lift (constι S A a) (constι S B b) ≫ g) :
    f = g := by
  rw [← cancel_epi (constOverTensorIso S A B).hom]
  refine constOver_ext _ _ fun ⟨a, b⟩ => ?_
  rw [← Category.assoc, ← Category.assoc, constι_constOverTensorIso_hom]
  exact h a b

lemma constOver_tensor3_ext {S : Scheme.{u}} {A B C : Type} {Z : Over S}
    (f g : (constOver S A ⊗ constOver S B) ⊗ constOver S C ⟶ Z)
    (h : ∀ (a : A) (b : B) (c : C),
      lift (lift (constι S A a) (constι S B b)) (constι S C c) ≫ f =
        lift (lift (constι S A a) (constι S B b)) (constι S C c) ≫ g) :
    f = g := by
  have : IsIso ((constOverTensorIso S A B).hom ▷ constOver S C) := inferInstance
  rw [← cancel_epi ((constOverTensorIso S A B).hom ▷ constOver S C)]
  refine constOver_tensor_ext _ _ fun ⟨a, b⟩ c => ?_
  have hlift : lift (constι S (A × B) (a, b)) (constι S C c) ≫
      ((constOverTensorIso S A B).hom ▷ constOver S C) =
      lift (lift (constι S A a) (constι S B b)) (constι S C c) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [constι_constOverTensorIso_hom]
    · simp
  rw [← Category.assoc, ← Category.assoc, hlift]
  exact h a b c

noncomputable def constMap (S : Scheme.{u}) {A B : Type} (φ : A → B) :
    constOver S A ⟶ constOver S B :=
  Over.homMk (Sigma.desc fun a => Sigma.ι (fun _ : B => S) (φ a))
    (by
      refine Sigma.hom_ext _ _ fun a => ?_
      change (Sigma.ι (fun _ : A => S) a ≫ Sigma.desc fun a => Sigma.ι (fun _ : B => S) (φ a)) ≫
          constHom S B =
        Sigma.ι (fun _ : A => S) a ≫ constHom S A
      rw [Sigma.ι_desc]
      dsimp [constHom]
      rw [Sigma.ι_desc, Sigma.ι_desc])

@[simp]
lemma constι_constMap (S : Scheme.{u}) {A B : Type} (φ : A → B) (a : A) :
    constι S A a ≫ constMap S φ = constι S B (φ a) := by
  ext1
  dsimp [constι, constMap]
  exact Sigma.ι_desc _ _

noncomputable def constGrpObj (S : Scheme.{u}) (A : Type) [Group A] :
    GrpObj (constOver S A) where
  one := constι S A 1
  mul := (constOverTensorIso S A A).inv ≫ constMap S (fun p => p.1 * p.2)
  one_mul := by
    rw [← cancel_epi (λ_ (constOver S A)).inv]
    refine constOver_ext _ _ fun a => ?_
    have hl : constι S A a ≫ (λ_ (constOver S A)).inv =
        lift (toUnit (Over.mk (𝟙 S))) (constι S A a) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
    have hr : lift (toUnit (Over.mk (𝟙 S))) (constι S A a) ≫
        (constι S A 1 ▷ constOver S A) =
        lift (constι S A 1) (constι S A a) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
        rw [toUnit_unique (toUnit (Over.mk (𝟙 S))) (𝟙 _), Category.id_comp]
      · simp
    rw [← Category.assoc, hl, ← Category.assoc, hr]
    have hmul : lift (constι S A 1) (constι S A a) ≫
        ((constOverTensorIso S A A).inv ≫ constMap S (fun p => p.1 * p.2)) =
        constι S A a := by
      rw [← constι_constOverTensorIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
        constι_constMap, _root_.one_mul]
    rw [hmul, Iso.inv_hom_id, Category.comp_id]
  mul_one := by
    rw [← cancel_epi (ρ_ (constOver S A)).inv]
    refine constOver_ext _ _ fun a => ?_
    have hl : constι S A a ≫ (ρ_ (constOver S A)).inv =
        lift (constι S A a) (toUnit (Over.mk (𝟙 S))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
    have hr : lift (constι S A a) (toUnit (Over.mk (𝟙 S))) ≫
        (constOver S A ◁ constι S A 1) =
        lift (constι S A a) (constι S A 1) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
        rw [toUnit_unique (toUnit (Over.mk (𝟙 S))) (𝟙 _), Category.id_comp]
    rw [← Category.assoc, hl, ← Category.assoc, hr]
    have hmul : lift (constι S A a) (constι S A 1) ≫
        ((constOverTensorIso S A A).inv ≫ constMap S (fun p => p.1 * p.2)) =
        constι S A a := by
      rw [← constι_constOverTensorIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
        constι_constMap, _root_.mul_one]
    rw [hmul, Iso.inv_hom_id, Category.comp_id]
  mul_assoc := by
    refine constOver_tensor3_ext _ _ fun a b c => ?_
    have hmul : ∀ x y : A,
        lift (constι S A x) (constι S A y) ≫
          ((constOverTensorIso S A A).inv ≫ constMap S (fun p => p.1 * p.2)) =
          constι S A (x * y) := by
      intro x y
      rw [← constι_constOverTensorIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
        constι_constMap]
    have hl1 : lift (lift (constι S A a) (constι S A b)) (constι S A c) ≫
        (((constOverTensorIso S A A).inv ≫ constMap S (fun p => p.1 * p.2)) ▷
          constOver S A) =
        lift (constι S A (a * b)) (constι S A c) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [hmul]
      · simp
    have hr1 : lift (lift (constι S A a) (constι S A b)) (constι S A c) ≫
        (α_ (constOver S A) (constOver S A) (constOver S A)).hom =
        lift (constι S A a) (lift (constι S A b) (constι S A c)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    have hr2 : lift (constι S A a) (lift (constι S A b) (constι S A c)) ≫
        (constOver S A ◁ ((constOverTensorIso S A A).inv ≫ constMap S (fun p => p.1 * p.2))) =
        lift (constι S A a) (constι S A (b * c)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [hmul]
    rw [← Category.assoc, hl1, hmul, ← Category.assoc, ← Category.assoc, hr1, hr2, hmul,
      _root_.mul_assoc]
  inv := constMap S (fun a => a⁻¹)
  left_inv := by
    refine constOver_ext _ _ fun a => ?_
    have h1 : constι S A a ≫
        lift (constMap S (fun x : A => x⁻¹)) (𝟙 (constOver S A)) =
        lift (constι S A a⁻¹) (constι S A a) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, h1, ← constι_constOverTensorIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, constι_constMap, _root_.inv_mul_cancel]
    symm
    rw [← Category.assoc, toUnit_unique (constι S A a ≫ toUnit (constOver S A)) (𝟙 _),
      Category.id_comp]
  right_inv := by
    refine constOver_ext _ _ fun a => ?_
    have h1 : constι S A a ≫
        lift (𝟙 (constOver S A)) (constMap S (fun x : A => x⁻¹)) =
        lift (constι S A a) (constι S A a⁻¹) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, h1, ← constι_constOverTensorIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, constι_constMap, _root_.mul_inv_cancel]
    symm
    rw [← Category.assoc, toUnit_unique (constι S A a ≫ toUnit (constOver S A)) (𝟙 _),
      Category.id_comp]

lemma constMap_isMonHom (S : Scheme.{u}) {A B : Type} [Group A] [Group B]
    (φ : A →* B) :
    letI := constGrpObj S A
    letI := constGrpObj S B
    IsMonHom (constMap S φ) := by
  let := constGrpObj S A
  let := constGrpObj S B
  constructor
  · change constι S A 1 ≫ constMap S φ = constι S B 1
    rw [constι_constMap, map_one]
  · refine constOver_tensor_ext _ _ fun a b => ?_
    have h1 : lift (constι S A a) (constι S A b) ≫
        ((constOverTensorIso S A A).inv ≫ constMap S (fun p => p.1 * p.2)) =
        constι S A (a * b) := by
      rw [← constι_constOverTensorIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
        constι_constMap]
    have h2 : lift (constι S A a) (constι S A b) ≫
        (constMap S φ ⊗ₘ constMap S φ) =
        lift (constι S B (φ a)) (constι S B (φ b)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have h3 : lift (constι S B (φ a)) (constι S B (φ b)) ≫
        ((constOverTensorIso S B B).inv ≫ constMap S (fun p => p.1 * p.2)) =
        constι S B (φ a * φ b) := by
      rw [← constι_constOverTensorIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
        constι_constMap]
    erw [← Category.assoc, h1, constι_constMap, ← Category.assoc, h2, h3, map_mul]

lemma constMap_isClosedImmersion (S : Scheme.{u}) {A B : Type} {φ : A → B}
    (hφ : Function.Injective φ) :
    IsClosedImmersion (constMap S φ).left := by
  have : IsOpenImmersion (constMap S φ).left := by
    refine @isOpenImmersion_sigmaDesc _ _ _ _ _ (fun a => sigmaι_isOpenImmersion S B (φ a))
      fun a1 a2 hne => ?_
    have hne' : φ a1 ≠ φ a2 := fun h => hne (hφ h)
    have hd := disjoint_opensRange_sigmaι (fun _ : B => S) (φ a1) (φ a2) hne'
    intro s hs1 hs2 x hx
    exact (disjoint_iff.mp hd).le (TopologicalSpace.Opens.mem_inf.mpr ⟨hs1 hx, hs2 hx⟩)
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [← isOpen_compl_iff]
  have hcompl : (Set.range (constMap S φ).left)ᶜ =
      ⋃ (b : B) (_ : b ∉ Set.range φ), Set.range (Sigma.ι (fun _ : B => S) b) := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, y, rfl⟩ := exists_sigmaι_eq x
      refine Set.mem_iUnion₂.mpr ⟨b, ?_, ⟨y, rfl⟩⟩
      rintro ⟨a, rfl⟩
      apply hx
      refine ⟨Sigma.ι (fun _ : A => S) a y, ?_⟩
      exact congr_arg (fun f : S ⟶ constScheme S B => f.base y)
        (Sigma.ι_desc (fun a => Sigma.ι (fun _ : B => S) (φ a)) a)
    · intro hx hrx
      rcases Set.mem_iUnion₂.mp hx with ⟨b, hb, ⟨y, rfl⟩⟩
      rcases hrx with ⟨z, hz⟩
      obtain ⟨a, w, rfl⟩ := exists_sigmaι_eq z
      have hz' : Sigma.ι (fun _ : B => S) (φ a) w = Sigma.ι (fun _ : B => S) b y := by
        rw [← hz]
        exact (congr_arg (fun f : S ⟶ constScheme S B => f.base w)
          (Sigma.ι_desc (fun a => Sigma.ι (fun _ : B => S) (φ a)) a)).symm
      obtain ⟨hba, _⟩ := Sigma.mk.inj ((sigmaι_eq_iff _ _ _ _ _).mp hz')
      exact hb ⟨a, hba⟩
  rw [hcompl]
  refine isOpen_iUnion fun b => isOpen_iUnion fun _ => ?_
  exact (@Scheme.Hom.isOpenEmbedding _ _ (Sigma.ι (fun _ : B => S) b)
    (sigmaι_isOpenImmersion S B b)).isOpen_range

lemma const_isCentral (S : Scheme.{u}) {A B : Type} [CommGroup A] [Group B]
    (φ : B →* A) :
    letI := constGrpObj S A
    letI := constGrpObj S B
    IsCentral (constMap S φ) := by
  let := constGrpObj S A
  let := constGrpObj S B
  intro T t g h
  dsimp [overPointsMul]
  have hcomm : μ[constOver S A] = (β_ (constOver S A) (constOver S A)).hom ≫ μ[constOver S A] := by
    refine constOver_tensor_ext _ _ fun a1 a2 => ?_
    have hl : lift (constι S A a1) (constι S A a2) ≫
        (β_ (constOver S A) (constOver S A)).hom =
        lift (constι S A a2) (constι S A a1) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hl]
    change lift (constι S A a1) (constι S A a2) ≫
        ((constOverTensorIso S A A).inv ≫ constMap S (fun p => p.1 * p.2)) =
      lift (constι S A a2) (constι S A a1) ≫
        ((constOverTensorIso S A A).inv ≫ constMap S (fun p => p.1 * p.2))
    rw [← constι_constOverTensorIso_hom, Category.assoc, Iso.hom_inv_id_assoc, constι_constMap,
      ← constι_constOverTensorIso_hom, Category.assoc, Iso.hom_inv_id_assoc, constι_constMap,
      mul_comm]
  conv_lhs => rw [hcomm]
  rw [← Category.assoc]
  have hswap : lift g (h ≫ constMap S φ) ≫ (β_ (constOver S A) (constOver S A)).hom =
      lift (h ≫ constMap S φ) g := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hswap]

lemma const_isFpqcLocallySurjective (S : Scheme.{u}) {B C : Type} (π : B → C)
    (hπ : Function.Surjective π) :
    IsFpqcLocallySurjective (constMap S π) := by
  choose sec hsec using hπ
  let s : constScheme S C ⟶ constScheme S B :=
    Sigma.desc fun c => Sigma.ι (fun _ : B => S) (sec c)
  have hs : s ≫ (constMap S π).left = 𝟙 (constScheme S C) := by
    refine Sigma.hom_ext _ _ fun c => ?_
    change (Sigma.ι (fun _ : C => S) c ≫ Sigma.desc fun c => Sigma.ι (fun _ : B => S) (sec c)) ≫
        Sigma.desc (fun a => Sigma.ι (fun _ : C => S) (π a)) =
      Sigma.ι (fun _ : C => S) c ≫ 𝟙 (constScheme S C)
    rw [Sigma.ι_desc, Sigma.ι_desc, hsec c]
    exact (Category.comp_id _).symm
  have htop : Sieve.generate (Presieve.singleton (constMap S π).left) = ⊤ := by
    rw [eq_top_iff]
    intro Z f _
    let f' : Z ⟶ constScheme S C := f
    refine ⟨constScheme S B, f' ≫ s, (constMap S π).left, Presieve.singleton_self _, ?_⟩
    change f' ≫ (s ≫ (constMap S π).left) = f'
    rw [hs]
    exact Category.comp_id f'
  rw [IsFpqcLocallySurjective, htop]
  exact GrothendieckTopology.top_mem _ _

noncomputable def baseSpec : Scheme.{u} :=
  Scheme.Spec.obj (op (CommRingCat.of (ULift.{u} ℚ)))

noncomputable def ratToBase (q : ℚ) : Scheme.Γ.obj (op baseSpec.{u}) :=
  (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℚ))).inv (ULift.up q)

lemma ratToBase_mul (q1 q2 : ℚ) :
    ratToBase.{u} (q1 * q2) = ratToBase.{u} q1 * ratToBase.{u} q2 := by
  dsimp [ratToBase]
  erw [← map_mul]
  rfl

lemma ratToBase_one : ratToBase.{u} 1 = 1 := by
  dsimp [ratToBase]
  exact map_one _

noncomputable def gluingSecPair {T : Scheme.{u}} (t : T ⟶ baseSpec.{u})
    (g : Over.mk t ⟶ constOver baseSpec.{u} G0) :
    { u : Γ(T, ⊤)ˣ // ∀ q : G0,
      (T.presheaf.map (g.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange).leTop.op).hom u.1 =
        (t.appLE ⊤ (g.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange) le_top).hom
          (ratToBase.{u} (q : ℚ)) } :=
  let U : G0 → T.Opens := fun q => g.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange
  have hcov : ⨆ q : G0, U q = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨q, y, hq⟩ := exists_sigmaι_eq (g.left x)
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨q, ⟨y, hq⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro q1 q2 hne
    rw [Function.onFun_apply, disjoint_iff]
    have hd := disjoint_opensRange_sigmaι (fun _ : G0 => baseSpec.{u}) q1 q2 hne
    rw [disjoint_iff] at hd
    change g.left ⁻¹ᵁ ((Sigma.ι (fun _ : G0 => baseSpec.{u}) q1).opensRange ⊓
      (Sigma.ι (fun _ : G0 => baseSpec.{u}) q2).opensRange) = ⊥
    erw [hd]
    rfl
  let sec : ∀ q : G0, Γ(T, U q) :=
    fun q => (t.appLE ⊤ (U q) le_top).hom (ratToBase.{u} (q : ℚ))
  let secInv : ∀ q : G0, Γ(T, U q) :=
    fun q => (t.appLE ⊤ (U q) le_top).hom (ratToBase.{u} ((q⁻¹ : G0) : ℚ))
  have hcompat : TopCat.Presheaf.IsCompatible T.presheaf U sec := by
    intro q1 q2
    by_cases hq : q1 = q2
    · subst hq; rfl
    · have hemp : U q1 ⊓ U q2 = ⊥ := disjoint_iff.mp (hdisj hq)
      have : IsEmpty (U q1 ⊓ U q2 : T.Opens) := by
        rw [hemp]
        exact Set.isEmpty_coe_sort.mpr rfl
      have : Subsingleton Γ(T, U q1 ⊓ U q2) := by
        rw [hemp]
        infer_instance
      exact Subsingleton.elim _ _
  have hcompatInv : TopCat.Presheaf.IsCompatible T.presheaf U secInv := by
    intro q1 q2
    by_cases hq : q1 = q2
    · subst hq; rfl
    · have hemp : U q1 ⊓ U q2 = ⊥ := disjoint_iff.mp (hdisj hq)
      have : IsEmpty (U q1 ⊓ U q2 : T.Opens) := by
        rw [hemp]
        exact Set.isEmpty_coe_sort.mpr rfl
      have : Subsingleton Γ(T, U q1 ⊓ U q2) := by
        rw [hemp]
        infer_instance
      exact Subsingleton.elim _ _
  let gl : Γ(T, ⊤) := (T.sheaf.existsUnique_gluing' U ⊤ (fun q => (U q).leTop)
    (le_of_eq hcov.symm) sec hcompat).choose
  let glInv : Γ(T, ⊤) := (T.sheaf.existsUnique_gluing' U ⊤ (fun q => (U q).leTop)
    (le_of_eq hcov.symm) secInv hcompatInv).choose
  have hgl := (T.sheaf.existsUnique_gluing' U ⊤ (fun q => (U q).leTop)
    (le_of_eq hcov.symm) sec hcompat).choose_spec.1
  have hglInv := (T.sheaf.existsUnique_gluing' U ⊤ (fun q => (U q).leTop)
    (le_of_eq hcov.symm) secInv hcompatInv).choose_spec.1
  have hmul1 : gl * glInv = 1 := by
    refine T.sheaf.eq_of_locally_eq' U ⊤ (fun q => (U q).leTop)
      (le_of_eq hcov.symm) _ _ fun q => ?_
    change (T.presheaf.map (U q).leTop.op).hom (gl * glInv) =
      (T.presheaf.map (U q).leTop.op).hom 1
    rw [map_mul, map_one]
    erw [hgl q, hglInv q]
    dsimp [sec, secInv]
    erw [← map_mul]
    have hq1 : ratToBase.{u} (q : ℚ) * ratToBase.{u} ((q⁻¹ : G0) : ℚ) = 1 := by
      rw [← ratToBase_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, ratToBase_one]
    erw [hq1, map_one]
  ⟨⟨gl, glInv, hmul1, by rw [mul_comm, hmul1]⟩, fun q => hgl q⟩

noncomputable def gluingSec {T : Scheme.{u}} (t : T ⟶ baseSpec.{u})
    (g : Over.mk t ⟶ constOver baseSpec.{u} G0) :
    Γ(T, ⊤)ˣ :=
  (gluingSecPair t g).1

lemma gluingSec_res {T : Scheme.{u}} (t : T ⟶ baseSpec.{u})
    (g : Over.mk t ⟶ constOver baseSpec.{u} G0)
    (V : T.Opens) (q : G0)
    (hV : V ≤ g.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange) :
    (T.presheaf.map (homOfLE le_top : V ⟶ ⊤).op).hom (gluingSec t g).1 =
      (t.appLE ⊤ V le_top).hom (ratToBase.{u} (q : ℚ)) := by
  have hgl := (gluingSecPair t g).2 q
  have hcomp : homOfLE (le_top : V ≤ ⊤) =
      homOfLE hV ≫ (g.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange).leTop := rfl
  rw [hcomp, op_comp, T.presheaf.map_comp, CommRingCat.hom_comp, RingHom.comp_apply]
  change (T.presheaf.map (homOfLE hV).op).hom
      ((T.presheaf.map
        (g.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange).leTop.op).hom
        (gluingSec t g).1) =
    (t.appLE ⊤ V le_top).hom (ratToBase.{u} (q : ℚ))
  erw [hgl]
  have hmap := t.appLE_map (U := ⊤)
    (V := g.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange)
    (V' := V) le_top (homOfLE hV).op
  exact RingHom.congr_fun (congr_arg CommRingCat.Hom.hom hmap) (ratToBase.{u} (q : ℚ))

lemma gl1_isLinear_G0 :
    letI := constGrpObj baseSpec.{u} G0
    IsLinear (constOver baseSpec.{u} G0) := by
  let := constGrpObj baseSpec.{u} G0
  refine ⟨1, ?_, ?_, ?_, ?_⟩
  · intro T t g
    exact Units.map (Matrix.scalar (Fin 1)).toMonoidHom (gluingSec t g)
  · intro T U' t s a g
    have hsec : (gluingSec s (a ≫ g)).1 = (a.left.appTop).hom (gluingSec t g).1 := by
      let Uag : G0 → U'.Opens := fun q =>
        (a ≫ g).left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange
      have hcov : ⨆ q : G0, Uag q = ⊤ := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨q, y, hq⟩ := exists_sigmaι_eq ((a ≫ g).left x)
        rw [TopologicalSpace.Opens.mem_iSup]
        exact ⟨q, ⟨y, hq⟩⟩
      refine U'.sheaf.eq_of_locally_eq' Uag ⊤ (fun q => (Uag q).leTop)
        (le_of_eq hcov.symm) _ _ fun q => ?_
      change (U'.presheaf.map (Uag q).leTop.op).hom (gluingSec s (a ≫ g)).1 =
        (U'.presheaf.map (Uag q).leTop.op).hom ((a.left.appTop).hom (gluingSec t g).1)
      erw [gluingSec_res s (a ≫ g) (Uag q) q le_rfl]
      have hle : Uag q ≤ a.left ⁻¹ᵁ (g.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange) :=
        le_rfl
      have hres := gluingSec_res t g
        (g.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange) q le_rfl
      have hnat : (U'.presheaf.map (Uag q).leTop.op).hom ((a.left.appTop).hom (gluingSec t g).1) =
          (a.left.appLE (g.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange)
            (Uag q) hle).hom
            ((T.presheaf.map (homOfLE le_top).op).hom (gluingSec t g).1) := by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp,
          ← RingHom.comp_apply, ← CommRingCat.hom_comp]
        congr 2
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        erw [Scheme.Hom.appLE_map]
        symm
        exact a.left.map_appLE hle (homOfLE (le_top : _ ≤ ⊤)).op
      rw [hnat, hres]
      have hcomp : (a.left.appLE _ (Uag q) hle).hom
          ((t.appLE ⊤ _ le_top).hom (ratToBase.{u} (q : ℚ))) =
          (s.appLE ⊤ (Uag q) le_top).hom (ratToBase.{u} (q : ℚ)) := by
        have hcat := Scheme.Hom.appLE_comp_appLE a.left t ⊤
          (g.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange) (Uag q) le_top hle
        have haw : a.left ≫ t = s := a.w
        have hcongr := Scheme.Hom.congr_app haw ⊤
        have htot : t.appLE ⊤ (g.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange)
            le_top ≫ a.left.appLE _ (Uag q) hle = s.appLE ⊤ (Uag q) le_top := by
          rw [hcat, Scheme.Hom.appLE, hcongr, Category.assoc, ← Functor.map_comp]
          rfl
        exact RingHom.congr_fun (congr_arg CommRingCat.Hom.hom htot) (ratToBase.{u} (q : ℚ))
      exact hcomp.symm
    ext i j
    let a_hom : Γ(T, ⊤) →* Γ(U', ⊤) := (a.left.appTop).hom.toMonoidHom
    have h1 : gluingSec s (a ≫ g) = Units.map a_hom (gluingSec t g) :=
      Units.ext hsec
    rw [h1]
    simp only [Matrix.GeneralLinearGroup.map, Units.coe_map]
    change Matrix.diagonal (fun _ => (a.left.appTop).hom (gluingSec t g).1) i j =
      (Scheme.Γ.map a.left.op).hom (Matrix.diagonal (fun _ => (gluingSec t g).1) i j)
    by_cases hij : i = j
    · subst hij; simp; rfl
    · simp [hij]
      exact (map_zero (Scheme.Γ.map a.left.op).hom).symm
  · intro T t f g
    have hsec : (gluingSec t (overPointsMul f g)).1 = (gluingSec t f).1 * (gluingSec t g).1 := by
      let Uf : G0 → T.Opens := fun p => f.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) p).opensRange
      let Vg : G0 → T.Opens := fun q => g.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange
      let W : G0 × G0 → T.Opens := fun pq => Uf pq.1 ⊓ Vg pq.2
      have hcov : ⨆ pq : G0 × G0, W pq = ⊤ := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨p, yp, hp⟩ := exists_sigmaι_eq (f.left x)
        obtain ⟨q, yq, hq⟩ := exists_sigmaι_eq (g.left x)
        rw [TopologicalSpace.Opens.mem_iSup]
        exact ⟨(p, q), ⟨⟨yp, hp⟩, ⟨yq, hq⟩⟩⟩
      refine T.sheaf.eq_of_locally_eq' W ⊤ (fun pq => (W pq).leTop)
        (le_of_eq hcov.symm) _ _ fun ⟨p, q⟩ => ?_
      change (T.presheaf.map (W (p, q)).leTop.op).hom (gluingSec t (overPointsMul f g)).1 =
        (T.presheaf.map (W (p, q)).leTop.op).hom ((gluingSec t f).1 * (gluingSec t g).1)
      rw [map_mul]
      have hres_f := gluingSec_res t f (W (p, q)) p inf_le_left
      have hres_g := gluingSec_res t g (W (p, q)) q inf_le_right
      have hres_fg : W (p, q) ≤ (overPointsMul f g).left ⁻¹ᵁ
          (Sigma.ι (fun _ : G0 => baseSpec.{u}) (p * q)).opensRange := by
        intro x hx
        have hxf : f.left x ∈ (Sigma.ι (fun _ : G0 => baseSpec.{u}) p).opensRange := hx.1
        have hxg : g.left x ∈ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange := hx.2
        have hlift : (lift f g).left x ∈ Set.range (pairι baseSpec.{u} G0 G0 (p, q)) := by
          rw [range_pairι]
          refine ⟨?_, ?_⟩
          · have hf_eq : (pullback.fst (constHom baseSpec.{u} G0) (constHom baseSpec.{u} G0))
                ((lift f g).left x) = f.left x := by
              change (lift f g ≫ fst _ _).left x = f.left x
              rw [lift_fst]
            change (pullback.fst (constHom baseSpec.{u} G0) (constHom baseSpec.{u} G0))
              ((lift f g).left x) ∈ Set.range (Sigma.ι (fun _ : G0 => baseSpec.{u}) p)
            rw [hf_eq]
            exact hxf
          · have hg_eq : (pullback.snd (constHom baseSpec.{u} G0) (constHom baseSpec.{u} G0))
                ((lift f g).left x) = g.left x := by
              change (lift f g ≫ snd _ _).left x = g.left x
              rw [lift_snd]
            change (pullback.snd (constHom baseSpec.{u} G0) (constHom baseSpec.{u} G0))
              ((lift f g).left x) ∈ Set.range (Sigma.ι (fun _ : G0 => baseSpec.{u}) q)
            rw [hg_eq]
            exact hxg
        rcases hlift with ⟨y, hy⟩
        have hmul : pairι baseSpec.{u} G0 G0 (p, q) ≫ (μ[constOver baseSpec.{u} G0]).left =
            Sigma.ι (fun _ : G0 => baseSpec.{u}) (p * q) := by
          have h1 : pairι baseSpec.{u} G0 G0 (p, q) =
              (constι baseSpec.{u} (G0 × G0) (p, q) ≫
                (constOverTensorIso baseSpec.{u} G0 G0).hom).left := by
            rw [constι_constOverTensorIso_hom]
            rfl
          rw [h1]
          change (constι baseSpec.{u} (G0 × G0) (p, q) ≫
            (constOverTensorIso baseSpec.{u} G0 G0).hom ≫
              ((constOverTensorIso baseSpec.{u} G0 G0).inv ≫
                constMap baseSpec.{u} (fun r => r.1 * r.2))).left = _
          rw [Iso.hom_inv_id_assoc, constι_constMap]
          rfl
        refine ⟨y, ?_⟩
        symm
        change ((lift f g).left ≫ (μ[constOver baseSpec.{u} G0]).left) x = _
        rw [Scheme.Hom.comp_apply, ← hy, ← Scheme.Hom.comp_apply, hmul]
        rfl
      have hres_mul := gluingSec_res t (overPointsMul f g) (W (p, q)) (p * q) hres_fg
      erw [hres_mul, hres_f, hres_g]
      rw [Units.val_mul, ratToBase_mul]
      erw [map_mul]
    have h1 : gluingSec t (overPointsMul f g) = gluingSec t f * gluingSec t g := Units.ext hsec
    rw [h1, map_mul]
  · intro T t f g hfg
    have hsec : (gluingSec t f).1 = (gluingSec t g).1 := by
      have h00 := congr_arg (fun M : Matrix.GeneralLinearGroup (Fin 1) (Scheme.Γ.obj (op T)) =>
        (M : Matrix (Fin 1) (Fin 1) (Scheme.Γ.obj (op T))) 0 0) hfg
      have h00' : Matrix.diagonal (fun _ : Fin 1 => (gluingSec t f).1) 0 0 =
          Matrix.diagonal (fun _ : Fin 1 => (gluingSec t g).1) 0 0 := h00
      simpa using h00'
    let Uf : G0 → T.Opens := fun p => f.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) p).opensRange
    let Vg : G0 → T.Opens := fun q => g.left ⁻¹ᵁ (Sigma.ι (fun _ : G0 => baseSpec.{u}) q).opensRange
    have hdisj : ∀ p q : G0, p ≠ q → Uf p ⊓ Vg q = ⊥ := by
      intro p q hpq
      by_contra hne
      have hnon : (Uf p ⊓ Vg q : Set T).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hemp
        apply hne
        ext x
        simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        intro hx
        have hx' : x ∈ (Uf p ⊓ Vg q : Set T) := hx
        rw [hemp] at hx'
        exact hx'
      obtain ⟨x, hx⟩ := hnon
      have : Nontrivial (T.presheaf.stalk x) := inferInstance
      have : Nontrivial Γ(T, Uf p ⊓ Vg q) :=
        RingHom.domain_nontrivial (T.presheaf.germ (Uf p ⊓ Vg q) x hx).hom
      have hres_f := gluingSec_res t f (Uf p ⊓ Vg q) p inf_le_left
      have hres_g := gluingSec_res t g (Uf p ⊓ Vg q) q inf_le_right
      have heq : (t.appLE ⊤ (Uf p ⊓ Vg q) le_top).hom (ratToBase.{u} (p : ℚ)) =
          (t.appLE ⊤ (Uf p ⊓ Vg q) le_top).hom (ratToBase.{u} (q : ℚ)) := by
        rw [← hres_f, ← hres_g, hsec]
      let φ : ℚ →+* Γ(T, Uf p ⊓ Vg q) :=
        (t.appLE ⊤ (Uf p ⊓ Vg q) le_top).hom.comp
          ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℚ))).inv.hom.comp
            ULift.ringEquiv.symm.toRingHom)
      have hinjφ : Function.Injective φ := RingHom.injective φ
      have heq' : φ (p : ℚ) = φ (q : ℚ) := heq
      exact hpq (Units.ext (hinjφ heq'))
    have hcov_f : ⨆ p : G0, Uf p = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨p, y, hp⟩ := exists_sigmaι_eq (f.left x)
      rw [TopologicalSpace.Opens.mem_iSup]
      exact ⟨p, ⟨y, hp⟩⟩
    have hcov_g : ⨆ q : G0, Vg q = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨q, y, hq⟩ := exists_sigmaι_eq (g.left x)
      rw [TopologicalSpace.Opens.mem_iSup]
      exact ⟨q, ⟨y, hq⟩⟩
    have hUV : ∀ p : G0, Uf p = Vg p := by
      intro p
      apply le_antisymm
      · calc Uf p = Uf p ⊓ ⊤ := (inf_top_eq _).symm
          _ = Uf p ⊓ ⨆ q : G0, Vg q := by rw [hcov_g]
          _ = ⨆ q : G0, Uf p ⊓ Vg q := inf_iSup_eq _ _
          _ ≤ Vg p := iSup_le fun q => by
            by_cases hpq : p = q
            · subst hpq; exact inf_le_right
            · rw [hdisj p q hpq]; exact bot_le
      · calc Vg p = ⊤ ⊓ Vg p := (top_inf_eq _).symm
          _ = (⨆ q : G0, Uf q) ⊓ Vg p := by rw [hcov_f]
          _ = ⨆ q : G0, Uf q ⊓ Vg p := iSup_inf_eq _ _
          _ ≤ Uf p := iSup_le fun q => by
            by_cases hpq : q = p
            · subst hpq; exact inf_le_left
            · rw [hdisj q p hpq]; exact bot_le
    ext1
    refine Scheme.hom_ext_of_forall f.left g.left fun x => ?_
    have hxtop : x ∈ (⊤ : T.Opens) := trivial
    rw [← hcov_f, TopologicalSpace.Opens.mem_iSup] at hxtop
    obtain ⟨p, hxp⟩ := hxtop
    refine ⟨Uf p, hxp, ?_⟩
    have hf_fac : (Uf p).ι ≫ f.left =
        ((Uf p).ι ≫ t) ≫ Sigma.ι (fun _ : G0 => baseSpec.{u}) p := by
      have hgt : (Uf p).ι ≫ f.left ≫ constHom baseSpec.{u} G0 = (Uf p).ι ≫ t := by
        congr 1; exact f.w
      rw [← hgt]
      refine factor_through_sigmaι ((Uf p).ι ≫ f.left) p ?_
      rintro _ ⟨z, rfl⟩
      exact z.2
    have hg_fac : (Uf p).ι ≫ g.left =
        ((Uf p).ι ≫ t) ≫ Sigma.ι (fun _ : G0 => baseSpec.{u}) p := by
      have hgt : (Uf p).ι ≫ g.left ≫ constHom baseSpec.{u} G0 = (Uf p).ι ≫ t := by
        congr 1; exact g.w
      rw [← hgt]
      refine factor_through_sigmaι ((Uf p).ι ≫ g.left) p ?_
      rintro _ ⟨z, rfl⟩
      change (Uf p).ι z ∈ Vg p
      rw [← hUV p]
      exact z.2
    exact hf_fac.trans hg_fac.symm

lemma const_isKernel (S : Scheme.{u}) {A B C : Type} [Group A] [Group B] [Group C]
    (inj : A →* B) (π : B →* C)
    (hinj : Function.Injective inj)
    (hker : ∀ b : B, π b = 1 ↔ ∃ a : A, inj a = b) :
    @IsKernel S (constOver S B) (constOver S A) (constOver S C)
      (constGrpObj S B) (constGrpObj S A) (constGrpObj S C)
      (constMap S inj) (constMap S π) := by
  let := constGrpObj S A
  let := constGrpObj S B
  let := constGrpObj S C
  constructor
  · refine constOver_ext _ _ fun a => ?_
    rw [← Category.assoc, constι_constMap, constι_constMap, (hker (inj a)).mpr ⟨a, rfl⟩]
    rw [← Category.assoc, toUnit_unique (constι S A a ≫ toUnit (constOver S A)) (𝟙 _),
      Category.id_comp]
    rfl
  · intro T t g hg
    have : Mono (constMap S inj).left := by
      have := (constMap_isClosedImmersion S hinj)
      infer_instance
    let U : A → T.Opens := fun a => g.left ⁻¹ᵁ (Sigma.ι (fun _ : B => S) (inj a)).opensRange
    have hcov : ⨆ a : A, U a = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨b, y, hb⟩ := exists_sigmaι_eq (g.left x)
      have hgb : (g.left ≫ (constMap S π).left) x = Sigma.ι (fun _ : C => S) (π b) y := by
        rw [Scheme.Hom.comp_apply, ← hb]
        exact congr_arg (fun f : S ⟶ constScheme S C => f.base y)
          (Sigma.ι_desc (fun a => Sigma.ι (fun _ : C => S) (π a)) b)
      have hto : (toUnit (Over.mk t)).left = t := by
        have hw := (toUnit (Over.mk t)).w
        simp only [Over.mk_hom] at hw
        exact hw
      have h1 : (g ≫ constMap S π).left = t ≫ (η[constOver S C]).left := by
        have h' := congr_arg CommaMorphism.left hg
        simpa [overPointsOne, hto] using h'
      have h1x : (g.left ≫ (constMap S π).left) x = Sigma.ι (fun _ : C => S) 1 (t x) := by
        change (g ≫ constMap S π).left x = _
        rw [h1]
        rfl
      have hpi : π b = 1 := by
        have := (sigmaι_eq_iff _ _ _ _ _).mp (hgb.symm.trans h1x)
        exact (Sigma.mk.inj this).1
      obtain ⟨a, rfl⟩ := (hker b).mp hpi
      rw [TopologicalSpace.Opens.mem_iSup]
      exact ⟨a, ⟨y, hb⟩⟩
    have hdisj : Pairwise (Function.onFun Disjoint U) := by
      intro a1 a2 hne
      rw [Function.onFun_apply, disjoint_iff]
      have hne' : inj a1 ≠ inj a2 := fun h => hne (hinj h)
      have hd := disjoint_opensRange_sigmaι (fun _ : B => S) (inj a1) (inj a2) hne'
      rw [disjoint_iff] at hd
      change g.left ⁻¹ᵁ ((Sigma.ι (fun _ : B => S) (inj a1)).opensRange ⊓
        (Sigma.ι (fun _ : B => S) (inj a2)).opensRange) = ⊥
      erw [hd]
      rfl
    let f_a : ∀ a : A, (U a : Scheme.{u}) ⟶ constScheme S A :=
      fun a => (U a).ι ≫ t ≫ Sigma.ι (fun _ : A => S) a
    have : ∀ a : A, IsOpenImmersion (U a).ι := fun a => inferInstance
    have hc := (nonempty_isColimit_cofanMk_of (fun a => (U a).ι)
      (by simpa only [Scheme.Opens.opensRange_ι] using hcov)
      (by simpa only [Scheme.Opens.opensRange_ι] using hdisj)).some
    let isoT : T ≅ (∐ fun a : A => (U a : Scheme.{u})) :=
      (colimit.isoColimitCocone ⟨_, hc⟩).symm
    have hisoT_inv : ∀ a : A, Sigma.ι (fun a => (U a : Scheme.{u})) a ≫ isoT.inv = (U a).ι :=
      fun a => colimit.isoColimitCocone_ι_hom ⟨_, hc⟩ ⟨a⟩
    let h_left : T ⟶ constScheme S A := isoT.hom ≫ Sigma.desc f_a
    have hh_w : h_left ≫ constHom S A = t := by
      change isoT.hom ≫ (Sigma.desc f_a ≫ constHom S A) = t
      rw [← Iso.eq_inv_comp]
      refine Sigma.hom_ext _ _ fun a => ?_
      change (Sigma.ι (fun a => (U a : Scheme.{u})) a ≫ Sigma.desc f_a) ≫ constHom S A =
        (Sigma.ι (fun a => (U a : Scheme.{u})) a ≫ isoT.inv) ≫ t
      rw [Sigma.ι_desc, hisoT_inv a]
      dsimp [f_a, constHom]
      change ((U a).ι ≫ t) ≫ (Sigma.ι (fun _ : A => S) a ≫ Sigma.desc fun _ => 𝟙 S) = (U a).ι ≫ t
      rw [Sigma.ι_desc, Category.comp_id]
    let h : Over.mk t ⟶ constOver S A := Over.homMk h_left hh_w
    have hh_eq : h ≫ constMap S inj = g := by
      ext1
      change isoT.hom ≫ (Sigma.desc f_a ≫ (constMap S inj).left) = g.left
      rw [← Iso.eq_inv_comp]
      refine Sigma.hom_ext _ _ fun a => ?_
      change (Sigma.ι (fun a => (U a : Scheme.{u})) a ≫ Sigma.desc f_a) ≫
          (constMap S inj).left =
        (Sigma.ι (fun a => (U a : Scheme.{u})) a ≫ isoT.inv) ≫ g.left
      rw [Sigma.ι_desc, hisoT_inv a]
      dsimp [f_a]
      have hcomp : Sigma.ι (fun _ : A => S) a ≫ (constMap S inj).left =
          Sigma.ι (fun _ : B => S) (inj a) := by
        dsimp [constMap]
        exact Sigma.ι_desc _ _
      change (U a).ι ≫ t ≫ (Sigma.ι (fun _ : A => S) a ≫ (constMap S inj).left) =
        (U a).ι ≫ g.left
      rw [hcomp]
      have hfac := factor_through_sigmaι ((U a).ι ≫ g.left) (inj a) (by
        rintro _ ⟨z, rfl⟩
        exact z.2)
      have hgw : ((U a).ι ≫ g.left) ≫ constHom S B = (U a).ι ≫ t := by
        change (U a).ι ≫ (g.left ≫ (constOver S B).hom) = (U a).ι ≫ t
        rw [g.w]
        rfl
      erw [hgw, Category.assoc] at hfac
      exact hfac.symm
    refine ⟨h, hh_eq, ?_⟩
    intro h' hh'
    ext1
    rw [← cancel_mono (constMap S inj).left]
    exact congr_arg CommaMorphism.left (hh'.trans hh_eq.symm)

end ConstScheme

end OMA.P_mo_297958_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297958_c2.main) := by
  intro hmain
  let S := OMA.P_mo_297958_c2.baseSpec.{u_1}
  have : IsAffine S := inferInstanceAs (IsAffine (Scheme.Spec.obj _))
  let := OMA.P_mo_297958_c2.constGrpObj S OMA.P_mo_297958_c2.G0
  let := OMA.P_mo_297958_c2.constGrpObj S OMA.P_mo_297958_c2.H0
  let := OMA.P_mo_297958_c2.constGrpObj S OMA.P_mo_297958_c2.Q0
  let incl := OMA.P_mo_297958_c2.constMap S OMA.P_mo_297958_c2.H0.subtype
  let π := OMA.P_mo_297958_c2.constMap S (QuotientGroup.mk' OMA.P_mo_297958_c2.H0)
  have : IsMonHom incl := OMA.P_mo_297958_c2.constMap_isMonHom S _
  have : IsMonHom π := OMA.P_mo_297958_c2.constMap_isMonHom S _
  have hincl_ci : IsClosedImmersion incl.left :=
    OMA.P_mo_297958_c2.constMap_isClosedImmersion S Subtype.coe_injective
  have hincl_central : IsCentral incl :=
    OMA.P_mo_297958_c2.const_isCentral S OMA.P_mo_297958_c2.H0.subtype
  have hQ_flat : Flat (OMA.P_mo_297958_c2.constOver S OMA.P_mo_297958_c2.Q0).hom := by
    change Flat (Sigma.desc fun (_ : OMA.P_mo_297958_c2.Q0) => 𝟙 S)
    infer_instance
  have hker : IsKernel incl π :=
    OMA.P_mo_297958_c2.const_isKernel S OMA.P_mo_297958_c2.H0.subtype
      (QuotientGroup.mk' OMA.P_mo_297958_c2.H0) Subtype.coe_injective
      (fun b => by simp [QuotientGroup.eq_one_iff])
  have hfpqc : IsFpqcLocallySurjective π :=
    OMA.P_mo_297958_c2.const_isFpqcLocallySurjective S _ QuotientGroup.mk_surjective
  have hGlin : IsLinear (OMA.P_mo_297958_c2.constOver S OMA.P_mo_297958_c2.G0) :=
    OMA.P_mo_297958_c2.gl1_isLinear_G0
  obtain ⟨n, ρ, _, hmul, hinj⟩ :=
    hmain S
      (OMA.P_mo_297958_c2.constOver S OMA.P_mo_297958_c2.G0)
      (OMA.P_mo_297958_c2.constOver S OMA.P_mo_297958_c2.H0)
      (OMA.P_mo_297958_c2.constOver S OMA.P_mo_297958_c2.Q0)
      incl π hincl_ci hincl_central hQ_flat hker hfpqc hGlin
  let e : Scheme.Γ.obj (op S) ≃+* ℚ :=
    RingEquiv.trans
      (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u_1} ℚ))).commRingCatIsoToRingEquiv
      ULift.ringEquiv
  let glToEnd : Matrix.GeneralLinearGroup (Fin n) (Scheme.Γ.obj (op S)) →*
      Module.End ℚ (Fin n → ℚ) :=
    { toFun := fun A =>
        Matrix.toLin' (Matrix.GeneralLinearGroup.map e.toRingHom A : Matrix (Fin n) (Fin n) ℚ)
      map_one' := by
        simp only [map_one, Units.val_one, Matrix.toLin'_one]
        rfl
      map_mul' := fun A B => by
        simp only [map_mul, Units.val_mul, Matrix.toLin'_mul]
        rfl }
  have hglToEnd_inj : Function.Injective glToEnd := by
    intro A B hAB
    ext i j
    have hAB' : Matrix.toLin' ((Matrix.GeneralLinearGroup.map e.toRingHom A :
        Matrix (Fin n) (Fin n) ℚ)) =
        Matrix.toLin' ((Matrix.GeneralLinearGroup.map e.toRingHom B :
        Matrix (Fin n) (Fin n) ℚ)) := hAB
    have hmat := Matrix.toLin'.injective hAB'
    have hij := congr_fun (congr_fun hmat i) j
    exact e.injective hij
  let qToPoint : OMA.P_mo_297958_c2.Q0 →
      overPoints (OMA.P_mo_297958_c2.constOver S OMA.P_mo_297958_c2.Q0) (𝟙 S) :=
    fun q => OMA.P_mo_297958_c2.constι S OMA.P_mo_297958_c2.Q0 q
  have hqToPoint_inj : Function.Injective qToPoint := by
    intro q1 q2 hq
    have hS : Nonempty S := ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (ULift.{u_1} ℚ))⟩
    obtain ⟨x0⟩ := hS
    have hx := congr_arg (fun f : S ⟶ _ => f.base x0) (congr_arg CommaMorphism.left hq)
    exact (Sigma.mk.inj ((sigmaι_eq_iff _ _ _ _ _).mp hx)).1
  have hqToPoint_mul : ∀ q1 q2 : OMA.P_mo_297958_c2.Q0,
      overPointsMul (qToPoint q1) (qToPoint q2) = qToPoint (q1 * q2) := by
    intro q1 q2
    dsimp [overPointsMul, qToPoint]
    rw [← OMA.P_mo_297958_c2.constι_constOverTensorIso_hom, Category.assoc]
    change (OMA.P_mo_297958_c2.constι S _ (q1, q2) ≫
      (OMA.P_mo_297958_c2.constOverTensorIso S _ _).hom) ≫
      ((OMA.P_mo_297958_c2.constOverTensorIso S _ _).inv ≫
        OMA.P_mo_297958_c2.constMap S (fun p => p.1 * p.2)) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, OMA.P_mo_297958_c2.constι_constMap]
  let φ : OMA.P_mo_297958_c2.Q0 → Module.End ℚ (Fin n → ℚ) :=
    fun q => glToEnd (ρ (𝟙 S) (qToPoint q))
  have hφ_inj : Function.Injective φ := by
    intro q1 q2 hq
    exact hqToPoint_inj (hinj (𝟙 S) _ _ (hglToEnd_inj hq))
  have hφ_mul : ∀ q1 q2, φ (q1 * q2) = φ q1 * φ q2 := by
    intro q1 q2
    dsimp [φ]
    rw [← hqToPoint_mul, hmul]
    exact glToEnd.map_mul _ _
  let embed : Finset (Fin (n + 1)) → Module.End ℚ (Fin n → ℚ) :=
    fun s => φ (∏ i ∈ s, QuotientGroup.mk' OMA.P_mo_297958_c2.H0
      (OMA.P_mo_297958_c2.primeUnit i.1))
  have hembed_inj : Set.InjOn embed Set.univ := by
    intro s hs t ht hst
    exact OMA.P_mo_297958_c2.prod_primeUnit_injOn (n + 1) hs ht (hφ_inj hst)
  classical
  let F : Finset (Module.End ℚ (Fin n → ℚ)) := Finset.univ.image embed
  have hF_sq : ∀ f ∈ F, f * f = 1 := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨s, _, rfl⟩
    dsimp [embed]
    rw [← hφ_mul, OMA.P_mo_297958_c2.q0_mul_self]
    have hrho1 : ρ (𝟙 S) (qToPoint 1) = 1 := by
      have hmul1 : ρ (𝟙 S) (qToPoint 1) * ρ (𝟙 S) (qToPoint 1) = ρ (𝟙 S) (qToPoint 1) * 1 := by
        rw [← hmul, hqToPoint_mul, _root_.mul_one, _root_.mul_one]
      exact mul_left_cancel hmul1
    dsimp [φ]
    rw [hrho1]
    exact glToEnd.map_one
  have hF_comm : ∀ f ∈ F, ∀ g ∈ F, f * g = g * f := by
    intro f hf g hg
    rcases Finset.mem_image.mp hf with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hg with ⟨t, _, rfl⟩
    dsimp [embed]
    rw [← hφ_mul, ← hφ_mul, mul_comm]
  have hcard := OMA.P_mo_297958_c2.card_comm_involutions_le (by norm_num : (2 : ℚ) ≠ 0)
    n (Fin n → ℚ) (Module.finrank_fin_fun ℚ) F hF_sq hF_comm
  have hcard_F : F.card = 2 ^ (n + 1) := by
    rw [Finset.card_image_of_injOn (by simpa using hembed_inj), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  rw [hcard_F] at hcard
  have hlt : 2 ^ n < 2 ^ (n + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
  omega
