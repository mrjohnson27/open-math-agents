import OMAStatements.S_mo_446781

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f335a57c901238dc1df35b3db6fa876b4d8ed7e2/proofs/mo-446781.lean (via LTS Wiki)
-- MathOverflow 446781, Dirac cohomology in degrees zero and one.
-- Shortened from the original merged proof, retaining its graph equivalences.

section
open OMA.S_mo_446781

variable {A : Type} [CommRing A] [Algebra ℝ A]

@[simp] lemma d_app (f : A) (X : VF A) : d f X = X f := rfl
@[simp] lemma lieForm_app (X : VF A) (b : Form A) (Z : VF A) :
    lieForm X b Z = X (b Z) - b ⁅X, Z⁆ := rfl
@[simp] lemma contrD_app (Y : VF A) (a : Form A) (Z : VF A) :
    contrD Y a Z = Y (a Z) - Z (a Y) - a ⁅Y, Z⁆ := rfl

lemma smul_lie' (X Z : VF A) (a : A) : ⁅a • X, Z⁆ = a • ⁅X, Z⁆ - Z a • X := by
  ext f; simp only [Derivation.commutator_apply, Derivation.sub_apply, Derivation.smul_apply,
    smul_eq_mul, Derivation.leibniz]; ring

lemma mem_gf (w : VF A →ₗ[A] Form A) (u : E A) : u ∈ graphForm w ↔ u.2 = w u.1 :=
  ⟨by rintro ⟨X, rfl⟩; rfl, fun h => ⟨u.1, Prod.ext rfl h.symm⟩⟩

lemma mem_gb (p : Form A →ₗ[A] VF A) (u : E A) : u ∈ graphBiv p ↔ u.1 = p u.2 :=
  ⟨by rintro ⟨X, rfl⟩; rfl, fun h => ⟨u.2, Prod.ext h.symm rfl⟩⟩

lemma gf_dirac (w : VF A →ₗ[A] Form A) (hw : ∀ X Y, w X Y = - w Y X) :
    IsDirac (graphForm w) ↔ ClosedForm w := by
  constructor
  · intro h X Y Z
    have h2 := DFunLike.congr_fun ((mem_gf w _).1 (h.2 (X, w X) ⟨X, rfl⟩ (Y, w Y) ⟨Y, rfl⟩)) Z
    simp only [dorf, LinearMap.sub_apply, lieForm_app, contrD_app] at h2
    rw [hw ⁅X, Z⁆ Y, hw ⁅Y, Z⁆ X, ← h2]; ring
  · intro h
    refine ⟨fun u => ⟨fun hu v hv => ?_, fun hu => ?_⟩, fun u hu v hv => ?_⟩
    · rw [mem_gf] at hu hv
      rw [pair, hu, hv, hw]; ring
    · rw [mem_gf]
      ext Y
      have := hu (Y, w Y) ⟨Y, rfl⟩
      simp only [pair] at this
      linear_combination this - hw Y u.1
    · rw [mem_gf] at hu hv ⊢
      ext Z
      simp only [dorf, LinearMap.sub_apply, lieForm_app, contrD_app, hu, hv]
      linear_combination h u.1 v.1 Z - hw ⁅u.1, Z⁆ v.1 + hw ⁅v.1, Z⁆ u.1

noncomputable def eqH {M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P B : Submodule ℝ M) (Q C : Submodule ℝ N) (e : P ≃ₗ[ℝ] Q)
    (h : ∀ x : P, (x : M) ∈ B ↔ (e x : N) ∈ C) :
    Coh P B ≃ₗ[ℝ] Coh Q C :=
  Submodule.Quotient.equiv _ _ e (by
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact (h x).1 hx,
      fun hy => ⟨e.symm y, (h _).2 (by simpa using hy), by simp⟩⟩)

noncomputable def eForm (w : VF A →ₗ[A] Form A) (hD : IsDirac (graphForm w)) :
    Z1 (graphForm w) ≃ₗ[ℝ] Closed1 A where
  toFun φ := ⟨(φ : graphForm w →ₗ[A] A).comp
      (LinearMap.id.prod w).rangeRestrict, fun X Y =>
    φ.2 ⟨(X, w X), X, rfl⟩ ⟨(Y, w Y), Y, rfl⟩ ⟨(⁅X, Y⁆, w ⁅X, Y⁆), ⁅X, Y⁆, rfl⟩
      (Prod.ext rfl ((mem_gf w _).1 (hD.2 (X, w X) ⟨X, rfl⟩ (Y, w Y) ⟨Y, rfl⟩)).symm)⟩
  invFun a := ⟨(a : Form A).comp ((LinearMap.fst A _ _).comp (graphForm w).subtype), by
    intro u v z e
    change (a : Form A) (z : E A).1 = _
    rw [e]
    exact a.2 _ _⟩
  map_add' φ ψ := rfl
  map_smul' r φ := rfl
  left_inv φ := by ext ⟨_, X, rfl⟩; rfl
  right_inv a := rfl

section
variable (hs : Submodule.span A (Set.range (d (A := A))) = ⊤)
    (p : Form A →ₗ[A] VF A) (hp : ∀ a b : Form A, b (p a) = - a (p b))

-- The extra hypotheses enter the graph and tensor identities, not the definition of gel.
include hp in
lemma pb_skew (f g : A) :
    pb p f g = - pb p g f := hp (d f) (d g)

lemma dorf_exact (f g : A) :
    (dorf (p (d f), d f) (p (d g), d g)).2 = d (pb p f g) := by
  ext Z
  simp only [dorf, LinearMap.sub_apply, lieForm_app, contrD_app, d_app,
    Derivation.commutator_apply, pb]
  ring

lemma d_mul (f g : A) : d (f * g) = f • d g + g • d f := by
  ext X; simp

include hs hp in
lemma pv_tensor (X : VF A) (hX : X ∈ PoissonVF p) (a b : Form A) :
    X (a (p b)) - b ⁅p a, X⁆ + a ⁅p b, X⁆ = 0 := by
  have ha := Submodule.eq_top_iff'.1 hs a
  have hb := Submodule.eq_top_iff'.1 hs b
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨g, rfl⟩ := hb
      have h1 := hX f g
      have h2 := pb_skew p hp (X f) g
      simp only [pb, d_app, Derivation.commutator_apply] at h1 h2 ⊢
      linear_combination h1 + h2
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [map_add, LinearMap.add_apply, add_lie] at *
      linear_combination hx + hy
    | smul c x _ hx =>
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_lie', map_sub,
        Derivation.leibniz] at *
      linear_combination c * hx
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply, add_lie] at *
    linear_combination hx + hy
  | smul c x _ hx =>
    have h3 := hp x b
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_lie', map_sub,
      Derivation.leibniz] at *
    linear_combination c * hx + X c * h3

include hs hp in
lemma gb_dirac :
    IsDirac (graphBiv p) ↔
      ∀ f g h, pb p f (pb p g h) + pb p g (pb p h f) + pb p h (pb p f g) = 0 := by
  have h3 : ∀ k x, p x k = -x (p (d k)) := fun k x => hp x (d k)
  constructor
  · intro h f g k
    have := DFunLike.congr_fun
      ((mem_gb p _).1 (h.2 (p (d f), d f) ⟨d f, rfl⟩ (p (d g), d g) ⟨d g, rfl⟩)) k
    simp only [dorf, pb, h3 k, d_app, Derivation.commutator_apply, map_neg, LinearMap.sub_apply,
      lieForm_app, contrD_app] at this ⊢
    linear_combination this
  · intro hJ
    refine ⟨fun u => ⟨fun hu v hv => ?_, fun hu => ?_⟩, fun u hu v hv => ?_⟩
    · rw [mem_gb] at hu hv
      rw [pair, hu, hv, hp]; ring
    · rw [mem_gb]
      ext f
      have := hu (p (d f), d f) ⟨d f, rfl⟩
      have h2 := hp u.2 (d f)
      simp only [pair, d_app] at this h2
      linear_combination this - h2
    · rw [mem_gb] at hu hv ⊢
      ext k
      have := pv_tensor hs p hp (p (d k)) (fun f g => by
        have := hJ k f g
        rw [pb_skew p hp g k, pb_skew p hp g] at this
        simp only [pb, map_neg] at this ⊢
        linear_combination this) u.2 v.2
      simp only [dorf, hu, hv, h3 k, Derivation.commutator_apply, map_neg, LinearMap.sub_apply,
        lieForm_app, contrD_app]
      linear_combination this

/-- The element of the graph attached to a one form. -/
def gel : Form A →ₗ[A] graphBiv p :=
  (p.prod LinearMap.id).rangeRestrict

include hs in
lemma gel_ext (φ ψ : graphBiv p →ₗ[A] A) (h : ∀ f, φ (gel p (d f)) = ψ (gel p (d f))) : φ = ψ :=
  (LinearMap.cancel_right (g := gel p) fun u =>
    ⟨_, Subtype.ext (Prod.ext ((mem_gb p _).1 u.2).symm rfl)⟩).1 (LinearMap.ext_on_range hs h)

noncomputable def eBiv (hD : IsDirac (graphBiv p)) :
    Z1 (graphBiv p) ≃ₗ[ℝ] PoissonVF p where
  toFun φ := ⟨Derivation.mk' (((φ : graphBiv p →ₗ[A] A).comp (gel p)).restrictScalars ℝ ∘ₗ d)
      fun f g => by simp [d_mul], fun f g => by
      have h1 := (mem_gb p _).1 (hD.2 (p (d f), d f) ⟨d f, rfl⟩ (p (d g), d g) ⟨d g, rfl⟩)
      rw [dorf_exact] at h1
      refine (φ.2 (gel p (d f)) (gel p (d g)) (gel p (d (pb p f g)))
        (Prod.ext h1.symm (dorf_exact p f g).symm)).trans ?_
      rw [pb_skew p hp _ g]
      exact sub_eq_neg_add _ _⟩
  invFun X := ⟨{ toFun := fun u => (u : E A).2 X, map_add' := by simp, map_smul' := by simp },
    fun u v z e => by
      have h := pv_tensor hs p hp X X.2 (u : E A).2 (v : E A).2
      rw [← (mem_gb p _).1 u.2, ← (mem_gb p _).1 v.2] at h
      simp only [LinearMap.coe_mk, AddHom.coe_mk, e, dorf, LinearMap.sub_apply, lieForm_app,
        contrD_app]
      linear_combination h⟩
  map_add' φ ψ := rfl
  map_smul' r φ := rfl
  left_inv φ := Subtype.ext (gel_ext hs p _ _ fun _ => rfl)
  right_inv X := rfl

end

theorem OMA.solution : type_of% @OMA.S_mo_446781.main := by
  intro A _ _
  refine ⟨?_, fun w hw => ⟨gf_dirac w hw, fun hc => ⟨?_, ?_⟩⟩,
    fun hs p hp => ⟨gb_dirac hs p hp, fun hD => ?_⟩⟩
  -- Prove the four bracket and differential laws in the same context.
  · intro L hL
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu v hv
      rw [eq_neg_iff_add_eq_zero]
      refine Prod.ext ?_ ?_
      · simp only [dorf, Prod.fst_add, Prod.fst_zero]
        rw [← lie_skew]; abel
      · ext Z
        have h := congrArg (fun a : A => Z a) ((hL.1 u).1 hu v hv)
        simp only [dorf, pair, Prod.snd_add, Prod.snd_zero, LinearMap.sub_apply,
          LinearMap.add_apply, LinearMap.zero_apply, lieForm_app, contrD_app, map_add,
          map_zero] at h ⊢
        linear_combination h
    · intro u _ v _ a
      refine Prod.ext ?_ ?_ <;> ext <;>
        simp only [dorf, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Derivation.commutator_apply, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul,
          Derivation.leibniz, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          lieForm_app, contrD_app, smul_lie', map_sub, map_smul] <;> ring
    · intro u _ v _ w _
      refine Prod.ext ?_ ?_
      · simp only [dorf, Prod.fst_add]
        exact leibniz_lie _ _ _
      · ext Z
        simp only [dorf, Prod.snd_add, LinearMap.sub_apply, LinearMap.add_apply, lieForm_app,
          contrD_app, map_sub, lie_lie, Derivation.commutator_apply]
        ring
    · rintro _ ⟨f, rfl⟩ u v w e
      exact congrArg (fun x : E A => x.1 f) e
  · ext f
    exact ⟨fun h => LinearMap.ext fun X => h (X, w X) ⟨X, rfl⟩,
      fun h u _ => DFunLike.congr_fun h u.1⟩
  · refine ⟨eqH _ _ _ _ (eForm w ((gf_dirac w hw).2 hc)) fun φ => ⟨?_, ?_⟩⟩
    · rintro ⟨f, hf⟩
      exact ⟨f, LinearMap.ext fun X => DFunLike.congr_fun hf ⟨(X, w X), X, rfl⟩⟩
    · rintro ⟨f, hf⟩
      refine ⟨f, ?_⟩
      ext ⟨_, X, rfl⟩
      exact DFunLike.congr_fun hf X
  · refine ⟨?_, ⟨eBiv hs p hp hD, fun φ f => rfl, ?hB⟩, ⟨eqH _ _ _ _ (eBiv hs p hp hD) ?hB⟩⟩
    · ext f
      refine ⟨fun h g => (pb_skew p hp f g).trans
        (neg_eq_zero.2 (h (p (d g), d g) ⟨d g, rfl⟩)), ?_⟩
      rintro h _ ⟨a, rfl⟩
      have := hp a (d f)
      rw [show p (d f) = 0 from Derivation.ext h, map_zero, neg_zero] at this
      exact this
    · refine fun φ => ⟨?_, ?_⟩
      · rintro ⟨f, hf⟩
        refine ⟨-f, Derivation.ext fun g => ?_⟩
        rw [map_neg, Derivation.neg_apply]
        exact (neg_eq_iff_eq_neg.2 (pb_skew p hp f g)).trans (DFunLike.congr_fun hf (gel p (d g)))
      · rintro ⟨f, hf⟩
        exact ⟨-f, gel_ext hs p _ _ fun g => (map_neg (p (d g)) f).trans
          ((pb_skew p hp f g).symm.trans (DFunLike.congr_fun hf g))⟩

end
