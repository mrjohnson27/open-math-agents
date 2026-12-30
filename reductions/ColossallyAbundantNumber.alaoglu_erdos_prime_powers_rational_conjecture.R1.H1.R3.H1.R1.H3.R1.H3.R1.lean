import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/Transcendence, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Shared.LogCard ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
public def logCard (α : Type*) : ℝ := Real.log (Nat.card α)
variable (α β : Type*)
theorem logCard_nonneg : 0 ≤ logCard α := Real.log_natCast_nonneg _
theorem logCard_pos [Nontrivial α] [Finite α] : 0 < logCard α := by
  let := Fintype.ofFinite α
  apply Real.log_pos
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.one_lt_card
theorem exp_logCard [Nonempty α] [Finite α] : Real.exp (logCard α) = Nat.card α :=
  Real.exp_log (Nat.cast_pos.mpr Nat.card_pos)
theorem card_le_exp_logCard : (Nat.card α : ℝ) ≤ Real.exp (logCard α) := by
  rcases Nat.eq_zero_or_pos (Nat.card α) with h | h
  · rw [h, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · exact (Real.exp_log (Nat.cast_pos.mpr h)).symm.le
variable {α β}
theorem logCard_congr (e : α ≃ β) : logCard α = logCard β := by
  simp only [logCard, Nat.card_congr e]
theorem logCard_le_logCard (h : Nat.card α ≤ Nat.card β) : logCard α ≤ logCard β := by
  rcases Nat.eq_zero_or_pos (Nat.card α) with hz | hp
  · simp only [logCard, hz, Nat.cast_zero, Real.log_zero]
    exact logCard_nonneg β
  · exact Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr h)
theorem logCard_le_of_injective [Finite β] {f : α → β} (hf : Function.Injective f) :
    logCard α ≤ logCard β :=
  logCard_le_logCard (Nat.card_le_card_of_injective _ hf)
theorem logCard_le_of_surjective [Finite α] {f : α → β} (hf : Function.Surjective f) :
    logCard β ≤ logCard α :=
  logCard_le_logCard (Nat.card_le_card_of_surjective _ hf)
theorem logCard_le_iff_le_exp [Nonempty α] [Finite α] {x : ℝ} :
    logCard α ≤ x ↔ (Nat.card α : ℝ) ≤ Real.exp x :=
  Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)
theorem le_logCard_iff_exp_le [Nonempty α] [Finite α] {x : ℝ} :
    x ≤ logCard α ↔ Real.exp x ≤ (Nat.card α : ℝ) :=
  Real.le_log_iff_exp_le (Nat.cast_pos.mpr Nat.card_pos)
theorem logCard_fin (n : ℕ) : logCard (Fin n) = Real.log n := by
  rw [logCard, Nat.card_fin]
theorem logCard_zmod (n : ℕ) : logCard (ZMod n) = Real.log n := by
  rw [logCard, Nat.card_zmod]
theorem logCard_punit : logCard PUnit = 0 := by simp [logCard]
theorem logCard_unit : logCard Unit = 0 := logCard_punit
variable (α β)
theorem logCard_prod [Nonempty α] [Finite α] [Nonempty β] [Finite β] :
    logCard (α × β) = logCard α + logCard β := by
  unfold logCard
  rw [Nat.card_prod, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne'
theorem logCard_fun [Finite α] :
    logCard (α → β) = Nat.card α * logCard β := by
  rw [logCard, Nat.card_fun, Nat.cast_pow, Real.log_pow]
  rfl
theorem logCard_pi {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, Nonempty (A i)] [∀ i, Finite (A i)] :
    logCard ((i : ι) → A i) = ∑ i, logCard (A i) := by
  unfold logCard
  rw [Nat.card_pi, Nat.cast_prod]
  exact Real.log_prod fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'
theorem logCard_eq_log_fintype_card [Fintype α] :
    logCard α = Real.log (Fintype.card α) := by
  rw [logCard, Nat.card_eq_fintype_card]
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Mask ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
public abbrev Digs (n e : ℕ) := Fin e → ZMod n × ZMod n
theorem logCard_digs (n e : ℕ) [NeZero n] :
    logCard (Digs n e) = e * (2 * Real.log n) := by
  rw [logCard_fun, Nat.card_fin, logCard_prod, logCard_zmod, two_mul]
public structure Mask (n : ℕ) (I K : Type) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  e : ℕ
  f : ℕ
  c : I → C
  d : I → D
  E : I → Digs n e
  F : I → Digs n f
  μ : K → C → Digs n e
  ν : K → C → D → Digs n f
  inj : Function.Injective (fun i => (c i, d i, E i, F i))
public noncomputable instance _inst_6b60_finC_1 : {n : ℕ} → {I K : Type} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Mask n I K) → Fintype.{0} self.C := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Mask.finC
public noncomputable instance _inst_6b60_finD_2 : {n : ℕ} → {I K : Type} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Mask n I K) → Fintype.{0} self.D := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Mask.finD
public noncomputable instance _inst_6b60_neC_3 : ∀ {n : ℕ} {I K : Type} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Mask n I K), Nonempty.{1} self.C := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Mask.neC
public noncomputable instance _inst_6b60_neD_4 : ∀ {n : ℕ} {I K : Type} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Mask n I K), Nonempty.{1} self.D := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Mask.neD
namespace Mask
variable {n : ℕ} {I K : Type} (L : Mask n I K)
public def front (k : K) (i : I) : Digs n L.e × Digs n L.f :=
  (L.E i + L.μ k (L.c i), L.F i + L.ν k (L.c i) (L.d i))
public def back (i : I) : L.C × Digs n L.e :=
  (L.c i, L.E i)
public structure Valid (s : ℕ) (a N : ℝ) : Prop where
  padding : logCard L.C + logCard L.D + logCard (Digs n L.e) + logCard (Digs n L.f)
    ≤ logCard I + (s : ℝ) ^ (-30 : ℤ)
  budget : logCard (Digs n L.e) + logCard (Digs n L.f) ≤ a + N / (s : ℝ)^30
  saving : N / (s : ℝ)^2 ≤ logCard L.D
end Mask
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Clean ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open MatrixApprox
open scoped Classical in
public def Ported {X I M Z K R : Type}
    (slot : M → K) (read : K → I → R) (b : ℝ)
    (g : X → Matrix (I × M × Z) (I × M × Z) ℂ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P), logCard P ≤ b ∧
  ∃ (U : P → X → R → Matrix M M ℂ) (V : P → Matrix Z Z ℂ),
    ∀ x i' m' z' i m z, g x (i', m', z') (i, m, z) =
      if i' = i ∧ slot m' = slot m then
        ∑ p, U p x (read (slot m) i) m' m * V p z' z
      else 0
public def CleanNear (s n : ℕ) (a N r h : ℝ)
    {S X Y : Type} [Fintype S] (ga : X → Matrix S S ℂ) (gb : Y → Matrix S S ℂ) : Prop :=
  ∃ (I M Z K : Type) (_ : Fintype I) (_ : Fintype M) (_ : Fintype Z)
      (slot : M → K) (L : Mask n I K),
    logCard I ≤ N * (1 + (s : ℝ) ^ (-30 : ℤ)) ∧
    logCard M ≤ N / (s : ℝ)^30 ∧
    L.Valid s a N ∧
    ∃ (A : X → Matrix (I × M × Z) (I × M × Z) ℂ)
      (B : Y → Matrix (I × M × Z) (I × M × Z) ℂ)
      (g₀ g₁ g₂ : Coord (I × M × Z) S ℂ),
      Ported slot L.front (√N / (s : ℝ)^30) A ∧
      Ported (fun _ => ()) (fun _ => L.back) (√N / (s : ℝ)^30) B ∧
      (∀ x, Near r h (ga x) (g₁.inv * A x * g₀.mat)) ∧
      (∀ y, Near r h (gb y) (g₂.inv * B y * g₁.mat))
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Often ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open MeasureTheory
namespace Often
scoped instance measurableSpaceGQ : MeasurableSpace GQ := borel GQ
scoped instance : BorelSpace GQ := ⟨rfl⟩
end Often
open scoped Often
public abbrev haarGQ : Measure GQ := Measure.haarMeasure ⊤
public instance : IsProbabilityMeasure haarGQ :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
public def Often (δ : ℝ) (P : GQ → Prop) : Prop :=
  ∃ s : Set GQ, IsClopen s ∧ δ ≤ haarGQ.real s ∧ ∀ g ∈ s, P g
namespace Often
variable {δ δ' : ℝ} {P P' : GQ → Prop}
lemma mono (h : Often δ P) (hδ : δ' ≤ δ) (hp : ∀ g, P g → P' g) : Often δ' P' :=
  let ⟨s, hs, hle, h⟩ := h
  ⟨s, hs, hδ.trans hle, fun g hg => hp g (h g hg)⟩
lemma of_forall (h : ∀ g, P g) : Often 1 P :=
  ⟨Set.univ, isClopen_univ, by simp, fun g _ => h g⟩
lemma exists_of_pos (h : Often δ P) (hδ : 0 < δ) : ∃ g, P g := by
  obtain ⟨s, -, hle, h⟩ := h
  rcases Set.eq_empty_or_nonempty s with h0|⟨g,hg⟩
  · simpa [h0] using hδ.trans_le hle
  · exact ⟨g, h g hg⟩
lemma comp_mul_left (h : Often δ P) (g : GQ) : Often δ (fun x => P (g*x)) := by
  obtain ⟨s, hs, hδ, h⟩ := h
  refine ⟨(g * ·) ⁻¹' s, hs.preimage (continuous_const.mul continuous_id'), ?_, fun _ hy => h _ hy⟩
  rwa [Measure.real_def, measure_preimage_mul]
lemma mass_subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    haarGQ.real H = (H.index : ℝ)⁻¹ := by
  have : H.FiniteIndex := by
    obtain ⟨K, _, rfl⟩ := exists_GK_eq H hH
    infer_instance
  apply eq_inv_of_mul_eq_one_right
  simpa [Measure.real_def] using congrArg ENNReal.toReal
    (MeasureTheory.Subgroup.index_mul_measure H hH.measurableSet haarGQ)
lemma subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    Often ((H.index : ℝ)⁻¹) (· ∈ H) :=
  ⟨H, ⟨H.isClosed_of_isOpen hH, hH⟩, (mass_subgroup H hH).ge, fun _ => id⟩
lemma fixing (K : IntermediateField ℚ ℂ) [NumberField K] :
    Often ((Module.finrank ℚ K : ℝ)⁻¹) (· ∈ GK K) := by
  rw [← index_GK]
  exact subgroup _ (isOpen_GK K)
end Often
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Arith MatrixApprox
public structure Shape where
  A : Type
  B : Type
  U : Type
  X : Type
  Y : Type
  R : Type
  V : Type
  [finA : Fintype A]
  [finB : Fintype B]
  [finU : Fintype U]
  [finX : Fintype X]
  [finY : Fintype Y]
  [finR : Fintype R]
  [finV : Fintype V]
  [neA : Nonempty A]
  [neB : Nonempty B]
  [neU : Nonempty U]
  [neX : Nonempty X]
  [neY : Nonempty Y]
  [neR : Nonempty R]
  [neV : Nonempty V]
  sendA : A → X → R
  sendB : B → Y → V
namespace Shape
public noncomputable instance _inst_0645_finA_1 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.A := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finA
public noncomputable instance _inst_0645_finB_2 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.B := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finB
public noncomputable instance _inst_0645_finU_3 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.U := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finU
public noncomputable instance _inst_0645_finX_4 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.X := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finX
public noncomputable instance _inst_0645_finY_5 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.Y := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finY
public noncomputable instance _inst_0645_finR_6 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.R := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finR
public noncomputable instance _inst_0645_finV_7 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.V := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finV
public noncomputable instance _inst_0645_neA_8 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.A := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neA
public noncomputable instance _inst_0645_neB_9 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.B := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neB
public noncomputable instance _inst_0645_neU_10 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.U := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neU
public noncomputable instance _inst_0645_neX_11 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.X := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neX
public noncomputable instance _inst_0645_neY_12 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.Y := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neY
public noncomputable instance _inst_0645_neR_13 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.R := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neR
public noncomputable instance _inst_0645_neV_14 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.V := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neV
variable (P : Shape)
public abbrev Msg := P.A × P.B × P.U
public def N : ℝ := logCard P.A + logCard P.B
public structure Valid (s n : ℕ) : Prop where
  size : (s : ℝ)^30 ≤ P.N
  digits : Real.log P.N ≤ Real.log n / (s : ℝ)^30
  rails : logCard P.X + logCard P.Y ≤ 10 * P.N
  returnA : logCard P.R ≤ logCard P.X + (s : ℝ) ^ (-30 : ℤ)
  returnB : logCard P.V ≤ logCard P.Y + (s : ℝ) ^ (-30 : ℤ)
open scoped Classical in
public def Reach (r h : ℝ) {S : Type} [Fintype S]
    (ga : P.X → Matrix S S ℂ) (gb : P.Y → Matrix S S ℂ) : Prop :=
  ∃ (A : P.X → Matrix S S ℂ) (B : P.Y → Matrix S S ℂ),
    (∀ x, LowRank r (A x - ga x)) ∧
    (∀ y, LowRank r (B y - gb y)) ∧
    ∃ (α : P.A → ℂ) (β : P.B → ℂ) (γ : P.Msg → P.X → P.Y → ℂ)
      (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ),
      ∀ (o o' : P.Msg) x x' y y' a b,
        P.sendA a x = P.sendA o'.1 x' →
        P.sendB b y = P.sendB o'.2.1 y' →
        ‖α a * β b * γ o' x' y' * (j * B y * A x * i) o' o -
          (if o = o' ∧ x = x' ∧ y = y' ∧ a = o.1 ∧ b = o.2.1 then 1 else 0)‖ ≤ Real.exp h
end Shape
open Filter
public def NoBraid : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ᶠ D : ℝ in atTop,
    ∀ (n : ℕ) [NeZero n] (P : Shape), P.Valid s n →
    ∀ (S : Type) [Fintype S] [Nonempty S], Nat.card S = Nat.card P.Msg →
      logCard S ≤ D ^ (0.0001 : ℝ) →
    ∀ (A : P.X → Matrix S S qbar) (B : P.Y → Matrix S S qbar),
      affineHeight (fun i : P.X × S × S => A i.1 i.2.1 i.2.2) ≤ (s : ℝ)^100 * D →
      affineHeight (fun i : P.Y × S × S => B i.1 i.2.1 i.2.2) ≤ (s : ℝ)^100 * D →
      P.Reach ((s : ℝ) ^ (-1000000 : ℤ) * Nat.card S) (-(D ^ (0.1 : ℝ)))
        (fun x => (A x).map (↑)) (fun y => (B y).map (↑)) →
      ¬ Often (1 / s) (fun σ =>
        let a x := (A x).map (fun z => (σ z : ℂ))
        let b y := (B y).map (fun z => (σ z : ℂ))
        (∀ x, MatSmall ((s : ℝ)^200 * D) (a x)) ∧
        (∀ y, MatSmall ((s : ℝ)^200 * D) (b y)) ∧
        CleanNear s n (logCard P.A) P.N
          ((s : ℝ) ^ (-2000000 : ℤ) * Nat.card S) (-((s : ℝ)^2000000 * D)) a b)
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix MvPolynomial
public abbrev Coord (ι ν : Type*) := (ι × ι) ⊕ ν
variable {ι ν : Type*}
section Coordinates
variable {R : Type*}
public def block (x : Coord ι ν → R) : Matrix ι ι R :=
  .of fun i j => x (.inl (i, j))
public def glueCoords (m : Matrix ι ι R) (z : ν → R) : Coord ι ν → R :=
  Sum.elim (fun ij => m ij.1 ij.2) z
@[simp] theorem block_glueCoords (m : Matrix ι ι R) (z : ν → R) :
    block (glueCoords m z) = m := rfl
@[simp] theorem glueCoords_inl (m : Matrix ι ι R) (z : ν → R) (ij : ι × ι) :
    glueCoords m z (.inl ij) = m ij.1 ij.2 := rfl
@[simp] theorem glueCoords_inr (m : Matrix ι ι R) (z : ν → R) (j : ν) :
    glueCoords m z (.inr j) = z j := rfl
theorem coord_ext {x y : Coord ι ν → R}
    (h : block x = block y) (h' : ∀ j, x (.inr j) = y (.inr j)) : x = y := by
  funext c
  rcases c with (⟨i,j⟩ | j)
  · exact congrArg (fun m => m i j) h
  · exact h' j
variable [CommRing R] [Fintype ι]
public def translate (x : Coord ι ν → R) (g : Matrix ι ι R) : Coord ι ν → R :=
  glueCoords (block x * g) (x ∘ Sum.inr)
variable (x : Coord ι ν → R) (g : Matrix ι ι R)
@[simp] theorem block_translate : block (translate x g) = block x * g := rfl
@[simp] theorem translate_inr (j : ν) : translate x g (.inr j) = x (.inr j) := rfl
theorem translate_inl (i j : ι) :
    translate x g (.inl (i,j)) = ∑ k, x (.inl (i,k)) * g k j := rfl
theorem translate_mul (g' : Matrix ι ι R) :
    translate x (g * g') = translate (translate x g) g' := by
  apply coord_ext
  · rw [block_translate, block_translate, block_translate, Matrix.mul_assoc]
  · exact fun _ => rfl
@[simp] theorem translate_one [DecidableEq ι] : translate x 1 = x := by
  apply coord_ext
  · rw [block_translate, mul_one]
  · exact fun _ => rfl
theorem map_translate {R' F : Type*} [CommRing R'] [FunLike F R R'] [RingHomClass F R R']
    (f : F) :
    f ∘ translate x g = translate (f ∘ x) (g.map f) := by
  funext c
  rcases c with (⟨i,j⟩ | j)
  · simp only [Function.comp_apply, translate_inl, map_sum, map_mul, Matrix.map_apply]
  · rfl
end Coordinates
section Frame
variable {R : Type*} [CommRing R] {e : ℕ}
public def bFrame (i₀ : Fin e) (c : Matrix (Fin e) (Fin e) R) :
    Matrix (Fin e ⊕ Fin e) (Fin (2 * e)) R :=
  Matrix.of fun i a =>
    Sum.elim (fun j => (c ^ a.val) j i₀)
      (fun j => -(a.val : R) * (c ^ a.val) j i₀) i
theorem bFrame_map {R' : Type*} [CommRing R'] (i₀ : Fin e)
    (c : Matrix (Fin e) (Fin e) R) (f : R →+* R') :
    bFrame i₀ (c.map f) = (bFrame i₀ c).map f := by
  ext (i|i) a <;> simp [bFrame, ← Matrix.map_pow]
end Frame
public abbrev argField (x : Coord ι ν → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range x)
public structure Witness {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
    (G : Subgroup (GL ι ℂ)) (x : Coord ι ν → ℂ) (y : ℂ) where
  D : Derivation ℚ ℂ ℂ
  L : Matrix (Coord ι ν) (Coord ι ν) ℤ
  w : ℂ
  e : ℕ
  d : MvPolynomial (Coord ι ν) ℤ
  u : Fin e → MvPolynomial (Coord ι ν) ℤ
  c : Matrix (Fin e) (Fin e) (MvPolynomial (Coord ι ν) ℤ)
  indep : AlgebraicIndependent ℚ x
  y_ne : y ≠ 0
  D_x : D ∘ x = (L.map (Int.castRingHom ℂ)).mulVec x
  equivariance {R : Type} [CommRing R] (x' : Coord ι ν → R) (g : Matrix ι ι R) :
    (L.map (Int.castRingHom R)).mulVec (translate x' g) =
    translate ((L.map (Int.castRingHom R)).mulVec x') g
  w_eq : w = D y / y
  e_pos : 0 < e
  d_ne : aeval x d ≠ 0
  linearIndependent : LinearIndependent (argField x) (fun i : Fin e => w ^ i.val)
  w_pow : aeval x d * w ^ e = ∑ i, aeval x (u i) * w ^ i.val
  y_mul (j : Fin e) :
    aeval x d * y * w ^ j.val = ∑ i, aeval x (c i j) * w ^ i.val
  moves : ∃ i, ∃ g ∈ G,
    aeval x (u i) * aeval (translate x g.val) d ≠
    aeval (translate x g.val) (u i) * aeval x d
  det_ne : c.det ≠ 0
  frame : Function.Bijective (bFrame ⟨0, e_pos⟩ (c.map (aeval x))).mulVec
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Cancel ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix Groups Arith
public def Cancels {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (GL ι ℂ)) (P : GL ι ℂ) : Prop :=
  ∀ (σ : Scale) (M : GL ι ℂ), (∀ i j, M i j ∈ σ.S) →
  ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ j, z j ∈ σ.S) →
  ∀ (β : qbar) (a : ℂ), a ∈ σ.S →
  ∀ (x : Coord ι ν → ℂ) (y : ℂ),
    x = glueCoords (M.val * P.val.map σ.ι) z →
    y = a * σ.ι (Complex.exp β) →
    Witness G x y → False
public def CancelToChar : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Subgroup (GL ι ℂ)) (P : GL ι ℂ),
    ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
    DefinedOver qbar (G : Set (GL ι ℂ)) →
    Cancels G P → TorsorCharObstruction G P
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.EquivariantDerivation ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix
variable {ι ν : Type} [Fintype ι]
public def act {R : Type} [CommRing R] (a x : Coord ι ν → R) : Coord ι ν → R :=
  glueCoords (block a * block x)
    (fun j => a (.inr j) * x (.inr j))
theorem act_inl {R : Type} [CommRing R] (a x : Coord ι ν → R) (i j : ι) :
    act a x (.inl (i,j)) = ∑ k, a (.inl (i,k)) * x (.inl (k,j)) := rfl
theorem act_inr {R : Type} [CommRing R] (a x : Coord ι ν → R) (j : ν) :
    act a x (.inr j) = a (.inr j) * x (.inr j) := rfl
theorem act_equivariance {R : Type} [CommRing R] (a x : Coord ι ν → R) (g : Matrix ι ι R) :
    act a (translate x g) = translate (act a x) g := by
  apply coord_ext
  · exact (Matrix.mul_assoc _ _ _).symm
  · exact fun _ => rfl
theorem act_add {R : Type} [CommRing R] (a b x : Coord ι ν → R) :
    act (a+b) x = act a x + act b x := by
  apply coord_ext
  · exact Matrix.add_mul (block a) (block b) (block x)
  · intro j
    exact add_mul _ _ _
theorem act_smul {R : Type} [CommRing R] (t : R) (a x : Coord ι ν → R) :
    act (t • a) x = t • act a x := by
  apply coord_ext
  · exact Matrix.smul_mul t (block a) (block x)
  · intro j
    exact mul_assoc _ _ _
public def actMatrix [DecidableEq ι] [DecidableEq ν] (a : Coord ι ν → ℤ) :
    Matrix (Coord ι ν) (Coord ι ν) ℤ :=
  .of fun
    | .inl (i,j), .inl (k,l) => if j = l then a (.inl (i,k)) else 0
    | .inr j, .inr l => if j = l then a (.inr j) else 0
    | _, _ => 0
theorem actMatrix_mul [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    {R : Type} [CommRing R] (a : Coord ι ν → ℤ) (x : Coord ι ν → R) :
    ((actMatrix a).map (Int.castRingHom R)).mulVec x = act (fun i => ↑(a i)) x := by
  funext i
  rcases i with (⟨i,j⟩ | i)
  · simp [act_inl, actMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, apply_ite, ite_mul]
  · simp [act_inr, actMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      apply_ite, ite_mul]
variable (x : Coord ι ν → ℂ)
public def good : AddSubmonoid (Derivation ℚ ℂ ℂ) where
  carrier := {D | ∃ a : Coord ι ν → ℤ, ∀ i, D (x i) = act (fun k => ↑(a k)) x i}
  zero_mem' := by
    refine ⟨0, ?_⟩
    rintro (⟨i,j⟩ | i) <;> simp [act_inl, act_inr]
  add_mem' := by
    rintro D E ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a+b, fun i => ?_⟩
    rw [Derivation.add_apply, ha, hb, ← Pi.add_apply, ← act_add]
    simp only [Pi.add_apply, Int.cast_add, Pi.add_def]
theorem act_zero {R : Type} [CommRing R] (x : Coord ι ν → R) : act 0 x = 0 := by
  funext i
  rcases i with (⟨i,j⟩ | i) <;> simp [act_inl, act_inr]
variable {x}
variable [DecidableEq ι]
theorem act_surj (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (z : Coord ι ν → ℂ) :
    ∃ a, act a x = z := by
  refine ⟨glueCoords (block z * (hx'.unit⁻¹).val)
    (fun j => z (.inr j) / x (.inr j)), ?_⟩
  apply coord_ext
  · change block z * (hx'.unit⁻¹).val * hx'.unit.val = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  · intro j
    exact div_mul_cancel₀ _ (hx.ne_zero _)
variable [Fintype ν]
open FieldDerivation in
theorem exists_good (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {t : ℂ} (ht : t ∉ qbar) :
    ∃ D ∈ good x, D t ≠ 0 := by
  classical
  by_contra! h
  have span (a : Coord ι ν → ℂ) :
      ∃ D : Derivation ℚ ℂ ℂ, (∀ i, D (x i) = act a x i) ∧ D t = 0 := by
    induction a using Pi.single_induction with
    | zero => exact ⟨0, by simp [act_zero], rfl⟩
    | add a b ha hb =>
      obtain ⟨D, hD, hDt⟩ := ha
      obtain ⟨E, hE, hEt⟩ := hb
      exact ⟨D + E, by simp [hD, hE, act_add], by simp [hDt, hEt]⟩
    | single i m =>
      let b : Coord ι ν → ℤ := Pi.single i 1
      let c : Coord ι ν → ℂ := fun k => ↑(b k)
      obtain ⟨D, hD⟩ := derivation_of_independent hx (act c x)
      have hz := h D ⟨b, hD⟩
      rw [show Pi.single i m = m • c by
        funext j
        by_cases i = j
        · subst j; simp [c, b]
        · simp [c, b, Ne.symm ‹i ≠ j›]]
      rw [act_smul]
      exact ⟨m • D, by simp [hD], by simp [hz]⟩
  apply ht
  rw [mem_algebraicClosure_iff]
  apply isAlgebraic_iff_deriv_zero.mpr
  intro D
  obtain ⟨a, ha⟩ := act_surj hx hx' (D ∘ x)
  obtain ⟨E, hE, hEt⟩ := span a
  have hgood : D - E ∈ good x := by
    refine ⟨0, fun i => ?_⟩
    rw [Derivation.sub_apply, hE, ha]
    simp
    exact congrFun (act_zero x).symm i
  simpa [hEt] using h _ hgood
theorem exists_good_fin (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ t ∈ s, t ∉ qbar) :
    ∃ D ∈ good x, ∀ t ∈ s, D t ≠ 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | @insert t s _ hs ih =>
    obtain ⟨D, hD, hDs⟩ := ih fun z hz => hs' z (.inr hz)
    by_cases h : D t = 0
    · obtain ⟨E, hE, hEt⟩ := exists_good hx hx' (hs' t (.inl rfl))
      obtain ⟨n, hn⟩ :=
        ((hs.image (fun z => -E z / D z)).preimage Nat.cast_injective.injOn).exists_notMem
      refine ⟨n • D + E, add_mem ((good x).nsmul_mem hD n) hE, ?_⟩
      rintro z (rfl | hz)
      · simpa [h] using hEt
      · rw [Derivation.add_apply, Derivation.smul_apply, nsmul_eq_mul]
        intro he
        apply hn
        exact ⟨z, hz, (div_eq_iff (hDs z hz)).mpr (eq_neg_of_add_eq_zero_left he).symm⟩
    · exact ⟨D, hD, Set.forall_mem_insert.mpr ⟨h, hDs⟩⟩
omit [Fintype ν] [DecidableEq ι] in
theorem algEquiv_act (a : Coord ι ν → ℤ) (τ : ℂ ≃ₐ[ℚ] ℂ) :
    τ ∘ act (fun k => ↑(a k)) x = act (fun k => ↑(a k)) (τ ∘ x) := by
  funext k
  rcases k with (⟨i,j⟩ | j) <;> simp [act_inl, act_inr]
omit [Fintype ν] [DecidableEq ι] in
open FieldDerivation in
theorem good_intertwine {D : Derivation ℚ ℂ ℂ} (hD : D ∈ good x)
    {τ : ℂ ≃ₐ[ℚ] ℂ} {g : Matrix ι ι ℂ}
    (hg : ∀ i j, g i j ∈ qbar) (hτ : τ ∘ x = translate x g)
    {t : ℂ} (ht : IsAlgebraic (argField x) t) :
    τ (D t) = D (τ t) := by
  obtain ⟨a, ha⟩ := hD
  apply deriv_intertwine_of_isAlgebraic_adjoin τ ht
  rintro _ ⟨k, rfl⟩
  rw [ha, ← Function.comp_apply (f := τ), ← Function.comp_apply (f := τ),
    algEquiv_act, hτ, act_equivariance]
  have hgd (i j) := deriv_zero_of_isAlgebraic D (mem_algebraicClosure_iff.mp (hg i j))
  rcases k with (⟨i,j⟩ | j)
  · simp only [translate_inl, map_sum, D.leibniz, hgd, mul_zero, zero_add, smul_eq_mul, ha]
    simp [mul_comm]
  · rw [translate_inr, translate_inr, ha]
section
public def SameLine (a b : ℂ) : Prop :=
  ∃ c ∈ qbar, c ≠ 0 ∧ a = c * b
namespace SameLine
theorem refl (a : ℂ) : SameLine a a :=
  ⟨1, one_mem _, one_ne_zero, (one_mul _).symm⟩
variable {a b d : ℂ}
theorem symm (h : SameLine a b) : SameLine b a := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  exact ⟨c⁻¹, inv_mem hc, inv_ne_zero hc', (inv_mul_cancel_left₀ hc' _).symm⟩
theorem trans (h : SameLine a b) (h' : SameLine b d) : SameLine a d := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  obtain ⟨e, he, he', rfl⟩ := h'
  exact ⟨c * e, mul_mem hc he, mul_ne_zero hc' he', (mul_assoc ..).symm⟩
theorem ne (h : SameLine a b) (hb : b ≠ 0) : a ≠ 0 := by
  obtain ⟨c, _, hc, rfl⟩ := h
  exact mul_ne_zero hc hb
theorem div_mem (h : SameLine a b) : a / b ∈ qbar := by
  obtain ⟨c, hc, _, rfl⟩ := h
  by_cases hb : b = 0
  · simp [hb]
  rwa [mul_div_cancel_right₀ _ hb]
theorem of_div_mem (ha : a ≠ 0) (hb : b ≠ 0) (h : a / b ∈ qbar) : SameLine a b :=
  ⟨_, h, div_ne_zero ha hb, (div_mul_cancel₀ _ hb).symm⟩
theorem map (h : SameLine a b)
    {K : Type*} [Field K] [Algebra K ℂ] (τ : ℂ ≃ₐ[K] ℂ) :
    SameLine (τ a) (τ b) := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  refine ⟨τ c, ?_, (map_ne_zero τ).mpr hc', map_mul τ c b⟩
  rw [mem_algebraicClosure_iff] at hc ⊢
  exact hc.algHom (⟨τ.toRingEquiv.toRingHom, RingHom.map_rat_algebraMap _⟩ : ℂ →ₐ[ℚ] ℂ)
theorem of_pow {n : ℕ} (hn : 0 < n) (h : SameLine (a ^ n) (b ^ n)) :
    SameLine a b := by
  by_cases hb : b = 0
  · have ha : a = 0 := by
      by_contra hne
      exact h.symm.ne (pow_ne_zero _ hne) (by rw [hb, zero_pow hn.ne'])
    rw [ha, hb]
    exact refl _
  have ha : a ≠ 0 := fun e => h.ne (pow_ne_zero _ hb) (by rw [e, zero_pow hn.ne'])
  apply of_div_mem ha hb
  rw [mem_algebraicClosure_iff]
  apply IsAlgebraic.of_pow hn
  rw [div_pow]
  exact mem_algebraicClosure_iff.mp h.div_mem
theorem mul {a' b' : ℂ} (h : SameLine a b) (h' : SameLine a' b') :
    SameLine (a * a') (b * b') := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  obtain ⟨e, he, he', rfl⟩ := h'
  exact ⟨c * e, mul_mem hc he, mul_ne_zero hc' he', mul_mul_mul_comm ..⟩
theorem prod {ι : Type*} {s : Finset ι} {f g : ι → ℂ} (h : ∀ i ∈ s, SameLine (f i) (g i)) :
    SameLine (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem eq_of_add_one (τ : ℂ ≃ₐ[qbar] ℂ) (h : SameLine (τ a) a)
    (h' : SameLine (τ (a+1)) (a+1)) : τ a = a := by
  obtain ⟨c, hc, _, hc'⟩ := h
  obtain ⟨e, he, _, he'⟩ := h'
  rw [map_add, map_one, hc', mul_add, mul_one] at he'
  by_cases hce : c = e
  · subst e
    rw [hc', ← add_left_cancel he', one_mul]
  have ha : a = (e-1) / (c-e) := by
    apply (eq_div_iff (sub_ne_zero.mpr hce)).mpr
    linear_combination he'
  have hqa : a ∈ qbar := ha.symm ▸ qbar.div_mem (sub_mem he (one_mem _)) (sub_mem hc he)
  exact τ.commutes ⟨a, hqa⟩
theorem pow_apply {K : Type*} [Field K] [Algebra K ℂ] {τ : ℂ ≃ₐ[K] ℂ}
    (h : SameLine (τ a) a) (n : ℕ) :
    SameLine ((τ ^ n) a) a := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact refl _
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply]
    exact (ih.map τ).trans h
theorem pow_apply_of_dvd {K : Type*} [Field K] [Algebra K ℂ] {τ : ℂ ≃ₐ[K] ℂ}
    {n m : ℕ} (h : SameLine ((τ ^ n) a) a) (hn : n ∣ m) :
    SameLine ((τ ^ m) a) a := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_mul]
  exact h.pow_apply _
theorem pow_apply_of_representatives {K : Type*} [Field K] [Algebra K ℂ]
    (τ : ℂ ≃ₐ[K] ℂ) {e : ℕ} (z : Fin e → ℂ)
    (h : ∀ i : ℕ, ∃ j, SameLine ((τ ^ i) a) (z j)) :
    SameLine ((τ ^ e.factorial) a) a := by
  have h' : ∀ i : Fin (e+1), ∃ j, SameLine ((τ ^ i.val) a) (z j) := fun i => h _
  choose f hf using h'
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (e+1), i.val < j.val ∧ f i = f j := by
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨i, j, hlt, he⟩
    · exact ⟨j, i, hlt, he.symm⟩
  have hi := hf i
  rw [he] at hi
  have hji := (hf j).trans hi.symm
  have hpow : τ ^ j.val = τ ^ i.val * τ ^ (j.val - i.val) := by
    rw [← pow_add, Nat.add_sub_of_le hij.le]
  rw [hpow, AlgEquiv.mul_apply] at hji
  have hd := hji.map (τ ^ i.val).symm
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hd
  exact hd.pow_apply_of_dvd (Nat.dvd_factorial (by omega) (by omega))
end SameLine
variable {K : Type*} [Field K] [Algebra K ℂ] {y : ℂ}
theorem finite_orbit (hy : IsAlgebraic K y) :
    (Set.range fun τ : ℂ ≃ₐ[K] ℂ => τ y).Finite := by
  obtain ⟨p, hp, hp'⟩ := hy
  apply (p.rootSet_finite ℂ).subset
  rintro _ ⟨τ, rfl⟩
  rw [Polynomial.mem_rootSet, Polynomial.aeval_algHom_apply, hp', map_zero]
  exact ⟨hp, rfl⟩
theorem enum_orbit (hy : IsAlgebraic K y) :
    ∃ (e : ℕ), 0 < e ∧ ∃ z : Fin e → ℂ, Function.Injective z ∧
        Set.range z = Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y) := by
  let s := Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y)
  let : Fintype s := (finite_orbit hy).fintype
  have : Nonempty s := ⟨⟨y, 1, rfl⟩⟩
  let r := (Fintype.equivFin s).symm
  exact ⟨_, Fintype.card_pos, Subtype.val ∘ r, Subtype.val_injective.comp r.injective,
    show Set.range (Subtype.val ∘ r) = s by
      rw [Set.range_comp, r.surjective.range_eq, Set.image_univ, Subtype.range_val]⟩
theorem SameLine.transfer {a : ℂ} {n : ℕ} (h : SameLine a (y ^ n)) (hn : 0 < n)
    (τ : ℂ ≃ₐ[K] ℂ) (hτ : SameLine (τ a) a) : SameLine (τ y) y := by
  apply of_pow hn
  rw [← map_pow]
  exact (h.symm.map τ).trans (hτ.trans h)
theorem exists_normalized (hy : IsAlgebraic K y) :
    ∃ a : ℂ, IsAlgebraic K a ∧ (∃ n : ℕ, 0 < n ∧ SameLine a (y ^ n)) ∧
      ∀ τ σ : ℂ ≃ₐ[K] ℂ, SameLine (τ a) (σ a) → τ a = σ a := by
  let r := Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y)
  let H : {t ∈ r | SameLine t y}.Finite :=
    (finite_orbit hy).subset (fun _ ht => ht.1)
  let s := H.toFinset
  let a := ∏ t ∈ s, t
  have mem (t : ℂ) : t ∈ s ↔ t ∈ r ∧ SameLine t y := H.mem_toFinset
  have pos : 0 < s.card := Finset.card_pos.mpr
    ⟨y, (mem y).mpr ⟨⟨1, rfl⟩, .refl _⟩⟩
  have line : SameLine a (y ^ s.card) := by
    rw [← Finset.prod_const]
    exact .prod fun t ht => ((mem t).mp ht).2
  refine ⟨a, ?_, ⟨_, pos, line⟩, ?_⟩
  · rw [← mem_algebraicClosure_iff]
    apply prod_mem
    intro t ht
    obtain ⟨τ, rfl⟩ := ((mem t).mp ht).1
    exact mem_algebraicClosure_iff.mpr (hy.algHom τ.toAlgHom)
  · have perm (ρ : ℂ ≃ₐ[K] ℂ) (h : SameLine (ρ y) y) (t : ℂ) (ht : t ∈ s) :
        ρ t ∈ s := by
      obtain ⟨⟨σ, rfl⟩, ht'⟩ := (mem t).mp ht
      exact (mem _).mpr ⟨⟨ρ * σ, rfl⟩, (ht'.map ρ).trans h⟩
    intro τ σ h
    let ρ := σ.symm * τ
    have hρ : SameLine (ρ y) y := line.transfer pos ρ <| by
      have h' := h.map σ.symm
      rw [AlgEquiv.symm_apply_apply] at h'
      exact h'
    have hρ' := hρ.symm.map ρ.symm
    rw [AlgEquiv.symm_apply_apply] at hρ'
    apply σ.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    change ρ a = a
    unfold a
    rw [map_prod]
    exact Finset.prod_bij' (fun t _ => ρ t) (fun t _ => ρ.symm t)
      (perm ρ hρ) (perm ρ.symm hρ')
      (fun _ _ => ρ.symm_apply_apply _) (fun _ _ => ρ.apply_symm_apply _) (fun _ _ => rfl)
public structure Seed (G : Subgroup (GL ι ℂ)) (x : Coord ι ν → ℂ) (y : ℂ) where
  D : Derivation ℚ ℂ ℂ
  L : Matrix (Coord ι ν) (Coord ι ν) ℤ
  D_x : D ∘ x = (L.map (Int.castRingHom ℂ)).mulVec x
  equivariance {R : Type} [CommRing R] (x' : Coord ι ν → R) (g : Matrix ι ι R) :
    (L.map (Int.castRingHom R)).mulVec (translate x' g) =
    translate ((L.map (Int.castRingHom R)).mulVec x') g
  w : ℂ
  w_eq : w = D y / y
  e : ℕ
  pos : 0 < e
  Y : Fin e → ℂ
  W : Fin e → ℂ
  injY : Function.Injective Y
  injW : Function.Injective W
  orbit : Set.range (fun i => (Y i, W i)) =
    Set.range (fun τ : ℂ ≃ₐ[argField x] ℂ => (τ y, τ w))
  moving : ∃ g ∈ G, ∃ σ : ℂ ≃ₐ[qbar] ℂ,
    σ ∘ x = translate x g.val ∧ σ w ∉ Set.range W
end
variable {G : Subgroup (GL ι ℂ)} {y : ℂ}
private theorem exists_good_log (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ a ∈ s, a ≠ 0) :
    ∃ D ∈ good x, ∀ a ∈ s, ∀ b ∈ s, D a / a = D b / b → SameLine a b := by
  let rs := Set.image2 (· / ·) s s \ (qbar : Set ℂ)
  have hrs : rs.Finite := (hs.image2 _ hs).sdiff
  obtain ⟨D, hD, hd⟩ := exists_good_fin hx hx' hrs fun _ ht => ht.2
  refine ⟨D, hD, fun a ha b hb h => ?_⟩
  have hz : D (a / b) = 0 := by
    have hcross := (div_eq_div_iff (hs' a ha) (hs' b hb)).mp h
    rw [D.leibniz_div, smul_eq_mul b, mul_comm b, hcross,
      smul_eq_mul a, mul_comm a, sub_self, smul_zero]
  apply SameLine.of_div_mem (hs' a ha) (hs' b hb)
  exact not_not.mp fun hno => hd _ ⟨⟨a, ha, b, hb, rfl⟩, hno⟩ hz
omit [Fintype ν] in
private theorem good_intertwine_orbit {D : Derivation ℚ ℂ ℂ} (hD : D ∈ good x)
    (hy : IsAlgebraic (argField x) y) (τ : ℂ ≃ₐ[argField x] ℂ) :
    τ (D y / y) = D (τ y) / τ y := by
  rw [map_div₀]
  congr 1
  refine good_intertwine hD (τ := τ.restrictScalars ℚ) (g := 1) ?_ ?_ hy
  · intro i j; rw [Matrix.one_apply]; split <;> simp
  · rw [translate_one]
    funext k
    exact τ.commutes ⟨x k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
private theorem seed_of_line_motion (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (hy : IsAlgebraic (argField x) y) (hy0 : y ≠ 0)
    (hsep : ∀ τ σ : ℂ ≃ₐ[argField x] ℂ, SameLine (τ y) (σ y) → τ y = σ y)
    (g : GL ι ℂ) (hg : g ∈ G) (hg' : ∀ i j, g i j ∈ qbar)
    (σ : ℂ ≃ₐ[qbar] ℂ) (hσ : σ ∘ x = translate x g.val)
    (hmove : ∀ τ : ℂ ≃ₐ[argField x] ℂ, ¬ SameLine (σ y) (τ y)) :
    Nonempty (Seed G x y) := by
  classical
  let s := insert (σ y) (Set.range fun τ : ℂ ≃ₐ[argField x] ℂ => τ y)
  have hs0 : ∀ a ∈ s, a ≠ 0 := by
    rintro _ (rfl | ⟨τ, rfl⟩) <;> exact (map_ne_zero _).mpr hy0
  obtain ⟨D, hD, hd⟩ := exists_good_log hx hx' ((finite_orbit hy).insert _) hs0
  obtain ⟨e, he, Y, hY, horbit⟩ := enum_orbit hy
  have witness (i) : ∃ τ : ℂ ≃ₐ[argField x] ℂ, τ y = Y i :=
    horbit.subset (Set.mem_range_self i)
  obtain ⟨a, ha⟩ := hD
  have hD : D ∈ good x := ⟨a, ha⟩
  refine ⟨{
    D := D, L := actMatrix a,
    D_x := by rw [actMatrix_mul]; exact funext ha,
    equivariance := by
      intro R _ x' g'
      rw [actMatrix_mul, actMatrix_mul, act_equivariance],
    w := D y / y, w_eq := rfl, e := e, pos := he, Y := Y, W := fun i => D (Y i) / Y i,
    injY := hY, injW := ?_, orbit := ?_, moving := ⟨g, hg, σ, hσ, ?_⟩ }⟩
  · intro i j h
    apply hY
    obtain ⟨τ, ht⟩ := witness i
    obtain ⟨ρ, hr⟩ := witness j
    change D (Y i) / Y i = D (Y j) / Y j at h
    rw [← ht, ← hr] at h ⊢
    exact hsep τ ρ <| hd _ (.inr ⟨τ, rfl⟩) _ (.inr ⟨ρ, rfl⟩) h
  · apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      obtain ⟨τ, ht⟩ := witness i
      exact ⟨τ, by dsimp only; rw [good_intertwine_orbit hD hy, ht]⟩
    · rintro _ ⟨τ, rfl⟩
      obtain ⟨i, hi⟩ := show τ y ∈ Set.range Y from horbit.symm ▸ Set.mem_range_self τ
      exact ⟨i, by dsimp only; rw [good_intertwine_orbit hD hy, hi]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨τ, ht⟩ := witness i
    apply hmove τ
    apply hd _ (.inl rfl) _ (.inr ⟨τ, rfl⟩)
    have hint : σ (D y) = D (σ y) :=
      good_intertwine hD (τ := σ.restrictScalars ℚ) hg' hσ hy
    dsimp only at hi ⊢
    rw [ht, hi, map_div₀, hint]
omit [Fintype ν] in
theorem pow_translate
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ qbar)
    {σ : ℂ ≃ₐ[qbar] ℂ} (hσ : σ ∘ x = translate x g.val)
    (k : ℕ) :
    (σ ^ k) ∘ x = translate x (g ^ k).val ∧ ∀ i j, (g ^ k) i j ∈ qbar := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Units.val_one, translate_one]
    refine ⟨rfl, fun i j => ?_⟩
    change (1 : Matrix ι ι ℂ) i j ∈ qbar
    rw [Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Units.val_mul, translate_mul]
    constructor
    · change (σ ^ k) ∘ σ ∘ x = _
      have hm : g.val.map (σ ^ k) = g.val :=
        Matrix.ext fun i j => (σ ^ k).commutes ⟨_, hg i j⟩
      rw [hσ, map_translate, ih.1, hm]
    · intro i j
      exact sum_mem fun a _ => mul_mem (ih.2 i a) (hg a j)
section
theorem period_of_no_seed (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (hy : IsAlgebraic (argField x) y)
    (h : ∀ (m : ℕ), 0 < m → ∀ a : ℂ, a ≠ 0 → SameLine a (y ^ m) → Seed G x a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∀ σ : ℂ ≃ₐ[qbar] ℂ, σ ∘ x = translate x g.val → SameLine ((σ ^ n) y) y := by
  by_cases hy0 : y = 0
  · subst y
    refine ⟨1, by decide, fun _ _ _ _ _ => ?_⟩
    rw [map_zero]
    exact .refl _
  obtain ⟨a, ha, ⟨m, hm, hm'⟩, hsep⟩ := exists_normalized hy
  have ha0 := hm'.ne (pow_ne_zero _ hy0)
  obtain ⟨e, _, Y, _, hY⟩ := enum_orbit ha
  refine ⟨e.factorial, Nat.factorial_pos _, fun g hg hg' σ hσ => ?_⟩
  apply hm'.transfer hm
  apply SameLine.pow_apply_of_representatives σ Y
  intro k
  obtain ⟨hσk, hgk⟩ := pow_translate hg' hσ k
  by_contra! hk
  have hs : Nonempty (Seed G x a) := by
    apply seed_of_line_motion hx hx' ha ha0 hsep (g ^ k) (G.pow_mem hg k) hgk (σ ^ k) hσk
    intro τ
    obtain ⟨i, hi⟩ := show τ a ∈ Set.range Y from hY.symm ▸ Set.mem_range_self τ
    rw [← hi]
    exact hk i
  exact h m hm a ha0 hm' hs.some
end
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Interpolation ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix Function
section confluent
open Polynomial
variable {e : ℕ}
private theorem double_root_vanish {p : ℂ[X]} {y : Fin e → ℂ}
    (inj : Injective y) (deg : p.degree < (↑(2 * e : ℕ) : WithBot ℕ))
    (root : ∀ i, p.IsRoot (y i) ∧ (derivative p).IsRoot (y i)) :
    p = 0 := by
  classical
  by_contra hp
  have hd : p.roots.card < 2 * e := WithBot.coe_lt_coe.mp ((card_roots hp).trans_lt deg)
  let s := Finset.univ.map (⟨y, inj⟩ : Fin e ↪ ℂ)
  apply hd.not_ge
  calc
    _ = ∑ _x ∈ s, 2 := by simp [s, Nat.mul_comm]
    _ ≤ ∑ x ∈ s, p.roots.count x := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      rw [count_roots]
      exact (one_lt_rootMultiplicity_iff_isRoot hp).mpr (root i)
    _ ≤ ∑ x ∈ s ∪ p.roots.toFinset, p.roots.count x :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = _ := Multiset.sum_count_eq_card (fun _ h =>
      Finset.subset_union_right (Multiset.mem_toFinset.mpr h))
private theorem confluent_vanish {v : Fin (2 * e) → ℂ} {y : Fin e → ℂ}
    (inj : Injective y) (ne : ∀ i, y i ≠ 0)
    (h : ∀ i, ∑ a, v a * y i ^ a.val = 0)
    (h' : ∀ i, ∑ a, v a * (-(a.val : ℂ)) * y i ^ a.val = 0) :
    v = 0 := by
  let p := ∑ a, monomial a.val (v a)
  have hp : p = 0 := by
    apply double_root_vanish inj
    · simpa only [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt v
    intro i
    unfold p Polynomial.IsRoot
    simp only [eval_finsetSum, map_sum, derivative_monomial, eval_monomial]
    refine ⟨h i, ?_⟩
    apply mul_right_cancel₀ (neg_ne_zero.mpr (ne i))
    rw [zero_mul, Finset.sum_mul, ← h' i]
    apply Finset.sum_congr rfl
    intro a _
    cases a.val with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one, pow_succ, mul_assoc, mul_neg, neg_mul]
  funext i
  have hc := congrArg (fun q => Polynomial.coeff q i.val) hp
  simpa [p, finsetSum_coeff, coeff_monomial, Fin.val_inj] using hc
private theorem frame_bijective
    {i₀ : Fin e} {c v : Matrix (Fin e) (Fin e) ℂ} {y : Fin e → ℂ}
    (inj : Injective y) (ne : ∀ i, y i ≠ 0) (hv : ∀ i, v i i₀ = 1)
    (hc : SemiconjBy v c (diagonal y)) :
    Bijective (bFrame i₀ c).mulVec := by
  suffices h : Injective (bFrame i₀ c).mulVecLin by
    refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
    simp [two_mul]
  rw [injective_iff_map_eq_zero]
  intro u hu
  have eigen (i k) : y i ^ k = ∑ j, v i j * (c ^ k) j i₀ := by
    rw [← Matrix.mul_apply, (hc.pow_right k).eq, diagonal_pow, diagonal_mul, hv,
      mul_one, Pi.pow_apply]
  have reduce (z : Fin (2 * e) → ℂ)
      (hz : ∀ j, ∑ a, z a * (c ^ a.val) j i₀ = 0) (i) :
      ∑ a, z a * y i ^ a.val = 0 := by
    simp_rw [eigen, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    simp_rw [mul_left_comm _ (v i j), ← Finset.mul_sum, hz, mul_zero]
  apply confluent_vanish inj ne (reduce u ?_) (reduce _ ?_)
  · intro j
    convert! congrFun hu (.inl j) using 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro j
    convert! congrFun hu (.inr j) using 1
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).trans (mul_comm ..)
end confluent
open MvPolynomial
section denominators
section
variable {R E κ : Type*} [CommRing R] [Field E] [Finite κ]
theorem clear_of_closure (f : R →+* E) {z : κ → E}
    (hz : ∀ i, z i ∈ Subfield.closure (Set.range f)) :
    ∃ d, f d ≠ 0 ∧ ∃ c : κ → R, ∀ i, f d * z i = f (c i) := by
  classical
  let := Fintype.ofFinite κ
  have hle : Subring.closure (Set.range f) ≤ f.range :=
    Subring.closure_le.mpr Set.Subset.rfl
  have one (i : κ) : ∃ d, f d ≠ 0 ∧ ∃ c, f d * z i = f c := by
    obtain ⟨x, hx, y, hy, he⟩ := Subfield.mem_closure_iff.mp (hz i)
    obtain ⟨c, rfl⟩ := hle hx
    obtain ⟨d, rfl⟩ := hle hy
    by_cases hd : f d = 0
    · exact ⟨1, by simp, 0, by simp [← he, hd]⟩
    exact ⟨d, hd, c, by rw [← he, mul_div_cancel₀ _ hd]⟩
  choose d hd c hc using one
  refine ⟨∏ i, d i, ?_, fun i => (∏ j ∈ Finset.univ.erase i, d j) * c i, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, mul_assoc, hc]
variable {ν : Type*}
private theorem clear_of_adjoin_aux {K : Type*} [Field K] [Algebra K E] [Algebra R E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x))
    (hk : ∀ S : Subfield E, (∀ a : R, algebraMap R E a ∈ S) →
      ∀ a, algebraMap K E a ∈ S) :
    ∃ d : MvPolynomial ν R, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν R, ∀ i, aeval x d * z i = aeval x (c i) := by
  let f := aeval (R := R) x
  let S := Subfield.closure (Set.range f)
  have hR (a) : algebraMap R E a ∈ S :=
    Subfield.subset_closure ⟨_, f.commutes a⟩
  have le : IntermediateField.adjoin K (Set.range x) ≤ S.toIntermediateField (hk S hR) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure ⟨X i, aeval_X x i⟩
  exact clear_of_closure f.toRingHom (z := z) fun i => le (hz i)
theorem clear_of_adjoin {K : Type*} [Field K] [Algebra K E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x)) :
    ∃ d : MvPolynomial ν K, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν K, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun _ => id)
theorem clear_of_rat_adjoin [CharZero E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ d : MvPolynomial ν ℤ, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν ℤ, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun S _ a => SubfieldClass.ratCast_mem S a)
end
end denominators
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
  {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
namespace Seed
variable (s : Seed G x y)
private theorem to_auto (i : Fin s.e) :
    ∃ τ : ℂ ≃ₐ[(argField x)] ℂ, τ y = s.Y i ∧ τ s.w = s.W i := by
  simpa only [Set.mem_range, Prod.mk.injEq] using s.orbit.subset (Set.mem_range_self i)
private theorem from_auto (τ : ℂ ≃ₐ[(argField x)] ℂ) :
    ∃ i, s.Y i = τ y ∧ s.W i = τ s.w := by
  simpa only [Set.mem_range, Prod.mk.injEq] using s.orbit.symm.subset (Set.mem_range_self τ)
private theorem base : ∃ i, s.Y i = y ∧ s.W i = s.w := s.from_auto 1
private theorem vdet : (vandermonde s.W).det ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr s.injW
private theorem vunit : IsUnit (vandermonde s.W) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr s.vdet)
private theorem linearIndependent :
    LinearIndependent (argField x) (fun i : Fin s.e => s.w ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  suffices h : (fun j => (g j : ℂ)) = 0 from Subtype.ext (congrFun h i)
  apply mulVec_injective_iff_isUnit.mpr s.vunit
  rw [mulVec_zero]
  ext k
  change ∑ j, s.W k ^ j.val * (g j : ℂ) = 0
  obtain ⟨τ, -, hk⟩ := s.to_auto k
  have h := congrArg τ hg
  simp only [map_sum, map_mul, AlgEquiv.commutes, map_pow, map_zero, hk, Algebra.smul_def] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private theorem interpolate
    (f : ℂ → ℂ → ℂ) (hf : ∀ a b, ∀ τ : ℂ ≃ₐ[(argField x)] ℂ, τ (f a b) = f (τ a) (τ b)) :
    ∃ v : Fin s.e → ℂ, (∀ i, v i ∈ (argField x)) ∧
      ∀ k, f (s.Y k) (s.W k) = ∑ i, v i * s.W k ^ i.val := by
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.mpr s.vunit (fun k => f (s.Y k) (s.W k))
  have hv' (k) : ∑ i, s.W k ^ i.val * v i = f (s.Y k) (s.W k) := congrFun hv k
  refine ⟨v, ?_, fun k => by rw [← hv']; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩
  intro i
  apply (Fields.fixed_iff_mem (argField x) _).mp
  intro τ
  suffices τ ∘ v = v from congrFun this i
  apply mulVec_injective_iff_isUnit.mpr s.vunit
  rw [hv]
  funext k
  obtain ⟨σ, hy, hw⟩ := s.to_auto k
  obtain ⟨j, hy', hw'⟩ := s.from_auto (τ.symm * σ)
  have h := congrArg τ (hv' j)
  simp only [map_sum, map_mul, map_pow, hf, hy', hw', AlgEquiv.mul_apply,
    AlgEquiv.apply_symm_apply, hy, hw] at h
  exact h
private theorem interpolate_clear {κ : Type} [Finite κ]
    (f : κ → ℂ → ℂ → ℂ)
    (hf : ∀ j a b, ∀ τ : ℂ ≃ₐ[(argField x)] ℂ, τ (f j a b) = f j (τ a) (τ b)) :
    ∃ d : MvPolynomial (Coord ι ν) ℤ, aeval x d ≠ 0 ∧
      ∃ u : κ → Fin s.e → MvPolynomial (Coord ι ν) ℤ,
      ∀ j k, aeval x d * f j (s.Y k) (s.W k) =
        ∑ i, aeval x (u j i) * s.W k ^ i.val := by
  choose v hv hv' using fun j => s.interpolate (f j) (hf j)
  obtain ⟨d, hd, u, hu⟩ := clear_of_rat_adjoin (z := uncurry v)
    (x := x) (fun ji => hv ji.1 ji.2)
  refine ⟨d, hd, curry u, fun j k => ?_⟩
  rw [hv', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [curry_apply, ← hu, mul_assoc]
  rfl
private theorem no_extra {d : ℂ} {u : Fin s.e → ℂ}
    (hd : d ≠ 0)
    (hu : ∀ k, d * s.W k ^ s.e = ∑ i, u i * s.W k ^ i.val)
    {w : ℂ} (nw : w ∉ Set.range s.W) :
    d * w ^ s.e ≠ ∑ i, u i * w ^ i.val := by
  intro hw
  have inj := Fin.snoc_injective_iff.mpr ⟨s.injW, nw⟩
  have eq : (Fin.snoc u (-d) : Fin _ → ℂ) = 0 := by
    apply eq_zero_of_forall_index_sum_mul_pow_eq_zero inj
    intro j
    rw [Fin.sum_univ_castSucc]
    induction j using Fin.lastCases <;> simp [← hu, ← hw]
  exact hd (by simpa using congrFun eq (Fin.last _))
variable {d : MvPolynomial (Coord ι ν) ℤ}
private theorem moves
    {u : Fin s.e → MvPolynomial (Coord ι ν) ℤ}
    (hd : aeval x d ≠ 0)
    (hu : ∀ k, aeval x d * s.W k ^ s.e = ∑ i, aeval x (u i) * s.W k ^ i.val) :
    ∃ i, ∃ g ∈ G,
      aeval x (u i) * aeval (translate x g.val) d ≠
      aeval (translate x g.val) (u i) * aeval x d := by
  obtain ⟨g, hg, σ, hσ, nw⟩ := s.moving
  by_contra! h
  have hmap (p : MvPolynomial (Coord ι ν) ℤ) :
      aeval (translate x g.val) p = σ (aeval x p) := by
    rw [← hσ]
    exact (DFunLike.congr_fun (comp_aeval x (σ.restrictScalars ℤ).toAlgHom) p).symm
  apply s.no_extra (u := fun i => aeval x (u i)) hd hu nw
  obtain ⟨k, -, hk⟩ := s.base
  have eq := congrArg σ (hu k)
  simp only [hk, map_mul, map_pow, map_sum] at eq
  apply mul_left_cancel₀ ((map_ne_zero σ).mpr hd)
  rw [mul_left_comm, eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := h i g hg
  simp only [hmap] at hi
  rw [← mul_assoc, ← mul_assoc, mul_comm (aeval x d), ← hi,
    mul_comm (aeval x (u i))]
private theorem det_frame (hy : y ≠ 0)
    {c : Matrix (Fin s.e) (Fin s.e) (MvPolynomial (Coord ι ν) ℤ)}
    (hd : aeval x d ≠ 0)
    (hc : ∀ k j, aeval x d * s.Y k * s.W k ^ j.val =
      ∑ i, aeval x (c i j) * s.W k ^ i.val) :
    c.det ≠ 0 ∧ Bijective (bFrame ⟨0, s.pos⟩ (c.map (aeval x))).mulVec := by
  let f := fun k => aeval x d * s.Y k
  have ne (k) : f k ≠ 0 := by
    obtain ⟨τ, hk, -⟩ := s.to_auto k
    unfold f
    rw [← hk]
    exact mul_ne_zero hd ((map_ne_zero τ).mpr hy)
  have h : vandermonde s.W * c.map (aeval x) = diagonal f * vandermonde s.W := by
    ext k j
    rw [diagonal_mul, vandermonde_apply]
    unfold f
    rw [hc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · have hdet := congrArg det h
    have hmap : aeval x c.det = (c.map (aeval x)).det := (aeval x).map_det c
    intro hz
    rw [det_mul, det_mul, ← hmap, hz, map_zero, mul_zero, det_diagonal] at hdet
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne i) s.vdet hdet.symm
  · refine frame_bijective ?_ ne ?_ h
    · exact fun _ _ e => s.injY (mul_left_cancel₀ hd e)
    · exact fun _ => pow_zero _
include s in
theorem witness (hx : AlgebraicIndependent ℚ x) (hy : y ≠ 0) :
    Nonempty (Witness G x y) := by
  let f (j : Option (Fin s.e)) (y w : ℂ) : ℂ :=
    j.elim (w ^ s.e) fun i => y * w ^ i.val
  obtain ⟨d, hd, u, hu⟩ := s.interpolate_clear f (by
    rintro (_|i) a b τ <;> simp [f])
  let c := Matrix.of fun i j => u (some j) i
  have hc (k j) : aeval x d * s.Y k * s.W k ^ j.val =
      ∑ i, aeval x (c i j) * s.W k ^ i.val := by
    rw [mul_assoc]
    exact hu (some j) k
  obtain ⟨det_ne, frame⟩ := s.det_frame (c := c) hy hd hc
  obtain ⟨k, hyk, hwk⟩ := s.base
  exact ⟨{
    D := s.D
    L := s.L
    w := s.w
    e := s.e
    d := d
    u := u none
    c := c
    indep := hx
    y_ne := hy
    D_x := s.D_x
    equivariance := s.equivariance
    w_eq := s.w_eq
    e_pos := s.pos
    d_ne := hd
    linearIndependent := s.linearIndependent
    w_pow := by rw [← hwk]; exact hu none k
    y_mul := by
      intro j
      have h := hc k j
      rw [hyk, hwk] at h
      exact h
    moves := s.moves hd (hu none)
    det_ne := det_ne
    frame := frame
  }⟩
end Seed
section
open Groups IntermediateField
variable {K : IntermediateField ℚ ℂ}
theorem ai_qbar_iff {I : Type} {a : I → ℂ} :
    AlgebraicIndependent qbar a ↔ AlgebraicIndependent ℚ a := by
  rw [qbar, ← acl_bot, ai_acl_iff, ai_bot]
theorem translate_indep (hx : AlgebraicIndependent K x)
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ K) :
    AlgebraicIndependent K (translate x g.val) := by
  let z := translate x g.val
  let L := K.adjoinSet (Set.range z)
  have hK : K ≤ L := le_adjoinSet ..
  have hz (c) : z c ∈ L := subset_adjoinSet _ _ (Set.mem_range_self c)
  have hg' : ∀ i j, (g⁻¹) i j ∈ K := by
    rwa [← matrixField_le_iff, matrixField_inv, matrixField_le_iff]
  have he : translate z (g⁻¹).val = x := by
    rw [show z = translate x g.val from rfl, ← translate_mul, Units.mul_inv, translate_one]
  apply hx.replace_finite
  intro c
  suffices h : x c ∈ L from mem_acl.mp (le_acl _ h)
  rw [← he]
  rcases c with (⟨i,j⟩|c)
  · rw [translate_inl]
    exact sum_mem fun _ _ => mul_mem (hz _) (hK (hg' _ _))
  · exact hz (.inr c)
theorem exists_translate_auto (hx : AlgebraicIndependent K x)
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ K) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, σ ∘ x = translate x g.val := by
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_ai hx (translate_indep hx hg)
  exact ⟨σ, funext hσ⟩
theorem lift_of_no_witness (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ y ∈ s, IsAlgebraic (argField x) y)
    (h : ∀ y ∈ s, ∀ (m : ℕ), 0 < m → ∀ a, SameLine a (y ^ m) → Witness G x a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, σ ∘ x = translate x (g ^ n).val ∧
        ∀ y ∈ s, SameLine (σ y) y := by
  let := hs.fintype
  choose n hn hp using fun y : s =>
    period_of_no_seed (G := G) hx hx' (hs' y y.prop) (fun m hm a ha hl seed =>
      h y y.prop m hm a hl (seed.witness hx ha).some)
  refine ⟨∏ y, n y, Finset.prod_pos fun i _ => hn i, fun g hg hg' => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_translate_auto (ai_qbar_iff.mpr hx) hg'
  refine ⟨_, (pow_translate hg' hσ _).1, fun y hy => ?_⟩
  exact (hp ⟨y,hy⟩ g hg hg' σ hσ).pow_apply_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
open Cardinal
theorem countable_field_adjoin (F : Type) [Field F] [Countable F] [Algebra F ℂ]
    {s : Set ℂ} (hs : s.Countable) :
    Countable (adjoin F s) :=
  mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le F s).trans
    (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl))
theorem exists_indep_in (F : Type) [Field F] [Countable F] [Algebra F ℂ]
    (I : Type) [Countable I] {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ a : I → ℂ, (∀ i, a i ∈ s) ∧ AlgebraicIndependent F a := by
  obtain ⟨t, sub, ind, span⟩ := exists_basis_subset F s
  have ht : ¬ t.Countable := by
    intro ht
    have := countable_field_adjoin F ht
    exact hs ((Algebraic.countable (adjoin F t) ℂ).mono fun z hz => mem_acl.mp (span hz))
  have lt : ℵ₀ < #t := by
    rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]
  obtain ⟨e⟩ : Nonempty (I ↪ t) := show #I ≤ #t from mk_le_aleph0.trans lt.le
  exact ⟨_, fun i => sub (e i).prop, ind.comp e e.injective⟩
theorem isUnit_of_indep {F : Type*} [Field F] [Algebra F ℂ] {a : Matrix ι ι ℂ}
    (ha : AlgebraicIndependent F (fun ij : ι × ι => a ij.1 ij.2)) :
    IsUnit a := by
  let m : Matrix ι ι (MvPolynomial (ι × ι) F) := .of (fun i j => X (i,j))
  have eval (b : Matrix ι ι ℂ) :
      aeval (fun ij : ι × ι => b ij.1 ij.2) m.det = b.det := by
    rw [AlgHom.map_det]
    congr 1
    exact Matrix.ext fun i j => aeval_X _ (i,j)
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  have hm : m.det = 0 := ha (by rw [eval, h, map_zero])
  simpa [hm] using eval 1
private abbrev entries (p : GL ι ℂ) (ij : ι × ι) : ℂ := p ij.1 ij.2
private theorem exists_pad (p : GL ι ℂ) {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ M : GL ι ℂ, (∀ i j, M i j ∈ s) ∧ AlgebraicIndependent ℚ (entries (M*p)) := by
  have : Countable (matrixField ℚ p) :=
    countable_field_adjoin ℚ (Set.countable_range _)
  obtain ⟨a, mem, ha⟩ := exists_indep_in (matrixField ℚ p) (Coord ι Empty) hs
  have u : IsUnit (block a) := isUnit_of_indep (ha.comp Sum.inl Sum.inl_injective)
  refine ⟨u.unit, fun i j => mem (.inl (i,j)), ?_⟩
  exact ai_bot.mp (((translate_indep ha (matrixField_mem ℚ p)).comp
    Sum.inl Sum.inl_injective).mono_base bot_le)
private theorem finite_basis_for
    (K : IntermediateField ℚ ℂ) (S : Set ℂ) {s : Set ℂ}
    (fin : s.Finite) (span : s ⊆ (K.adjoinSet S).acl) :
    ∃ t ⊆ S, t.Finite ∧ AlgebraicIndependent K ((↑) : t → ℂ) ∧
      s ⊆ (K.adjoinSet t).acl := by
  obtain ⟨b, sub, ind, basis⟩ := K.exists_basis_subset' S
  have e : (K.adjoinSet S).acl ≤ (K.adjoinSet b).acl :=
    acl_le_acl.mpr (adjoinSet_le_iff.mpr
      ⟨(le_adjoinSet _ _).trans (le_acl _), basis⟩)
  have h (z) (hz : z ∈ s) : z ∈ (K.adjoinSet (Set.range ((↑) : b → ℂ))).acl := by
    rw [Subtype.range_coe]
    exact e (span hz)
  choose f hf using fun z : s => mem_acl_adjoinSet_range.mp (h z z.prop)
  let t := ⋃ z, Subtype.val '' (f z : Set b)
  have ht : t ⊆ b := by
    apply Set.iUnion_subset
    rintro z _ ⟨a, -, rfl⟩
    exact a.prop
  have := fin.to_subtype
  refine ⟨t, ht.trans sub, Set.finite_iUnion (fun z => (f z).finite_toSet.image _),
    ind.mono ht, fun z hz => ?_⟩
  let i : s := ⟨z,hz⟩
  have sub' : Subtype.val '' (f i : Set b) ⊆ t :=
    Set.subset_iUnion (fun j => Subtype.val '' (f j : Set b)) i
  exact acl_mono (adjoinSet_mono (K := K) le_rfl sub') (hf i)
variable {S : IntermediateField qbar ℂ} {M p : GL ι ℂ} {s : Set ℂ}
private theorem field_le_padded (hm : ∀ i j, M i j ∈ S) :
    (S ⊔ matrixField qbar p).restrictScalars ℚ ≤
      (matrixField ℚ (M*p)).adjoinSet S := by
  rw [← restrictScalars_sup, sup_le_iff]
  refine ⟨fun _ h => subset_adjoinSet _ _ h, ?_⟩
  have hp : matrixField ℚ p ≤ (matrixField ℚ (M*p)).adjoinSet S := by
    nth_rw 1 [← inv_mul_cancel_left M p]
    refine matrixField_mul_le ?_ (le_adjoinSet _ _)
    rw [matrixField_inv]
    exact matrixField_le_iff.mpr fun i j => subset_adjoinSet _ _ (hm i j)
  refine (restrictScalars_adjoin ℚ qbar (Set.range (entries p))).le.trans (adjoin_le_iff.mpr ?_)
  exact Set.union_subset (fun a ha => subset_adjoinSet _ _ (S.algebraMap_mem ⟨a,ha⟩))
    (adjoin_le_iff.mp hp)
private theorem lift_indep_block {s : Set ℂ} (ind : AlgebraicIndependent ℚ (entries p))
    (fin : s.Finite) (alg : s ⊆ ((matrixField ℚ p).adjoinSet S).acl)
    (h : ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ y ∈ s, ∀ (m : ℕ), 0 < m → ∀ a, SameLine a (y ^ m) →
      Witness G (glueCoords p.val z) a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, GeneralLinearGroup.map σ.toAlgHom.toRingHom p = p * g ^ n ∧
        ∀ y ∈ s, SameLine (σ y) y := by
  obtain ⟨t, sub, ft, it, span⟩ := finite_basis_for (matrixField ℚ p) S fin alg
  let := ft.fintype
  let z : t → ℂ := Subtype.val
  let x := glueCoords p.val z
  have ix : AlgebraicIndependent ℚ x :=
    ai_sum_iff.mpr ⟨ind, it⟩
  have le : (matrixField ℚ p).adjoinSet t ≤ argField x := by
    rw [adjoinSet_le_iff, matrixField_le_iff]
    exact ⟨fun i j => subset_adjoin _ _ ⟨Sum.inl (i,j), rfl⟩,
      fun a ha => subset_adjoin _ _ ⟨Sum.inr ⟨a,ha⟩, rfl⟩⟩
  obtain ⟨n, hn, lift⟩ := lift_of_no_witness (G := G) ix p.isUnit fin
    (fun _ hy => mem_acl.mp (acl_mono le (span hy))) (h z fun i => sub i.prop)
  refine ⟨n, hn, fun g hg hg' => ?_⟩
  obtain ⟨σ, hσ, lines⟩ := lift g hg hg'
  exact ⟨σ, Units.ext (congrArg block hσ), lines⟩
theorem lift_matrix_of_no_witness
    (hS : ¬ (S : Set ℂ).Countable)
    (hy : IsAlgebraic ↥(S ⊔ matrixField qbar p) y)
    (h : ∀ M : GL ι ℂ, (∀ i j, M i j ∈ S) →
      ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ c ∈ S, ∀ m : ℕ, Witness G (glueCoords (M*p).val z) (c * y ^ m) → False)
    (fin : s.Finite) (small : s ⊆ S) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, GeneralLinearGroup.map σ.toAlgHom.toRingHom p = p * g ^ n ∧
        SameLine (σ y) y ∧ ∀ a ∈ s, σ a = a := by
  obtain ⟨M, hm, ind⟩ := exists_pad p hS
  let t := s ∪ Set.range (entries M)
  let u := t ∪ (· + 1) '' t
  have ft := fin.union (Set.finite_range (entries M))
  have fu : (insert y u).Finite := (ft.union (ft.image _)).insert _
  have st : t ⊆ S := Set.union_subset small (Set.range_subset_iff.mpr fun i => hm i.1 i.2)
  have su : u ⊆ S := Set.union_subset st (Set.image_subset_iff.mpr
    fun _ ha => add_mem (st ha) (one_mem _))
  have alg : insert y u ⊆ ((matrixField ℚ (M*p)).adjoinSet S).acl := by
    rintro _ (rfl|ha)
    · exact acl_mono (field_le_padded hm) (mem_acl.mpr hy)
    · exact le_acl _ (subset_adjoinSet _ _ (su ha))
  obtain ⟨n, hn, lift⟩ := lift_indep_block (G := G) ind fu alg (by
    intro ν _ z hz b hb m _ a ha
    obtain ⟨c, hc, -, rfl⟩ := ha
    have cs : c ∈ S := S.algebraMap_mem ⟨c,hc⟩
    rcases hb with (rfl|hb)
    · exact h M hm z hz c cs m
    · simpa only [pow_zero, mul_one] using
        h M hm z hz _ (mul_mem cs (pow_mem (su hb) m)) 0)
  refine ⟨n, hn, fun g hg hg' => ?_⟩
  obtain ⟨σ, hp, lines⟩ := lift g hg hg'
  have fixed (a) (ha : a ∈ t) : σ a = a :=
    SameLine.eq_of_add_one σ (lines _ (.inr (.inl ha)))
      (lines _ (.inr (.inr ⟨_,ha,rfl⟩)))
  refine ⟨σ, ?_, lines _ (.inl rfl), fun a ha => fixed a (.inl ha)⟩
  have hM : GeneralLinearGroup.map σ.toAlgHom.toRingHom M = M :=
    Units.ext (Matrix.ext fun i j => fixed (M i j) (.inr ⟨(i,j), rfl⟩))
  rwa [map_mul, hM, mul_assoc, mul_right_inj] at hp
end
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Character ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Groups Arith Matrix Set
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
public structure CharacterGroupInputs (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  equations (K : IntermediateField qbar ℂ) (s : Set (GL ι ℂ)) (x : GL ι ℂ) :
    (∀ f ∈ GLRelations K s, MvPolynomial.aeval (glEntries x) f = 0) →
      x ∈ zClosureOver K s
  powers (G : Subgroup (GL ι ℂ)) :
    ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
    DefinedOver qbar (G : Set (GL ι ℂ)) →
    ∀ n : ℕ, 0 < n →
      (G : Set (GL ι ℂ)) ⊆ zClosure ((fun g => g ^ n) ''
        {g : GL ι ℂ | g ∈ G ∧ IsRationalPoint qbar g})
  closure_subgroup (H : Subgroup (GL ι ℂ × ℂˣ)) :
    ∃ H' : Subgroup (GL ι ℂ × ℂˣ), (H' : Set (GL ι ℂ × ℂˣ)) = zClosure (H : Set (GL ι ℂ × ℂˣ))
  fst_closed (H : Subgroup (GL ι ℂ × ℂˣ)) :
    ZClosed (H : Set (GL ι ℂ × ℂˣ)) → ZClosed (Prod.fst '' (H : Set (GL ι ℂ × ℂˣ)))
  descend (H : Subgroup (GL ι ℂ × ℂˣ)) (G : Subgroup (GL ι ℂ))
      (f : H →* G) (g : H →* ℂˣ) :
    ZClosed (H : Set (GL ι ℂ × ℂˣ)) → ZClosed (G : Set (GL ι ℂ)) →
    Regular f → Regular g → Function.Surjective f → f.ker ≤ g.ker →
    ∃ χ : G →* ℂˣ, Regular χ ∧ ∀ x, χ (f x) = g x
public structure CharacterInputs : Prop where
  groups (ι : Type) [Fintype ι] [DecidableEq ι] : CharacterGroupInputs ι
  uncountable (σ : Scale) : ¬ (σ.S : Set ℂ).Countable
end
namespace Character
private abbrev Pair (ι : Type) [Fintype ι] [DecidableEq ι] := GL ι ℂ × ℂˣ
variable {K S : IntermediateField qbar ℂ} {G : Subgroup (GL ι ℂ)}
    {p : GL ι ℂ} {y : ℂˣ}
private structure Test (K : IntermediateField qbar ℂ) (f : Pair ι → ℂ) : Prop where
  regular : Regular f
  support : ∃ s ⊆ (K : Set ℂ), s.Finite ∧ ∀ σ : GalC, (∀ a ∈ s, σ a = a) →
    ∀ x, σ (f x) = f (twist σ x)
private theorem Test.fixed {f : Pair ι → ℂ} (hf : Test K f) {σ : GalC} (hσ : Fixes σ K) :
    ∀ x, σ (f x) = f (twist σ x) := by
  obtain ⟨s, hs, -, h⟩ := hf.support
  exact h σ fun a ha => hσ ⟨a, hs ha⟩
private theorem Test.mul {f g : Pair ι → ℂ} (hf : Test K f) (hg : Test K g) :
    Test K (f * g) := by
  obtain ⟨s, hs, fs, h⟩ := hf.support
  obtain ⟨t, ht, ft, h'⟩ := hg.support
  refine ⟨hf.regular.mul hg.regular, s ∪ t, union_subset hs ht, fs.union ft, fun σ hσ x => ?_⟩
  simp only [Pi.mul_apply, map_mul,
    h σ (fun a ha => hσ a (.inl ha)), h' σ (fun a ha => hσ a (.inr ha))]
private theorem Test.add {f g : Pair ι → ℂ} (hf : Test K f) (hg : Test K g) :
    Test K (f + g) := by
  obtain ⟨s, hs, fs, h⟩ := hf.support
  obtain ⟨t, ht, ft, h'⟩ := hg.support
  refine ⟨hf.regular.add hg.regular, s ∪ t, union_subset hs ht, fs.union ft, fun σ hσ x => ?_⟩
  simp only [Pi.add_apply, map_add,
    h σ (fun a ha => hσ a (.inl ha)), h' σ (fun a ha => hσ a (.inr ha))]
private theorem Test.const {a : ℂ} (ha : a ∈ K) :
    Test K (fun _ : Pair ι => a) :=
  ⟨regular_const, {a}, singleton_subset_iff.mpr ha, finite_singleton _,
    fun _ h _ => h a (mem_singleton _)⟩
private def tests (K : IntermediateField qbar ℂ) : Subsemiring (Pair ι → ℂ) where
  carrier := {f | Test K f}
  add_mem' := Test.add
  mul_mem' := Test.mul
  one_mem' := Test.const (one_mem K)
  zero_mem' := Test.const (zero_mem K)
private theorem test_entry (b : Bool × ι × ι) :
    Test K (fun x : Pair ι => glEntries x.1 b) := by
  constructor
  · rcases b with ⟨(_|_), i, j⟩
    · exact regular_fst.units_val.matrix_apply i j
    · exact regular_fst.inv.units_val.matrix_apply i j
  · refine ⟨∅, empty_subset _, finite_empty, fun σ _ x => ?_⟩
    rw [twist_fst, twist_gl_eq_map, glEntries_map]
    rfl
private theorem test_entries (f : MvPolynomial (Bool × ι × ι) K) :
    Test K (fun x : Pair ι => MvPolynomial.aeval (glEntries x.1) f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact Test.const a.prop
  | add _ _ hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X _ i hf =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hf.mul (test_entry _)
private theorem test_value : Test K (fun x : Pair ι => (x.2 : ℂ)) :=
  ⟨regular_snd.units_val, ∅, empty_subset _, finite_empty, fun _ _ _ => rfl⟩
open IntermediateField in
set_option synthInstance.maxHeartbeats 80000 in
private theorem finite_test_of_algebraic
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p) (y : ℂ)) :
    ∃ f, Test K f ∧ f (p, y) = 0 ∧ {z : ℂˣ | f (p, z) = 0}.Finite := by
  obtain ⟨q, ne, hy⟩ := hy
  have le : K ⊔ matrixField qbar p ≤ K.adjoinSet (Set.range (glEntries p)) :=
    sup_le (le_adjoinSet ..) (matrixField_le_iff.mpr
      fun i j => subset_adjoinSet _ _ ⟨(false, i, j), rfl⟩)
  let n := q.natDegree + 1
  obtain ⟨d, hd, a, ha⟩ := clear_of_adjoin (K := K) (x := glEntries p)
    (z := fun i : Fin n => (q.coeff i.val : ℂ)) (fun i => le (q.coeff i.val).prop)
  let f : Pair ι → ℂ :=
    ∑ i : Fin n, (fun x => MvPolynomial.aeval (glEntries x.1) (a i))
      * (fun x => (x.2 : ℂ)) ^ i.val
  have eq (z : ℂˣ) :
      f (p, z) = MvPolynomial.aeval (glEntries p) d * Polynomial.aeval (z : ℂ) q := by
    rw [Polynomial.aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    simp only [f, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, ← ha, mul_assoc]
    rfl
  refine ⟨f, ?_, by rw [eq, hy, mul_zero], ?_⟩
  · change f ∈ tests K
    unfold f
    apply sum_mem
    intro i _
    apply mul_mem
    · exact test_entries _
    apply pow_mem
    exact test_value
  · apply Finite.of_injOn (f := fun z : ℂˣ => (z : ℂ)) _ _ (q.rootSet_finite ℂ)
    · intro z hz
      simp only [mem_ofPred_eq, eq, mul_eq_zero] at hz
      exact Polynomial.mem_rootSet.mpr ⟨ne, hz.resolve_left hd⟩
    · exact fun _ _ _ _ => Units.ext
private def Lifts (G : Subgroup (GL ι ℂ)) (K : IntermediateField qbar ℂ)
    (a : Pair ι) : Prop :=
  ∀ f, Test K f → f a = 0 →
    ∃ H : Subgroup (Pair ι), ZClosed (H : Set (Pair ι)) ∧
      DefinedOver qbar (H : Set (Pair ι)) ∧
      Prod.fst '' (H : Set (Pair ι)) = G ∧
      ∀ x ∈ H, f (a * x) = 0
private def rawGroup (G : Subgroup (GL ι ℂ)) (s : Set ℂ) (a : Pair ι) :
    Subgroup (Pair ι) where
  carrier := {x | x.1 ∈ G ∧ IsRationalPoint qbar x ∧
    ∃ σ : GalC, Fixes σ qbar ∧ (∀ z ∈ s, σ z = z) ∧ twist σ a = a * x}
  one_mem' :=
    ⟨G.one_mem, isRationalPoint_one, .refl _, Fixes.refl _, fun _ _ => rfl,
      by rw [twist_refl, mul_one]⟩
  mul_mem' := by
    rintro x y ⟨hx, rx, σ, hσ, sσ, ax⟩ ⟨hy, ry, τ, hτ, sτ, ay⟩
    refine ⟨G.mul_mem hx hy, rx.mul ry, τ.trans σ, hτ.trans hσ,
      fun z hz => by rw [RingEquiv.trans_apply, sτ _ hz, sσ _ hz], ?_⟩
    rw [twist_trans, ay, twist_mul, ry σ hσ, ax, mul_assoc]
  inv_mem' := by
    rintro x ⟨hx, rx, σ, hσ, sσ, ax⟩
    exact ⟨G.inv_mem hx, rx.inv, σ.symm, hσ.symm,
      fun z hz => σ.injective (by rw [RingEquiv.apply_symm_apply, sσ _ hz]),
      by rw [← rx σ.symm hσ.symm, eq_mul_inv_iff_mul_eq,
        ← twist_mul, ← ax, twist_symm_twist]⟩
private structure Setting (G : Subgroup (GL ι ℂ)) : Prop where
  facts : CharacterGroupInputs ι
  closed : ZClosed (G : Set (GL ι ℂ))
  connected : ZConnected (G : Set (GL ι ℂ))
  defined : DefinedOver qbar (G : Set (GL ι ℂ))
private theorem lifts_of_powers (hG : Setting G) {a : Pair ι}
    (lift : ∀ s ⊆ (K : Set ℂ), s.Finite →
      ∃ n : ℕ, 0 < n ∧ ∀ g ∈ G, IsRationalPoint qbar g →
        ∃ c, (g ^ n, c) ∈ rawGroup G s a) :
    Lifts G K a := by
  intro f hf hfa
  obtain ⟨s, hs, fs, supp⟩ := hf.support
  let R := rawGroup G s a
  obtain ⟨H, he⟩ := hG.facts.closure_subgroup R
  have le : (R : Set (Pair ι)) ⊆ H := he.symm ▸ subset_zClosure
  have hc : ZClosed (H : Set (Pair ι)) := he.symm ▸ zClosed_zClosure
  refine ⟨H, hc, ?_, Subset.antisymm ?_ ?_, ?_⟩
  · rw [he]
    exact (DefinedOver.of_isRationalPoint fun _ hx => hx.2.1).zClosure
  · rw [he, image_subset_iff]
    exact zClosure_minimal (fun _ hx => hx.1) (hG.closed.preimage regular_fst)
  · obtain ⟨n, hn, lift'⟩ := lift s hs fs
    refine (hG.facts.powers G hG.closed hG.connected hG.defined n hn).trans
      (zClosure_minimal ?_ (hG.facts.fst_closed H hc))
    rintro _ ⟨g, ⟨hg, rat⟩, rfl⟩
    obtain ⟨c, h⟩ := lift' g hg rat
    exact ⟨_, le h, rfl⟩
  · have reg : Regular (fun x => f (a * x)) :=
      hf.regular.comp (regular_const.mul regular_id)
    change (H : Set (Pair ι)) ⊆ {x | f (a * x) = 0}
    rw [he]
    refine zClosure_minimal ?_ reg.zClosed_eq_zero
    rintro x ⟨-, -, σ, -, sσ, ax⟩
    rw [mem_ofPred_eq, ← ax, ← supp σ sσ, hfa, map_zero]
private theorem rational_iff_mem (z : ℂ) :
    IsRationalPoint qbar z ↔ z ∈ qbar :=
  ⟨fun h => (Fields.fixed_iff_mem qbar _).mp fun σ => h _ (fixes_algEquiv σ),
    fun h _ hσ => hσ ⟨z, h⟩⟩
private theorem entries_mem (hp : IsRationalPoint qbar p) :
    ∀ i j, p i j ∈ qbar := by
  simpa only [isRationalPoint_gl_iff, isRationalPoint_matrix_iff, rational_iff_mem] using hp
private theorem lifts_of_no_witness (hG : Setting G) (hk : K ≤ S)
    (hS : ¬ (S : Set ℂ).Countable)
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p) (y : ℂ))
    (h : ∀ M : GL ι ℂ, (∀ i j, M i j ∈ S) →
      ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ c ∈ S, ∀ m : ℕ,
        Witness G (glueCoords (M * p).val z) (c * (y : ℂ) ^ m) → False) :
    Lifts G K (p, y) := by
  apply lifts_of_powers hG
  intro s hs fin
  obtain ⟨n, hn, lift⟩ := lift_matrix_of_no_witness (G := G) (p := p)
    hS (hy.mono_base (sup_le_sup hk le_rfl)) h fin (fun _ ha => hk (hs ha))
  refine ⟨n, hn, fun g hg rat => ?_⟩
  obtain ⟨σ, pσ, ⟨c, hc, ne, yσ⟩, sσ⟩ := lift g hg (entries_mem rat)
  have rat' : IsRationalPoint qbar (g ^ n) :=
    fun τ hτ => by rw [twist_pow, rat τ hτ]
  exact ⟨Units.mk0 c ne, G.pow_mem hg _,
    isRationalPoint_prod_iff.mpr ⟨rat', isRationalPoint_units_iff.mpr
      ((rational_iff_mem _).mpr hc)⟩,
    σ.toRingEquiv, fixes_algEquiv σ, sσ, Prod.ext pσ
      (Units.ext (yσ.trans (mul_comm ..)))⟩
private theorem generic (hG : Setting G)
    (lift : Lifts G K (p, y)) (hp : p ∈ G) :
    zClosureOver K {p} = (G : Set (GL ι ℂ)) := by
  refine Subset.antisymm (zClosureOver_minimal (singleton_subset_iff.mpr hp)
    hG.closed (hG.defined.mono K)) (fun q hq => ?_)
  apply hG.facts.equations
  intro f hf
  obtain ⟨H, -, -, surj, rel⟩ := lift _ (test_entries f) (hf p (mem_singleton _))
  obtain ⟨x, hx, hx'⟩ := surj.symm.subset (G.mul_mem (G.inv_mem hp) hq)
  simpa only [Prod.fst_mul, hx', mul_inv_cancel_left] using rel x hx
variable {H : Subgroup (Pair ι)}
private theorem character_of_finite_kernel (hG : Setting G)
    (hc : ZClosed (H : Set (Pair ι))) (hd : DefinedOver qbar (H : Set (Pair ι)))
    (im : Prod.fst '' (H : Set (Pair ι)) = G)
    (fin : {c | (1, c) ∈ H}.Finite) :
    ∃ n : ℕ, 0 < n ∧ ∃ χ : G →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧
      ∀ (g : G) (c), (g.val, c) ∈ H → χ g = c ^ n := by
  let ker := H.comap (MonoidHom.inr (GL ι ℂ) ℂˣ)
  have : Finite ker := fin.to_subtype
  let n := Nat.card ker
  let φ : H →* G := ((MonoidHom.fst _ _).domRestrict H).codRestrict G
    (fun x => im.subset (mem_image_of_mem _ x.prop))
  let ψ : H →* ℂˣ := (powMonoidHom n).comp ((MonoidHom.snd _ _).domRestrict H)
  have surj : Function.Surjective φ := fun g => by
    obtain ⟨x, hx, e⟩ := im.symm.subset g.prop
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have le : φ.ker ≤ ψ.ker := by
    rintro ⟨⟨g, c⟩, hx⟩ eq
    have : g = 1 := congrArg Subtype.val (show φ _ = _ from eq)
    subst g
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨c, hx⟩ : ker)))
  obtain ⟨χ, reg, eq⟩ := hG.facts.descend H G φ ψ hc hG.closed
    (regular_subtype_iff.mpr ((regular_subgroup_subtype H).fst))
    ((regular_subgroup_subtype H).snd.pow n) surj le
  have spec (g : G) (c) (h : (g.val, c) ∈ H) : χ g = c ^ n := eq ⟨_, h⟩
  refine ⟨n, Nat.card_pos, χ, reg, ?_, spec⟩
  intro σ hσ g hg hg'
  obtain ⟨⟨g, c⟩, hc', rfl⟩ := im.symm.subset hg
  rw [spec _ _ hc', spec _ (twist σ c) (hd σ hσ hc'), twist_pow]
private theorem character [Uncountable ℂ] (hG : Setting G) (p : G)
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p.val) (y : ℂ))
    (lift : Lifts G K (p.val, y)) :
    ∃ n : ℕ, 0 < n ∧ ∃ χ : G →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧
      IsAlgebraic K ((y ^ n / χ p : ℂˣ) : ℂ) := by
  obtain ⟨f, test, van, fin⟩ := finite_test_of_algebraic hy
  obtain ⟨H, hc, hd, im, rel⟩ := lift f test van
  have ker : {c | (1, c) ∈ H}.Finite := by
    refine fin.of_injOn (f := (y * ·)) ?_ (fun _ _ _ _ => mul_left_cancel)
    intro c h
    have e := rel (1, c) h
    rwa [Prod.mk_mul_mk, mul_one] at e
  obtain ⟨n, hn, χ, reg, rat, spec⟩ := character_of_finite_kernel hG hc hd im ker
  refine ⟨n, hn, χ, reg, rat, Fields.isAlgebraic_of_countable_orbit _ ?_⟩
  refine (fin.image (fun z => ((z ^ n / χ p : ℂˣ) : ℂ))).countable.mono ?_
  rintro _ ⟨τ, rfl⟩
  let σ := τ.toRingEquiv
  have hσ : Fixes σ K := fixes_algEquiv τ
  have hσ' : Fixes σ qbar := hσ.of_tower _
  let g : G := p⁻¹ * ⟨_, hG.defined _ hσ'.symm p.prop⟩
  have pg : twist σ (p.val * g.val) = p.val := by
    change twist σ (p.val * (p.val⁻¹ * twist σ.symm p.val)) = _
    rw [mul_inv_cancel_left, twist_twist_symm]
  obtain ⟨⟨g', c⟩, hm, hg⟩ := im.symm.subset g.prop
  change g' = g.val at hg
  subst g'
  refine ⟨twist σ (y * c), ?_, ?_⟩
  · have eq := congrArg σ (rel (g.val, c) hm)
    rw [test.fixed hσ, Prod.mk_mul_mk, map_zero] at eq
    change f (twist σ (p.val * g.val), twist σ (y * c)) = 0 at eq
    rw [pg] at eq
    exact eq
  · have eq : twist σ (χ (p * g)) = χ p := rat.twist_eq hσ' pg
    suffices e : twist σ (y * c) ^ n / χ p = twist σ (y ^ n / χ p) from
      congrArg (fun z : ℂˣ => (z : ℂ)) e
    calc
      _ = twist σ ((y * c) ^ n / χ (p * g)) := by rw [twist_div, twist_pow, eq]
      _ = _ := by rw [mul_pow, map_mul, spec g c hm, mul_div_mul_right_eq_div]
private theorem cancel_shift (b : GL ι ℂ) (rat : IsRationalPoint qbar b)
    (h : Cancels G (b * p)) :
    Cancels G p := by
  intro σ M hm ν _ z hz β a ha x y hx hy
  let φ := GeneralLinearGroup.map (n := ι) σ.ι.toRingHom
  have ob : φ b = b :=
    Units.ext (Matrix.ext fun i j => σ.ι.commutes ⟨_, entries_mem rat i j⟩)
  apply h σ (M * b⁻¹) _ z hz β a ha x y _ hy
  · intro i j
    exact sum_mem fun k _ => mul_mem (hm i k)
      (σ.S.algebraMap_mem ⟨_, entries_mem rat.inv k j⟩)
  · change x = glueCoords ((M * b⁻¹) * φ (b * p)).val z
    rw [map_mul, ob, mul_assoc, inv_mul_cancel_left]
    exact hx
private theorem auto_map (σ : Scale) (p : GL ι ℂ) (z : ℂ) :
    ∃ τ : GalC, Fixes τ qbar ∧
      twist τ p = GeneralLinearGroup.map σ.ι.toRingHom p ∧ τ z = σ.ι z := by
  obtain ⟨τ, eq⟩ := Fields.exists_auto_eqOn σ.ι ((finite_range (glEntries p)).insert z)
  exact ⟨τ.toRingEquiv, fixes_algEquiv τ,
    Units.ext (Matrix.ext fun i j => eq (x := p i j) (.inr ⟨(false, i, j), rfl⟩)),
    eq (.inl rfl)⟩
private theorem scale_result (hG : Setting G) (p : G)
    (σ : Scale) (hS : ¬ (σ.S : Set ℂ).Countable)
    (hk : K ≤ σ.S) (h : Cancels G p.val) :
    CharObstructionAt G p σ.ι K := by
  have : Uncountable ℂ := not_countable_iff.mp (fun _ => hS (to_countable _))
  have hp : GeneralLinearGroup.map σ.ι.toRingHom p.val ∈ G := by
    obtain ⟨τ, hτ, ht, -⟩ := auto_map σ p.val 0
    rw [← ht]
    exact hG.defined τ hτ p.prop
  let q : G := ⟨_, hp⟩
  have lift (y : ℂˣ) (β : qbar) (eq : (y : ℂ) = σ.ι (Complex.exp β))
      (hy : IsAlgebraic ↥(K ⊔ matrixField qbar q.val) (y : ℂ)) :
      Lifts G K (q.val, y) := by
    apply lifts_of_no_witness hG hk hS hy
    intro M hm ν _ z hz c hc m
    apply h σ M hm z hz ((m : qbar) * β) c hc _ _ rfl
    simp [eq, Complex.exp_nat_mul]
  constructor
  · exact generic hG (lift 1 0 (by simp) isAlgebraic_one) hp
  · intro β hy
    rw [← matrixField_map] at hy
    let y := Units.mk0 (σ.ι (Complex.exp β)) ((map_ne_zero _).mpr (Complex.exp_ne_zero _))
    obtain ⟨n, hn, χ, reg, rat, alg⟩ :=
      character hG q (y := y) hy (lift y β rfl hy)
    obtain ⟨τ, hτ, ht, he⟩ := auto_map σ p.val (χ p : ℂ)
    have hc : σ.ι (χ p : ℂ) = (χ q : ℂ) :=
      he.symm.trans (congrArg (fun z : ℂˣ => (z : ℂ))
        (rat.twist_eq (x := p) (x' := q) hτ ht))
    refine ⟨n, hn, χ, reg, rat, ?_⟩
    rw [map_div₀, map_pow, hc]
    simpa [y] using alg
end Character
theorem CancelToChar.assemblyStep : CharacterInputs → CancelToChar := by
  intro input ι _ _ G P closed connected defined h p rp σ K hk
  apply Character.scale_result
    ⟨input.groups ι, closed, connected, defined⟩ p σ (input.uncountable σ) hk
  apply Character.cancel_shift _ rp
  rwa [mul_assoc, inv_mul_cancel, mul_one]
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Basic ===
section
section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
public structure Board where
  s : ℕ
  b : ℕ
  n : ℕ
  m : ℕ
  U : ℕ
  L : ℕ
  stride : ℕ
  ib : ℕ
  r : ℕ
  c : ℕ
  I : Option (Fin ib) → Type
  W : Type
  M : Type
  T : (i : Option (Fin ib)) → Fin L → Matrix W (I i) ℤ
  [nz_s : NeZero s]
  [nz_b : NeZero b]
  [nz_n : NeZero n]
  [nz_m : NeZero m]
  [nz_U : NeZero U]
  [nz_L : NeZero L]
  [nz_stride : NeZero stride]
  [nz_ib : NeZero ib]
  [nz_r : NeZero r]
  [nz_c : NeZero c]
  [finI : ∀ i, Fintype (I i)]
  [finW : Fintype W]
  [finM : Fintype M]
  [decI : ∀ i, DecidableEq (I i)]
  [decW : DecidableEq W]
  [decM : DecidableEq M]
  [neI : ∀ i, Nonempty (I i)]
namespace Board
public noncomputable instance _inst_86a6_nz_s_1 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.s := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_s
public noncomputable instance _inst_86a6_nz_b_2 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.b := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_b
public noncomputable instance _inst_86a6_nz_n_3 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.n := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_n
public noncomputable instance _inst_86a6_nz_m_4 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.m := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_m
public noncomputable instance _inst_86a6_nz_U_5 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.U := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_U
public noncomputable instance _inst_86a6_nz_L_6 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.L := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_L
public noncomputable instance _inst_86a6_nz_stride_7 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.stride := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_stride
public noncomputable instance _inst_86a6_nz_ib_8 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.ib := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_ib
public noncomputable instance _inst_86a6_nz_r_9 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.r := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_r
public noncomputable instance _inst_86a6_nz_c_10 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.c := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_c
public noncomputable instance _inst_86a6_finI_11 : (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board) → (i : Option.{0} (Fin self.ib)) → Fintype.{0} (self.I i) := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.finI
public noncomputable instance _inst_86a6_finW_12 : (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board) → Fintype.{0} self.W := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.finW
public noncomputable instance _inst_86a6_finM_13 : (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board) → Fintype.{0} self.M := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.finM
public noncomputable instance _inst_86a6_decI_14 : (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board) → (i : Option.{0} (Fin self.ib)) → DecidableEq.{1} (self.I i) := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.decI
public noncomputable instance _inst_86a6_decW_15 : (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board) → DecidableEq.{1} self.W := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.decW
public noncomputable instance _inst_86a6_decM_16 : (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board) → DecidableEq.{1} self.M := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.decM
public noncomputable instance _inst_86a6_neI_17 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board) (i : Option.{0} (Fin self.ib)), Nonempty.{1} (self.I i) := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.neI
open scoped Matrix
variable (B : Board)
public abbrev Island := Option (Fin B.ib)
public abbrev Slot := Fin B.L
public abbrev Row := Fin B.r
public abbrev Col := Fin B.c
public abbrev Cell := B.Row × B.Col
public def pos (i : B.Island) (k : B.Slot) : ℕ :=
  k.val * B.stride + i.elim 0 (fun j => j.val + 1)
public abbrev Pad := (i : B.Island) → (B.M → ZMod B.n) → B.I i → ZMod B.n
public abbrev Label := (B.W → ZMod B.n) × (B.M → ZMod B.n)
public abbrev Sig := B.Cell → B.Label
public abbrev Arg (i : B.Island) := B.Cell → B.I i → Fin B.U
public abbrev Reads (i : B.Island) := B.Cell → B.I i → ZMod B.n
public abbrev Ia := B.Cell × B.I none
public abbrev Ib := (j : Fin B.ib) × B.Cell × B.I (some j)
public abbrev PayloadA := B.Ia → Fin B.m
public abbrev PayloadB := B.Ib → Fin B.m
public abbrev RailA := B.Ia → Fin B.U
public abbrev RailB := B.Ib → Fin B.U
public noncomputable def probe (pad : B.Pad) (i : B.Island) (k : B.Slot) (z : B.Label) :
    B.I i → ZMod B.n :=
  z.1 ᵥ* (B.T i k).map (fun a => (a : ZMod B.n)) + pad i z.2
public noncomputable def reads (pad : B.Pad) (i : B.Island) (k : B.Slot) (z : B.Sig) : B.Reads i :=
  fun x => B.probe pad i k (z x)
public def Reference (pad : B.Pad) : Prop :=
  ∃ t > 0, ∀ k : B.Slot, ∃ e : B.Sig ≃ ((i : B.Island) → B.Reads i) × Fin t,
    ∀ z i, (e z).1 i = B.reads pad i k z
theorem nonempty_ib : Nonempty B.Ib :=
  ⟨⟨0, Classical.choice inferInstance⟩⟩
end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Valid ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe.Board
variable (B : Board)
public def payloadA : ℝ := logCard B.PayloadA
public def payloadB : ℝ := logCard B.PayloadB
public def N : ℝ := B.payloadA + B.payloadB
public def Masked (pad : B.Pad) : Prop :=
  ∃ C : Braid.Mask B.n B.Sig B.Slot, C.Valid B.s B.payloadA B.N ∧
    (∀ k z z', C.front k z = C.front k z' →
      B.reads pad none k z = B.reads pad none k z') ∧
    (∀ i k z z', C.back z = C.back z' →
      B.reads pad (some i) k z = B.reads pad (some i) k z')
public structure Valid : Prop where
  s_low : 2 ≤ B.s
  b_low : B.s ^ 100000000 ≤ B.b
  L_eq : B.L = B.s ^ 100000000
  r_eq : B.r = 2 * B.b ^ 10000
  c_eq : B.c = B.b ^ 500
  stride_low : 10 ^ 1000 ≤ B.stride
  stride_high : B.stride ≤ B.b
  ib_le : B.ib ≤ B.s
  n_low : (B.b : ℝ) ^ 100 ≤ Real.log B.n
  n_high : Real.log B.n ≤ (B.b : ℝ) ^ 101
  m_dvd : B.m ∣ B.n
  m_low : 2 ≤ B.m
  m_lt_U : B.m < B.U
  U_lt_n : B.U < B.n
  m_gap : Real.log B.n - Real.log B.m ≤ (B.b : ℝ) ^ 60
  U_gap : (B.b : ℝ) ^ 50 ≤ Real.log B.n - Real.log B.U
  m_U_gap : (B.b : ℝ) ^ 50 ≤ Real.log B.U - Real.log B.m
  card_W : Nat.card B.W ≤ B.b
  card_M : Nat.card B.M ≤ B.b
  card_I (i : B.Island) : Nat.card (B.I i) ≤ B.b
  T_le (i k w j) : |(B.T i k w j : ℝ)| ≤ Real.exp B.b
  N_pos : 0 < B.N
  N_s : (B.s : ℝ) ^ 100000000 ≤ B.N
  N_low : (B.r : ℝ) * B.c * (B.b : ℝ) ^ 99 ≤ B.N
  N_high : B.N ≤ (B.b : ℝ) ^ 10610
  log_N : Real.log B.N ≤ Real.log B.n / (B.s : ℝ) ^ 30
  logCard_sig : logCard B.Sig ≤ B.N * (1 + (B.s : ℝ) ^ (-30 : ℤ))
  U_tiny : ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * B.U / B.n ≤
    (B.s : ℝ) ^ (-3000000 : ℤ)
  m_tiny : ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * B.m / B.U ≤
    (B.s : ℝ) ^ (-100 : ℤ)
  log_U : Real.log B.U ≤ 2 * Real.log B.m
end OAI.NumberTheory.Transcendence.Exponential.Probe.Board
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open MatrixApprox
section
variable {S : Type*} [Fintype S] [d : DecidableEq S]
public def flat (β : ℂ) (w : S → ℕ) (l : ℕ) : Coord S S ℂ where
  mat := Matrix.diagonal fun i => (Complex.exp β ^ l) ^ w i
  inv := Matrix.diagonal fun i => ((Complex.exp β ^ l) ^ w i)⁻¹
  mat_inv := by
    intro d'
    have hd : d' = d := Subsingleton.elim _ _
    subst d'
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, Complex.exp_ne_zero]
  inv_mat := by
    intro d'
    have hd : d' = d := Subsingleton.elim _ _
    subst d'
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, Complex.exp_ne_zero]
end
variable {B : Probe.Board}
public def colPhase (κ : (ZMod B.n)ˣ) (i : B.Island) (c : B.Col)
    (x : B.Arg i) (r : B.Reads i) : ℂ :=
  ZMod.stdAddChar
    (κ.val * ∑ a : B.Row, ∑ j : B.I i, ((x (a,c) j).val : ZMod B.n) * r (a,c) j)
public structure Columns (B : Probe.Board) where
  S : Type
  [finS : Fintype S]
  [decS : DecidableEq S]
  [neS : Nonempty S]
  wt : S → ℕ
  raw : (i : B.Island) → B.Slot → B.Col → B.Arg i → Matrix S S qbar
  Aux : Type
  Spine : Type
  [finAux : Fintype Aux]
  [finSpine : Fintype Spine]
  [decAux : DecidableEq Aux]
  [decSpine : DecidableEq Spine]
  [neAux : Nonempty Aux]
  [neSpine : Nonempty Spine]
namespace Columns
public noncomputable instance _inst_4d69_finS_1 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → Fintype.{0} self.S := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.finS
public noncomputable instance _inst_4d69_decS_2 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → DecidableEq.{1} self.S := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.decS
public noncomputable instance _inst_4d69_neS_3 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B), Nonempty.{1} self.S := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.neS
public noncomputable instance _inst_4d69_finAux_4 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → Fintype.{0} self.Aux := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.finAux
public noncomputable instance _inst_4d69_finSpine_5 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → Fintype.{0} self.Spine := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.finSpine
public noncomputable instance _inst_4d69_decAux_6 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → DecidableEq.{1} self.Aux := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.decAux
public noncomputable instance _inst_4d69_decSpine_7 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → DecidableEq.{1} self.Spine := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.decSpine
public noncomputable instance _inst_4d69_neAux_8 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B), Nonempty.{1} self.Aux := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.neAux
public noncomputable instance _inst_4d69_neSpine_9 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B), Nonempty.{1} self.Spine := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.neSpine
variable (C : Columns B)
public abbrev Labels := B.Sig × C.Aux × C.Spine
public abbrev Basis := Coord C.Labels C.S ℂ
public def gauge (β : ℂ) (G : C.Basis) (l : ℕ) : C.Basis :=
  G.comp (flat β C.wt l)
public def express (β : ℂ) (G : C.Basis) (i : B.Island) (k : B.Slot)
    (A : Matrix C.S C.S ℂ) : Matrix C.Labels C.Labels ℂ :=
  let g := C.gauge β G (B.pos i k)
  g.change g A
public def ideal (pad : B.Pad) (κ : (ZMod B.n)ˣ) (i : B.Island) (k : B.Slot)
    (c : B.Col) (x : B.Arg i) : Matrix C.Labels C.Labels ℂ :=
  Matrix.diagonal (fun z => colPhase κ i c x (B.reads pad i k z.1))
public def rankBudget : ℝ := Fintype.card C.S / (B.b : ℝ)^600
public def Reference (β : qbar) (D : ℝ) : Prop :=
  ∃ (pad : B.Pad) (κ : (ZMod B.n)ˣ) (G : C.Basis),
    B.Reference pad ∧ G.Small (D / (B.b : ℝ)^600) ∧
    ∀ i k c x, Near C.rankBudget (-(D ^ (0.99 : ℝ)))
      (C.express β G i k ((C.raw i k c x).map (fun a => (a : ℂ))))
      (C.ideal pad κ i k c x)
public def Saving (β : qbar) (D : ℝ) (σ : GQ) : Prop :=
  σ β = β ∧
  (∀ i k c x, MatSmall (D / (B.b : ℝ)^600)
    ((C.raw i k c x).map (fun a => (σ a : ℂ)))) ∧
  ∃ (pad : B.Pad) (G : C.Basis),
    B.Masked pad ∧ G.Small (D / (B.b : ℝ)^600) ∧
    ∀ i k c, ∃ clean : B.Arg i → Matrix C.Labels C.Labels ℂ,
      Braid.Ported (fun _ => ()) (fun _ => B.reads pad i k) ((B.b : ℝ)^2000) clean ∧
      ∀ x, Near C.rankBudget (-((B.b : ℝ)^1000 * D))
        (C.express β G i k ((C.raw i k c x).map (fun a => (σ a : ℂ))))
        (clean x)
public structure Valid (β : qbar) (wtMax : ℕ) (D : ℝ) : Prop where
  wt_le : ∀ j, C.wt j ≤ wtMax
  size : logCard C.S ≤ D ^ (0.00001 : ℝ)
  aux_size : logCard C.Aux ≤ B.r * (B.b : ℝ)^200
  height : ∀ i k c, Arith.affineHeight
    (fun z : B.Arg i × C.S × C.S => C.raw i k c z.1 z.2.1 z.2.2) ≤ D / (B.b : ℝ)^600
  reference : C.Reference β D
  saving : Arith.Often (1 / (B.s : ℝ)) (C.Saving β D)
end Columns
open Filter
public def NoColumn : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ B : Probe.Board, s = B.s → B.Valid →
    ∀ (β : qbar) (wtMax : ℕ), ∀ᶠ D : ℝ in atTop, ∀ C : Columns B,
      ¬ C.Valid β wtMax D
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient ===
section
namespace MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q := by
  simp [coeff]
@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]
theorem coeff_X_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ) :
    coeff m (X i : MvPolynomial σ R) = if Finsupp.single i 1 = m then 1 else 0 :=
  coeff_X i m
@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a
theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m
theorem coeff_smul_apply {S : Type*} [SMulZeroClass S R]
    (m : σ →₀ ℕ) (a : S) (p : MvPolynomial σ R) :
    coeff m (a • p) = a • coeff m p :=
  coeff_smul m a p
theorem coeff_neg_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p : MvPolynomial σ T) : coeff m (-p) = -coeff m p :=
  coeff_neg σ m p
theorem coeff_sub_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p q : MvPolynomial σ T) : coeff m (p - q) = coeff m p - coeff m q := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, ← sub_eq_add_neg]
theorem coeff_one_apply [DecidableEq σ] (m : σ →₀ ℕ) :
    coeff m (1 : MvPolynomial σ R) = if 0 = m then 1 else 0 :=
  coeff_one m
theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m
theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m
theorem coeff_C_apply [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
  coeff m (C a : MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a
theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p
theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p
end MvPolynomial
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
public structure Mon (σ : Type*) (d : ℕ) where
  val : σ →₀ ℕ
  le : val.degree ≤ d
theorem _root_.OAI.NumberTheory.Transcendence.PolyAction.Mon.ext.{_su0} {σ : Type _su0} {d : ℕ} {x y : OAI.NumberTheory.Transcendence.PolyAction.Mon.{_su0} σ d} : Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.PolyAction.Mon.val.{_su0} x) (OAI.NumberTheory.Transcendence.PolyAction.Mon.val.{_su0} y) → Eq.{_su0 + 1} x y := by cases x; cases y; intros; simp_all
variable {σ τ : Type*} {d : ℕ}
namespace Mon
public instance : Zero (Mon σ d) := ⟨⟨0, by simp⟩⟩
@[simp] lemma val_zero : (0 : Mon σ d).val = 0 := rfl
theorem val_injective : Function.Injective (@val σ d) := fun _ _ => Mon.ext
public def equivSubtype : Mon σ d ≃ {v : σ →₀ ℕ | v.degree ≤ d} where
  toFun m := ⟨m.val, m.le⟩
  invFun v := ⟨v.val, v.property⟩
public instance [Finite σ] : Fintype (Mon σ d) :=
  letI := (Finsupp.finite_of_degree_le (σ := σ) d).fintype
  Fintype.ofEquiv _ equivSubtype.symm
public instance [DecidableEq σ] : DecidableEq (Mon σ d) :=
  val_injective.decidableEq
public instance : Inhabited (Mon σ d) := ⟨0⟩
theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le
theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h; apply Mon.ext; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf
end Mon
public def evalVec {R : Type*} [CommMonoid R] (d : ℕ) (x : σ → R) : Mon σ d → R :=
  fun m => m.val.prod (fun i n => x i ^ n)
open MvPolynomial
variable {R : Type*} [CommSemiring R]
public def subMat {I J : Type*} (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    (f : τ → MvPolynomial σ R) : Matrix I J R :=
  .of fun i j => coeff (inp j) ((out i).prod fun k n => f k ^ n)
variable [Fintype σ]
public def affine (M : Matrix τ σ R) (b : τ → R) (i : τ) : MvPolynomial σ R :=
  (∑ j, C (M i j) * X j) + C (b i)
public def affMat (d : ℕ) (M : Matrix τ σ R) (b : τ → R) : Matrix (Mon τ d) (Mon σ d) R :=
  subMat Mon.val Mon.val (affine M b)
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Probe Drive PolyAction Arith Filter
open scoped Matrix
public structure Seed (B : Board) where
  F : IntermediateField ℚ ℂ
  K : IntermediateField ℚ ℂ
  [nfF : NumberField F]
  [nfK : NumberField K]
  α : Scale
  β : qbar
  ι : Type
  [dec : DecidableEq ι]
  [fin : Fintype ι]
  V : Vertex F ι
  d : ℕ
  x : ι → ℤ
  M : (i : B.Island) → B.I i → Matrix (B.I i) (Mon ι d) ℤ
  ev : B.W → ℂ
  u : (i : B.Island) → B.Slot → B.I i → Mon ι d → ℂ
  β_mem : (β : ℂ) ∈ K
  decks : ∃ c ≤ B.b, V.HasDecks False 1 c
  card_ι : Nat.card ι ≤ B.b
  card_Mon : Nat.card (Mon ι d) ≤ B.b
  d_le : d ≤ B.b
  x_le (t) : (x t).natAbs ≤ B.b
  M_le (i j a m) : |(M i j a m : ℝ)| ≤ Real.exp B.b
  ev_indep : LinearIndependent ℚ ev
  u_light (i k j m) :
    ∃ v, α.Light v ∧ α.Rep v (u i k j m) ∧ ∀ᶠ r in α.ultra, v r ∈ K
  law (i k j) :
    (α.ι (Complex.exp β)) ^ B.pos i k •
        (u i k j ᵥ* affMat d (V.P.val.map α.ι) 0) =
      (ev ᵥ* (B.T i k).map (Int.castRingHom ℂ)) ᵥ* (M i j).map (Int.castRingHom ℂ)
namespace Seed
public noncomputable instance _inst_8f3b_dec_1 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Seed B) → DecidableEq.{1} self.ι := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Seed.dec
public noncomputable instance _inst_8f3b_fin_2 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Seed B) → Fintype.{0} self.ι := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Seed.fin
public noncomputable instance _inst_8f3b_nfF_3 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Seed B), NumberField.{0} ↥self.F := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Seed.nfF
public noncomputable instance _inst_8f3b_nfK_4 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Seed B), NumberField.{0} ↥self.K := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Seed.nfK
variable {B : Board} (S : Seed B)
public def Activates {n : ℕ} (κ : (ZMod n)ˣ) : Prop :=
  ∀ i j, (S.M i j).map (Int.castRingHom (ZMod n)) *ᵥ
      evalVec S.d (fun t => (S.x t : ZMod n)) =
    Pi.single j (κ : ZMod n)
public def Rel {n : ℕ} [NeZero n] (σ : GK S.F) (τ : (ZMod n)ˣ) (i : B.Island)
    (a a' : B.I i → ZMod n) : Prop :=
  ∀ j,
    (a ᵥ* (S.M i j).map (Int.castRingHom (ZMod n))) ᵥ*
        affMat S.d (S.V.galMod n σ)⁻¹.val 0 =
      (τ : ZMod n) • (a' ᵥ* (S.M i j).map (Int.castRingHom (ZMod n)))
public def Saves (pad : B.Pad) : Prop :=
  Often (B.s : ℝ)⁻¹ fun σ =>
    σ ∈ GK S.K ∧ ∃ h : σ ∈ GK S.F, ∃ (pad' : B.Pad) (τ : (ZMod B.n)ˣ),
      B.Masked pad' ∧ ∀ i t, S.Rel ⟨σ, h⟩ τ i (pad i t) (pad' i t)
end Seed
public def NoLift : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ B : Board, B.s = s → B.Valid →
    ∀ (S : Seed B) (κ : (ZMod B.n)ˣ), S.Activates κ →
      ∀ pad, B.Reference pad → S.Saves pad → False
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Packet ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe.Board
open scoped Matrix
variable (B : Board)
public def push {q : ℕ} (i : B.Island) (k : B.Slot) (v : B.W → ZMod q) : B.I i → ZMod q :=
  v ᵥ* (B.T i k).map (fun a => (a : ZMod q))
public def InF {q : ℕ} (F : Finset B.W) (k : B.Slot) (u : B.I none → ZMod q) : Prop :=
  ∃ v : B.W → ZMod q, (∀ w, w ∉ F → v w = 0) ∧ B.push none k v = u
public structure Packet (q : ℕ) (Γ : Type) [One Γ] where
  F : Finset B.W
  d : Γ → B.M → B.I none → ZMod q
  b : Γ → B.M → B.I none → ZMod q
  surj_A (k) (r : B.I none → ZMod q) : ∃ v, B.push none k v = r
  surj_B (k) (r : (i : Fin B.ib) → B.I (some i) → ZMod q) :
    ∃ v, ∀ i, B.push (some i) k v = r i
  zero_B (k) (v : B.W → ZMod q) : (∀ w, w ∉ F → v w = 0) → ∀ i, B.push (some i) k v = 0
  fill_A (k) (r : B.I none → ZMod q) :
    ∃ t : B.M → ZMod q, B.InF F k (r - ∑ x, t x • d 1 x)
  absorbed_A (k x) : B.InF F k (b 1 x)
public def Packet.Good {B : Board} {q : ℕ} {Γ : Type} [One Γ] (P : B.Packet q Γ)
    (σ : Γ) (x : B.M) : Prop :=
  ∃ a : ZMod q, ∀ k, B.InF P.F k (P.d σ x + a • P.b σ x)
public structure Model (C e d d' : ℕ) : Prop where
  e_pos : 0 < e
  e_le : e ≤ C
  d_le : d ≤ d'
  d_gap : (d' - d) * B.s ^ 100 ≤ d
  b_low : B.s ^ 100000000 ≤ B.b
  b_high : B.b ≤ B.s ^ C
  L_eq : B.L = B.s ^ 100000000
  stride_low : 10 ^ 1000 ≤ B.stride
  stride_high : B.stride ≤ B.b
  ib_eq : B.ib = 2 * e
  card_M : Nat.card B.M = d
  card_W : Nat.card B.W = (2 * e ^ 2 + e) * d'
  card_A : Nat.card (B.I none) = (e + 1) * d
  card_B (i) : Nat.card (B.I (some i)) = e * d
  width : Nat.card B.W ≤ B.b
  T_le (i k w j) : |(B.T i k w j : ℝ)| ≤ Real.exp B.b
end OAI.NumberTheory.Transcendence.Exponential.Probe.Board
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Filter Arith
public def Admits {B : Board} (S : Lift.Seed B) (Γ : Subgroup GQ) (hF : Γ ≤ GK S.F)
    (q : ℕ) [NeZero q] (C f : ℕ) : Prop :=
  (∃ κ : (ZMod q)ˣ, S.Activates κ) ∧
  ∃ P : B.Packet q Γ, P.F.card = f ∧
    (∀ x, Often (C : ℝ)⁻¹ fun σ => ∃ h : σ ∈ Γ, P.Good ⟨σ, h⟩ x) ∧
    ∀ σ : Γ, ∃ τ : (ZMod q)ˣ, ∀ x,
      S.Rel ⟨σ.1, hF σ.2⟩ τ none (P.d 1 x) (P.d σ x) ∧
      S.Rel ⟨σ.1, hF σ.2⟩ τ none (P.b 1 x) (P.b σ x)
public def NoPacket : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (C : ℕ),
    ∃ᶠ s : ℕ in atTop,
      ∀ (B : Board), B.s = s → ∀ e d d', B.Model C e d d' →
      ∀ (S : Lift.Seed B) (Γ : Subgroup GQ) (hF : Γ ≤ GK S.F), Γ ≤ GK S.K →
      (∀ p : Nat.Primes, Real.log (p : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) →
        (E →+* ℚ_[p]) → Admits S Γ hF p C (e * d')) → False
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Local ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Function
public def Shiftable {X Y : Type*} [Add Y] (f : X → Y) : Prop :=
  ∀ y, ∃ e : Equiv.Perm X, ∀ x, f (e x) = f x + y
namespace Board
section
variable (B : Board)
public abbrev Tag (q : ℕ) := (B.W → ZMod q) × (B.M → ZMod q)
public def pL (q : ℕ) (k : B.Slot) (i : B.Island) :
    (B.W → ZMod q) →ₗ[ZMod q] (B.I i → ZMod q) :=
  Matrix.vecMulLinear ((B.T i k).map (fun a => (a : ZMod q)))
end
namespace Packet
variable {B : Board} {q : ℕ} {Γ : Type} [One Γ] (P : B.Packet q Γ)
public def tooth (σ : Γ) (x : B.M) (r : ZMod q) : B.I none → ZMod q :=
  r • P.d σ x + r ^ 2 • P.b σ x
public def foam (σ : Γ) (i : B.Island) (t : B.M → ZMod q) : B.I i → ZMod q :=
  Option.rec (motive := fun j => B.I j → ZMod q)
    (∑ x, P.tooth σ x (t x)) (fun _ => 0) i
public def tests (σ : Γ) (k : B.Slot) (z : B.Tag q) (i : B.Island) :
    B.I i → ZMod q :=
  B.push i k z.1 + P.foam σ i z.2
public def fRows : Submodule (ZMod q) (B.W → ZMod q) :=
  Submodule.pi {w | w ∉ P.F} (fun _ => ⊥)
public def imageF (k : B.Slot) := P.fRows.map (B.pL q k none)
theorem inF {k} {r : B.I none → ZMod q} (h : B.InF P.F k r) : r ∈ P.imageF k :=
  h
public def lin : (B.M → ZMod q) →ₗ[ZMod q] (B.I none → ZMod q) where
  toFun t := ∑ x, t x • P.d 1 x
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp only [RingHom.id_apply, Pi.smul_apply, smul_assoc, Finset.smul_sum]
theorem foam_mod (k) (t : B.M → ZMod q) :
    P.foam 1 none t - P.lin t ∈ P.imageF k := by
  change (∑ x, (t x • P.d 1 x + _)) - ∑ x, t x • P.d 1 x ∈ _
  rw [Finset.sum_add_distrib, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (P.inF (P.absorbed_A k x))
theorem tests_shiftable (k : B.Slot) : Shiftable (P.tests 1 k) := by
  intro y
  obtain ⟨w, hw⟩ := P.surj_B k (fun i => y (some i))
  let r := y none - B.pL q k none w
  obtain ⟨t, ht⟩ := P.fill_A k r
  have ht' : r - P.lin t ∈ P.imageF k := P.inF ht
  have corr (s) : r + P.foam 1 none s - P.foam 1 none (s+t) ∈ P.imageF k := by
    convert (P.imageF k).sub_mem ((P.imageF k).add_mem ht' (P.foam_mod k s))
      (P.foam_mod k (s+t)) using 1
    rw [map_add]
    abel
  choose v hv hc using corr
  refine ⟨{
    toFun z := (z.1 + (w + v z.2), z.2+t)
    invFun z := (z.1 - (w + v (z.2-t)), z.2-t)
    left_inv _ := by simp
    right_inv _ := by simp
  }, ?_⟩
  rintro ⟨a,s⟩
  funext i
  change B.pL q k i (a + (w + v s)) + P.foam 1 i (s+t) =
    B.pL q k i a + P.foam 1 i s + y i
  rw [map_add, map_add]
  cases i with
  | none =>
    rw [hc]
    unfold r
    abel
  | some i =>
    have hc₁ : B.pL q k (some i) w = _ := hw i
    have hc₂ : B.pL q k (some i) (v s) = 0 := P.zero_B k _ (hv s) i
    rw [hc₁, hc₂]
    simp only [foam, add_zero]
section linear
open Submodule
open Module (finrank)
variable {K V A I : Type*} [Field K] [Finite K] [Fintype I]
  [AddCommGroup V] [Module K V] [Finite V]
  [AddCommGroup A] [Module K A] [Finite A]
theorem avoid (p : I → Submodule K V) (hp : ∀ i, p i ≠ ⊤) (hK : Nat.card I < Nat.card K) :
    ∃ v : V, ∀ i, v ∉ p i := by
  by_contra! h
  have low : Nat.card V ≤ Nat.card ((i : I) × p i) := by
    apply Nat.card_le_card_of_surjective (fun x => x.2.1)
    intro v
    obtain ⟨i, hi⟩ := h v
    exact ⟨⟨i, v, hi⟩, rfl⟩
  rw [Nat.card_sigma] at low
  exact lt_irrefl _ (calc
    Nat.card V * Nat.card K ≤ ∑ i, Nat.card (p i) * Nat.card K := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ low
    _ ≤ ∑ _ : I, Nat.card V := Finset.sum_le_sum fun i _ => by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := p i),
        Module.natCard_eq_pow_finrank (K := K) (V := V), ← pow_succ]
      exact Nat.pow_le_pow_right Nat.card_pos (finrank_lt (hp i))
    _ = Nat.card V * Nat.card I := by simp [Nat.card_eq_fintype_card, mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left hK Nat.card_pos)
theorem grow [Nonempty I]
    (g : I → V →ₗ[K] A) (hg : ∀ i, Surjective (g i)) (hK : Nat.card I < Nat.card K)
    (F : Submodule K V) (m : ℕ) (hV : finrank K F + m ≤ finrank K V)
    (hA : ∀ i, finrank K A ≤ finrank K (F.map (g i)) + m) :
    ∃ D ≥ F, finrank K D = finrank K F + m ∧ ∀ i, D.map (g i) = ⊤ := by
  classical
  induction m generalizing F with
  | zero =>
    exact ⟨F, le_rfl, rfl, fun i =>
      eq_top_of_finrank_eq ((finrank_le _).antisymm (hA i))⟩
  | succ m ih =>
    have hF : F ≠ ⊤ := by intro e; rw [e, finrank_top] at hV; omega
    let p i := if F.map (g i) = ⊤ then F else (F.map (g i)).comap (g i)
    have hp i : p i ≠ ⊤ := by
      unfold p; split
      · exact hF
      · rename_i e
        intro h
        apply e
        have t := map_comap_eq_of_surjective (hg i) (F.map (g i))
        rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr (hg i)] at t
        exact t.symm
    obtain ⟨v, hv⟩ := avoid p hp hK
    have hvF : v ∉ F := by
      obtain ⟨i⟩ := ‹Nonempty I›
      have hFi : F ≤ p i := by
        unfold p; split
        · exact le_rfl
        · exact map_le_iff_le_comap.mp le_rfl
      exact fun h => hv i (hFi h)
    have hdim : finrank K ↥(F ⊔ K ∙ v) + m = finrank K F + (m+1) := by
      rw [finrank_sup_span_singleton hvF]; omega
    have hu i : finrank K A ≤ finrank K ((F ⊔ K ∙ v).map (g i)) + m := by
      rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
      by_cases e : F.map (g i) = ⊤
      · rw [e, top_sup_eq, finrank_top]
        exact Nat.le_add_right _ _
      · have h := hv i
        rw [show p i = _ from if_neg e] at h
        have h' : g i v ∉ F.map (g i) := h
        rw [finrank_sup_span_singleton h']
        specialize hA i
        omega
    obtain ⟨D, hD, hd, h⟩ := ih _ (hdim.trans_le hV) hu
    exact ⟨D, le_trans le_sup_left hD, hd.trans hdim, h⟩
omit [Finite K] in
theorem splitFlag (F D : Submodule K V) (h : F ≤ D)
    (e f : ℕ) (hf : finrank K F = f) (hd : finrank K D = finrank K F + e) :
    ∃ (R : Submodule K V) (l : (R × (Fin e → K) × (Fin f → K)) ≃ₗ[K] V),
      (∀ v ∈ D, ∃ a b, l (0,a,b) = v) ∧
      (∀ v, v ∈ F ↔ ∃ b, l (0,0,b) = v) := by
  let F' := F.comap D.subtype
  have hf' : finrank K F' = f := (comapSubtypeEquivOfLe h).finrank_eq.trans hf
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl F'
  have he : finrank K E = e := by
    have := finrank_add_eq_of_isCompl hE
    omega
  obtain ⟨R, hR⟩ := Submodule.exists_isCompl D
  let r : (Fin e → K) ≃ₗ[K] E := .ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, he])
  let s : (Fin f → K) ≃ₗ[K] F' := .ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, hf'])
  let t := (r.prodCongr s).trans (prodEquivOfIsCompl E F' hE.symm)
  let l := ((LinearEquiv.refl K R).prodCongr t).trans (prodEquivOfIsCompl R D hR.symm)
  have lt a b : l (0,a,b) = (t (a,b) : V) := zero_add _
  have ts b : t (0,b) = (s b : D) := by
    change (r 0 : D) + (s b : D) = _
    rw [map_zero, coe_zero, zero_add]
  refine ⟨R, l, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨a,b⟩, heq⟩ := t.surjective ⟨v,hv⟩
    exact ⟨a, b, by rw [lt, heq]⟩
  · intro v; constructor
    · intro hv
      obtain ⟨b, heq⟩ := s.surjective ⟨⟨v,h hv⟩, hv⟩
      exact ⟨b, by rw [lt, ts, heq]⟩
    · rintro ⟨b,rfl⟩
      rw [lt, ts]
      exact (s b).2
end linear
theorem rank_fRows [Fact q.Prime] : Module.finrank (ZMod q) P.fRows = P.F.card := by
  let e : P.fRows ≃ₗ[ZMod q] (P.F → ZMod q) := {
    toFun v x := v.1 x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    invFun a := ⟨fun w => if h : w ∈ P.F then a ⟨w,h⟩ else 0, by
      intro w hw
      exact dif_neg hw⟩
    left_inv v := by
      ext w
      by_cases h : w ∈ P.F
      · exact dif_pos h
      · exact (dif_neg h).trans (Eq.symm (v.2 w h))
    right_inv a := funext fun w => dif_pos w.2
  }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]
public abbrev Rack (q n : ℕ) := Fin n → ZMod q
open Module (finrank) in
theorem grow_F [Fact q.Prime] {e f : ℕ} (hq : B.L < q)
    (he : Nat.card B.M = e) (hf : P.F.card = f)
    (hV : f + e ≤ Nat.card B.W) :
    ∃ (R : Submodule (ZMod q) (B.W → ZMod q))
      (l : (R × Rack q e × Rack q f) ≃ₗ[ZMod q] (B.W → ZMod q)),
      (∀ k y, ∃ a b, B.pL q k none (l (0,a,b)) = y) ∧
      (∀ v, v ∈ P.fRows ↔ ∃ b, l (0,0,b) = v) := by
  have hq' : Nat.card B.Slot < Nat.card (ZMod q) := by rwa [Nat.card_fin, Nat.card_zmod]
  have hf' := P.rank_fRows.trans hf
  have hV' : finrank (ZMod q) P.fRows + e ≤ finrank (ZMod q) (B.W → ZMod q) := by
    rwa [hf', Module.finrank_pi, ← Nat.card_eq_fintype_card]
  have hA k : finrank (ZMod q) (B.I none → ZMod q) ≤
      finrank (ZMod q) (P.imageF k) + e := by
    have h : P.imageF k ⊔ P.lin.range = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨t,ht⟩ := P.fill_A k y
      exact Submodule.mem_sup.mpr
        ⟨y - P.lin t, P.inF ht, P.lin t, ⟨_,rfl⟩, sub_add_cancel ..⟩
    have hsum := (P.imageF k).finrank_sup_add_finrank_inf_eq P.lin.range
    rw [h, finrank_top] at hsum
    have hle := P.lin.finrank_range_le
    rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, he] at hle
    omega
  obtain ⟨D,hD,hd,hg⟩ := grow (fun k => B.pL q k none) P.surj_A hq' P.fRows e hV' hA
  obtain ⟨R,l,hl,hl'⟩ := splitFlag _ _ hD e f hf' hd
  refine ⟨R,l,fun k y => ?_,hl'⟩
  have : y ∈ D.map (B.pL q k none) := by rw [hg]; exact trivial
  obtain ⟨v,hv,rfl⟩ := this
  obtain ⟨a,b,rfl⟩ := hl v hv
  exact ⟨a,b,rfl⟩
open scoped Classical in
public def win (σ : Γ) (x : B.M) : ℝ := if P.Good σ x then 1 else 0
public structure SplitBit (σ : Γ) (x : B.M) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  dec : C → D → ZMod q
  surj (y) : ∃ c d, dec c d = y
  diff (c d d' k) :
    P.tooth σ x (dec c d) - P.tooth σ x (dec c d') ∈ P.imageF k
  cost : logCard C + logCard D ≤ logCard (ZMod q) + 2 / q
  hidden : logCard D = P.win σ x * Real.log 2
noncomputable local instance _linst_59a0_finC_1 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → {q : ℕ} → {Γ : Type} → [inst : One.{0} Γ] → {P : B.Packet q Γ} → {σ : Γ} → {x : B.M} → (self : P.SplitBit σ x) → Fintype.{0} self.C := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.SplitBit.finC
noncomputable local instance _linst_59a0_neC_2 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} {q : ℕ} {Γ : Type} [inst : One.{0} Γ] {P : B.Packet q Γ} {σ : Γ} {x : B.M} (self : P.SplitBit σ x), Nonempty.{1} self.C := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.SplitBit.neC
noncomputable local instance _linst_59a0_finD_3 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → {q : ℕ} → {Γ : Type} → [inst : One.{0} Γ] → {P : B.Packet q Γ} → {σ : Γ} → {x : B.M} → (self : P.SplitBit σ x) → Fintype.{0} self.D := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.SplitBit.finD
noncomputable local instance _linst_59a0_neD_4 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} {q : ℕ} {Γ : Type} [inst : One.{0} Γ] {P : B.Packet q Γ} {σ : Γ} {x : B.M} (self : P.SplitBit σ x), Nonempty.{1} self.D := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.SplitBit.neD
theorem tooth_transfer (σ : Γ) (x : B.M) (a r r' : ZMod q) (k : B.Slot)
    (ha : B.InF P.F k (P.d σ x + a • P.b σ x)) (hr : r = r' ∨ r+r' = a) :
    P.tooth σ x r - P.tooth σ x r' ∈ P.imageF k := by
  rcases hr with rfl | rfl
  · rw [sub_self]; exact Submodule.zero_mem _
  convert (P.imageF k).smul_mem (r - r') (P.inF ha) using 1
  rw [tooth, tooth, smul_add, smul_smul, mul_comm (r-r'), ← sq_sub_sq,
    sub_smul, sub_smul]
  abel
public def branch (b : ZMod q) (i : Fin (q/2+1)) (d : Bool) : ZMod q :=
  if d then b + i.val else b - i.val
theorem branch_surj [NeZero q] (b y : ZMod q) : ∃ i d, branch b i d = y := by
  by_cases h : (y-b).val < q/2+1
  · exact ⟨⟨_,h⟩, true, by simp [branch]⟩
  have : NeZero (y-b) := ⟨by intro e; simp [e] at h⟩
  have h' : (-(y-b)).val < q/2+1 := by rw [ZMod.val_neg_of_ne_zero]; omega
  exact ⟨⟨_,h'⟩, false, by simp [branch]⟩
theorem branch_cost [NeZero q] :
    logCard (Fin (q/2+1)) + logCard Bool ≤ logCard (ZMod q) + 2 / q := by
  rw [← logCard_prod, logCard_zmod, logCard_eq_log_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  calc
    _ ≤ Real.log (q+2) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show (q/2+1)*2 ≤ q+2 by omega)
    _ ≤ _ := by
      rw [← sub_le_iff_le_add', ← Real.log_div (by positivity) hq.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [add_div, div_self hq.ne', add_sub_cancel_left]
theorem branch_flip (b : ZMod q) (i : Fin (q/2+1)) (d d' : Bool) :
    branch b i d = branch b i d' ∨ branch b i d + branch b i d' = b+b := by
  cases d <;> cases d'
  · exact Or.inl rfl
  · right; change b - _ + (b + _) = _; abel
  · right; change b + _ + (b - _) = _; abel
  · exact Or.inl rfl
theorem splitBit [Fact q.Prime] (hq : 2 < q) (σ : Γ) (x : B.M) :
    Nonempty (P.SplitBit σ x) := by
  by_cases h : P.Good σ x
  · obtain ⟨a, ha⟩ := id h
    have : NeZero (2 : ZMod q) := ⟨by
      have := ZMod.val_natCast_of_lt hq
      rw [Nat.cast_ofNat] at this
      intro e
      simp [e] at this⟩
    exact ⟨{
      C := Fin (q/2+1)
      D := Bool
      dec := branch (a/2)
      surj := branch_surj _
      diff c d d' k := P.tooth_transfer _ _ a _ _ k (ha k) (by
        exact (branch_flip (a/2) c d d').imp_right fun ht => ht.trans (add_halves a))
      cost := branch_cost
      hidden := by rw [win, if_pos h, logCard_eq_log_fintype_card]; simp
    }⟩
  · exact ⟨{
      C := ZMod q
      D := Unit
      dec c _ := c
      surj y := ⟨y, (), rfl⟩
      diff _ _ _ _ := by rw [sub_self]; exact Submodule.zero_mem _
      cost := by rw [logCard_unit]; gcongr; positivity
      hidden := by rw [win, if_neg h, zero_mul, logCard_unit]
    }⟩
public structure Codec (e f : ℕ) (σ : Γ) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  c : B.Tag q → C
  d : B.Tag q → D
  E : B.Tag q → Rack q e
  F : B.Tag q → Rack q f
  μ : B.Slot → C → Rack q e
  ν : B.Slot → C → D → Rack q f
  inj {z z'} : c z = c z' → d z = d z' → E z = E z' → F z = F z' → z = z'
  front (k z z') :
    E z + μ k (c z) = E z' + μ k (c z') →
    F z + ν k (c z) (d z) = F z' + ν k (c z') (d z') →
    P.tests σ k z none = P.tests σ k z' none
  back (i k z z') :
    c z = c z' → E z = E z' →
    P.tests σ k z (some i) = P.tests σ k z' (some i)
  cost :
    logCard C + logCard D + logCard (Rack q e) + logCard (Rack q f) ≤
      logCard (B.Tag q) + Nat.card B.M * (2 / q)
  hidden : logCard D = (∑ x, P.win σ x) * Real.log 2
public noncomputable instance _inst_59a0_finC_5 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → {q : ℕ} → {Γ : Type} → [inst : One.{0} Γ] → {P : B.Packet q Γ} → {e f : ℕ} → {σ : Γ} → (self : P.Codec e f σ) → Fintype.{0} self.C := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.Codec.finC
public noncomputable instance _inst_59a0_neC_6 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} {q : ℕ} {Γ : Type} [inst : One.{0} Γ] {P : B.Packet q Γ} {e f : ℕ} {σ : Γ} (self : P.Codec e f σ), Nonempty.{1} self.C := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.Codec.neC
public noncomputable instance _inst_59a0_finD_7 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → {q : ℕ} → {Γ : Type} → [inst : One.{0} Γ] → {P : B.Packet q Γ} → {e f : ℕ} → {σ : Γ} → (self : P.Codec e f σ) → Fintype.{0} self.D := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.Codec.finD
public noncomputable instance _inst_59a0_neD_8 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} {q : ℕ} {Γ : Type} [inst : One.{0} Γ] {P : B.Packet q Γ} {e f : ℕ} {σ : Γ} (self : P.Codec e f σ), Nonempty.{1} self.D := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.Codec.neD
theorem codec [Fact q.Prime] {e f : ℕ} (hq : max 2 B.L < q)
    (he : Nat.card B.M = e) (hf : P.F.card = f)
    (hV : f + e ≤ Nat.card B.W) (σ : Γ) :
    Nonempty (P.Codec e f σ) := by
  classical
  obtain ⟨R,l,hD,hF⟩ := P.grow_F (max_lt_iff.mp hq).2 he hf hV
  let L x := Classical.choice (P.splitBit (max_lt_iff.mp hq).1 σ x)
  let C' := (x : B.M) → (L x).C
  let C := R × C'
  let D := (x : B.M) → (L x).D
  choose code bit section_eq using fun x => (L x).surj
  let c (z : B.Tag q) : C := ((l.symm z.1).1, fun x => code x (z.2 x))
  let d (z : B.Tag q) : D := fun x => bit x (z.2 x)
  let E (z : B.Tag q) := (l.symm z.1).2.1
  let F (z : B.Tag q) := (l.symm z.1).2.2
  let dec (s : C) (t : D) := fun x => (L x).dec (s.2 x) (t x)
  have tag₁ z : l ((c z).1, E z, F z) = z.1 := l.apply_symm_apply _
  have tag₂ z : dec (c z) (d z) = z.2 := funext fun x => section_eq x _
  let base : D := Classical.ofNonempty
  have mask k (s : C) : ∃ a, ∀ t, ∃ b,
      B.pL q k none (l (-s.1,a,b)) = P.foam σ none (dec s t) := by
    obtain ⟨a,b₀,h₀⟩ := hD k (P.foam σ none (dec s base)
      - B.pL q k none (l (-s.1,0,0)))
    refine ⟨a, fun t => ?_⟩
    have hi : P.foam σ none (dec s t) - P.foam σ none (dec s base) ∈ P.imageF k := by
      simp only [foam, ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun x _ => (L x).diff _ _ _ k
    obtain ⟨v,hv,h₁⟩ := hi
    obtain ⟨b₁,rfl⟩ := (hF v).mp hv
    refine ⟨b₀ + b₁, ?_⟩
    have ht : (-s.1,a,b₀+b₁) = (-s.1,0,0) + (0,a,b₀) + (0,0,b₁) := by simp
    rw [ht, map_add, map_add, map_add, map_add, h₀, h₁]
    abel
  choose μ hμ using mask
  choose ν hν using hμ
  have front k z : P.tests σ k z none =
      B.pL q k none (l (0,E z + μ k (c z), F z + ν k (c z) (d z))) := by
    change B.pL q k none z.1 + P.foam σ none z.2 = _
    rw [← tag₁ z, ← tag₂ z, ← hν, ← map_add, ← map_add]
    simp
  refine ⟨{
    C := C
    D := D
    c := c
    d := d
    E := E
    F := F
    μ := μ
    ν := ν
    inj := by
      intro z z' hc hd hE hF'
      apply Prod.ext
      · rw [← tag₁ z, hc, hE, hF', tag₁]
      · rw [← tag₂ z, hc, hd, tag₂]
    front := fun k z z' ha hb => by rw [front, front, ha, hb]
    back := fun i k z z' hc hE => by
      have hf' : z.1 - z'.1 ∈ P.fRows := by
        rw [← tag₁ z, ← tag₁ z', hc, hE, ← map_sub, hF]
        exact ⟨F z - F z', by simp⟩
      have h : B.pL q k (some i) (z.1 - z'.1) = 0 := P.zero_B k _ hf' i
      change B.pL q k (some i) z.1 + 0 = B.pL q k (some i) z'.1 + 0
      rw [map_sub, sub_eq_zero] at h
      rw [h]
    cost := ?_
    hidden := by
      rw [logCard_pi, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => (L x).hidden
  }⟩
  have u : logCard C' + logCard D ≤ logCard (B.M → ZMod q) + Nat.card B.M * (2 / q) := by
    rw [logCard_pi, logCard_pi, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun x _ => (L x).cost).trans ?_
    simp [logCard_fun, Nat.card_eq_fintype_card]
  rw [logCard_prod, logCard_prod, ← logCard_congr l.toEquiv, logCard_prod, logCard_prod]
  linarith only [u]
end Packet
end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
variable {σ : Type*} {d : ℕ}
private lemma degree_opt (m : Option σ →₀ ℕ) : m.degree = m none + m.some.degree :=
  m.sum_option_index (fun _ x => x) (by intros; rfl) (by intros; rfl)
public def Mon.homogEquiv : Mon σ d ≃ {m : Option σ →₀ ℕ // m.degree = d} where
  toFun m := ⟨m.val.optionElim (d - m.val.degree), by
    rw [degree_opt, Finsupp.some_optionElim, Finsupp.optionElim_apply_none,
      Nat.sub_add_cancel m.le]⟩
  invFun m := ⟨m.val.some, by
    exact le_trans (Nat.le_add_left _ (m.val none))
      ((degree_opt m.val).symm.trans m.property).le⟩
  left_inv m := Mon.ext (Finsupp.some_optionElim _ _)
  right_inv m := Subtype.ext <| by
    change m.val.some.optionElim (d - m.val.some.degree) = m.val
    rw [show d - m.val.some.degree = m.val none by
          have := (degree_opt m.val).symm.trans m.property
          omega, Finsupp.optionElim_some]
@[simp] lemma Mon.homogEquiv_apply (m : Mon σ d) :
    (Mon.homogEquiv m).val = m.val.optionElim (d - m.val.degree) :=
  rfl
theorem Mon.card [Fintype σ] :
    Fintype.card (Mon σ d) = (d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [Fintype.card_congr (Mon.homogEquiv.trans (Sym.equivNatSum (Option σ) d).symm),
      Sym.card_sym_eq_choose, Fintype.card_option,
      show Fintype.card σ + 1 + d - 1 = d + Fintype.card σ by omega, Nat.choose_symm_add]
variable {R S : Type*}
section
variable [CommMonoid R] [CommMonoid S]
lemma map_evalVec {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (x : σ → R) (m : Mon σ d) :
    f (evalVec d x m) = evalVec d (fun i => f (x i)) m := by
  simp only [evalVec, map_finsuppProd, map_pow]
lemma evalVec_prod [Fintype σ] (x : σ → R) (m : Mon σ d) :
    evalVec d x m = ∏ i, x i ^ m.val i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
@[simp] lemma evalVec_apply_zero (x : σ → R) : evalVec d x 0 = 1 := by
  simp [evalVec]
lemma evalVec_smul (a : R) (x : σ → R) (m : Mon σ d) :
    evalVec d (a • x) m = a ^ m.val.degree * evalVec d x m := by
  simp only [evalVec, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
             Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
end
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
public def coeffVec (d : ℕ) : MvPolynomial σ R →ₗ[R] (Mon σ d → R) where
  toFun p m := coeff m.val p
  map_add' p q := by funext m; simp [coeff_add_apply]
  map_smul' a p := by funext m; simp
lemma coeffVec_apply (m : Mon σ d) (p : MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl
lemma coeffVec_ext {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm : m.degree ≤ d
  · exact congrFun h ⟨m, hm⟩
  · have H (r : MvPolynomial σ R) (hr : r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm
lemma coeffVec_map (f : R →+* S) (p : MvPolynomial σ R) :
    coeffVec d (map f p) = fun m => f (coeffVec d p m) := by
  funext m
  exact coeff_map_apply f p m.val
variable [Finite σ]
public def fromCoeffs : (Mon σ d → R) →ₗ[R] MvPolynomial σ R where
  toFun c := ∑ m, monomial m.val (c m)
  map_add' c b := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
lemma fromCoeffs_apply (c : Mon σ d → R) :
    fromCoeffs c = ∑ m, monomial m.val (c m) :=
  rfl
lemma totalDegree_fromCoeffs (c : Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le
@[simp] lemma coeffVec_fromCoeffs (c : Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply, fromCoeffs_apply, coeff_sum_apply, Mon.val_injective.eq_iff]
@[simp] lemma fromCoeffs_coeffVec {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)
lemma map_fromCoeffs (f : R →+* S) (c : Mon σ d → R) :
    map f (fromCoeffs c) = fromCoeffs (fun m => f (c m)) := by
  simp only [fromCoeffs_apply, map_sum, map_monomial]
lemma eval₂Hom_fromCoeffs (f : R →+* S) (x : σ → S) (c : Mon σ d → R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x := by
  simp only [fromCoeffs_apply, map_sum, eval₂Hom_monomial, dotProduct, evalVec]
lemma eval_fromCoeffs (x : σ → R) (c : Mon σ d → R) :
    eval x (fromCoeffs c) = c ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (.id R) x c
lemma aeval_fromCoeffs [Algebra R S] (x : σ → S) (c : Mon σ d → R) :
    aeval x (fromCoeffs c) = (fun m => algebraMap R S (c m)) ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (algebraMap R S) x c
lemma coeffVec_dotProduct (x : σ → R) {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    coeffVec d p ⬝ᵥ evalVec d x = eval x p := by
  rw [← eval_fromCoeffs, fromCoeffs_coeffVec hp]
lemma map_coeffVec_dotProduct (f : R →+* S) (x : σ → S)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    (fun m => f (coeffVec d p m)) ⬝ᵥ evalVec d x = eval₂Hom f x p := by
  rw [← eval₂Hom_fromCoeffs, fromCoeffs_coeffVec hp]
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support ===
section
section
namespace MvPolynomial
variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
lemma eq_of_mem_support_monomial {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)
lemma eq_zero_of_mem_support_C {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  eq_of_mem_support_monomial h
lemma eq_single_of_mem_support_X {i : σ} {e : σ →₀ ℕ}
    (h : e ∈ (X i : MvPolynomial σ R).support) : e = Finsupp.single i 1 :=
  eq_of_mem_support_monomial h
lemma mem_support_add {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p + q).support) : e ∈ p.support ∨ e ∈ q.support := by
  classical
  exact Finset.mem_union.mp (support_add h)
lemma mem_support_sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)
lemma mem_support_mul {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)
open scoped Pointwise in
lemma mem_support_prod {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∏ i ∈ s, p i).support) :
    ∃ d : ι → σ →₀ ℕ, (∀ i ∈ s, d i ∈ (p i).support) ∧ ∑ i ∈ s, d i = e := by
  classical
  have : e ∈ ∑ i ∈ s, ((p i).support : Set (σ →₀ ℕ)) := by
    induction s using Finset.induction_on generalizing e with
    | empty =>
      rw [Finset.sum_empty, Set.mem_zero]
      rw [Finset.prod_empty] at h
      exact eq_zero_of_mem_support_C (a := (1 : R)) h
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at h
      obtain ⟨d, hd, d', hd', rfl⟩ := mem_support_mul h
      rw [Finset.sum_insert hi]
      exact Set.add_mem_add hd (ih hd')
  obtain ⟨d, hd, hsum⟩ := (Set.mem_finsetSum ..).mp this
  exact ⟨d, fun _ => hd, hsum⟩
lemma mem_support_pow {p : MvPolynomial σ R} {n : ℕ} {e}
    (h : e ∈ (p ^ n).support) :
    ∃ d : Fin n → σ →₀ ℕ, (∀ i, d i ∈ p.support) ∧ ∑ i, d i = e := by
  rw [show p ^ n = ∏ _ : Fin n, p by simp] at h
  simpa using mem_support_prod h
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h
lemma mem_support_eval₂Hom_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {φ : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S}
    (hφ : ∀ a, ∀ e ∈ (φ a).support, r 0 e)
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support, r d e := by
  rw [p.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := mem_support_sum h
  refine ⟨d, hd, ?_⟩
  revert h
  clear hd h
  generalize coeff d p = a
  induction d using Finsupp.induction_single_one generalizing e with
  | zero =>
    rw [monomial_zero', eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
    intro h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)
lemma mem_support_bind₁_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, r d e :=
  mem_support_eval₂Hom_rel (φ := C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h
section Weight
variable {M : Type*} [AddCommMonoid M]
    (a : (σ →₀ ℕ) →+ M) (b : (τ →₀ ℕ) →+ M)
    {x : σ → MvPolynomial τ R}
    {p : MvPolynomial σ R} {e : τ →₀ ℕ}
lemma mem_support_bind₁_eq
    (hx : ∀ i, ∀ e ∈ (x i).support, b e = a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e = a d :=
  mem_support_bind₁_rel (fun d e => b e = a d) (by simp)
    (fun h h' => by rw [map_add, h, h', map_add]) hx h
lemma mem_support_bind₁_le [Preorder M] [IsOrderedAddMonoid M]
    (hx : ∀ i, ∀ e ∈ (x i).support, b e ≤ a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e ≤ a d :=
  mem_support_bind₁_rel (fun d e => b e ≤ a d) (by simp)
    (fun h h' => by rw [map_add, map_add]; exact add_le_add h h') hx h
end Weight
lemma totalDegree_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    p.totalDegree ≤ n ↔ ∀ d ∈ p.support, d.degree ≤ n :=
  Finset.sup_le_iff
lemma degree_le_totalDegree {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h
lemma totalDegree_bind₁_le {x : σ → MvPolynomial τ R} {n : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (bind₁ x p).totalDegree ≤ p.totalDegree * n := by
  refine totalDegree_le_iff.mpr fun e he => ?_
  obtain ⟨d, hd, hb⟩ := mem_support_bind₁_rel (fun d e => e.degree ≤ d.degree * n)
    (by simp) (fun h h' => by rw [map_add, map_add, add_mul]; exact add_le_add h h')
    (fun i _ h => by simpa using (degree_le_totalDegree h).trans (hx i)) he
  exact hb.trans (Nat.mul_le_mul_right n (degree_le_totalDegree hd))
lemma as_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : p = ∑ d ∈ s, monomial d (coeff d p) :=
  p.as_sum.trans <| Finset.sum_subset h fun d _ hd => by simp [notMem_support_iff.mp hd]
lemma _root_.Finsupp.card_le_of_apply_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : σ → ℕ}
    (h : ∀ d ∈ s, ∀ i, d i ≤ b i) : s.card ≤ ∏ i, (b i + 1) := by
  classical
  let f (d : s) (i : σ) : Fin (b i + 1) := ⟨d.val i, Nat.lt_succ_iff.mpr (h d d.property i)⟩
  have hf : Function.Injective f := by
    intro d e hde
    ext i
    exact congrArg Fin.val (congrFun hde i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf
lemma _root_.Finsupp.card_le_of_degree_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : ℕ}
    (h : ∀ d ∈ s, d.degree ≤ b) : s.card ≤ (b + 1) ^ Fintype.card σ := by
  simpa using Finsupp.card_le_of_apply_le (b := fun _ => b)
    (fun d hd i => (Finsupp.le_degree i d).trans (h d hd))
lemma card_support_le [Fintype σ] (p : MvPolynomial σ R) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ :=
  Finsupp.card_le_of_degree_le fun _ => degree_le_totalDegree
end MvPolynomial
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}
section
variable [CommMonoid R] [CommMonoid S]
public def monoEval (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun i n => x i ^ n)
lemma evalVec_eq (x : σ → R) (m : Mon σ d) : evalVec d x m = monoEval m.val x :=
  rfl
lemma monoEval_prod [Fintype σ] (m : σ →₀ ℕ) (x : σ → R) :
    monoEval m x = ∏ i, (x i) ^ m i :=
  Finsupp.prod_fintype m _ (fun _ => pow_zero _)
@[simp] lemma monoEval_zero (x : σ → R) : monoEval 0 x = 1 := by
  simp [monoEval]
lemma monoEval_add (m n : σ →₀ ℕ) (x : σ → R) :
    monoEval (m + n) x = monoEval m x * monoEval n x := by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp] lemma monoEval_single (i : σ) (n : ℕ) (x : σ → R) :
    monoEval (Finsupp.single i n) x = (x i) ^ n := by
  simp [monoEval]
lemma monoEval_mul (m : σ →₀ ℕ) (x y : σ → R) :
    monoEval m (x * y) = monoEval m x * monoEval m y := by
  simp [monoEval, mul_pow, Finsupp.prod, Finset.prod_mul_distrib]
lemma monoEval_mapDomain (f : σ → τ) (m : σ →₀ ℕ) (x : τ → R) :
    monoEval (Finsupp.mapDomain f m) x = monoEval m (x ∘ f) := by
  unfold monoEval
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma map_monoEval {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (m : σ →₀ ℕ) (x : σ → R) :
    f (monoEval m x) = monoEval m (fun i => f (x i)) := by
  simp [monoEval, map_finsuppProd]
end
open MvPolynomial
open scoped Matrix
variable [CommSemiring R] [CommSemiring S]
lemma monoEval_X (m : σ →₀ ℕ) :
    monoEval m X = monomial m (1 : R) := by
  rw [monomial_eq, map_one, one_mul, monoEval]
lemma bind₁_monomial_eq (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) (c : R) :
    bind₁ f (monomial m c) = C c * monoEval m f :=
  bind₁_monomial f m c
lemma bind₁_monomial_one (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) :
    bind₁ f (monomial m 1) = monoEval m f := by
  rw [bind₁_monomial_eq, map_one, one_mul]
lemma sum_monomial_coeff_on [Fintype I] (idx : I → σ →₀ ℕ)
    (hi : Function.Injective idx) (p : MvPolynomial σ R)
    (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ∑ i, monomial (idx i) (coeff (idx i) p) = p := by
  classical
  ext m
  by_cases hm : m ∈ Set.range idx
  · obtain ⟨i, rfl⟩ := hm
    simp [coeff_sum, coeff_monomial, hi.eq_iff]
  · have hne (i : I) : idx i ≠ m := fun h => hm ⟨i, h⟩
    have hz : coeff m p = 0 := notMem_support_iff.mp fun h => hm (hp _ h)
    simp [coeff_sum, coeff_monomial, hne, hz]
section subMat
variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)
lemma subMat_apply (i : I) (j : J) :
    subMat out inp f i j = coeff (inp j) (monoEval (out i) f) :=
  rfl
lemma map_subMat (φ : R →+* S) :
    (subMat out inp f).map φ = subMat out inp (fun i => map φ (f i)) := by
  ext i j
  rw [Matrix.map_apply, subMat_apply, ← coeff_map, map_monoEval, subMat_apply]
lemma subMat_X [DecidableEq J] (hi : Function.Injective inp) :
    subMat inp inp X = (1 : Matrix J J R) := by
  classical
  ext i j
  simp [subMat_apply, monoEval_X, coeff_monomial, hi.eq_iff, Matrix.one_apply]
public def ClosedOn : Prop :=
  ∀ i, ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp
lemma closedOn_X : ClosedOn (R := R) inp inp X := by
  classical
  intro i m hm
  rw [monoEval_X, mem_support_iff, coeff_monomial] at hm
  exact ⟨i, of_not_not fun h => hm (if_neg h)⟩
variable {out inp f}
lemma ClosedOn.map (h : ClosedOn out inp f) (φ : R →+* S) :
    ClosedOn out inp (fun i => map φ (f i)) := by
  intro i m hm
  rw [← map_monoEval] at hm
  exact h i m (support_map_subset _ _ hm)
lemma ClosedOn.bind (h : ClosedOn out inp f) {p : MvPolynomial τ R}
    (hp : ∀ m ∈ p.support, m ∈ Set.range out) :
    ∀ m ∈ (bind₁ f p).support, m ∈ Set.range inp := by
  intro m hm
  rw [p.as_sum, map_sum, mem_support_iff, coeff_sum] at hm
  obtain ⟨n, hn, hnm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨i, rfl⟩ := hp n hn
  rw [bind₁_monomial_eq, coeff_C_mul] at hnm
  exact h i m (mem_support_iff.mpr (right_ne_zero_of_mul hnm))
lemma ClosedOn.comp (h : ClosedOn out inp f) {inp' : K → υ →₀ ℕ}
    {g : σ → MvPolynomial υ R} (hg : ClosedOn inp inp' g) :
    ClosedOn out inp' (fun i => bind₁ g (f i)) := by
  intro i
  rw [← map_monoEval]
  exact hg.bind (h i)
lemma coeff_bind₁_of_support [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (f : τ → MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (bind₁ f p) = ∑ i, coeff (out i) p * coeff m (monoEval (out i) f) := by
  conv_lhs => rw [← sum_monomial_coeff_on out hi p hp]
  simp_rw [map_sum, coeff_sum, bind₁_monomial_eq, coeff_C_mul]
lemma coeff_vecMul_subMat [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R) :
    (fun i => coeff (out i) p) ᵥ* subMat out inp f =
      fun j => coeff (inp j) (bind₁ f p) := by
  funext j
  exact (coeff_bind₁_of_support hi hp f (inp j)).symm
variable [Fintype J]
lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)
lemma subMat_mul_apply_of_support (hi : Function.Injective inp) {i : I}
    (h : ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp)
    (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) (j : K) :
    (subMat out inp f * subMat inp inp' g) i j =
      subMat out inp' (fun k => bind₁ g (f k)) i j := by
  rw [subMat_apply, ← map_monoEval]
  exact (coeff_bind₁_of_support hi h g (inp' j)).symm
lemma subMat_mul_of_closed (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) :
    subMat out inp f * subMat inp inp' g = subMat out inp' (fun k => bind₁ g (f k)) := by
  ext i j
  exact subMat_mul_apply_of_support hi (h i) inp' g j
lemma map_subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (φ : R →+* S) (x : σ → S) :
    (subMat out inp f).map φ *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval₂Hom φ x (f k)) := by
  funext i
  rw [← map_monoEval, ← h.sum_monomial hi i, map_sum]
  simp_rw [eval₂Hom_monomial]
  rfl
lemma subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (x : σ → R) :
    subMat out inp f *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval x (f k)) :=
  map_subMat_mulVec_monoEval hi h (.id R) x
end subMat
section affine
variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)
lemma affine_eq :
    affine M b = M.map C *ᵥ X + C ∘ b :=
  rfl
lemma eval₂Hom_affine (φ : R →+* S) (x : σ → S) (i : τ) :
    eval₂Hom φ x (affine M b i) = (M.map φ *ᵥ x + φ ∘ b) i := by
  simp [affine, Matrix.mulVec, dotProduct]
lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i
lemma map_affine (φ : R →+* S) (i : τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i := by
  simp [affine]
lemma bind₁_affine (g : σ → MvPolynomial υ R) (i : τ) :
    bind₁ g (affine M b i) = (M.map C *ᵥ g) i + C (b i) :=
  eval₂Hom_affine M b C g i
lemma bind₁_affine_affine [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (i : τ) :
    bind₁ (affine N c) (affine M b i) =
      affine (M * N) (M *ᵥ c + b) i := by
  rw [bind₁_affine]
  simp [affine_eq, Matrix.mulVec_add, Matrix.map_mul, RingHom.map_mulVec,
    add_assoc]
lemma bind₁_affine_comp [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (p : MvPolynomial τ R) :
    bind₁ (affine N c) (bind₁ (affine M b) p) =
      bind₁ (affine (M * N) (M *ᵥ c + b)) p := by
  simp_rw [bind₁_bind₁, bind₁_affine_affine]
@[simp] lemma affine_one [DecidableEq σ] :
    affine (1 : Matrix σ σ R) 0 = X := by
  funext i
  simp [affine, Matrix.one_apply]
lemma affine_diagonal [DecidableEq σ] (a : σ → R) :
    affine (Matrix.diagonal a) 0 = (C ∘ a) * X := by
  funext i
  simp [affine, Matrix.diagonal_apply, apply_ite C]
lemma monoEval_affine_diagonal [DecidableEq σ] (a : σ → R) (m : σ →₀ ℕ) :
    monoEval m (affine (Matrix.diagonal a) 0) = monomial m (monoEval m a) := by
  rw [affine_diagonal, monoEval_mul, Function.comp_def, ← map_monoEval, monoEval_X,
    C_mul_monomial, mul_one]
@[simp] lemma coeff_zero_affine (i : τ) :
    coeff 0 (affine M b i) = b i := by
  classical
  simp [affine, coeff_add, coeff_sum, coeff_C_mul, coeff_X, coeff_C]
@[simp] lemma coeff_single_affine (i : τ) (j : σ) :
    coeff (Finsupp.single j 1) (affine M b i) = M i j := by
  classical
  have ne : 0 ≠ Finsupp.single j (1 : ℕ) := Ne.symm (by simp)
  simp [affine, coeff_add, coeff_sum, coeff_C_mul, coeff_X, coeff_C, ne,
    (Finsupp.single_left_injective (one_ne_zero (α := ℕ))).eq_iff]
lemma mem_support_affine (i : τ) (m : σ →₀ ℕ) :
    m ∈ (affine M b i).support ↔
      (∃ j, m = Finsupp.single j 1 ∧ M i j ≠ 0) ∨ (m = 0 ∧ b i ≠ 0) := by
  classical
  rw [mem_support_iff]
  change coeff m (affine M b i) ≠ 0 ↔ _
  constructor
  · intro h
    by_cases hz : 0 = m
    · subst m
      rw [coeff_zero_affine] at h
      exact .inr ⟨rfl, h⟩
    by_cases hs : ∃ j, Finsupp.single j 1 = m
    · obtain ⟨j, rfl⟩ := hs
      rw [coeff_single_affine] at h
      exact .inl ⟨j, rfl, h⟩
    push Not at hs
    simp [affine, coeff_add, coeff_sum, coeff_C_mul, coeff_X, coeff_C, hz, hs] at h
  · rintro (⟨j, rfl, hj⟩ | ⟨rfl, hb⟩)
    · rwa [coeff_single_affine]
    · rwa [coeff_zero_affine]
lemma totalDegree_affine_le (i : τ) :
    (affine M b i).totalDegree ≤ 1 := by
  refine totalDegree_le_iff.mpr fun m hm => ?_
  rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩ <;> simp
lemma totalDegree_bind₁_affine_le (p : MvPolynomial τ R) :
    (bind₁ (affine M b) p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_bind₁_le (totalDegree_affine_le M b) p
end affine
lemma totalDegree_monoEval_le {f : τ → MvPolynomial σ R}
    (hf : ∀ i, (f i).totalDegree ≤ d) (m : τ →₀ ℕ) :
    (monoEval m f).totalDegree ≤ m.degree * d := by
  rw [← bind₁_monomial_one]
  exact (totalDegree_bind₁_le hf _).trans
    (Nat.mul_le_mul_right d (totalDegree_monomial_le _ _))
lemma totalDegree_le_iff_Mon {p : MvPolynomial σ R} :
    p.totalDegree ≤ d ↔ ∀ m ∈ p.support, m ∈ Set.range (@Mon.val σ d) := by
  rw [totalDegree_le_iff]
  constructor
  · exact fun h m hm => ⟨⟨m, h m hm⟩, rfl⟩
  · intro h m hm
    obtain ⟨j, rfl⟩ := h m hm
    exact j.le
section affMat
variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)
lemma totalDegree_monoEval_affine_le (m : τ →₀ ℕ) :
    (monoEval m (affine M b)).totalDegree ≤ m.degree := by
  simpa using totalDegree_monoEval_le (totalDegree_affine_le M b) m
lemma closedOn_affine :
    ClosedOn (@Mon.val τ d) (@Mon.val σ d) (affine M b) :=
  fun m => totalDegree_le_iff_Mon.mp ((totalDegree_monoEval_affine_le M b m.val).trans m.le)
lemma affMat_apply (m : Mon τ d) (n : Mon σ d) :
    affMat d M b m n = coeff n.val (monoEval m.val (affine M b)) :=
  rfl
@[simp] lemma affMat_one [DecidableEq σ] :
    affMat d (1 : Matrix σ σ R) 0 = 1 := by
  rw [affMat, affine_one, subMat_X _ Mon.val_injective]
lemma affMat_mul [Fintype υ] (N : Matrix σ υ R) (c : σ → R) :
    affMat d M b * affMat d N c = affMat d (M * N) (M *ᵥ c + b) := by
  unfold affMat
  rw [subMat_mul_of_closed Mon.val_injective (closedOn_affine d M b)]
  simp_rw [bind₁_affine_affine]
lemma affMat_mul_linear [Fintype υ] (N : Matrix σ υ R) :
    affMat d (M * N) 0 = affMat d M 0 * affMat d N 0 := by
  simp [affMat_mul]
lemma map_affMat (φ : R →+* S) :
    (affMat d M b).map φ = affMat d (M.map φ) (φ ∘ b) := by
  simp_rw [affMat, map_subMat, map_affine]
lemma map_affMat_linear (φ : R →+* S) :
    (affMat d M 0).map φ = affMat d (M.map φ) 0 := by
  rw [map_affMat]
  congr
  ext; simp
lemma map_affMat_apply {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (m : Mon τ d) (n : Mon σ d) :
    φ (affMat d M b m n) = affMat d (M.map φ) (φ ∘ b) m n :=
  congrFun (congrFun (map_affMat d M b (φ : R →+* S)) m) n
lemma affMat_diagonal [DecidableEq σ] (a : σ → R) :
    affMat d (Matrix.diagonal a) 0 = Matrix.diagonal (evalVec d a) := by
  ext m n
  simp [affMat_apply, monoEval_affine_diagonal, coeff_monomial, Matrix.diagonal_apply,
    evalVec_eq, Mon.val_injective.eq_iff]
lemma affMat_mulVec_evalVec (x : σ → R) :
    affMat d M b *ᵥ evalVec d x = evalVec d (M *ᵥ x + b) := by
  have h := subMat_mulVec_monoEval Mon.val_injective (closedOn_affine d M b) x
  simp_rw [eval_affine] at h
  exact h
lemma affMat_mulVec_evalVec_linear (x : σ → R) :
    affMat d M 0 *ᵥ evalVec d x = evalVec d (M *ᵥ x) := by
  rw [affMat_mulVec_evalVec, add_zero]
lemma fromCoeffs_affMat (m : Mon τ d) :
    fromCoeffs (affMat d M b m) = monoEval m.val (affine M b) :=
  (closedOn_affine d M b).sum_monomial Mon.val_injective m
variable {d} [Finite τ]
lemma coeffVec_bind₁_affine {p : MvPolynomial τ R} (hp : p.totalDegree ≤ d) :
    coeffVec d (bind₁ (affine M b) p) = coeffVec d p ᵥ* affMat d M b :=
  (coeff_vecMul_subMat Mon.val_injective (totalDegree_le_iff_Mon.mp hp) _ _).symm
lemma bind₁_affine_fromCoeffs (c : Mon τ d → R) :
    bind₁ (affine M b) (fromCoeffs c) = fromCoeffs (c ᵥ* affMat d M b) := by
  apply coeffVec_ext ((totalDegree_bind₁_affine_le M b _).trans (totalDegree_fromCoeffs c))
    (totalDegree_fromCoeffs _)
  rw [coeffVec_bind₁_affine M b (totalDegree_fromCoeffs c),
    coeffVec_fromCoeffs, coeffVec_fromCoeffs]
end affMat
section Weight
lemma mem_support_monoEval_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i, ∀ n ∈ (f i).support, r (Finsupp.single i 1) n)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m f).support) :
    r m n := by
  rw [← bind₁_monomial_one] at h
  obtain ⟨k, hk, hk'⟩ := mem_support_bind₁_rel r h0 hadd hf h
  rwa [← eq_of_mem_support_monomial hk]
variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
lemma mem_support_monoEval_affine_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    (hM : ∀ i j, M i j ≠ 0 → r (Finsupp.single i 1) (Finsupp.single j 1))
    (hb : ∀ i, b i ≠ 0 → r (Finsupp.single i 1) 0)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m (affine M b)).support) :
    r m n := by
  refine mem_support_monoEval_rel r h0 hadd (fun i k hk => ?_) h
  rcases (mem_support_affine ..).mp hk with ⟨j, rfl, hj⟩|⟨rfl, h⟩
  · exact hM i j hj
  · exact hb i h
variable {W : Type*} [AddCommMonoid W] (w : τ → W) (v : σ → W)
lemma weight_eq_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n = Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n = Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact congrArg₂ (· + ·) h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h
lemma weight_eq_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val = Finsupp.weight w m.val :=
  weight_eq_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
variable [Preorder W] [IsOrderedAddMonoid W]
lemma weight_le_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≤ Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n ≤ Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact add_le_add h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h
lemma weight_le_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≤ Finsupp.weight w m.val :=
  weight_le_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
lemma weight_ge_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≥ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≥ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≥ Finsupp.weight w m :=
  weight_le_of_mem_support_monoEval_affine (W := Wᵒᵈ) w v hM hb h
lemma weight_ge_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≥ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≥ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≥ Finsupp.weight w m.val :=
  weight_ge_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
lemma degree_le_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M b m n ≠ 0) : n.val.degree ≤ m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_le_of_affMat _ _ (by simp) (by simp) h
lemma degree_eq_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M 0 m n ≠ 0) : n.val.degree = m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_eq_of_affMat _ _ (by simp) (by simp) h
end Weight
end OAI.NumberTheory.Transcendence.PolyAction
namespace OAI.NumberTheory.Transcendence.AGL
open Matrix PolyAction
variable {ι R S : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S]
variable (d : ℕ)
public def sym : AGL ι R →* GL (Mon ι d) R :=
  MonoidHom.toHomUnits {
    toFun := fun g => affMat d g.lin.val g.offset
    map_one' := affMat_one d
    map_mul' := fun g h => (affMat_mul d g.lin.val g.offset h.lin.val h.offset).symm
  }
lemma val_sym (g : AGL ι R) :
    (sym d g).val = affMat d g.lin.val g.offset := rfl
lemma map_sym (φ : R →+* S) (g : AGL ι R) :
    GeneralLinearGroup.map φ (sym d g) = sym d (map φ g) :=
  Units.ext (map_affMat d g.lin.val g.offset φ)
lemma map_val_sym (φ : R →+* S) (g : AGL ι R) :
    (sym d g).val.map φ = (sym d (map φ g)).val :=
  map_affMat d g.lin.val g.offset φ
lemma sym_mulVec_evalVec (g : AGL ι R) (x : ι → R) :
    (sym d g).val *ᵥ evalVec d x = evalVec d (g.act x) :=
  affMat_mulVec_evalVec d g.lin.val g.offset x
open MvPolynomial (aeval X)
variable (ι) in
public def symPoly (d : ℕ) : Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.lin i j)) (fun i => X (.offset i))
lemma aeval_symPoly (g : AGL ι R) (m n : Mon ι d) :
    aeval g.coord (symPoly ι d m n) = (sym d g).val m n := by
  simp only [symPoly, map_affMat_apply, val_sym]
  congr 1 <;> ext <;> simp
lemma map_symPoly (g : AGL ι R) :
    (symPoly ι d).map (aeval g.coord) = (sym d g).val :=
  Matrix.ext (aeval_symPoly d g)
variable (ι) in
public def symInvPoly (d : ℕ) : Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.linInv i j)) (fun i => X (.offsetInv i))
lemma aeval_symInvPoly (g : AGL ι R) (m n : Mon ι d) :
    aeval g.coord (symInvPoly ι d m n) = (sym d g⁻¹).val m n := by
  simp only [symInvPoly, map_affMat_apply, val_sym]
  congr 1 <;> ext <;> simp
lemma map_symInvPoly (g : AGL ι R) :
    (symInvPoly ι d).map (aeval g.coord) = (sym d g⁻¹).val :=
  Matrix.ext (aeval_symInvPoly d g)
end OAI.NumberTheory.Transcendence.AGL
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Global ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
namespace Shiftable
variable {X Y : Type*} [AddGroup Y] {f : X → Y}
theorem uniform [Finite X] [Finite Y] (h : Shiftable f) :
    ∃ e : X ≃ Y × Fin (Nat.card X / Nat.card Y), ∀ x, (e x).1 = f x := by
  let Z := {x // f x = 0}
  choose g hg using fun y => h (-y)
  let s (y : Y) : {x // f x = y} ≃ Z :=
    (g y).subtypeEquiv fun x => by rw [hg, ← sub_eq_add_neg, sub_eq_zero]
  let t := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaEquivProdOfEquiv s)
  have hc : Nat.card X = Nat.card Y * Nat.card Z := (Nat.card_congr t).trans (Nat.card_prod _ _)
  rw [Nat.div_eq_of_eq_mul_right Nat.card_pos hc]
  exact ⟨t.trans (.prodCongr (.refl _) (Finite.equivFin Z)), fun _ => rfl⟩
theorem reference {B : Board} {pad : B.Pad}
    (h : ∀ k, Shiftable fun z i => B.reads pad i k z) : B.Reference pad := by
  choose e he using fun k => uniform (h k)
  exact ⟨_, Nat.zero_lt_of_lt (e 0 0).2.isLt, fun k => ⟨e k, fun z i => congrFun (he k z) i⟩⟩
end Shiftable
namespace Board
variable {I : Type}
public structure CRT (B : Board) (p : I → Nat.Primes) where
  iso : ZMod B.n ≃+* ((i : I) → ZMod (p i))
namespace CRT
variable {B : Board} {p : I → Nat.Primes} (R : B.CRT p)
public def red (i : I) : ZMod B.n →+* ZMod (p i) :=
  (Pi.evalRingHom _ i).comp R.iso.toRingHom
theorem ext_red (x y) (h : ∀ i, R.red i x = R.red i y) : x = y :=
  R.iso.injective (funext h)
theorem red_symm (i : I) (x) : R.red i (R.iso.symm x) = x i :=
  congrFun (R.iso.apply_symm_apply x) i
theorem lift_unit (u : (i : I) → (ZMod (p i))ˣ) :
    ∃ v : (ZMod B.n)ˣ, ∀ i, R.red i v = u i := by
  let w : ((i : I) → ZMod (p i))ˣ :=
    ⟨fun i => u i, fun i => (u i).inv, funext fun i => (u i).mul_inv, funext fun i => (u i).inv_mul⟩
  exact ⟨Units.mapEquiv R.iso.symm.toMulEquiv w, fun i => R.red_symm i w⟩
theorem exists_crt [Fintype I] (hp : Function.Injective p)
    (hn : B.n = ∏ i, (p i : ℕ)) : Nonempty (B.CRT p) := by
  refine ⟨⟨(ZMod.ringEquivCongr hn).trans (ZMod.prodEquivPi _ ?_)⟩⟩
  intro i j hij
  exact (Nat.coprime_primes (p i).2 (p j).2).mpr fun h => hij (hp (Subtype.ext h))
public def split : B.Label ≃ ((i : I) → B.Tag (p i)) where
  toFun z i := (R.red i ∘ z.1, R.red i ∘ z.2)
  invFun t := (fun a => R.iso.symm (fun i => (t i).1 a), fun a => R.iso.symm (fun i => (t i).2 a))
  left_inv _ := Prod.ext (funext fun _ => R.iso.symm_apply_apply _)
    (funext fun _ => R.iso.symm_apply_apply _)
  right_inv _ := funext fun _ => Prod.ext (funext fun _ => R.red_symm ..)
    (funext fun _ => R.red_symm ..)
public def decomp : B.Sig ≃ (B.Cell → (i : I) → B.Tag (p i)) :=
  Equiv.piCongrRight fun _ => R.split
variable {Γ : Type} [One Γ] (P : (i : I) → B.Packet (p i) Γ)
public def pad (σ : Γ) : B.Pad :=
  fun j t a => R.iso.symm (fun i => (P i).foam σ j (R.red i ∘ t) a)
theorem red_pad (σ i j t) :
    R.red i ∘ R.pad P σ j t = (P i).foam σ j (R.red i ∘ t) :=
  funext fun _ => R.red_symm ..
theorem red_reads (σ i j k z c a) :
    R.red i (B.reads (R.pad P σ) j k z c a) =
      (P i).tests σ k (R.decomp z c i) j a := by
  rw [reads, probe, Pi.add_apply, map_add, RingHom.map_vecMul]
  simp only [Matrix.map_map, Function.comp_def, map_intCast]
  exact congrArg₂ _ rfl (R.red_symm ..)
theorem reference : B.Reference (R.pad P 1) := by
  apply Shiftable.reference
  intro k y
  choose e he using fun c i =>
    (P i).tests_shiftable k (fun j a => R.red i (y j c a))
  let f := Equiv.piCongrRight fun c => Equiv.piCongrRight (e c)
  let g := R.decomp.trans (f.trans R.decomp.symm)
  refine ⟨g, fun z => ?_⟩
  funext j c a
  apply R.ext_red
  intro i
  have hg : R.decomp (g z) = f (R.decomp z) := R.decomp.apply_symm_apply _
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, map_add, red_reads, red_reads, hg]
  exact congrFun (congrFun (he c i _) j) a
open Braid Packet
include R in
theorem pack_digs (hc : Even (Nat.card B.Cell)) (e : ℕ) :
    ∃ (j : ℕ) (_ : (B.Cell → (i : I) → Rack (p i) e) ≃+ Digs B.n j),
      logCard (Digs B.n j) = Nat.card B.Cell * (e * Real.log B.n) := by
  obtain ⟨m,hm⟩ := hc
  let j := m * e
  let vals := (i : I) → ZMod (p i)
  let swap : ((i : I) → Rack (p i) e) ≃+ (Fin e → vals) :=
    { Equiv.piComm _ with map_add' := fun _ _ => rfl }
  let uncurry : (B.Cell → Fin e → vals) ≃+ (B.Cell × Fin e → vals) :=
    { (Equiv.curry ..).symm with map_add' := fun _ _ => rfl }
  let reindex : (B.Cell × Fin e) ≃ (Fin j × Bool) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, hm, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
      dsimp [j]; ring)
  let pair : (Fin j × Bool → ZMod B.n) ≃+ Digs B.n j :=
    { (Equiv.curry ..).trans (.piCongrRight fun _ => Equiv.boolArrowEquivProd _) with
      map_add' := fun _ _ => rfl }
  refine ⟨j, (.trans (.piCongrRight fun _ => swap) (.trans uncurry
    (.trans (.arrowCongr reindex R.iso.symm.toAddEquiv) pair))), ?_⟩
  rw [logCard_digs, hm]
  dsimp [j]; push_cast; ring
end CRT
variable [Fintype I]
public structure Budget (B : Board) (p : I → Nat.Primes) (C f : ℕ) : Prop where
  valid : B.Valid
  even_cells : Even (Nat.card B.Cell)
  prime_low (i) : max 2 B.L < (p i : ℕ)
  width : f + Nat.card B.M ≤ Nat.card B.W
  padding :
    (Nat.card B.Cell : ℝ) * (∑ i, Nat.card B.M * ((2 : ℝ) / (p i : ℕ))) ≤
      (B.s : ℝ) ^ (-30 : ℤ)
  follower :
    (Nat.card B.Cell : ℝ) * ((Nat.card B.M + (f : ℝ)) * Real.log B.n) ≤
      B.payloadA + B.N / (B.s : ℝ)^30
  saving :
    B.N / (B.s : ℝ)^2 ≤ Nat.card B.Cell *
      ((Nat.card I * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) * Real.log 2)
  cover : (B.s : ℝ)⁻¹ ≤ (C : ℝ)⁻¹ / 2
namespace CRT
open Braid Packet
variable {B : Board} {p : I → Nat.Primes} (R : B.CRT p)
variable {Γ : Type} [One Γ] (P : (i : I) → B.Packet (p i) Γ)
theorem logCard_cell (B : Board) (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    logCard (B.Cell → (i : I) → X i) = Nat.card B.Cell * ∑ i, logCard (X i) := by
  rw [logCard_fun, logCard_pi]
theorem masked {C f : ℕ} (h : B.Budget p C f)
    (hf : ∀ i, (P i).F.card = f) (σ : Γ)
    (hw : (Nat.card I * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) ≤
      ∑ i, ∑ x, (P i).win σ x) :
    B.Masked (R.pad P σ) := by
  classical
  obtain ⟨j,u,hu⟩ := R.pack_digs h.even_cells (Nat.card B.M)
  obtain ⟨l,v,hv⟩ := R.pack_digs h.even_cells f
  let L i := Classical.choice ((P i).codec (h.prime_low i) rfl (hf i) h.width σ)
  let M : Mask B.n B.Sig B.Slot := {
    C := B.Cell → (i : I) → (L i).C
    D := B.Cell → (i : I) → (L i).D
    e := j
    f := l
    c z a i := (L i).c (R.decomp z a i)
    d z a i := (L i).d (R.decomp z a i)
    E z := u (fun a i => (L i).E (R.decomp z a i))
    F z := v (fun a i => (L i).F (R.decomp z a i))
    μ k s := u (fun a i => (L i).μ k (s a i))
    ν k s t := v (fun a i => (L i).ν k (s a i) (t a i))
    inj := by
      intro z z' hz
      simp only [Prod.mk.injEq] at hz
      obtain ⟨hc,hd,he,hf'⟩ := hz
      apply R.decomp.injective
      funext a i
      exact (L i).inj (congrFun (congrFun hc a) i) (congrFun (congrFun hd a) i)
        (congrFun (congrFun (u.injective he) a) i)
        (congrFun (congrFun (v.injective hf') a) i)
  }
  refine ⟨M, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  ·
    dsimp only [M]
    rw [← logCard_congr u.toEquiv, ← logCard_congr v.toEquiv, logCard_congr R.decomp]
    simp only [logCard_cell, ← mul_add, ← Finset.sum_add_distrib]
    refine le_trans ?_ (add_le_add le_rfl h.padding)
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (L i).cost) (Nat.cast_nonneg _)
  ·
    dsimp only [M]
    rw [hu, hv, ← mul_add, ← add_mul]
    exact h.follower
  ·
    dsimp only [M]
    rw [logCard_cell]
    simp only [Codec.hidden, ← Finset.sum_mul]
    refine h.saving.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right hw (Real.log_nonneg (by norm_num))
  ·
    intro k z z' hz
    funext a b
    apply R.ext_red
    intro i
    rw [red_reads, red_reads]
    simp only [Mask.front, M, Prod.mk.injEq, ← map_add] at hz
    exact congrFun ((L i).front k _ _
      (congrFun (congrFun (u.injective hz.1) a) i)
      (congrFun (congrFun (v.injective hz.2) a) i)) b
  ·
    intro m k z z' hz
    funext a b
    apply R.ext_red
    intro i
    rw [red_reads, red_reads]
    simp only [Mask.back, M, Prod.mk.injEq] at hz
    exact congrFun ((L i).back m k _ _
      (congrFun (congrFun hz.1 a) i)
      (congrFun (congrFun (u.injective hz.2) a) i)) b
end CRT
end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Filter Arith
section
open MeasureTheory
open scoped Often
variable {I : Type} [Fintype I] [Nonempty I]
theorem simultaneous {δ : ℝ} (hδ : 0 < δ)
    (s : I → Set GQ) (hs : ∀ i, IsClopen (s i)) (hm : ∀ i, δ ≤ haarGQ.real (s i)) :
    Often (δ / 2) fun g =>
      (Nat.card I : ℝ) * (δ / 2) ≤ ∑ i, (s i).indicator (1 : GQ → ℝ) g := by
  let m : ℝ := Nat.card I
  have hp : 0 < m := Nat.cast_pos.mpr Nat.card_pos
  let F (g : GQ) : ℝ := ∑ i, (s i).indicator 1 g
  let a := m * (δ / 2)
  let U := {g | a ≤ F g}
  have hU : IsClopen U := by
    let N (g : GQ) : ℕ := ∑ i, (s i).indicator 1 g
    have hN : Continuous N :=
      continuous_finsetSum _ fun i _ => (hs i).continuous_indicator continuous_const
    have hNF g : (N g : ℝ) = F g := by simp [N, F, Set.indicator]
    have hEq : U = N ⁻¹' {n | a ≤ (n : ℝ)} := by ext; simp [U, hNF]
    rw [hEq]
    exact (isClopen_discrete _).preimage hN
  refine ⟨U, hU, ?_, fun _ => id⟩
  have hsum : m*δ ≤ a + m*haarGQ.real U := by
    have hi i : Integrable ((s i).indicator (1 : GQ → ℝ)) haarGQ :=
      (integrable_const _).indicator (hs i).isOpen.measurableSet
    have ht : Integrable (fun g => m * U.indicator 1 g) haarGQ :=
      ((integrable_const _).indicator hU.isOpen.measurableSet).const_mul _
    calc
      _ = ∑ _i : I, δ := by simp [m, Nat.card_eq_fintype_card]
      _ ≤ ∫ g, F g ∂haarGQ := by
        unfold F
        rw [integral_finsetSum _ fun i _ => hi i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_indicator_one (hs i).isOpen.measurableSet]
        exact hm i
      _ ≤ ∫ g, a + m * U.indicator 1 g ∂haarGQ := by
        refine integral_mono (integrable_finsetSum _ fun i _ => hi i)
          ((integrable_const a).add ht) ?_
        intro g
        change F g ≤ a + _
        by_cases h : g ∈ U
        · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
          apply le_trans _ (le_add_of_nonneg_left (show 0 ≤ a by unfold a; positivity))
          have : m = ∑ _i : I, (1 : ℝ) := by simp [m, Nat.card_eq_fintype_card]
          rw [this]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : g ∈ s i <;> simp [h]
        · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
          exact le_of_not_ge h
      _ = _ := by
        rw [integral_add (integrable_const a) ht, integral_const, integral_const_mul,
          integral_indicator_one hU.isOpen.measurableSet]
        simp
  apply le_of_mul_le_mul_left _ hp
  unfold a at hsum
  linarith only [hsum]
end
namespace Board
open PolyAction
open scoped Matrix
variable {B : Board}
theorem foam_covariant {Γ : Type} [One Γ] {q : ℕ} [NeZero q] {P : B.Packet q Γ}
    {S : Lift.Seed B} {g : GK S.F} {τ : (ZMod q)ˣ} {σ : Γ}
    (h : ∀ x,
      S.Rel g τ none (P.d 1 x) (P.d σ x) ∧
      S.Rel g τ none (P.b 1 x) (P.b σ x)) (j t) :
    S.Rel g τ j (P.foam 1 j t) (P.foam σ j t) := by
  intro a
  cases j with
  | some j => simp [Packet.foam]
  | none =>
    simp only [Packet.foam, Matrix.sum_vecMul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Packet.tooth, Matrix.add_vecMul, Matrix.smul_vecMul,
      (h x).1 a, (h x).2 a, smul_add]
    rw [smul_comm (t x), smul_comm (t x ^ 2)]
namespace CRT
variable {I : Type} {p : I → Nat.Primes} (R : B.CRT p) (S : Lift.Seed B)
theorem red_int {A D : Type} (M : Matrix A D ℤ) (i : I) :
    (M.map (Int.castRingHom (ZMod B.n))).map (R.red i) =
      M.map (Int.castRingHom (ZMod (p i))) := by
  ext a d
  exact map_intCast (R.red i) _
include R in
theorem activates (h : ∀ i, ∃ κ : (ZMod (p i))ˣ, S.Activates κ) :
    ∃ κ : (ZMod B.n)ˣ, S.Activates κ := by
  choose u hu using h
  obtain ⟨κ,hκ⟩ := R.lift_unit u
  refine ⟨κ, ?_⟩
  intro j a
  funext b
  apply R.ext_red
  intro i
  rw [RingHom.map_mulVec, red_int]
  simp only [Function.comp_def, map_evalVec, map_intCast]
  rw [hu i j a]
  by_cases he : b = a
  · rw [he, Pi.single_eq_same, Pi.single_eq_same, hκ]
  · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he, map_zero]
theorem red_gal (g : GK S.F) (i) :
    (S.V.galMod B.n g)⁻¹.val.map (R.red i) = (S.V.galMod (p i) g)⁻¹.val := by
  ext a b
  exact DFunLike.congr_fun (ZHat.eq_mod _ ((R.red i).comp (ZHat.mod B.n)))
    ((S.V.gal g)⁻¹.val a b)
theorem pad_covariant {Γ : Type} [One Γ]
    {P : (i : I) → B.Packet (p i) Γ} {σ : Γ} {g : GK S.F}
    (h : ∀ i, ∃ τ : (ZMod (p i))ˣ, ∀ x,
      S.Rel g τ none ((P i).d 1 x) ((P i).d σ x) ∧
      S.Rel g τ none ((P i).b 1 x) ((P i).b σ x)) :
    ∃ τ : (ZMod B.n)ˣ, ∀ j t, S.Rel g τ j (R.pad P 1 j t) (R.pad P σ j t) := by
  choose u hu using h
  obtain ⟨τ,hτ⟩ := R.lift_unit u
  refine ⟨τ, ?_⟩
  intro j t a
  funext m
  apply R.ext_red
  intro i
  have inner (y) :
      R.red i ∘ (R.pad P y j t ᵥ* (S.M j a).map (Int.castRingHom (ZMod B.n))) =
        (P i).foam y j (R.red i ∘ t) ᵥ*
          (S.M j a).map (Int.castRingHom (ZMod (p i))) := by
    funext a'
    rw [Function.comp_apply, RingHom.map_vecMul, red_pad, red_int]
  rw [RingHom.map_vecMul, inner, map_affMat_linear, red_gal, Pi.smul_apply, smul_eq_mul,
    map_mul, hτ, ← Function.comp_apply (f := R.red i), inner]
  exact congrFun (foam_covariant (hu i) j _ a) m
variable [Fintype I] {C f : ℕ} {Γ : Subgroup GQ}
theorem wins (h : B.Budget p C f) (P : (i : I) → B.Packet (p i) Γ)
    (hp : ∀ i x, Often (C : ℝ)⁻¹ fun g => ∃ hg : g ∈ Γ, (P i).Good ⟨g,hg⟩ x) :
    Often (B.s : ℝ)⁻¹ fun g => ∃ hg : g ∈ Γ,
      (Nat.card I * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) ≤
        ∑ i, ∑ x, (P i).win ⟨g,hg⟩ x := by
  have hspos : 0 < (B.s : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hδ : 0 < (C : ℝ)⁻¹ :=
    by linarith only [h.cover, inv_pos.mpr hspos]
  have : Nonempty (I × B.M) := by
    rw [← Finite.card_pos_iff]
    by_contra! e
    have ez : (Nat.card I : ℝ) * Nat.card B.M = 0 := by
      rw [← Nat.cast_mul, ← Nat.card_prod, Nat.eq_zero_of_le_zero e, Nat.cast_zero]
    have hs := h.saving
    rw [ez, zero_mul, zero_mul, mul_zero] at hs
    exact (div_pos h.valid.N_pos (by positivity)).not_ge hs
  choose s hs hm hgood using fun w : I × B.M => hp w.1 w.2
  refine (simultaneous hδ s hs hm).mono h.cover fun g hg => ?_
  have hΓ : g ∈ Γ := by
    by_contra hbad
    have hzero w : g ∉ s w := by
      intro hx
      obtain ⟨hΓ,-⟩ := hgood w g hx
      exact hbad hΓ
    rw [Finset.sum_eq_zero fun w _ => Set.indicator_of_notMem (hzero w) _] at hg
    exact (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (half_pos hδ)).not_ge hg
  refine ⟨hΓ, ?_⟩
  rw [Nat.card_prod, Nat.cast_mul, Fintype.sum_prod_type] at hg
  refine hg.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_)
  by_cases e : g ∈ s (i,x)
  · obtain ⟨hΓ',hok⟩ := hgood _ _ e
    rw [Set.indicator_of_mem e, Pi.one_apply, Packet.win, if_pos hok]
  · rw [Set.indicator_of_notMem e, Packet.win]
    split <;> norm_num
include R in
theorem lift (h : B.Budget p C f) (hF : Γ ≤ GK S.F) (hK : Γ ≤ GK S.K)
    (ha : ∀ i, Admits S Γ hF (p i) C f) :
    (∃ κ : (ZMod B.n)ˣ, S.Activates κ) ∧ ∃ pad, B.Reference pad ∧ S.Saves pad := by
  choose P hf hp hrel using fun i => (ha i).2
  refine ⟨R.activates S (fun i => (ha i).1), R.pad P 1, R.reference P, ?_⟩
  refine (wins h P hp).mono le_rfl ?_
  rintro g ⟨hg,hw⟩
  obtain ⟨τ,hτ⟩ := R.pad_covariant S (fun i => hrel i ⟨g,hg⟩)
  exact ⟨hK hg, hF hg, _, τ, R.masked P h hf ⟨g,hg⟩ hw, hτ⟩
end CRT
end Board
public structure Kit where
  n : ℕ
  m : ℕ
  U : ℕ
  r : ℕ
  c : ℕ
  [nz_n : NeZero n]
  [nz_m : NeZero m]
  [nz_U : NeZero U]
  [nz_r : NeZero r]
  [nz_c : NeZero c]
public noncomputable instance _inst_640c_nz_n_1 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Kit), NeZero.{0} self.n := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Kit.nz_n
public noncomputable instance _inst_640c_nz_m_2 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Kit), NeZero.{0} self.m := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Kit.nz_m
public noncomputable instance _inst_640c_nz_U_3 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Kit), NeZero.{0} self.U := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Kit.nz_U
public noncomputable instance _inst_640c_nz_r_4 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Kit), NeZero.{0} self.r := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Kit.nz_r
public noncomputable instance _inst_640c_nz_c_5 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Kit), NeZero.{0} self.c := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Kit.nz_c
public def Board.expand (B : Board) (K : Kit) : Board :=
  { B with
    n := K.n
    m := K.m
    U := K.U
    r := K.r
    c := K.c
    nz_n := inferInstance
    nz_m := inferInstance
    nz_U := inferInstance
    nz_r := inferInstance
    nz_c := inferInstance }
public def Supply : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (C : ℕ),
    ∃ᶠ s : ℕ in atTop,
      ∀ (B : Board), B.s = s → ∀ e d d', B.Model C e d d' →
        ∃ (I : Type) (_ : Fintype I) (p : I → Nat.Primes) (K : Kit),
          Function.Injective p ∧
          (∀ i, Real.log (p i : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) ∧
            Nonempty (E →+* ℚ_[p i])) ∧
          K.n = ∏ i, (p i : ℕ) ∧
          (B.expand K).Budget p C (e*d')
theorem NoPacket.assemblyStep (setup : Supply) (lift : Lift.NoLift) : NoPacket := by
  intro E _ C
  refine ((setup E C).and_eventually lift).mono ?_
  rintro s ⟨hs,hl⟩ B hs' e d d' hm S Γ hF hK ha
  obtain ⟨I,_,p,K,hp,hpr,hn,h⟩ := hs B hs' e d d' hm
  obtain ⟨R⟩ := Board.CRT.exists_crt (B := B.expand K) hp hn
  let S' : Lift.Seed (B.expand K) := { S with }
  have ha' (i : I) : Admits S' Γ hF (p i) C (e*d') := by
    obtain ⟨act,P,hP⟩ := ha _ (hpr i).1 (hpr i).2.some
    exact ⟨act, { P with }, hP⟩
  obtain ⟨⟨κ,hκ⟩,pad,hpad,hsave⟩ := R.lift S' h hF hK ha'
  exact hl (B.expand K) hs' h.valid S' κ hκ pad hpad hsave
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Numeric ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Filter
open Real (exp log)
public def Windows : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (D : ℕ),
    ∃ᶠ s : ℕ in atTop, ∃ S : Finset Nat.Primes, s^D ≤ S.card ∧
      ∀ p ∈ S, log (p : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) ∧ Nonempty (E →+* ℚ_[p])
namespace Board
public def width (e : ℕ) : ℕ := 2 * e^2 + e + 1
theorem width_mono : Monotone width := fun _ _ h => by unfold width; gcongr
public structure Large (C s : ℕ) : Prop where
  abs : (10610 : ℝ) ≤ s
  coeff : 2*C ≤ s
  margin : (width C : ℝ) * 4 * C ≤ s * log 2
  room : ((s : ℝ)^C)^10610 ≤ exp s
theorem large (C : ℕ) : ∀ᶠ s in atTop, Large C s := by
  have t : Tendsto (fun s : ℕ => (s : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop 10610), eventually_ge_atTop (2*C),
    t.eventually (eventually_ge_atTop ((width C : ℝ) * 4 * C / log 2)),
    ((Real.tendsto_exp_div_pow_atTop (C*10610)).comp t).eventually (eventually_ge_atTop 1)]
    with s h1 h2 h3 h4
  change 10610 ≤ (s : ℝ) at h1
  have hs : 0 < (s : ℝ) := by linarith only [h1]
  refine ⟨h1,h2,(div_le_iff₀ (Real.log_pos (by norm_num))).mp h3,?_⟩
  rw [← pow_mul]
  exact (one_le_div (pow_pos hs _)).mp h4
public structure Plan (B : Board) (C e d d' : ℕ) : Prop extends Model B C e d d', Large C B.s where
  row : B.r = 2 * B.b^10000
  col : B.c = B.b^500
  dvd : B.m ∣ B.n
  pay : log B.m ∈ Set.Icc ((B.b : ℝ)^100 * B.s) ((B.b : ℝ)^100 * (2 * B.s))
  rail : log B.U - log B.m ∈ Set.Icc ((B.b : ℝ)^50 * B.s) ((B.b : ℝ)^50 * (2 * B.s))
  last : log B.n - log B.U ∈ Set.Icc ((B.b : ℝ)^50 * B.s) ((B.b : ℝ)^50 * (2 * B.s))
public abbrev Index (t : ℕ) :=
  (Fin (t^100) ⊕ Fin (t^50)) ⊕ Fin (t^50)
theorem card_index (t : ℕ) :
    (Nat.card (Index t) : ℝ) = (t : ℝ)^100 + (t : ℝ)^50 + (t : ℝ)^50 := by
  simp [Index, Nat.card_eq_fintype_card]
theorem card_index_le {t : ℕ} (ht : 3 ≤ (t : ℝ)) :
    (Nat.card (Index t) : ℝ) ≤ (t : ℝ)^101 := by
  have ht1 : 1 ≤ (t : ℝ) := by linarith
  rw [card_index, pow_succ (t : ℝ) 100]
  linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg (Nat.cast_nonneg t) 100),
    pow_le_pow_right₀ ht1 (show 50 ≤ 100 by decide)]
namespace Plan
variable {B : Board} {C e d d' : ℕ} (P : B.Plan C e d d')
include P
theorem s1 : 1 ≤ ((B.s : ℝ)) := by linarith only [P.abs]
theorem s0 : 0 < ((B.s : ℝ)) := zero_lt_one.trans_le P.s1
theorem sbPow {k : ℕ} (hk : k ≤ 100000000) : ((B.s : ℝ))^k ≤ ((B.b : ℝ)) :=
  (pow_le_pow_right₀ P.s1 hk).trans (by exact_mod_cast P.b_low)
theorem sb : ((B.s : ℝ)) ≤ ((B.b : ℝ)) := (pow_one ((B.s : ℝ))).symm.trans_le (P.sbPow (by decide))
theorem sb6 : 6 * ((B.s : ℝ)) ≤ ((B.b : ℝ)) := calc
  _ ≤ ((B.s : ℝ))^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [P.abs]) P.s0.le
  _ ≤ ((B.b : ℝ)) := P.sbPow (by decide)
theorem b1 : 1 ≤ ((B.b : ℝ)) := P.s1.trans P.sb
theorem b2 : 2 ≤ ((B.b : ℝ)) := by linarith only [P.abs, P.sb]
theorem b0 : 0 < ((B.b : ℝ)) := zero_lt_one.trans_le P.b1
theorem bmono {i j : ℕ} (h : i ≤ j) : ((B.b : ℝ))^i ≤ ((B.b : ℝ))^j := pow_le_pow_right₀ P.b1 h
theorem bExp : ((B.b : ℝ))^10610 ≤ exp ((B.s : ℝ)) :=
  (pow_le_pow_left₀ P.b0.le (show ((B.b : ℝ)) ≤ ((B.s : ℝ))^C by exact_mod_cast P.b_high) 10610).trans P.room
theorem pay_low : ((B.b : ℝ))^100 ≤ log B.m :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.pay.1
theorem pay_pos : 0 < log B.m := (pow_pos P.b0 _).trans_le P.pay_low
theorem rail_low : ((B.b : ℝ))^50 ≤ log B.U - log B.m :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.rail.1
theorem last_low : ((B.b : ℝ))^50 ≤ log B.n - log B.U :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.last.1
theorem mu : log B.m < log B.U := sub_pos.mp ((pow_pos P.b0 _).trans_le P.rail_low)
theorem un : log B.U < log B.n := sub_pos.mp ((pow_pos P.b0 _).trans_le P.last_low)
theorem n_low : ((B.b : ℝ))^100 ≤ log B.n := P.pay_low.trans (P.mu.trans P.un).le
theorem n_pos : 0 < log B.n := P.pay_pos.trans (P.mu.trans P.un)
theorem nHigh : log B.n ≤ ((B.b : ℝ))^101 := calc
  _ ≤ ((B.b : ℝ))^100 * (6 * ((B.s : ℝ))) := by
    have h : ((B.b : ℝ))^50 * (2 * ((B.s : ℝ))) ≤ ((B.b : ℝ))^100 * (2 * ((B.s : ℝ))) :=
      mul_le_mul_of_nonneg_right (P.bmono (by decide)) (by positivity)
    linarith only [P.pay.2, P.rail.2, P.last.2, h]
  _ ≤ _ := by rw [pow_succ ((B.b : ℝ)) 100]; gcongr; exact P.sb6
theorem gap : log B.n - log B.m ≤ ((B.b : ℝ))^60 := calc
  _ ≤ ((B.b : ℝ))^50 * (4 * ((B.s : ℝ))) := by linarith only [P.rail.2, P.last.2]
  _ ≤ ((B.b : ℝ))^51 := by rw [pow_succ ((B.b : ℝ)) 50]; gcongr; linarith only [P.s1, P.sb6]
  _ ≤ _ := P.bmono (by decide)
theorem double : log B.n ≤ 2 * log B.m := by
  linarith only [P.gap, P.bmono (show 60 ≤ 100 by decide), P.pay_low]
theorem scalar :
    d' * log B.n ≤ d * log B.m * (1 + (((B.s : ℝ))^30)⁻¹) := by
  have hd : (d : ℝ) ≤ d' := by exact_mod_cast P.d_le
  have hd1 : ((d' : ℝ)-d) * ((B.s : ℝ))^100 ≤ d := by
    rw [← Nat.cast_sub P.d_le]; exact_mod_cast P.d_gap
  have hs : ((B.s : ℝ))^30 * 4 ≤ ((B.s : ℝ))^100 := calc
    _ ≤ ((B.s : ℝ))^31 := by rw [pow_succ ((B.s : ℝ)) 30]; gcongr; linarith only [P.abs]
    _ ≤ _ := pow_le_pow_right₀ P.s1 (by decide)
  have a : ((d' : ℝ)-d) * (((B.s : ℝ))^30*4) * log B.n ≤ d * (2 * log B.m) :=
    mul_le_mul ((mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hd)).trans hd1)
      P.double P.n_pos.le (by positivity)
  have g : (log B.n - log B.m) * ((B.s : ℝ))^30 * 2 ≤ log B.m := calc
    _ ≤ ((B.b : ℝ))^60 * ((B.b : ℝ)) * ((B.b : ℝ)) := by
      exact mul_le_mul (mul_le_mul P.gap (P.sbPow (by decide)) (pow_nonneg P.s0.le _)
        (pow_nonneg P.b0.le _)) P.b2 (by norm_num)
        (mul_nonneg (pow_nonneg P.b0.le _) P.b0.le)
    _ = ((B.b : ℝ))^62 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.pay_low
  rw [mul_add, mul_one, ← div_eq_mul_inv, ← sub_le_iff_le_add']
  apply (le_div_iff₀ (pow_pos P.s0 _)).mpr
  linarith only [a, mul_le_mul_of_nonneg_left g (Nat.cast_nonneg d)]
theorem width_room : (e+1) * d' ≤ Nat.card B.W := by
  rw [P.card_W]
  have he : 1 ≤ e^2 := one_le_pow₀ P.e_pos
  exact Nat.mul_le_mul_right _ (by omega)
theorem d_room : d ≤ B.b := calc
  _ ≤ (e+1) * d' := P.d_le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))
  _ ≤ _ := P.width_room.trans P.width
theorem I_room (i : B.Island) : Nat.card (B.I i) ≤ B.b := by
  apply le_trans _ (P.width_room.trans P.width)
  cases i with
  | none => rw [P.card_A]; exact Nat.mul_le_mul_left _ P.d_le
  | some i => rw [P.card_B]; exact Nat.mul_le_mul (Nat.le_succ _) P.d_le
omit P in
theorem cells_eq : ((Nat.card B.Cell : ℝ)) = B.r * (B.c : ℝ) := by
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.cast_mul]
omit P in
theorem cells_ge : 1 ≤ ((Nat.card B.Cell : ℝ)) :=
  Nat.one_le_cast.mpr Nat.card_pos
theorem cells_le : ((Nat.card B.Cell : ℝ)) ≤ ((B.b : ℝ))^10501 := by
  rw [cells_eq, P.row, P.col]
  push_cast
  rw [mul_assoc, ← pow_add, pow_succ' ((B.b : ℝ)) 10500]
  exact mul_le_mul_of_nonneg_right P.b2 (pow_nonneg P.b0.le _)
theorem card_args :
    (Nat.card B.Ia : ℝ) + Nat.card B.Ib =
      ((Nat.card B.Cell : ℝ)) * (width e * (d : ℝ)) := by
  rw [Nat.card_prod, Nat.card_sigma]
  simp_rw [Nat.card_prod, P.card_A, P.card_B]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, P.ib_eq, width]
  push_cast
  ring
omit P in
theorem args_ge :
    ((Nat.card B.Cell : ℝ)) ≤ (Nat.card B.Ia : ℝ) + Nat.card B.Ib := by
  apply le_trans _ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  conv_rhs => rw [Nat.card_prod, Nat.cast_mul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr Nat.card_pos)
theorem args_le :
    (Nat.card B.Ia : ℝ) + Nat.card B.Ib ≤ ((B.b : ℝ))^10503 := by
  have hw : width e * d ≤ B.b + B.b := by
    unfold width
    rw [add_mul, one_mul]
    refine Nat.add_le_add ?_ P.d_room
    apply le_trans _ P.width
    rw [P.card_W]
    exact Nat.mul_le_mul_left _ P.d_le
  have hw' : width e * (d : ℝ) ≤ ((B.b : ℝ)) + ((B.b : ℝ)) := by exact_mod_cast hw
  have hh : ((B.b : ℝ)) + ((B.b : ℝ)) ≤ ((B.b : ℝ))^2 := by rw [← two_mul, sq]; exact mul_le_mul_of_nonneg_right P.b2 P.b0.le
  rw [P.card_args, show 10503 = 10501 + 2 from rfl, pow_add]
  exact mul_le_mul P.cells_le (hw'.trans hh) (by positivity) (pow_nonneg P.b0.le _)
omit P in
theorem pay_eq :
    B.N = ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * log B.m := by
  rw [N, payloadA, payloadB, logCard_fun, logCard_fun, logCard_fin, add_mul]
theorem total_ge : ((Nat.card B.Cell : ℝ)) * ((B.b : ℝ))^100 ≤ B.N := by
  rw [pay_eq]
  exact mul_le_mul args_ge P.pay_low (pow_nonneg P.b0.le _) (by positivity)
theorem total_pos : 0 < B.N :=
  (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (pow_pos P.b0 _)).trans_le P.total_ge
theorem total_s : ((B.s : ℝ))^100000000 ≤ B.N :=
  (P.sbPow le_rfl).trans (calc
    _ ≤ ((B.b : ℝ))^100 := le_self_pow₀ P.b1 (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (pow_nonneg P.b0.le _) cells_ge).trans P.total_ge)
theorem total_le : B.N ≤ ((B.b : ℝ))^10610 := calc
  _ ≤ ((B.b : ℝ))^10503 * ((B.b : ℝ))^101 := by
    rw [pay_eq]
    exact mul_le_mul P.args_le ((P.mu.trans P.un).le.trans P.nHigh) P.pay_pos.le
      (pow_nonneg P.b0.le _)
  _ ≤ _ := by rw [← pow_add]; exact P.bmono (by decide)
theorem log_total : log B.N ≤ log B.n / ((B.s : ℝ))^30 := by
  apply (le_div_iff₀ (pow_pos P.s0 _)).mpr
  calc
    _ ≤ 10610 * log ((B.b : ℝ)) * ((B.s : ℝ))^30 := by
      have h := Real.log_le_log P.total_pos P.total_le
      rw [Real.log_pow, Nat.cast_ofNat] at h
      exact mul_le_mul_of_nonneg_right h (pow_nonneg P.s0.le _)
    _ ≤ ((B.b : ℝ))*((B.b : ℝ))*((B.b : ℝ)) :=
      mul_le_mul (mul_le_mul (P.abs.trans P.sb) (Real.log_le_self P.b0.le)
        (Real.log_nonneg P.b1) P.b0.le) (P.sbPow (by decide)) (pow_nonneg P.s0.le _)
        (mul_nonneg P.b0.le P.b0.le)
    _ = ((B.b : ℝ))^3 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.n_low
theorem tiny {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : ((B.b : ℝ))^50 ≤ log y - log x) {k : ℕ} (hk : k ≤ 100000000) :
    ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * x / y ≤ (((B.s : ℝ))^k)⁻¹ := by
  rw [← one_div, div_le_div_iff₀ hy (pow_pos P.s0 _), one_mul, mul_right_comm]
  apply (le_div_iff₀ hx).mp
  calc
    _ ≤ ((B.b : ℝ))^10503 * ((B.b : ℝ)) :=
      mul_le_mul P.args_le (P.sbPow hk) (pow_nonneg P.s0.le _) (pow_nonneg P.b0.le _)
    _ ≤ exp ((B.s : ℝ)) := by rw [← pow_succ]; exact (P.bmono (by decide)).trans P.bExp
    _ ≤ _ := by
      rw [← Real.le_log_iff_exp_le (div_pos hy hx), Real.log_div hy.ne' hx.ne']
      exact P.sb.trans ((le_self_pow₀ P.b1 (by decide)).trans h)
theorem sig_le : logCard B.Sig ≤ B.N * (1 + (((B.s : ℝ))^30)⁻¹) := by
  rw [logCard_fun, logCard_prod, logCard_fun, logCard_fun, logCard_zmod,
    ← add_mul, pay_eq, P.card_args]
  have h : Nat.card B.W + Nat.card B.M ≤ width e * d' := by
    rw [P.card_W, P.card_M, width, add_mul _ 1, one_mul]
    exact Nat.add_le_add_left P.d_le _
  calc
    _ ≤ ((Nat.card B.Cell : ℝ)) * (width e * (d' : ℝ) * log B.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h) P.n_pos.le)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [mul_assoc] using P.scalar
theorem follows :
    ((Nat.card B.Cell : ℝ)) * ((Nat.card B.M + ((e*d' : ℕ) : ℝ)) * log B.n) ≤
      B.payloadA + B.N / ((B.s : ℝ))^30 := by
  have room : B.payloadA ≤ B.N :=
    le_add_of_nonneg_right (logCard_nonneg B.PayloadB)
  rw [P.card_M, Nat.cast_mul]
  calc
    _ ≤ ((Nat.card B.Cell : ℝ)) * (((e:ℝ)+1) * d' * log B.n) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ P.n_pos.le
      rw [add_mul, one_mul, add_comm]
      gcongr
      exact P.d_le
    _ ≤ B.payloadA * (1 + (((B.s : ℝ))^30)⁻¹) := by
      have ha : B.payloadA = ((Nat.card B.Cell : ℝ)) * (((e:ℝ)+1) * d) * log B.m := by
        rw [payloadA, logCard_fun, Nat.card_prod, P.card_A, logCard_fin]
        push_cast
        rfl
      rw [ha]
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [mul_assoc] using P.scalar
    _ ≤ _ := by
      rw [mul_add, mul_one, ← div_eq_mul_inv]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right room (pow_nonneg P.s0.le _))
theorem valid : B.Valid := by
  have hn : 0 < (B.n : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : 0 < (B.m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hu : 0 < (B.U : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm2 : 1 < (B.m : ℝ) :=
    (Real.log_lt_log_iff zero_lt_one hm).mp (Real.log_one.trans_lt P.pay_pos)
  exact {
    s_low := by exact_mod_cast (show 2 ≤ ((B.s : ℝ)) by linarith only [P.abs])
    b_low := P.b_low
    L_eq := P.L_eq
    r_eq := P.row
    c_eq := P.col
    stride_low := P.stride_low
    stride_high := P.stride_high
    ib_le := P.ib_eq.trans_le ((Nat.mul_le_mul_left _ P.e_le).trans P.coeff)
    n_low := P.n_low
    n_high := P.nHigh
    m_dvd := P.dvd
    m_low := by change 1 < B.m; exact_mod_cast hm2
    m_lt_U := Nat.cast_lt.mp ((Real.log_lt_log_iff hm hu).mp P.mu)
    U_lt_n := Nat.cast_lt.mp ((Real.log_lt_log_iff hu hn).mp P.un)
    m_gap := P.gap
    U_gap := P.last_low
    m_U_gap := P.rail_low
    card_W := P.width
    card_M := P.card_M.trans_le P.d_room
    card_I := P.I_room
    T_le := P.T_le
    N_pos := P.total_pos
    N_s := P.total_s
    N_low := by
      rw [← cells_eq]
      exact le_trans (mul_le_mul_of_nonneg_left (P.bmono (by decide)) (Nat.cast_nonneg _))
        P.total_ge
    N_high := P.total_le
    log_N := P.log_total
    logCard_sig := by rw [zpow_neg, zpow_ofNat]; exact P.sig_le
    U_tiny := by rw [zpow_neg, zpow_ofNat]; exact P.tiny hu hn P.last_low (by decide)
    m_tiny := by rw [zpow_neg, zpow_ofNat]; exact P.tiny hm hu P.rail_low (by decide)
    log_U := P.un.le.trans P.double
  }
theorem Cpos : 0 < (C : ℝ) := Nat.cast_pos.mpr (P.e_pos.trans_le P.e_le)
theorem saving_rate :
    (width e : ℝ) * (2*((B.s : ℝ))) ≤ ((C : ℝ)⁻¹ / 2 * log 2) * ((B.s : ℝ))^2 := by
  have ht : width e * 4 * (C : ℝ) ≤ ((B.s : ℝ)) * log 2 := by
    apply le_trans _ P.margin
    gcongr
    exact width_mono P.e_le
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (C : ℝ) from mul_pos (by norm_num) P.Cpos)
  calc
    _ = (width e : ℝ) * 4 * C * ((B.s : ℝ)) := by ring
    _ ≤ ((B.s : ℝ)) * log 2 * ((B.s : ℝ)) := mul_le_mul_of_nonneg_right ht P.s0.le
    _ = 1 * log 2 * ((B.s : ℝ))^2 := by ring
    _ = _ := by rw [← inv_mul_cancel₀ P.Cpos.ne']; ring
theorem saving :
    B.N / ((B.s : ℝ))^2 ≤ ((Nat.card B.Cell : ℝ)) *
      ((Nat.card (Index B.b) * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) * log 2) := by
  have hc : ((B.b : ℝ))^100 ≤ Nat.card (Index B.b) := by
    rw [card_index]
    exact (le_add_of_nonneg_right (pow_nonneg P.b0.le _)).trans
      (le_add_of_nonneg_right (pow_nonneg P.b0.le _))
  let r := (Nat.card (Index B.b) : ℝ)
  have hl : log B.m ≤ r * (2*((B.s : ℝ))) :=
    P.pay.2.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [pay_eq, P.card_args, P.card_M]
  apply (div_le_iff₀ (pow_pos P.s0 _)).mpr
  calc
    _ ≤ ((Nat.card B.Cell : ℝ)) * (width e * (d : ℝ)) * (r * (2*((B.s : ℝ)))) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = ((Nat.card B.Cell : ℝ)) * (r*d) * (width e * (2*((B.s : ℝ)))) := by ring
    _ ≤ ((Nat.card B.Cell : ℝ)) * (r*d) * (((C : ℝ)⁻¹ / 2 * log 2) * ((B.s : ℝ))^2) :=
      mul_le_mul_of_nonneg_left P.saving_rate (by unfold r; positivity)
    _ = _ := by unfold r; ring
omit P in
theorem charge {a a' c c' u u' v v' z z' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (ha' : a ≤ a') (hc' : c ≤ c') (hu' : u ≤ u') (hv' : v ≤ v') (hz' : z ≤ z') :
    a * (c * (u*v)) * z ≤ a' * (c' * (u'*v')) * z' := by
  have := ha.trans ha'
  have := hc.trans hc'
  have := hu.trans hu'
  have := hv.trans hv'
  gcongr
theorem pad_capacity :
    ((Nat.card B.Cell : ℝ)) * ((Nat.card (Index B.b) : ℝ) * (Nat.card B.M * 2)) * ((B.s : ℝ))^30 ≤ exp ((B.s : ℝ)) := by
  have hc := card_index_le ((show 3 ≤ ((B.s : ℝ)) by linarith only [P.abs]).trans P.sb)
  calc
    _ ≤ ((B.b : ℝ))^10501 * (((B.b : ℝ))^101 * (((B.b : ℝ))*((B.b : ℝ)))) * ((B.b : ℝ)) := by
      have ht : (Nat.card B.M : ℝ) ≤ ((B.b : ℝ)) := by exact_mod_cast (P.card_M.trans_le P.d_room)
      exact charge (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by norm_num) (pow_nonneg P.s0.le _) P.cells_le hc ht P.b2 (P.sbPow (by decide))
    _ = ((B.b : ℝ))^10605 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.bExp
theorem budget {p : Index B.b → Nat.Primes} (hp : ∀ i, ((B.s : ℝ)) ≤ log (p i : ℕ)) :
    B.Budget p C (e*d') := by
  have hlow i := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (p i).2.pos)).mp (hp i)
  refine {
    valid := P.valid
    even_cells := by
      rw [Nat.card_prod, Nat.card_fin, P.row, mul_assoc]
      exact even_two_mul _
    prime_low := fun i => by
      have hL : (B.L : ℝ) ≤ ((B.b : ℝ)) := by exact_mod_cast (P.L_eq.trans_le P.b_low)
      have hb : 1 < ((B.b : ℝ)) := (by norm_num : (1:ℝ)<2).trans_le P.b2
      have h : ((B.b : ℝ)) < ((B.b : ℝ))^10610 := by
        simpa only [pow_one] using pow_lt_pow_right₀ hb (show 1 < 10610 by decide)
      exact_mod_cast (max_le P.b2 hL).trans_lt (h.trans_le (P.bExp.trans (hlow i)))
    width := by
      rw [P.card_M]
      apply le_trans _ P.width_room
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left P.d_le _
    padding := ?_
    follower := P.follows
    saving := P.saving
    cover := by
      rw [div_eq_mul_inv, ← mul_inv_rev]
      exact (inv_le_inv₀ P.s0 (mul_pos (by norm_num) P.Cpos)).mpr (by exact_mod_cast P.coeff)
  }
  calc
    _ ≤ ((Nat.card B.Cell : ℝ)) * (∑ _ : Index B.b, Nat.card B.M * (2 / exp ((B.s : ℝ)))) := by
      gcongr with i
      exact hlow i
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      simp only [← mul_div_assoc]
      rw [zpow_neg, zpow_ofNat, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos P.s0 _), one_mul]
      exact P.pad_capacity
end Plan
theorem batch {s : ℝ} {k : ℕ} (p : Fin k → Nat.Primes)
    (h : ∀ i, log (p i : ℕ) ∈ Set.Icc s (2*s)) :
    0 < ∏ i, (p i : ℕ) ∧ log (∏ i, (p i : ℕ) : ℕ) ∈ Set.Icc (k*s) (k*(2*s)) := by
  refine ⟨Finset.prod_pos (fun i _ => (p i).2.pos), ?_⟩
  rw [Nat.cast_prod, Real.log_prod (fun i _ => (Nat.cast_pos.mpr (p i).2.pos).ne')]
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
theorem allocate {B : Board} {C e d d' : ℕ}
    (hL : Large C B.s) (h : B.Model C e d d') (p : Index B.b → Nat.Primes)
    (hp : ∀ i, log (p i : ℕ) ∈ Set.Icc (B.s : ℝ) (2*B.s)) :
    ∃ K : Kit, K.n = ∏ i, (p i : ℕ) ∧ (B.expand K).Budget p C (e*d') := by
  let m := ∏ i, (p (.inl (.inl i)) : ℕ)
  let x := ∏ i, (p (.inl (.inr i)) : ℕ)
  let y := ∏ i, (p (.inr i) : ℕ)
  obtain ⟨hm,hpm⟩ := batch (fun i => p (.inl (.inl i))) (fun _ => hp _)
  obtain ⟨hx,hpx⟩ := batch (fun i => p (.inl (.inr i))) (fun _ => hp _)
  obtain ⟨hy,hpy⟩ := batch (fun i => p (.inr i)) (fun _ => hp _)
  have hu : 0 < m*x := Nat.mul_pos hm hx
  rw [Nat.cast_pow] at hpm hpx hpy
  have hb := NeZero.pos B.b
  let K : Kit := {
    n := m*x*y
    m := m
    U := m*x
    r := 2 * B.b^10000
    c := B.b^500
    nz_n := ⟨(Nat.mul_pos hu hy).ne'⟩
    nz_m := ⟨hm.ne'⟩
    nz_U := ⟨hu.ne'⟩
    nz_r := ⟨(Nat.mul_pos (by decide) (pow_pos hb _)).ne'⟩
    nz_c := ⟨(pow_pos hb _).ne'⟩
  }
  have plan : (B.expand K).Plan C e d d' := {
    toModel := { h with }
    toLarge := hL
    row := rfl
    col := rfl
    dvd := dvd_mul_of_dvd_left (dvd_mul_right m x) y
    pay := hpm
    rail := by
      change log (m*x : ℕ) - log m ∈ _
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hm).ne' (Nat.cast_pos.mpr hx).ne',
        add_sub_cancel_left]
      exact hpx
    last := by
      change log (m*x*y : ℕ) - log (m*x : ℕ) ∈ _
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hu).ne' (Nat.cast_pos.mpr hy).ne',
        add_sub_cancel_left]
      exact hpy
  }
  refine ⟨K, ?_, plan.budget (p := p) (fun i => (hp i).1)⟩
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
end Board
theorem Supply.assemblyStep (primes : Windows) : Supply := by
  intro E _ C
  refine ((primes E (C*101)).and_eventually (Board.large C)).mono ?_
  rintro s ⟨⟨S,hS,hp⟩,hL⟩ B hs e d d' hm
  subst s
  let I := Board.Index B.b
  have hb : 3 ≤ (B.b : ℝ) := by
    have hs3 : 3 ≤ B.s := by exact_mod_cast ((by norm_num : (3:ℝ) ≤ 10610).trans hL.abs)
    exact_mod_cast hs3.trans ((Nat.le_self_pow (by decide) _).trans hm.b_low)
  have hcard : Nat.card I ≤ B.b ^ 101 := by exact_mod_cast Board.card_index_le hb
  have hr : Fintype.card I ≤ Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [pow_mul] at hS
    exact hcard.trans ((Nat.pow_le_pow_left hm.b_high _).trans hS)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hr
  let p i := (f i).1
  obtain ⟨K,hK⟩ := Board.allocate hL hm p (fun i => (hp _ (f i).2).1)
  exact ⟨I,inferInstance,p,K, Subtype.val_injective.comp f.injective, fun i => hp _ (f i).2, hK⟩
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Readout.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Readout
open Probe MatrixApprox
open Arith
public abbrev Slots (B : Board) (Aux : Type) :=
  (B.Ia → ZMod B.n) × (B.Ib → ZMod B.n) × Aux
section
variable (B : Board) (a : ZMod B.n → ℂ) (D : ℝ) {S : Type} [Fintype S]
public def Reference (ga : B.RailA → Matrix S S ℂ) (gb : B.RailB → Matrix S S ℂ) : Prop :=
  let r := (B.s : ℝ)^(-2000000 : ℤ) * Nat.card S
  let h := -(D ^ (0.9 : ℝ))
  ∃ (Aux : Type) (_ : Fintype Aux) (_ : DecidableEq Aux)
      (g₀ g₁ g₂ : Coord (Slots B Aux) S ℂ),
    (∀ x, Near r h (g₁.change g₀ (ga x))
      (Matrix.diagonal (fun i => ∏ j, a (i.1 j) ^ (x j).val))) ∧
    (∀ y, Near r h (g₂.change g₁ (gb y))
      (Matrix.diagonal (fun i => ∏ j, a (i.2.1 j) ^ (y j).val)))
public def Save (ga : B.RailA → Matrix S S ℂ) (gb : B.RailB → Matrix S S ℂ) : Prop :=
  (∀ x, MatSmall ((B.s : ℝ)^200 * D) (ga x)) ∧
  (∀ y, MatSmall ((B.s : ℝ)^200 * D) (gb y)) ∧
  Braid.CleanNear B.s B.n B.payloadA B.N
    ((B.s : ℝ)^(-2000000 : ℤ) * Nat.card S) (-((B.s : ℝ)^2000000 * D)) ga gb
end
open Filter
public def NoApprox : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ B : Board, B.s = s → B.Valid →
    ∀ a : ZMod B.n → ℂ, Function.Injective a → (∀ z, ‖a z‖ = 1) →
    ∀ᶠ D : ℝ in atTop, ∀ (S : Type) [Fintype S] [Nonempty S],
      logCard S ≤ D ^ (0.0001 : ℝ) →
      ∀ (A : B.RailA → Matrix S S qbar) (C : B.RailB → Matrix S S qbar),
      affineHeight (fun i : B.RailA × S × S => A i.1 i.2.1 i.2.2) ≤ (B.s : ℝ)^100 * D →
      affineHeight (fun i : B.RailB × S × S => C i.1 i.2.1 i.2.2) ≤ (B.s : ℝ)^100 * D →
      Reference B a D (fun x => (A x).map (↑)) (fun y => (C y).map (↑)) →
      ¬ Often (1 / B.s) (fun σ => Save B D
        (fun x => (A x).map (fun z => (σ z : ℂ))) (fun y => (C y).map (fun z => (σ z : ℂ))))
end OAI.NumberTheory.Transcendence.Exponential.Readout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
public structure Layout (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, rel s x (f s)
variable {S S' X Y Z I K : Type}
namespace Layout
theorem ext {L M : Layout S X} (h : ∀ s x y, L.rel s x y ↔ M.rel s x y) : L = M := by
  have : L.rel = M.rel := by funext s x y; exact propext (h s x y)
  cases L; cases M; cases this; rfl
@[simp]
theorem refl (L : Layout S X) (s : S) (x : X) : L.rel s x x :=
  (L.equivalence s).refl x
theorem symm (L : Layout S X) {s : S} {x y : X} (h : L.rel s x y) : L.rel s y x :=
  (L.equivalence s).symm h
theorem trans (L : Layout S X) {s : S} {x y z : X}
    (h : L.rel s x y) (k : L.rel s y z) : L.rel s x z :=
  (L.equivalence s).trans h k
public def atom (s : S) (X : Type) : Layout S X where
  rel t x y := t = s → x = y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  separate h := h s rfl
  glue _ f := ⟨_, fun _ e => congrArg f e.symm⟩
@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl
public def subsingle (S X : Type) [Subsingleton X] : Layout S X where
  rel _ _ _ := True
  equivalence _ := ⟨fun _ => ⟨⟩, id, fun _ => id⟩
  separate _ := Subsingleton.elim ..
  glue x _ := ⟨x, fun _ => ⟨⟩⟩
public def prod (L : Layout S X) (M : Layout S Y) : Layout S (X × Y) where
  rel s a b := L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence s :=
    ⟨fun a => ⟨L.refl s a.1, M.refl s a.2⟩,
      fun h => ⟨L.symm h.1, M.symm h.2⟩,
      fun h k => ⟨L.trans h.1 k.1, M.trans h.2 k.2⟩⟩
  separate h := Prod.ext (L.separate fun s => (h s).1) (M.separate fun s => (h s).2)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue a.1 fun s => (f s).1
    obtain ⟨y,hy⟩ := M.glue a.2 fun s => (f s).2
    exact ⟨(x,y), fun s => ⟨hx s, hy s⟩⟩
public def pi {A : I → Type} (L : ∀ i, Layout S (A i)) : Layout S (∀ i, A i) where
  rel s a b := ∀ i, (L i).rel s (a i) (b i)
  equivalence s :=
    ⟨fun a i => (L i).refl s (a i),
      fun h i => (L i).symm (h i),
      fun h k i => (L i).trans (h i) (k i)⟩
  separate h := funext fun i => (L i).separate fun s => h s i
  glue a f := by
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice fun i => (L i).glue (a i) fun s => f s i
    exact ⟨x, fun s i => hx i s⟩
public def comap (L : Layout S X) (e : Y ≃ X) : Layout S Y where
  rel s a b := L.rel s (e a) (e b)
  equivalence s := ⟨fun a => L.refl s (e a), fun h => L.symm h, fun h k => L.trans h k⟩
  separate h := e.injective (L.separate h)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue (e a) fun s => e (f s)
    exact ⟨e.symm x, by simpa only [Equiv.apply_symm_apply]⟩
public def map (L : Layout S X) (f : S → S') : Layout S' X where
  rel t x y := ∀ s, f s = t → L.rel s x y
  equivalence t :=
    ⟨fun x s _ => L.refl s x,
      fun h s e => L.symm (h s e),
      fun h k s e => L.trans (h s e) (k s e)⟩
  separate h := L.separate fun s => h (f s) s rfl
  glue x g := by
    obtain ⟨y,hy⟩ := L.glue x fun s => g (f s)
    exact ⟨y, fun t s e => e ▸ hy s⟩
public abbrev pow (L : Layout S X) (n : ℕ) : Layout S (Fin n → X) := pi (fun _ => L)
public abbrev wire (s t : S) (X : Type) := (atom s X).prod (atom t X)
public abbrev triple (s t u : S) (X : Type) := (atom s X).prod (wire t u X)
public abbrev shared (f : I → S) (X : Type) := pi (fun i => atom (f i) X)
variable (L : Layout S X) (M : Layout S Y)
@[simp]
theorem rel_subsingle [Subsingleton X] (s : S) (x y : X) :
    (subsingle S X).rel s x y := trivial
@[simp]
theorem rel_prod (s : S) (a b : X × Y) :
    (L.prod M).rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2 := Iff.rfl
@[simp]
theorem rel_pi {A : I → Type} (Ls : ∀ i, Layout S (A i)) (s : S) (a b : ∀ i, A i) :
    (pi Ls).rel s a b ↔ ∀ i, (Ls i).rel s (a i) (b i) := Iff.rfl
@[simp]
theorem rel_comap (e : Y ≃ X) (s : S) (a b : Y) :
    (L.comap e).rel s a b ↔ L.rel s (e a) (e b) := Iff.rfl
@[simp]
theorem rel_map (f : S → S') (t : S') (x y : X) :
    (L.map f).rel t x y ↔ ∀ s, f s = t → L.rel s x y := Iff.rfl
public def supp : Set S := {s | ∃ x y, ¬ L.rel s x y}
theorem rel_of_notMem {s : S} (h : s ∉ L.supp) (x y : X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩
public def At (s : S) (f : X → K) : Prop :=
  ∀ x y, L.rel s x y → f x = f y
public def Local (f : X → Y) : Prop :=
  ∀ s, ∀ ⦃x y⦄, L.rel s x y → M.rel s (f x) (f y)
public def Pure [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x
public def Res (L : Layout S X) [CommSemiring K] (T : X → K)
    (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x,y)
theorem res_iff [Fintype X] [CommSemiring K] (T : X → K) (U : Y → K) :
    L.Res T M U ↔ ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x,y) := by
  simp only [Res, finsum_eq_sum_of_fintype]
end Layout
public def tmul [Mul K] (T : X → K) (U : Y → K) : X × Y → K :=
  fun p => T p.1 * U p.2
public def tpi [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) : (∀ i, A i) → K :=
  fun x => ∏ i, T i (x i)
public abbrev tpow [CommMonoid K] (T : X → K) (n : ℕ) : (Fin n → X) → K :=
  tpi (fun _ => T)
@[simp] theorem tmul_apply [Mul K] (T : X → K) (U : Y → K) (p : X × Y) :
    tmul T U p = T p.1 * U p.2 := rfl
@[simp] theorem tpi_apply [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) (x : ∀ i, A i) :
    tpi T x = ∏ i, T i (x i) := rfl
theorem tpow_apply [CommMonoid K] (T : X → K) (n : ℕ) (x : Fin n → X) :
    tpow T n x = ∏ i, T (x i) := rfl
open Classical
public def wire (X K : Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0
public def triple (X K : Type) [Zero K] [One K] : X × X × X → K :=
  fun p => if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0
public def shared (I X K : Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j, p i = p j then 1 else 0
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
public abbrev Plane := EuclideanSpace ℝ (Fin 2)
variable {S X : Type}
public def bits (X : Type) : ℝ := Real.logb 2 (Nat.card X)
public def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2
public structure Wires (S : Type) where
  E : Type
  [finE : Fintype E]
  src : E → S
  dst : E → S
  alphabet : E → Type
  [finA : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]
public noncomputable instance _inst_3ac4_finE_1 : {S : Type} → (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) → Fintype.{0} self.E := @_root_.OAI.NumberTheory.Transcendence.Tensor.Wires.finE
public noncomputable instance _inst_3ac4_finA_2 : {S : Type} → (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) → (i : self.E) → Fintype.{0} (self.alphabet i) := @_root_.OAI.NumberTheory.Transcendence.Tensor.Wires.finA
public noncomputable instance _inst_3ac4_nonempty_3 : ∀ {S : Type} (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) (i : self.E), Nonempty.{1} (self.alphabet i) := @_root_.OAI.NumberTheory.Transcendence.Tensor.Wires.nonempty
namespace Wires
variable (W : Wires S)
public abbrev Index := ∀ i, W.alphabet i × W.alphabet i
public def layout : Layout S W.Index :=
  Layout.pi fun i => Layout.wire (W.src i) (W.dst i) (W.alphabet i)
public def tensor (K : Type) [CommSemiring K] : W.Index → K :=
  tpi fun i => wire (W.alphabet i) K
public def cost [Dist S] : ℝ :=
  ∑ i, dist (W.src i) (W.dst i) * bits (W.alphabet i)
end Wires
variable [Dist S]
public def Supply (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∃ W : Wires S, W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T
public def ShortSupply (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → X → ℂ),
    (Fintype.card I : ℝ) ≤ (2 : ℝ)^r ∧ (∀ i, Supply L (U i) p) ∧ T = ∑ i, U i
public def TP (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ShortSupply (L.pow n) (tpow T n) ((p + ε) * n) (ε * n)
public structure Width (A : Set S) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  tp {I : Type} [Finite I] (f : I → S) (hf : ∀ i, f i ∈ A)
    (X : Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w * bits X)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Spec ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor
public inductive IsTarget : {X : Type} → Layout Plane X → (X → ℂ) → ℝ → Prop where
  | wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b * bits A)
  | triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A)
  | prod {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {p q : ℝ}
      (hT : IsTarget L T p) (hU : IsTarget M U q) :
      IsTarget (L.prod M) (tmul T U) (p + q)
  | pi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout Plane (X i)}
      {T : ∀ i, X i → ℂ} {w : I → ℝ}
      (h : ∀ i, IsTarget (L i) (T i) (w i)) :
      IsTarget (Layout.pi L) (tpi T) (∑ i, w i)
  | reindex {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {w : ℝ}
      (h : IsTarget L T w) (e : Z ≃ X)
      (he : ∀ s x y, M.rel s x y ↔ L.rel s (e x) (e y))
      (hU : ∀ z, U z = T (e z)) :
      IsTarget M U w
public class RobustPrice : Prop where
  obstruction {X : Type} [Fintype X] {L : Layout Plane X}
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w)
    {u v : ℕ} {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ Z D : (Fin n → X) → ℂ,
        TP (L.pow n) Z ((w - g) * n) ∧
        TP (L.pow n) D ((w + h) * n) ∧
        (∀ x, ∃ c : ℤ, Z x = (c : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ c : ℤ, D x = (2 : ℂ)^(v*n) * c) ∧
        ∑ x, ‖tpow Y n x - Z x - D x‖ ≤ ((2 : ℝ)^n)⁻¹
namespace IsTarget
variable {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
theorem pow (h : IsTarget L Y w) (n : ℕ) :
    IsTarget (L.pow n) (tpow Y n) (w * n) := by
  simpa [mul_comm] using IsTarget.pi fun _ : Fin n => h
theorem finite (h : IsTarget L Y w) : Finite X := by
  induction h with
  | wire => infer_instance
  | triple => infer_instance
  | prod => infer_instance
  | pi => infer_instance
  | reindex _ e => exact Finite.of_equiv _ e.symm
theorem zero_or_one (h : IsTarget L Y w) (x : X) : Y x = 0 ∨ Y x = 1 := by
  induction h with
  | wire => unfold Tensor.wire; split <;> simp
  | triple => unfold Tensor.triple; split <;> simp
  | prod _ _ iT iU =>
    rw [tmul_apply]
    rcases iT x.1 with e | e
    · exact .inl (by rw [e, zero_mul])
    rw [e, one_mul]
    exact iU _
  | @pi I _ A _ T _ _ ih =>
    rw [tpi_apply]
    by_cases he : ∃ i, T i (x i) = 0
    · obtain ⟨i, hi⟩ := he
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (ih i (x i)).resolve_left fun hi => he ⟨i, hi⟩)
  | reindex _ e _ hU ih => rw [hU]; exact ih (e _)
theorem exists_one (h : IsTarget L Y w) : ∃ x, Y x = 1 := by
  induction h with
  | wire _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a), by simp [Tensor.wire]⟩
  | triple _ _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a, a), by simp [Tensor.triple]⟩
  | prod _ _ iT iU =>
    obtain ⟨x, hx⟩ := iT
    obtain ⟨y, hy⟩ := iU
    exact ⟨(x, y), by simp [hx, hy]⟩
  | pi _ ih =>
    obtain ⟨x, hx⟩ := Classical.axiomOfChoice ih
    exact ⟨x, by simp [hx]⟩
  | reindex _ e _ hU ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨e.symm x, by rw [hU, e.apply_symm_apply, hx]⟩
theorem nonempty (h : IsTarget L Y w) : Nonempty X := by
  obtain ⟨x, _⟩ := h.exists_one
  exact ⟨x⟩
theorem ne_zero (h : IsTarget L Y w) : Y ≠ 0 := by
  rintro rfl
  obtain ⟨_, h⟩ := h.exists_one
  exact zero_ne_one h
end IsTarget
theorem Wires.isTarget (W : Wires Plane) : IsTarget W.layout (W.tensor ℂ) W.cost :=
  .pi fun _ => .wire ..
end OAI.NumberTheory.Transcendence.Tensor
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPower ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Polynomial Finset
section SplitPower
variable {I R S : Type*} [CommSemiring R] [CommSemiring S]
public def splitPower (n j : ℕ) (a b : I → R) (i : Fin n → I) : R :=
  (∏ k, (C (a (i k)) + X * C (b (i k)))).coeff j
lemma coeff_prod_affine [DecidableEq I] (s : Finset I) (a b : I → R) (j : ℕ) :
    (∏ k ∈ s, (C (a k) + X * C (b k))).coeff j =
      ∑ t ∈ s.powersetCard j, (∏ k ∈ t, b k) * ∏ k ∈ s \ t, a k := by
  have h : s.powersetCard j = s.powerset.filter (fun t ↦ j = t.card) := by
    ext; simp [eq_comm]
  simp_rw [add_comm (C _) (X * _)]
  rw [Finset.prod_add, finsetSum_coeff, h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_mul_distrib, prod_const, mul_assoc, ← _root_.map_prod C, ← _root_.map_prod C,
    ← _root_.map_mul C, mul_comm, coeff_C_mul_X_pow]
lemma splitPower_sum (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, (∏ k ∈ s, b (i k)) * ∏ k ∈ univ \ s, a (i k) :=
  coeff_prod_affine univ (a ∘ i) (b ∘ i) j
lemma splitPower_sum_ite (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, ∏ k, if k ∈ s then b (i k) else a (i k) := by
  have h (s : Finset (Fin n)) : univ \ s = univ.filter (· ∉ s) := by ext; simp
  simp [splitPower_sum, Finset.prod_ite, h]
lemma map_splitPower (φ : R →+* S) (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    φ (splitPower n j a b i) = splitPower n j (φ ∘ a) (φ ∘ b) i := by
  unfold splitPower
  rw [← coeff_map, Polynomial.map_prod]
  simp
lemma splitPower_perm (n j : ℕ) (a b : I → R) (i : Fin n → I) (e : Equiv.Perm (Fin n)) :
    splitPower n j a b (i ∘ e) = splitPower n j a b i := by
  unfold splitPower
  rw [← Equiv.prod_comp e (fun k ↦ C (a (i k)) + X * C (b (i k)))]
  rfl
lemma splitPower_zero (n : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n 0 a b i = ∏ k, a (i k) := by
  simp [splitPower_sum]
lemma splitPower_of_lt {n j : ℕ} (h : n < j) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i = 0 := by
  rw [splitPower_sum, Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]
lemma splitPower_smul_right (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j a (z • b) i = z ^ j * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, (mem_powersetCard.mp hs).2, mul_assoc]
lemma splitPower_smul_left (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j (z • a) b i = z ^ (n - j) * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, Finset.card_sdiff_of_subset, (mem_powersetCard.mp hs).2]
  exact mul_left_comm _ _ _
end SplitPower
section SplitDot
variable {I R S : Type*} [Finite I] [CommRing R] [CommRing S] {n : ℕ}
public def splitDot (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) : R :=
  letI := Fintype.ofFinite (Fin n → I)
  ∑ i, (f i : R) * splitPower n j a b i
lemma splitDot_sum [inst : Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b = ∑ i, (f i : R) * splitPower n j a b i := by
  rw [show inst = Fintype.ofFinite _ from Subsingleton.elim _ _]
  rfl
lemma map_splitDot (φ : R →+* S) (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    φ (splitDot f j a b) = splitDot f j (φ ∘ a) (φ ∘ b) := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, map_sum, map_mul, map_intCast, map_splitPower]
lemma splitDot_zero [Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 a b = ∑ i, (f i : R) * ∏ k, a (i k) := by
  simp [splitDot_sum, splitPower_zero]
lemma splitDot_of_lt (f : (Fin n → I) → ℤ) {j : ℕ} (h : n < j) (a b : I → R) :
    splitDot f j a b = 0 := by
  let := Fintype.ofFinite I
  simp [splitDot_sum, splitPower_of_lt h]
lemma splitDot_smul_left (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j (z • a) b = z ^ (n - j) * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
lemma splitDot_smul_right (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j a (z • b) = z ^ j * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
public def PairVanishes (f : (Fin n → I) → ℤ) (θ : ℝ) (a b : I → R) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ θ * n → splitDot f j a b = 0
namespace PairVanishes
variable {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}
lemma mono (h : PairVanishes f θ a b) {θ' : ℝ} (h' : θ' ≤ θ) :
    PairVanishes f θ' a b :=
  fun j hj ↦ h j (hj.trans <| mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _))
lemma of_le_degree (h : ∀ j : ℕ, (j : ℝ) ≤ θ * n → j ≤ n → splitDot f j a b = 0) :
    PairVanishes f θ a b := by
  intro j hj
  exact (le_or_gt j n).elim (h j hj) (fun h' ↦ splitDot_of_lt f h' a b)
lemma map (h : PairVanishes f θ a b) (φ : R →+* S) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) := by
  intro j hj
  rw [← map_splitDot, h j hj, map_zero]
lemma map_iff (φ : R →+* S) (hi : Function.Injective φ) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) ↔ PairVanishes f θ a b := by
  refine ⟨fun h j hj ↦ hi ?_, fun h ↦ h.map _⟩
  rw [map_splitDot, h j hj, map_zero]
lemma smul_left (h : PairVanishes f θ a b) (z : R) :
    PairVanishes f θ (z • a) b := by
  intro j hj
  rw [splitDot_smul_left, h j hj, mul_zero]
lemma smul_right (h : PairVanishes f θ a b) (z : R) :
    PairVanishes f θ a (z • b) := by
  intro j hj
  rw [splitDot_smul_right, h j hj, mul_zero]
end PairVanishes
end SplitDot
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
variable {I X : Type}
public structure Atom (Cheap : (I → ℂ) → ℝ → Prop) (B p : ℝ) (T : I → qbar) : Prop where
  integral (i : I) : IsIntegral ℤ (T i)
  house (σ : qbar →+* ℂ) (i : I) : ‖σ (T i)‖ ≤ (2 : ℝ) ^ B
  cheap (σ : qbar →+* ℂ) : Cheap (σ ∘ T) p
public structure EntryLift (I X : Type) where
  row : X → I
  sign : X → ℤ
  bound (x : X) : |sign x| ≤ 1
public def EntryLift.act (E : EntryLift I X) (T : I → ℂ) : X → ℂ :=
  fun x => E.sign x * T (E.row x)
public class Multiplicity : Prop where
  lift {I X : Type} [Finite I] {L : Layout Plane X}
      {E : EntryLift I X} {Y : I → ℤ} {w : ℝ}
      (hY : IsTarget L (E.act fun i => Y i) w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 100 ≤ B)
      (hI : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T : I → ℂ, TP L (E.act T) (w + h))
      (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
      (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → I) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : I → qbar, Atom (fun T => TP L (E.act T)) B (w-g) a →
        Atom (fun T => TP L (E.act T)) B (w+d) b → PairVanishes f θ a b
theorem Multiplicity.exists_sep [Multiplicity] [Finite X] {L : Layout Plane X}
    {Y : X → ℤ} {w : ℝ}
    (hY : IsTarget L (fun x => Y x) w)
    (hwidth : Width L.supp 100)
    {B h g d θ : ℝ} (hB : 100 ≤ B)
    (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
    (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
    (hexpensive : ∀ T, TP L T (w + h))
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
    (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → X) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : X → qbar, Atom (TP L) B (w-g) a →
        Atom (TP L) B (w+d) b → PairVanishes f θ a b := by
  let E : EntryLift X X := ⟨id, fun _ => 1, by simp⟩
  have act (T) : E.act T = T := by funext; simp [E, EntryLift.act]
  simpa only [act] using
    Multiplicity.lift (E := E) (Y := Y) (w := w) (by rwa [act]) hwidth hB hX hX
      hg hgd hd hdh (fun _ => hexpensive _) hθ hθ' hrate
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.ZariskiCurve ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {K ι : Type*} [Field K]
public def zcl (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}
theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx
@[simp] theorem zcl_idem (S : Set (ι → K)) :
    zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_zcl _)
theorem mapsTo_zcl_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)
theorem mapsTo_zcl_of_mul (s : ι → K) {S : Set (ι → K)}
    (hs : Set.MapsTo (fun x i ↦ s i * x i) S S) :
    Set.MapsTo (fun x i ↦ s i * x i) (zcl S) (zcl S) := by
  let f (i : ι) : MvPolynomial ι K := MvPolynomial.C (s i) * MvPolynomial.X i
  have heval (x : ι → K) (i : ι) : MvPolynomial.eval x (f i) = s i * x i := by simp [f]
  simpa only [heval] using mapsTo_zcl_of_polynomial f (S := S) (T := S)
    (by simpa only [heval] using hs)
theorem polynomialCurve_zero_mem_zcl [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ zcl S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]
open MvPolynomial
theorem zcl_eq_zeroLocus (S : Set (ι → K)) :
    zcl S = zeroLocus K (vanishingIdeal K S) :=
  rfl
theorem zcl_mono {S T : Set (ι → K)} (h : S ⊆ T) : zcl S ⊆ zcl T :=
  fun _ hx p hp ↦ hx p fun _ hy ↦ hp _ (h hy)
theorem mem_zcl_iff {S : Set (ι → K)} {x : ι → K} :
    x ∈ zcl S ↔ ∀ p : MvPolynomial ι K, (∀ y ∈ S, eval y p = 0) → eval x p = 0 :=
  Iff.rfl
theorem zcl_subset_zcl {S T : Set (ι → K)} (h : S ⊆ zcl T) : zcl S ⊆ zcl T := by
  simpa using zcl_mono h
@[simp] theorem zcl_univ : zcl (Set.univ : Set (ι → K)) = Set.univ :=
  Set.univ_subset_iff.mp (subset_zcl _)
@[simp] theorem zcl_empty : zcl (∅ : Set (ι → K)) = ∅ := by
  simp [zcl_eq_zeroLocus, vanishingIdeal_empty]
theorem isClosed_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] (S : Set (ι → K)) :
    IsClosed (zcl S) := by
  simp only [zcl, Set.ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval p)
theorem closure_subset_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (S : Set (ι → K)) : closure S ⊆ zcl S :=
  closure_minimal (subset_zcl _) (isClosed_zcl _)
theorem zcl_pi (s : ι → Set K) (hs : ∀ i, (s i).Infinite) :
    zcl (Set.univ.pi s) = Set.univ := by
  refine Set.eq_univ_of_forall fun x p hp ↦ ?_
  rw [show p = 0 from funext_set s hs (by simpa using hp), map_zero]
theorem mem_zcl_of_grid {σ : Type*} {S : Set (ι → K)} (P : ι → MvPolynomial σ K)
    (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → (eval x ∘ P) ∈ S) (y : σ → K) :
    (eval y ∘ P) ∈ zcl S := by
  apply mapsTo_zcl_of_polynomial P (S := Set.univ.pi s)
  · exact fun x hx ↦ h x (fun i ↦ hx i (Set.mem_univ i))
  · simp [zcl_pi s hs]
theorem mem_zcl_of_map_grid {k σ : Type*} [Field k] {S : Set (ι → K)} (φ : k →+* K)
    (P : ι → MvPolynomial σ k) (s : σ → Set k) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → k, (∀ i, x i ∈ s i) → (φ ∘ eval x ∘ P) ∈ S) (y : σ → K) :
    (eval₂Hom φ y ∘ P) ∈ zcl S := by
  have he : eval₂Hom φ y ∘ P = eval y ∘ (map φ ∘ P) :=
    funext fun i ↦ (eval_map φ y (P i)).symm
  rw [he]
  refine mem_zcl_of_grid _ (fun i ↦ φ '' s i)
    (fun i ↦ (hs i).image φ.injective.injOn) ?_ _
  rintro z hz
  choose x hx hxz using hz
  rw [← show φ ∘ x = z from funext hxz,
    ← show φ ∘ eval x ∘ P = eval (φ ∘ x) ∘ (map φ ∘ P) from
      funext fun i ↦ map_eval φ x (P i)]
  exact h x hx
variable (K) in
theorem infinite_roots [CharZero K] [IsAlgClosed K] :
    Set.Infinite {x : K | IsOfFinOrder x} := by
  intro hc
  let := hc.fintype
  let S := {x : K | IsOfFinOrder x}
  let f (x : S) : S := ⟨x.val ^ 2, IsOfFinOrder.pow x.property⟩
  have hf : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by decide)
    exact ⟨⟨x, IsOfFinOrder.of_pow hy (by decide)⟩, rfl⟩
  have hneg : IsOfFinOrder (-1 : K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
  have h : f ⟨-1, hneg⟩ = f ⟨1, IsOfFinOrder.one⟩ := by simp [f]
  have hn : (-1 : K) = 1 := congrArg Subtype.val (hf h)
  exact (by norm_num : (-1 : K) ≠ 1) hn
lemma isIntegral_root {x : K} (hx : IsOfFinOrder x) : IsIntegral ℤ x := by
  obtain ⟨n, hn, h⟩ := hx.exists_pow_eq_one
  exact IsIntegral.of_pow hn (h.symm ▸ isIntegral_one)
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.TransferSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
variable {X : Type}
public def packet (L : Layout Plane X) (B p : ℝ) : Set (X → ℂ) :=
  zcl {U | ∃ a : X → qbar, Atom (TP L) B p a ∧ (fun x => (a x : ℂ)) = U}
public structure Saving (L : Layout Plane X) (B crude cheap H δ Q : ℝ) (T : X → qbar) : Prop where
  packet_mem : (fun x => (T x : ℂ)) ∈ packet L B crude
  height : Arith.affineHeight T ≤ H
  close : Arith.Often δ fun σ => ∃ U ∈ packet L B cheap,
    ∀ x, ‖(σ (T x) : ℂ) - U x‖ ≤ (2 : ℝ)^(-Q)
public class Transfer : Prop where
  obstruction {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
      (hY : IsTarget L Y w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 1000 ≤ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hg' : g ≤ 1) (hd : 1000 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T, TP L T (w + h))
      (hθ : 0 < θ) (hθ' : θ ≤ 1/4)
      (hrate : 10^4 * √θ * d ≤ g)
      {H δ Q P : ℝ} (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
      (hsaving : 10^10 * B * h/g + 10^4 * H ≤ δ * Q * θ)
      (href : 10^10 * B * h/g ≤ P * θ)
      {U : X → ℂ}
      (hU : U ∈ zcl {V | ∃ T, Saving L B (w+d) (w-g) H δ Q T ∧
        (fun x => (T x : ℂ)) = V})
      (hclose : ∀ x, ‖Y x - U x‖ ≤ (2 : ℝ)^(-P)) :
    False
end OAI.NumberTheory.Transcendence.Tensor.Dual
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
public def jointField (x : ι → K) : IntermediateField ℚ K := adjoin ℚ (Set.range x)
lemma jointDegree_eq (x : ι → K) : jointDegree x = Module.finrank ℚ (jointField x) := rfl
lemma mem_jointField (x : ι → K) (i : ι) : x i ∈ jointField x :=
  subset_adjoin ℚ _ ⟨i, rfl⟩
lemma jointField_le {F : IntermediateField ℚ K} :
    jointField x ≤ F ↔ ∀ i, x i ∈ F :=
  adjoin_le_iff.trans Set.range_subset_iff
lemma jointField_mono (h : Set.range x ⊆ Set.range y) :
    jointField x ≤ jointField y :=
  adjoin.mono ℚ _ _ h
public def jointRep (x : ι → K) (i : ι) : jointField x := ⟨x i, mem_jointField x i⟩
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
public abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val
public abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]
section
variable (p : Option Nat.Primes)
public instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
public instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance
public instance : CharZero (closureAt p) := by cases p <;> infer_instance
public instance : CharZero (completedAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance
public instance : CompleteSpace (completedAt p) := by cases p <;> infer_instance
public instance : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance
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
public structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base
namespace Emb
variable {K L : Type*} [Field K] [Field L] (v : Emb K)
public def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom
lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl
public def abv : AbsoluteValue K ℝ := NumberField.place v.hom
@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl
@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]
lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..
public def arch (c : ℝ) : ℝ := if v.base = none then c else 0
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
public def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩
section
variable (f : K →+* L) (w : Emb L)
@[simp] lemma base_comap : (w.comap f).base = w.base := rfl
lemma hom_comap : (w.comap f).hom = w.hom.comp f := rfl
lemma cHom_comap : (w.comap f).cHom = w.cHom.comp f := rfl
@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl
@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl
end
public def light (f : Emb K → ℝ) : Prop :=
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
public def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose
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
public structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field
namespace Stage
variable {K}
public instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd
public instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩
public instance : Preorder (Stage K) := Preorder.lift field
public instance : IsDirectedOrder (Stage K) :=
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
public def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose
lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x
variable [CharZero A]
public def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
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
public def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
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
public def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))
lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl
variable (K) in
public def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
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
public instance : Nonempty (Emb L) := base_surjective.nonempty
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
public def completedEquiv : (K →+* closureAt p) ≃ (K →+* completedAt p) :=
  (RingHom.equivRatAlgHom K (closureAt p)).trans
    ((Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits _ _ (fun _ ↦ IsAlgClosed.splits _)).trans
      (RingHom.equivRatAlgHom K (completedAt p)).symm)
public abbrev ofCompleted (κ : K →+* completedAt p) : Emb K :=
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
public abbrev FinPlace := HeightOneSpectrum (𝓞 K)
public inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)
variable {K}
variable {L : Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v : FinPlace K)
public def resPrime : Nat.Primes :=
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
public abbrev place : Place K := .fin v
public def e : ℕ := v.asIdeal.ramificationIdx ℤ
public def f : ℕ := v.asIdeal.inertiaDeg ℤ
public def deg : ℕ := v.e * v.f
lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..
lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..
lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos
public def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
public def abv : AbsoluteValue K ℝ where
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
public def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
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
public abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}
variable {p : ℕ}
namespace PPlace
public def place (v : PPlace K p) : Place K := .fin v.val
public def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩
end PPlace
namespace Place
variable (v : Place K)
public def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv
public def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg
public def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime
public def IsInf : Prop := v.base = none
public def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)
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
public def comap (f : K →+* L) (w : Place L) : Place K := match w with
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
public structure Completion where
  toRaw : AbsoluteValue.Completion v.abv
public def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl
public instance : NormedField v.Completion :=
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
public def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }
public instance : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }
public instance : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl
public instance : CompleteSpace v.Completion :=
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
public instance : NontriviallyNormedField v.Completion :=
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
public instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
public instance (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)
section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)
include hf
omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)
public def extend : v.Completion →+* F :=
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
public def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹
lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))
lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step
lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]
lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step
public def valToReal : ℤᵐ⁰ → ℝ :=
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
public instance : Subsingleton (PPlace ℚ p) :=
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
public instance : Fintype (PPlace K p) :=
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
public instance (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype
lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm
public instance : Countable (Place K) :=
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
public def ofHom (σ : K →+* F) : PPlace K p :=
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
public abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ
public instance : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩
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
public instance : NormedAlgebra ℚ_[p] v.place.Completion where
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
public instance : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩
public instance proper : ProperSpace v.place.Completion :=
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
public def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose
@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x
variable (F) in
public def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)
public def embedding : K →+* PadicAlgCl p :=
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
public def place : Emb K → Place K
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
public def logs (x : ι → K) : ℝ := log (⨆ i, v.abv (x i))
public def logsAff (x : ι → K) : ℝ := v.logs (fun o ↦ Option.elim o 1 x)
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
public def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)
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
public structure Budget (f : Emb K → ℝ) (a : ℝ) : Prop where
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

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RationalPoint ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
variable {K : Type} [Field K] [Algebra K ℂ]
theorem isRationalPoint_iff {z : ℂ} :
    IsRationalPoint K z ↔ z ∈ Set.range (algebraMap K ℂ) := by
  constructor
  · intro h
    have : CharZero K := CharZero.of_module ℂ
    exact (Fields.fixed_iff K z).mp (fun σ => h _ (fixes_algEquiv σ))
  · rintro ⟨x,rfl⟩
    exact isRationalPoint_algebraMap x
theorem isRationalPoint_iff_mem {F : IntermediateField K ℂ} {z : ℂ} :
    IsRationalPoint F z ↔ z ∈ F := by
  rw [isRationalPoint_iff]
  exact ⟨by rintro ⟨x,rfl⟩; exact x.2, fun h => ⟨⟨_,h⟩, rfl⟩⟩
variable {m n : Type}
theorem isRationalPoint_matrix_iff_range {A : Matrix m n ℂ} :
    IsRationalPoint K A ↔ ∃ A' : Matrix m n K, A'.map (algebraMap K ℂ) = A := by
  rw [isRationalPoint_matrix_iff]
  simp_rw [isRationalPoint_iff, Set.mem_range]
  exact ⟨fun h => by
    choose f hf using h
    exact ⟨of f, Matrix.ext hf⟩, by
    rintro ⟨A',rfl⟩ i j
    exact ⟨_,rfl⟩⟩
theorem isRationalPoint_gl_iff_range [Fintype n] [DecidableEq n] {g : GL n ℂ} :
    IsRationalPoint K g ↔ ∃ g' : GL n K,
      GeneralLinearGroup.map (algebraMap K ℂ) g' = g := by
  rw [isRationalPoint_gl_iff, isRationalPoint_matrix_iff_range]
  constructor
  · rintro ⟨A, hA⟩
    have u : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      apply ne_zero_of_map (f := algebraMap K ℂ)
      change (algebraMap K ℂ).mapMatrix A = g.val at hA
      rw [RingHom.map_det, hA]
      exact ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
    exact ⟨u.unit, Units.ext hA⟩
  · rintro ⟨g',rfl⟩
    exact ⟨g'.val,rfl⟩
namespace IsRationalPoint
variable [Fintype n] [Fintype m] {A : Matrix m n ℂ}
theorem exists_leftInverse [DecidableEq n]
    (h : IsRationalPoint K A) (hA : Function.Injective A.mulVec) :
    ∃ B : Matrix n m ℂ, IsRationalPoint K B ∧ B * A = 1 := by
  classical
  obtain ⟨A,rfl⟩ := isRationalPoint_matrix_iff_range.mp h
  have hi : Function.Injective (toLin' A) := by
    intro v w hvw
    have e : algebraMap K ℂ ∘ v = algebraMap K ℂ ∘ w := by
      apply hA
      funext i
      change A *ᵥ v = A *ᵥ w at hvw
      rw [← RingHom.map_mulVec, ← RingHom.map_mulVec, hvw]
    exact funext fun i => (algebraMap K ℂ).injective (congrFun e i)
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨B,rfl⟩ := toLin'.surjective f
  have he : B * A = 1 := toLin'.injective (by rw [toLin'_mul, hf, toLin'_one])
  refine ⟨B.map (algebraMap K ℂ), isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩, ?_⟩
  rw [← Matrix.map_mul, he, Matrix.map_one] <;> simp
theorem exists_rightInverse [DecidableEq m]
    (h : IsRationalPoint K A) (hA : Function.Surjective A.mulVec) :
    ∃ B : Matrix n m ℂ, IsRationalPoint K B ∧ A * B = 1 := by
  have h' : IsRationalPoint K Aᵀ :=
    isRationalPoint_matrix_iff.mpr fun _ _ => isRationalPoint_matrix_iff.mp h _ _
  have ht : Function.Injective Aᵀ.mulVec := by
    obtain ⟨B,hB⟩ := mulVec_surjective_iff_exists_right_inverse.mp hA
    intro x y hxy
    have h := congr_arg Bᵀ.mulVec hxy
    rwa [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, hB, transpose_one,
      one_mulVec, one_mulVec] at h
  obtain ⟨B,hB,e⟩ := h'.exists_leftInverse ht
  exact ⟨Bᵀ, isRationalPoint_matrix_iff.mpr fun _ _ =>
    isRationalPoint_matrix_iff.mp hB _ _, by simpa using congr_arg transpose e⟩
end IsRationalPoint
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Group.Localization ===
section
section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial
variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]
theorem exists_GL_map (f : R →+* S) (hf : Function.Injective f)
    (g : GL n S) (hg : ∀ i, glEntries g i ∈ Set.range f) :
    ∃ h, GeneralLinearGroup.map f h = g := by
  choose a ha using hg
  let M (b : Bool) : Matrix n n R := of fun i j => a (b,i,j)
  have h₀ : f.mapMatrix (M false) = g.val := Matrix.ext fun i j => ha (false,i,j)
  have h₁ : f.mapMatrix (M true) = g.inv := Matrix.ext fun i j => ha (true,i,j)
  have hi : Function.Injective (f.mapMatrix (m := n)) :=
    fun _ _ h => Matrix.ext fun _ _ => hf (congrFun (congrFun h _) _)
  refine ⟨⟨M false, M true, hi ?_, hi ?_⟩, Units.ext h₀⟩
  · rw [_root_.map_mul, _root_.map_one, h₀, h₁, g.val_inv]
  · rw [_root_.map_mul, _root_.map_one, h₀, h₁, g.inv_val]
noncomputable local instance _linst_algMvPoly.{_su0, _su1, _su2} {R : Type _su0} {S : Type _su1} {σ : Type _su2} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
variable {σ : Type*}
theorem clear_poly_denoms (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    (p : MvPolynomial σ S) :
    ∃ r ∈ M, ∃ q, MvPolynomial.map (algebraMap R S) q = C (algebraMap R S r) * p := by
  obtain ⟨⟨q, y, r, hr, rfl⟩, h⟩ := IsLocalization.surj (M.map <| C (σ := σ)) p
  refine ⟨r, hr, q, ?_⟩
  rw [mul_comm]
  simpa only [MvPolynomial.algebraMap_def, map_C] using h.symm
theorem clear_poly_denoms_int (p : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ q, MvPolynomial.map (algebraMap ℤ ℚ) q = (d : MvPolynomial σ ℚ) * p := by
  obtain ⟨d, hd, q, h⟩ := clear_poly_denoms (nonZeroDivisors ℤ) p
  exact ⟨d, nonZeroDivisors.ne_zero hd, q, by simpa using h⟩
theorem map_GLRelations_localization (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    [Algebra R ℂ] [Algebra S ℂ] [IsScalarTower R S ℂ]
    (s : Set (GL n ℂ)) :
    (GLRelations R s).map (MvPolynomial.map (algebraMap R S)) = GLRelations S s := by
  rw [← comap_GLRelations R S, ← MvPolynomial.algebraMap_def]
  exact IsLocalization.map_under (M.map (C (σ := Bool × n × n))) _ _
theorem map_GLRelations_int (s : Set (GL n ℂ)) :
    (GLRelations ℤ s).map (MvPolynomial.map (algebraMap ℤ ℚ)) = GLRelations ℚ s :=
  map_GLRelations_localization (nonZeroDivisors ℤ) s
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PadicSpread ===
section
section
namespace OAI.NumberTheory.Transcendence
open Filter
universe u v
theorem primes_tendsto : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Subtype.val_injective.tendsto_cofinite
theorem primes_eventually_coprime {n : ℕ} (h : n ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, Nat.Coprime p.val n := by
  filter_upwards [primes_tendsto.eventually (eventually_gt_atTop n)] with p hp
  exact p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) hp)
theorem primes_eventually_isCoprime {z : ℤ} (h : z ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, IsCoprime z (p.val : ℤ) := by
  filter_upwards [primes_eventually_coprime (Int.natAbs_ne_zero.mpr h)] with p hp
  simpa [Int.isCoprime_iff_nat_coprime] using hp.symm
theorem norm_le_one_of_integral {F : Type*} [NormedField F] [IsUltrametricDist F]
    [a : Algebra ℤ F] {x : F} (hx : IsIntegral ℤ x) :
    ‖x‖ ≤ 1 := by
  cases Subsingleton.elim a (Ring.toIntAlgebra F)
  exact (Valuation.integer.integers NormedField.valuation).isIntegral_iff_v_le_one.mp hx.tower_top
section
variable {K : Type v} [Field K] [Algebra ℚ K] {x : K}
theorem primes_eventually_norm_le_one (hx : IsAlgebraic ℚ x) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (F : Type u) [NormedField F] [NormedAlgebra ℚ_[p.val] F] [IsUltrametricDist F],
      ∀ σ : K →+* F, ‖σ x‖ ≤ 1 := by
  obtain ⟨z, hz, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr hx).exists_integral_multiple
  filter_upwards [primes_eventually_isCoprime hz] with p hp F _ _ _ σ
  have h : ‖σ (z • x)‖ ≤ 1 := norm_le_one_of_integral (hi.map σ.toIntAlgHom)
  rwa [map_zsmul, zsmul_eq_mul, norm_mul, ← map_intCast (algebraMap ℚ_[p.val] F),
    norm_algebraMap, Padic.norm_intCast_eq_one_iff.mpr hp, norm_one, mul_one, one_mul] at h
theorem primes_eventually_norm_eq_one (hx : IsAlgebraic ℚ x) (hne : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (F : Type u) [NormedField F] [NormedAlgebra ℚ_[p.val] F] [IsUltrametricDist F],
      ∀ σ : K →+* F, ‖σ x‖ = 1 := by
  filter_upwards [primes_eventually_norm_le_one.{u} hx,
    primes_eventually_norm_le_one.{u} hx.inv] with p hp hp' F _ _ _ σ
  specialize hp' F σ
  rw [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero σ).mpr hne))] at hp'
  exact le_antisymm (hp F σ) hp'
theorem primes_eventually_padic_le_one (hx : IsAlgebraic ℚ x) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ σ : K →+* ℚ_[p.val], ‖σ x‖ ≤ 1 :=
  (primes_eventually_norm_le_one hx).mono fun _ hp => hp _
end
section
variable (R : Type*) [CommRing R] [a : Algebra ℤ R] [Algebra.FiniteType ℤ R]
theorem exists_numberField_specialization [CharZero R] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ Nonempty (R →+* K) := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  let A := TensorProduct ℤ ℚ R
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have hi : Function.Injective (Algebra.TensorProduct.includeLeft : ℚ →ₐ[ℤ] A) :=
    Algebra.TensorProduct.includeLeft_injective Int.cast_injective
  have : Nontrivial A := hi.nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have : Module.Finite ℚ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ m)
  have : NumberField (A ⧸ m) := NumberField.of_module_finite ℚ (A ⧸ m)
  let f : A ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨f.fieldRange, NumberField.of_ringEquiv _ _ f.equivFieldRange.toRingEquiv, ⟨?_⟩⟩
  exact f.equivFieldRange.toAlgHom.toRingHom.comp
    ((Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom)
variable {R} {K : Type*} [Field K] [NumberField K]
theorem primes_eventually_maps_integral (f : R →+* K) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ σ : K →+* ℚ_[p.val], ∀ x, ‖σ (f x)‖ ≤ 1 := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := R)
  have : ∀ᶠ p : Nat.Primes in cofinite, ∀ x ∈ s, ∀ σ : K →+* ℚ_[p.val], ‖σ (f x)‖ ≤ 1 :=
    (eventually_all_finset s).mpr fun x _ =>
      primes_eventually_padic_le_one (Algebra.IsAlgebraic.isAlgebraic (f x))
  filter_upwards [this] with p hp σ x
  let S : Subring R := (PadicInt.subring p.val).comap (σ.comp f)
  let S' : Subalgebra ℤ R := { S with algebraMap_mem' := intCast_mem S }
  have : Algebra.adjoin ℤ (s : Set R) ≤ S' := Algebra.adjoin_le (fun x hx => hp x hx σ)
  rw [hs] at this
  exact this (Algebra.mem_top (x := x))
variable (R) in
theorem exists_padic_specialization [CharZero R] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      ∀ᶠ p : Nat.Primes in cofinite, (K →+* ℚ_[p.val]) → Nonempty (R →+* ℤ_[p.val]) := by
  obtain ⟨K, hK, ⟨f⟩⟩ := exists_numberField_specialization R
  refine ⟨K, hK, ?_⟩
  filter_upwards [primes_eventually_maps_integral f] with p hp σ
  exact ⟨(σ.comp f).codRestrict (PadicInt.subring p.val) (hp σ)⟩
end
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Motion.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial Filter Arith.Local
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable {S : Set Nat.Primes} {A : Type}
    {G : Subgroup (GL m ℂ)} {H : Subgroup (GL n ℂ)}
    {ρ : ↥S × A → GL m ℂ}
public abbrev glValues {R : Type*} [CommRing R] (g : GL n R) : n × n → R :=
  fun ij => g.val ij.1 ij.2
lemma aeval_glValues_map_int {R T : Type*} [CommRing R] [CommRing T]
    [a : Algebra ℤ R] [b : Algebra ℤ T]
    (u : R →+* T) (x : GL n R) (f : MvPolynomial (n × n) ℤ) :
    aeval (glValues (GeneralLinearGroup.map u x)) f = u (aeval (glValues x) f) := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  cases Subsingleton.elim b (Ring.toIntAlgebra T)
  exact (comp_aeval_apply (glValues x) u.toIntAlgHom f).symm
lemma exists_pull_glValues (F : GL m ℂ → GL n ℂ)
    (hpoly : ∃ Q : n × n → MvPolynomial (m × m) ℚ,
      ∀ x i, aeval (glValues x) (Q i) = glValues (F x) i)
    (f : MvPolynomial (n × n) ℤ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ r : MvPolynomial (m × m) ℤ,
      ∀ x, aeval (glValues x) r = d * aeval (glValues (F x)) f := by
  obtain ⟨Q, hQ⟩ := hpoly
  obtain ⟨d, hd, r, hr⟩ := clear_poly_denoms_int
    (aeval Q (MvPolynomial.map (algebraMap ℤ ℚ) f))
  refine ⟨d, hd, r, fun x => ?_⟩
  rw [← aeval_map_algebraMap ℚ, hr, _root_.map_mul, _root_.map_intCast,
    comp_aeval_apply, aeval_map_algebraMap]
  rw [funext (hQ x)]
lemma Motion.map (h : Motion G S ρ) (F : GL m ℂ → GL n ℂ)
    (hpoly : ∃ Q : n × n → MvPolynomial (m × m) ℚ,
      ∀ x i, aeval (glValues x) (Q i) = glValues (F x) i)
    (hdom : ∀ f : MvPolynomial (n × n) ℤ,
      (∃ g ∈ H, aeval (glValues g) f ≠ 0) → ∃ x ∈ G, aeval (glValues (F x)) f ≠ 0)
    (hlift : ∀ᶠ p : S in cofinite,
      ∀ x : GL m ℤ_[p.val.val], ∃ y : GL n ℤ_[p.val.val],
        GeneralLinearGroup.map (stdEmbInt _) y = F (GeneralLinearGroup.map (stdEmbInt _) x)) :
    Motion H S (F ∘ ρ) := by
  intro f hf
  obtain ⟨d, hd, r, hr⟩ := exists_pull_glValues F hpoly f
  obtain ⟨x, hx, hFx⟩ := hdom f hf
  have : aeval (glValues x) r ≠ 0 := by
    rw [hr]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hd) hFx
  obtain ⟨K, hK, hρ⟩ := h r ⟨x, hx, this⟩
  refine ⟨K, hK, ?_⟩
  filter_upwards [hlift, hρ] with p hlift hp σ
  obtain ⟨a, g, hg, hu⟩ := hp σ
  obtain ⟨y, hy⟩ := hlift g
  refine ⟨a, y, hy.trans (congrArg F hg), ?_⟩
  have heq : aeval (glValues g) r = d * aeval (glValues y) f := by
    apply stdEmbInt_injective
    rw [_root_.map_mul, _root_.map_intCast,
      ← aeval_glValues_map_int, ← aeval_glValues_map_int, hr, hy]
  exact isUnit_of_mul_isUnit_right (heq ▸ hu : IsUnit ((d : ℤ_[p.val.val]) * aeval (glValues y) f))
lemma primes_eventually_rat_mem_stdEmbInt (x : ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, algebraMap ℚ ℂ x ∈ Set.range (stdEmbInt p.val) := by
  filter_upwards [primes_eventually_padic_le_one (isAlgebraic_algebraMap x (A := ℚ))]
    with p hp
  specialize hp (algebraMap ℚ _)
  refine ⟨⟨_, hp⟩, ?_⟩
  change stdEmb p.val (algebraMap ℚ ℚ_[p.val] ((algebraMap ℚ ℚ) x)) = algebraMap ℚ ℂ x
  simp [eq_ratCast]
lemma primes_eventually_lift_GL (a : GL m ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ y, GeneralLinearGroup.map (stdEmbInt p.val) y =
      GeneralLinearGroup.map (algebraMap ℚ ℂ) a := by
  filter_upwards [eventually_all.mpr
    fun i => primes_eventually_rat_mem_stdEmbInt (glEntries a i)] with p hp
  refine exists_GL_map _ (stdEmbInt_injective _) _ fun i => ?_
  rw [glEntries_map]
  exact hp i
lemma Motion.conj (h : Motion G S ρ) (a : GL m ℚ) :
    let F := MulAut.conj (GeneralLinearGroup.map (algebraMap ℚ ℂ) a)
    Motion (G.map F.toMonoidHom) S (F ∘ ρ) := by
  intro F
  apply h.map
  · let Q := C.mapMatrix a.val * mvPolynomialX m m ℚ * C.mapMatrix (a⁻¹).val
    refine ⟨fun i => Q i.1 i.2, fun x i => ?_⟩
    have hC (b : GL m ℚ) : (aeval (glValues x)).mapMatrix (C.mapMatrix b.val) =
        (GeneralLinearGroup.map (algebraMap ℚ ℂ) b).val :=
      Matrix.ext fun i j => aeval_C (glValues x) (b.val i j)
    have hQ : (aeval (glValues x)).mapMatrix Q = (F x).val := by
      unfold Q
      rw [_root_.map_mul, _root_.map_mul, hC, hC,
        show (aeval (glValues x)).mapMatrix (mvPolynomialX m m ℚ) = x.val
          from mvPolynomialX_mapMatrix_aeval ℚ x.val, map_inv]
      rfl
    exact congrArg (fun z => z i.1 i.2) hQ
  · rintro f ⟨-, ⟨x, hx, rfl⟩, hf⟩
    exact ⟨x, hx, hf⟩
  · filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually
      (primes_eventually_lift_GL a)] with p hp x
    obtain ⟨b, hb⟩ := hp
    exact ⟨b * x * b⁻¹, by rw [_root_.map_mul, _root_.map_mul, map_inv, hb]; rfl⟩
lemma Motion.pow_of_dominant (h : Motion G S ρ) (d : ℕ)
    (hdom : ∀ f : MvPolynomial (m × m) ℤ,
      (∃ x ∈ G, aeval (glValues x) f ≠ 0) → ∃ x ∈ G, aeval (glValues (x ^ d)) f ≠ 0) :
    Motion G S (fun t => ρ t ^ d) := by
  apply h.map (· ^ d) _ hdom
  · exact .of_forall fun _ x => ⟨x ^ d, _root_.map_pow _ _ _⟩
  · let Q := mvPolynomialX m m ℚ ^ d
    refine ⟨fun i => Q i.1 i.2, fun x i => ?_⟩
    have hQ : (aeval (glValues x)).mapMatrix Q = (x ^ d).val := by
      unfold Q glValues
      rw [_root_.map_pow, mvPolynomialX_mapMatrix_aeval, Units.val_pow_eq_pow_val]
    exact congrArg (fun z => z i.1 i.2) hQ
theorem exists_modelPoint_pow_specialization
    (s : Set (GL m ℂ)) (f : MvPolynomial (m × m) ℤ) (d : ℕ)
    (hf : ∃ x ∈ s, aeval (glValues (x ^ d)) f ≠ 0) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      ∀ᶠ p : Nat.Primes in cofinite, (K →+* ℚ_[p.val]) →
        ∃ y : GL m (ZMod p.val), IsModelPoint s y ∧ aeval (glValues (y ^ d)) f ≠ 0 := by
  obtain ⟨x, hx, hfx⟩ := hf
  let z := aeval (glValues (x ^ d)) f
  let R := Algebra.adjoin ℤ (insert z⁻¹ (Set.range (glEntries x)))
  let ι := R.val.toRingHom
  have hi : Function.Injective ι := Subtype.val_injective
  obtain ⟨a, ha⟩ := exists_GL_map ι hi x (fun i =>
    ⟨⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩, rfl⟩)
  have hs : IsModelPoint s a := IsModelPoint.of_map ι hi
    (ha.symm ▸ isModelPoint_of_mem hx)
  have hu : IsUnit (aeval (glValues (a ^ d)) f) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨z⁻¹, Algebra.subset_adjoin (Set.mem_insert ..)⟩, hi ?_⟩
    rw [_root_.map_mul, _root_.map_one, ← aeval_glValues_map_int,
      _root_.map_pow, ha]
    exact mul_inv_cancel₀ hfx
  have hfg : R.FG := Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range (glEntries x)).insert z⁻¹, rfl⟩
  have := R.fg_iff_finiteType.mp hfg
  obtain ⟨K, hK, h⟩ := exists_padic_specialization R
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with p hp σ
  obtain ⟨ψ⟩ := hp σ
  let φ := PadicInt.toZMod.comp ψ
  refine ⟨_, hs.map φ, ?_⟩
  rw [← _root_.map_pow, aeval_glValues_map_int]
  exact (hu.map φ).ne_zero
lemma ResidualBoundedIndex.motion_of_dominant (h : ResidualBoundedIndex G S ρ)
    (hdom : ∀ d : ℕ, d ≠ 0 → ∀ f : MvPolynomial (m × m) ℤ,
      (∃ x ∈ G, aeval (glValues x) f ≠ 0) → ∃ x ∈ G, aeval (glValues (x ^ d)) f ≠ 0) :
    Motion G S ρ := by
  obtain ⟨d, hd⟩ := h
  intro f hf
  obtain ⟨K, hK, h⟩ := exists_modelPoint_pow_specialization G f d.factorial
    (hdom d.factorial (Nat.factorial_ne_zero _) f hf)
  refine ⟨K, hK, ?_⟩
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h, hd]
    with p hp hdp σ
  obtain ⟨y, hy, hy'⟩ := hp σ
  obtain ⟨ambient, image, ha, -, hi, hl⟩ := hdp
  have hym : y ^ d.factorial ∈ image := (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd
    Subgroup.index_ne_zero_of_finite (ha _ hy)
    (fun m hm hmi => Nat.dvd_factorial hm (hmi.trans hi))).1
  obtain ⟨a, g, hg, hg'⟩ := hl _ hym
  refine ⟨a, g, hg, ?_⟩
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
  rwa [← hg', aeval_glValues_map_int] at hy'
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Motion.Power ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
section
variable {A : Type*} [CommRing A]
private theorem injective_of_scalar [IsDomain A] [IsNoetherianRing A] (I : Ideal A)
    (φ : A →+* A) (hI : I ≠ ⊤) (hφ : ∀ x, φ x - x ∈ I)
    (r : A) (hr : IsUnit r) (h : ∀ x ∈ I, φ x - r * x ∈ I ^ 2) :
    Function.Injective φ := by
  have graded (d : ℕ) : ∀ x ∈ I ^ d, φ x - r ^ d * x ∈ I ^ (d + 1) := by
    induction d with
    | zero => simpa using hφ
    | succ d ih =>
      intro x hx
      rw [pow_succ] at hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy =>
        have hy' : φ y ∈ I := by simpa using I.add_mem (hφ y) hy
        rw [map_mul, pow_succ r,
          show φ x * φ y - r ^ d * r * (x * y) =
            (φ x - r ^ d * x) * φ y + (r ^ d * x) * (φ y - r * y) by ring]
        apply add_mem
        · rw [pow_succ]
          exact Ideal.mul_mem_mul (ih x hx) hy'
        · rw [show d + 1 + 1 = d + 2 from rfl, pow_add]
          exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hx) (h y hy)
      | add x _ y _ hx hy =>
        rw [map_add, mul_add, add_sub_add_comm]
        exact add_mem hx hy
  refine (injective_iff_map_eq_zero φ).mpr fun x hx => ?_
  rw [← Ideal.mem_bot, ← I.iInf_pow_eq_bot_of_isDomain hI, Ideal.mem_iInf]
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    apply (Submodule.smul_mem_iff_of_isUnit _ (hr.pow d)).mp
    simpa [hx] using graded d x ih
end
variable {X Y : Type} [Preaffine X] [Preaffine Y]
theorem coords_prod_induction {P : coords (X × Y) → Prop}
    (mul : ∀ a : coords X, ∀ b : coords Y, P (regular_fst.pull a * regular_snd.pull b))
    (add : ∀ f g, P f → P g → P (f + g)) (f : coords (X × Y)) : P f := by
  have h : f ∈ regular_fst.pull.range.toSubmodule * regular_snd.pull.range.toSubmodule := by
    rw [Subalgebra.mul_toSubmodule, sup_range_pull_prod]
    trivial
  apply Submodule.mul_induction_on (C := P) h _ add
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact mul a b
private theorem cross_mem_sq {Z : Type} [Preaffine Z] {a a' : Z → X} {b b' : Z → Y}
    (ha : Regular a) (ha' : Regular a') (hb : Regular b) (hb' : Regular b')
    {z : Z} (he : a z = a' z) (hd : b z = b' z)
    (f : coords (X × Y)) :
    (ha.prodMk hb).pull f - (ha.prodMk hb').pull f -
    ((ha'.prodMk hb).pull f - (ha'.prodMk hb').pull f) ∈ RingHom.ker (point z) ^ 2 := by
  induction f using coords_prod_induction with
  | mul u v =>
    have hu : ha.pull u - ha'.pull u ∈ RingHom.ker (point z) :=
      sub_eq_zero.mpr (congrArg u.val he)
    have hv : hb.pull v - hb'.pull v ∈ RingHom.ker (point z) :=
      sub_eq_zero.mpr (congrArg v.val hd)
    have h := Ideal.mul_mem_mul hu hv
    rw [sub_mul, mul_sub, mul_sub] at h
    rw [sq]
    exact h
  | add f g hf hg =>
    simp only [map_add, add_sub_add_comm]
    exact add_mem hf hg
section
variable [Group X] [RegularMul X]
private theorem pow_sub_mem_sq (n : ℕ) (f : coords X) (hf : f.val 1 = 0) :
    (regular_id'.pow n).pull f - n * f ∈ RingHom.ker (point (1 : X)) ^ 2 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero,
      show (regular_id'.pow 0).pull f = 0 from Subtype.ext (funext fun x =>
        show f.val (x ^ 0) = 0 by simp [hf])]
    exact zero_mem _
  | succ n ih =>
    have hr : Regular (fun _ : X => (1 : X)) := regular_const
    have h : (regular_id'.pow (n + 1)).pull f - (regular_id'.pow n).pull f - f ∈
        RingHom.ker (point (1 : X)) ^ 2 := by
      convert! cross_mem_sq (regular_id'.pow n) hr regular_id' hr (one_pow n) rfl
        (regular_mul.pull f) using 1
      apply Subtype.ext
      funext x
      change f.val (x ^ (n + 1)) - f.val (x ^ n) - f.val x =
        f.val (x ^ n * x) - f.val (x ^ n * 1) - (f.val (1 * x) - f.val (1 * 1))
      simp [hf, pow_succ]
    rw [Nat.cast_succ, add_mul, one_mul]
    convert! add_mem h ih using 1
    ring
variable [RegularInv X] [ZFiniteType X]
theorem ZConnected.zClosure_range_pow (h : ZConnected (univ : Set X))
    {n : ℕ} (hn : n ≠ 0) : Groups.zClosure (range fun x : X => x ^ n) = univ := by
  have := zIrreducible_univ_iff_isDomain.mp h.zIrreducible_univ
  refine (regular_id'.pow n).injective_pull_iff.mp (injective_of_scalar
    (RingHom.ker (point (1 : X))) (regular_id'.pow n).pull.toRingHom
    (RingHom.ker_ne_top _) ?_ n ?_ (pow_sub_mem_sq n))
  · intro f
    exact sub_eq_zero.mpr (congrArg f.val (one_pow n))
  · rw [← map_natCast (algebraMap ℂ (coords X))]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)).map _
theorem ZConnected.subset_zClosure_image_pow {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0) :
    (G : Set X) ⊆ Groups.zClosure ((· ^ n) '' (G : Set X)) := by
  intro x hx
  refine regular_subtype_val.mapsTo_zClosure
    (show MapsTo Subtype.val (range fun x : G => x ^ n) _ from ?_) (x := ⟨x, hx⟩)
    (by rw [h.univ_subgroup.zClosure_range_pow hn]; trivial)
  rintro _ ⟨y, rfl⟩
  exact ⟨y, y.prop, rfl⟩
theorem ZConnected.zClosure_image_pow {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0) :
    Groups.zClosure ((· ^ n) '' (G : Set X)) = Groups.zClosure (G : Set X) :=
  Subset.antisymm
    (zClosure_mono (image_subset_iff.mpr fun _ hx => G.pow_mem hx n))
    (zClosure_minimal (h.subset_zClosure_image_pow hn) zClosed_zClosure)
theorem ZConnected.exists_pow_mem {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0)
    {U : Set X} (ho : ZOpen U) (hu : ∃ x ∈ G, x ∈ U) :
    ∃ x ∈ G, x ^ n ∈ U := by
  obtain ⟨x, hx, hx'⟩ := hu
  obtain ⟨_, hy, y, hy', rfl⟩ := zClosure_nonempty.mp
    ⟨x, ho.inter_zClosure ⟨hx', h.subset_zClosure_image_pow hn hx⟩⟩
  exact ⟨y, hy', hy⟩
end
section
variable [Group X] [RegularMul X] [RegularInv X] [Affine X] {G H : Subgroup X}
open scoped Pointwise in
theorem ZConnected.exists_pow_mul_pow (h : ZConnected (G : Set X)) (hc : ZClosed (G : Set X))
    {n : ℕ} (hn : n ≠ 0) {x : X} (hx : x ∈ G) :
    ∃ a ∈ G, ∃ b ∈ G, a ^ n * b ^ n = x := by
  have he := (hc.zConstructible.image (regular_id'.pow n)).mul_self_eq_subgroup
    (image_subset_iff.mpr (fun _ hy => G.pow_mem hy n)) (h.subset_zClosure_image_pow hn)
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := he.symm.subset hx
  exact ⟨a, ha, b, hb, hab⟩
theorem ZClosed.zIdentityComponent_le_of_relIndex
    (hc : ZClosed (G : Set X)) (hf : H.relIndex G ≠ 0) :
    Groups.zIdentityComponent G ≤ H := by
  intro x hx
  let n := (H.relIndex G).factorial
  obtain ⟨a, ha, b, hb, rfl⟩ := (zConnected_zIdentityComponent G).exists_pow_mul_pow
    hc.zIdentityComponent (show n ≠ 0 from Nat.factorial_ne_zero _) hx
  have hp : ∀ c ∈ Groups.zIdentityComponent G, c ^ n ∈ H := fun c hc =>
    (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd hf (Groups.zIdentityComponent_le G hc)
      (fun _ => Nat.dvd_factorial)).1
  exact H.mul_mem (hp a ha) (hp b hb)
theorem ZClosed.relIndex_iff_component
    (hc : ZClosed (G : Set X)) :
    H.relIndex G ≠ 0 ↔ Groups.zIdentityComponent G ≤ H :=
  ⟨hc.zIdentityComponent_le_of_relIndex, fun h =>
    Subgroup.finiteIndex_iff.mp (zOpen_subgroupOf_iff.mpr h).finiteIndex⟩
theorem zOpen_iff_finiteIndex :
    ZOpen (G : Set X) ↔ G.FiniteIndex := by
  refine ⟨ZOpen.finiteIndex, fun h => ?_⟩
  exact zOpen_zIdentityComponent_top.subgroup_mono (zClosed_subgroup_top.zIdentityComponent_le_of_relIndex
    (by simpa using (Subgroup.finiteIndex_iff.mp h)))
end
open Matrix MvPolynomial Filter
variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Subgroup (GL n ℂ)} {S : Set Nat.Primes}
    {A : Type} {ρ : ↥S × A → GL n ℂ}
theorem regular_glValues : Regular (glValues (n := n) (R := ℂ)) := by
  unfold glValues
  exact regular_pi fun ij => (regular_apply ij.2).comp ((regular_apply ij.1).comp (regular_units_val (Y := Matrix n n ℂ)))
theorem ZConnected.exists_aeval_pow_ne_zero (hc : ZConnected (G : Set (GL n ℂ)))
    {d : ℕ} (hd : d ≠ 0) (f : MvPolynomial (n × n) ℤ)
    (h : ∃ x ∈ G, aeval (glValues x) f ≠ 0) :
    ∃ x ∈ G, aeval (glValues (x ^ d)) f ≠ 0 := by
  have hr : Regular (fun x : GL n ℂ => aeval (glValues x) f) := regular_glValues.mv_aeval f
  exact hc.exists_pow_mem hd hr.zOpen_ne_zero h
theorem ResidualBoundedIndex.motion (h : ResidualBoundedIndex G S ρ)
    (hc : ZConnected (G : Set (GL n ℂ))) : Motion G S ρ :=
  h.motion_of_dominant (fun _ => hc.exists_aeval_pow_ne_zero)
theorem Motion.pow (h : Motion G S ρ) (hc : ZConnected (G : Set (GL n ℂ)))
    {d : ℕ} (hd : d ≠ 0) :
    Motion G S (fun t => ρ t ^ d) :=
  h.pow_of_dominant d (hc.exists_aeval_pow_ne_zero hd)
theorem Motion.restrict_finiteIndex [Group A] (h : Motion G S ρ)
    (hc : ZConnected (G : Set (GL n ℂ)))
    (hm : ∀ p a b, ρ (p, a * b) = ρ (p, a) * ρ (p, b))
    {B : Type} [Group B] (f : B →* A) [f.range.FiniteIndex] :
    Motion G S (fun t : ↥S × B => ρ (t.1, f t.2)) := by
  apply (h.pow hc (Nat.factorial_ne_zero f.range.index)).mono_right
  apply Eventually.of_forall
  intro p a
  obtain ⟨b, hb⟩ := Subgroup.pow_mem_of_index_ne_zero_of_dvd
    (Subgroup.finiteIndex_iff.mp (by infer_instance : f.range.FiniteIndex)) a
    (fun _ => Nat.dvd_factorial)
  let ρp := MonoidHom.mk' (fun x => ρ (p, x)) (hm p)
  exact ⟨b, (congrArg ρp hb).trans (_root_.map_pow ρp _ _)⟩
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.ExpScale ===
section
section
noncomputable section
open Asymptotics Filter Real
namespace OAI.NumberTheory.Transcendence
public structure ExpScale (ι : Type*) where
  U : Ultrafilter ι
  B : ι → ℝ
  tendsto : Tendsto B U atTop
namespace ExpScale
variable {ι : Type*} (s : ExpScale ι) {E F : Type*}
section Norm
variable [Norm E] [Norm F]
public def Mild (f : ι → E) : Prop :=
  ∃ c : ℝ, f =O[↑s.U] fun i => exp (c * s.B i)
public def Tiny (f : ι → E) : Prop :=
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
public def mildRing : Subalgebra qbar (ι → ℂ) where
  carrier := {x | s.Mild x}
  algebraMap_mem' a := s.mild_const (a : ℂ)
  add_mem' := Mild.add
  mul_mem' := Mild.mul
lemma mem_mildRing (x : ι → ℂ) : x ∈ s.mildRing ↔ s.Mild x := Iff.rfl
public def mildSpec (i : ι) : s.mildRing →ₐ[qbar] ℂ :=
  (Pi.evalAlgHom _ _ i).comp s.mildRing.val
public def mildConst : ℂ →ₐ[qbar] s.mildRing :=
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
public def natScale (_t : Tendsto h u atTop) : ExpScale ℕ :=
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
public def s : ExpScale ℕ :=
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
public def residue : σ.s.mildRing →ₐ[qbar] ℂ where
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
public def HeightO (x : ι → K) : Prop :=
  (fun i => height (x i)) =O[↑s.U] s.B
public structure OfLight (E : IntermediateField ℚ K) (x : ι → K) : Prop where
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
public structure Portable (x : ι → qbar) : Prop where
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
public def portableAlg : Subalgebra qbar (ι → qbar) where
  carrier := {x | s.Portable x}
  algebraMap_mem' := s.portable_const
  add_mem' := Portable.add
  mul_mem' := Portable.mul
lemma mem_portableAlg {x : ι → qbar} : x ∈ s.portableAlg ↔ s.Portable x := Iff.rfl
public def portableSpec (i : ι) : s.portableAlg →ₐ[qbar] qbar :=
  (Pi.evalAlgHom _ _ i).comp s.portableAlg.val
lemma portableSpec_portable (x : s.portableAlg) :
    s.Portable (fun i ↦ s.portableSpec i x) := x.2
lemma portableSpec_ext {x y : s.portableAlg}
    (h : ∀ i, s.portableSpec i x = s.portableSpec i y) : x = y :=
  Subtype.ext (funext h)
public def portableToMild : s.portableAlg →ₐ[qbar] s.mildRing where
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
public def Floating (x : ι → ℂ) : Prop :=
  s.HeightO x ∧ ∃ d, ∀ᶠ i in s.U, IsAlgebraic ℚ (x i) ∧ (minpoly ℚ (x i)).natDegree ≤ d
public def Moored (x : ι → ℂ) : Prop :=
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
public def portableResidue : σ.s.portableAlg →ₐ[qbar] σ.S' :=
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
public def Sover : IntermediateField ℚ ℂ where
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
public instance : Uncountable (σ.Sover K) := by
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
public instance : Uncountable σ.S :=
  Function.Injective.uncountable (f := fun x : σ.Sover ⊥ ↦
    (⟨x, Sover_subset x.2⟩ : σ.S)) fun _ _ h ↦ Subtype.ext (congrArg (fun y : σ.S ↦ y.1) h)
public instance : Uncountable σ.S' :=
  (IntermediateField.inclusion σ.S_le).injective.uncountable
end OAI.NumberTheory.Transcendence.Arith.Scale
end
end
end

namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H3_R1

open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Exponential

def H1 : Prop := CurveTopo → Shrinking → FreeCurve
def H2 : Prop := Displacement.CancelToChar
def H3 : Prop := Probe.NoPacket
def H4 : Prop :=
  CurveTopo → Shrinking → FreeLine → Perfect → ProGalois →
    FreeCurve → CoverReadyQual → OAI.NumberTheory.Transcendence.Drive.Closure →
    Displacement.CancelToChar → Probe.NoPacket → PathCharacterObstruction

theorem main : H1 → H2 → H3 → H4 → OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1.H3 :=
  fun h1 h2 h3 h4 hCT hSh hFL hP hPG hCR hDC =>
    h4 hCT hSh hFL hP hPG (h1 hCT hSh) hCR hDC h2 h3

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H3_R1
