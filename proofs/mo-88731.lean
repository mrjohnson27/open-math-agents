import OMAStatements.S_mo_88731
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/954f6ff9b9f10a60bc03239e13fdc414bd47f296/proofs/mo-88731.lean
-- Credit: @Qwert-ly

namespace MO88731

open OMA.S_mo_88731

private abbrev Z := Fin 3 → ℤ
private abbrev V := Fin 3 → ℝ

-- The short and long roots of B₃ are two shells of the integer lattice.
private def Q (x : Z) := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
private def d (x y : Z) := x 0 * y 0 + x 1 * y 1 + x 2 * y 2
private abbrev B := {x : Z // Q x = 1 ∨ Q x = 2}

private lemma bound (i : B) (k : Fin 3) : -1 ≤ i.val k ∧ i.val k ≤ 1 := by
  have h : Q i.val ≤ 2 := by rcases i.property with h | h <;> omega
  unfold Q at h
  have hs : i.val k ^ 2 ≤ 2 := by
    fin_cases k <;> dsimp <;> nlinarith [sq_nonneg (i.val 0),
      sq_nonneg (i.val 1), sq_nonneg (i.val 2)]
  constructor <;> nlinarith

private noncomputable instance : Fintype B := by
  have : Finite B := Finite.of_injective
    (fun (i : B) (k : Fin 3) ↦ (⟨i.val k, Finset.mem_Icc.mpr (bound i k)⟩ : Finset.Icc (-1 : ℤ) 1))
    (fun _ _ h ↦ Subtype.ext (funext fun k ↦ congrArg Subtype.val (congrFun h k)))
  exact Fintype.ofFinite B

private def e₀ : B := ⟨![1, 0, 0], by decide⟩
private def e₁ : B := ⟨![0, 1, 0], by decide⟩
private def e₂ : B := ⟨![0, 0, 1], by decide⟩
private def s₁ : B := ⟨![1, -1, 0], by decide⟩
private def s₂ : B := ⟨![1, 0, -1], by decide⟩
private instance : Nonempty B := ⟨e₀⟩

private def c (i : B) := 3 - Q i.val
private def dual (i : B) : Z := fun k ↦ c i * i.val k

private lemma coeff (i : B) : c i = 1 ∨ c i = 2 := by
  unfold c
  rcases i.property with h | h <;> omega

private lemma two (i : B) : c i * Q i.val = 2 := by
  unfold c
  rcases i.property with h | h <;> rw [h] <;> norm_num

private lemma dual_inj : Function.Injective dual := by
  have len (i : B) : Q (dual i) = c i * 2 := by
    calc
      _ = c i * (c i * Q i.val) := by unfold Q dual; ring
      _ = _ := by rw [two]
  intro i j h
  have hc : c i = c j := by
    have he := congrArg Q h
    rw [len, len] at he
    omega
  apply Subtype.ext
  funext k
  have he : c i * i.val k = c j * j.val k := congrFun h k
  rw [← hc] at he
  exact mul_left_cancel₀ (by have := coeff i; omega) he

-- Reflect the entire lattice, so the same calculation controls the Weyl orbit.
private def act (i : B) (x : Z) : Z := fun k ↦ x k - c i * d x i.val * i.val k

private lemma length_act (i : B) (x : Z) : Q (act i x) = Q x := by
  unfold Q act
  linear_combination (norm := (unfold d Q; ring)) c i * d x i.val ^ 2 * two i

private def refl (i j : B) : B := ⟨act i j.val, by rw [length_act]; exact j.property⟩

private lemma twice (i j : B) : refl i (refl i j) = j := by
  apply Subtype.ext
  funext k
  change act i (act i j.val) k = j.val k
  linear_combination (norm := (unfold act d Q; ring)) (c i * d j.val i.val * i.val k) * two i

private def perm (i : B) : B ≃ B := ⟨refl i, refl i, twice i, twice i⟩

private def E (x : Z) : V := fun k ↦ (x k : ℝ)
private lemma inj : Function.Injective E :=
  fun _ _ h ↦ funext fun k ↦ Int.cast_injective (congrFun h k)

private noncomputable def D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (dotProductEquiv ℝ (Fin 3)).toLinearMap

private lemma evalZ (x : Z) (i : B) : D (E x) (E (dual i)) = ↑(c i * d x i.val) := by
  change E x ⬝ᵥ E (dual i) = _
  simp only [dotProduct, Fin.sum_univ_three, E, dual, d]
  push_cast
  ring

private lemma reflect (i : B) (x : Z) :
    E x - D (E x) (E (dual i)) • E i.val = E (act i x) := by
  rw [evalZ]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, E, act]
  push_cast; rfl

private noncomputable def P : RootPairing B ℝ V V where
  toLinearMap := D
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective D
    (dotProductEquiv ℝ (Fin 3)).bijective
  root := ⟨fun i ↦ E i.val, fun _ _ h ↦ Subtype.ext (inj h)⟩
  coroot := ⟨fun i ↦ E (dual i), fun _ _ h ↦ dual_inj (inj h)⟩
  root_coroot_two i := by
    change D (E i.val) (E (dual i)) = 2
    have hd : d i.val i.val = Q i.val := by unfold Q d; ring
    rw [evalZ, hd, two]; norm_num
  reflectionPerm := perm
  reflectionPerm_root i j := reflect i j.val
  reflectionPerm_coroot i j := by
    change E (dual j) - D (E i.val) (E (dual j)) • E (dual i) = E (dual (refl i j))
    have hc : c (refl i j) = c j := by
      exact congrArg (fun n : ℤ ↦ 3 - n) (length_act i j.val)
    rw [evalZ]
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, E, dual, hc]
    change _ = ((c j * act i j.val k : ℤ) : ℝ)
    unfold act d
    push_cast
    ring

private instance : P.IsCrystallographic where
  exists_value i j := by
    refine ⟨c j * d i.val j.val, ?_⟩
    rw [eq_intCast]
    exact (evalZ i.val j).symm

private instance : P.IsReduced where
  eq_or_eq_neg i j h := by
    have he := P.pairing_smul_root_eq_of_not_linearIndependent h
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (P.ne_zero j)
    have ha : P.pairing j i = 2 ∨ P.pairing j i = -2 := by
      have ht := congrFun he k
      change P.pairing j i * (i.val k : ℝ) = 2 * (j.val k : ℝ) at ht
      change (j.val k : ℝ) ≠ 0 at hk
      have hj : j.val k ≠ 0 := Int.cast_ne_zero.mp hk
      obtain ⟨a,b⟩ := bound i k
      obtain ⟨d,e⟩ := bound j k
      interval_cases h : i.val k <;> interval_cases h' : j.val k <;>
        norm_num [h,h'] at ht <;> grind
    rcases ha with a | a
    · rw [a] at he
      exact Or.inl (smul_right_injective V (two_ne_zero : (2 : ℝ) ≠ 0) he)
    · rw [a, neg_smul] at he
      right
      apply smul_right_injective V (two_ne_zero : (2 : ℝ) ≠ 0)
      change (2 : ℝ) • P.root i = (2 : ℝ) • (-P.root j)
      rw [smul_neg, ← he, neg_neg]

private lemma form (i : B) (x : V) :
    P.coroot' i x = x 0 * (dual i 0 : ℝ) + x 1 * (dual i 1 : ℝ) + x 2 * (dual i 2 : ℝ) := by
  change x ⬝ᵥ E (dual i) = _
  simp only [dotProduct, Fin.sum_univ_three, E]

private lemma coord (i : B) (x : V) (k : Fin 3) :
    P.reflection i x k = x k - P.coroot' i x * (i.val k : ℝ) := rfl

private lemma swap₁ (x : V) : P.reflection s₁ x = ![x 1, x 0, x 2] := by
  funext k
  rw [coord, form]
  fin_cases k <;> simp [dual, c, Q, s₁]

private lemma swap₂ (x : V) : P.reflection s₂ x = ![x 2, x 1, x 0] := by
  funext k
  rw [coord, form]
  fin_cases k <;> simp [dual, c, Q, s₂]

private instance : P.IsIrreducible := by
  apply RootPairing.IsIrreducible.mk'
  intro q hq hn
  have stable (i : B) {x : V} (hx : x ∈ q) : P.reflection i x ∈ q := by
    have hi := hq i
    rw [Module.End.mem_invtSubmodule] at hi
    exact hi hx
  have h₀ : (![1, 0, 0] : V) ∈ q := by
    obtain ⟨x, hx, hne⟩ := q.ne_bot_iff.mp hn
    have aux : ∃ y ∈ q, y 0 ≠ 0 := by
      by_contra! h
      apply hne
      have b := h _ (stable s₁ hx)
      have f := h _ (stable s₂ hx)
      rw [swap₁] at b
      rw [swap₂] at f
      funext k
      fin_cases k
      exacts [h x hx,b,f]
    obtain ⟨y, hy, h⟩ := aux
    have hs := q.sub_mem hy (stable e₀ hy)
    rw [RootPairing.reflection_apply,sub_sub_cancel] at hs
    have hn : P.coroot' e₀ y ≠ 0 := by rw [form]; simp [dual,e₀,c,Q,h]
    have hroot : P.root e₀ = (![1,0,0] : V) := by
      change E e₀.val = _
      funext k; fin_cases k <;> simp [E,e₀]
    rw [← hroot]
    exact (q.smul_mem_iff hn).mp hs
  have h₁ := stable s₁ h₀
  have h₂ := stable s₂ h₀
  rw [swap₁] at h₁
  rw [swap₂] at h₂
  rw [eq_top_iff]
  intro y _
  have he : y = y 0 • (![1, 0, 0] : V) + y 1 • (![0, 1, 0] : V) +
      y 2 • (![0, 0, 1] : V) := by
    funext k
    fin_cases k <;> simp
  rw [he]
  exact q.add_mem (q.add_mem (q.smul_mem _ h₀) (q.smul_mem _ h₁)) (q.smul_mem _ h₂)

private noncomputable def negW : P.weylGroup :=
  RootPairing.weylGroup.ofIdx P e₀ *
    (RootPairing.weylGroup.ofIdx P e₁ * RootPairing.weylGroup.ofIdx P e₂)

private lemma negW_apply (x : V) : negW • x = -x := by
  simp only [negW, mul_smul, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul]
  funext k
  simp only [coord, form]
  fin_cases k <;> simp [dual, c, Q, e₀, e₁, e₂] <;> ring

private lemma orbit (w : P.weylGroup) :
    ∀ x : Z, ∃ y : Z, w • E x = E y ∧ Q y = Q x := by
  obtain ⟨g, hg⟩ := w
  induction hg using RootPairing.weylGroup.induction with
  | mem i =>
    intro x
    refine ⟨act i x, ?_, length_act i x⟩
    change P.reflection i (E x) = _
    exact reflect i x
  | one =>
    intro x
    exact ⟨x, by simp, rfl⟩
  | mul a b ha hb ia ib =>
    intro x
    obtain ⟨y, hy, ey⟩ := ib x
    obtain ⟨z, hz, ez⟩ := ia y
    refine ⟨z, ?_, ez.trans ey⟩
    change (⟨a, ha⟩ : P.weylGroup) • ((⟨b, hb⟩ : P.weylGroup) • E x) = E z
    rw [hy, hz]

-- Work with integer signs on the lattice.
private lemma signs (x y : Z) (i : B) :
    ((0 < P.coroot' i (E x) ↔ 0 < P.coroot' i (E y)) ∧
      (P.coroot' i (E x) < 0 ↔ P.coroot' i (E y) < 0)) ↔
    ((0 < d x i.val ↔ 0 < d y i.val) ∧ (d x i.val < 0 ↔ d y i.val < 0)) := by
  have h (z : Z) : P.coroot' i (E z) = ↑(c i * d z i.val) := evalZ z i
  rcases coeff i with e|e <;> simp only [h,Int.cast_pos,Int.cast_lt_zero,e] <;> omega

private lemma diag (x : V) : P.coroot' s₁ x = x 0 - x 1 := by
  rw [form]
  simp [dual, c, Q, s₁]; ring

-- Two independent points in the face suffice to recover the whole plane.
private lemma plane (x y : V) (hx : x 0 = x 1) (hy : y 0 = y 1)
    (hd : x 0 * y 2 - y 0 * x 2 ≠ 0) (hf : SameFace P x y) :
    Submodule.span ℝ (faceOf P x) = LinearMap.ker (P.coroot' s₁) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro z hz
    have h := hz s₁
    rw [diag, diag, hx, sub_self] at h
    change P.coroot' s₁ z = 0
    rw [diag]
    grind
  · intro z hz
    change P.coroot' s₁ z = 0 at hz
    rw [diag, sub_eq_zero] at hz
    let S := Submodule.span ℝ (faceOf P x)
    have a : x ∈ S := Submodule.subset_span (show x ∈ faceOf P x from fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩)
    have b : y ∈ S := Submodule.subset_span (show y ∈ faceOf P x from hf)
    apply (S.smul_mem_iff hd).mp
    have he : (x 0 * y 2 - y 0 * x 2) • z =
        (z 0 * y 2 - y 0 * z 2) • x + (x 0 * z 2 - z 0 * x 2) • y := by
      funext k
      fin_cases k <;> simp [hx, hy, hz] <;> ring
    rw [he]
    exact S.add_mem (S.smul_mem _ a) (S.smul_mem _ b)

private def u : Z := ![1, 1, 3]
private def v : Z := ![3, 3, 1]

private lemma spans : Submodule.span ℝ (faceOf P (E v)) =
    Submodule.span ℝ (faceOf P (E u)) := by
  have a := plane (E v) (E ![4, 4, 1]) rfl rfl (by simp only [E,v,Matrix.cons_val]; norm_num) (by
    intro i
    apply (signs _ _ _).mpr
    have := bound i 2
    simp [d,v]; omega)
  have b := plane (E u) (E ![1, 1, 4]) rfl rfl (by simp only [E,u,Matrix.cons_val]; norm_num) (by
    intro i
    apply (signs _ _ _).mpr
    have := bound i 0
    have := bound i 1
    simp [d,u]; omega)
  exact a.trans b.symm

private lemma outside (y : Z) (hy : Q y = Q u) (h : SameFace P (E v) (E y)) : False := by
  have a := (signs v y s₁).mp (h s₁)
  have b := (signs v y s₂).mp (h s₂)
  have f := (signs v y e₂).mp (h e₂)
  simp only [d, v, s₁, s₂, e₂, Matrix.cons_val] at a b f
  norm_num at a b f
  have he : y 1 = y 0 := by omega
  simp only [Q,u,he,Matrix.cons_val] at hy
  norm_num at hy
  have ht : y 0 ≤ 2 := by
    by_contra! hn
    nlinarith [show 3 ≤ y 0 by omega,sq_nonneg (y 0-3),sq_nonneg (y 2)]
  rw [show y 0 = 2 by omega,show y 2 = 1 by omega] at hy
  norm_num at hy

end MO88731

open MO88731 OMA.S_mo_88731 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88731.main) := by
  intro main'
  obtain ⟨w, hw⟩ := main' P (faceOf P (E u)) ⟨E u, rfl⟩ (by
    intro x _ fixed
    have h := fixed negW (by
      intro z
      rw [negW_apply]
      exact Submodule.neg_mem_iff _)
    rw [negW_apply] at h
    exact neg_eq_self.mp h) (faceOf P (E v)) ⟨E v, rfl⟩ spans
  obtain ⟨y, he, hy⟩ := orbit w u
  apply outside y hy
  change E y ∈ faceOf P (E v)
  rw [← hw]
  exact ⟨E u, fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩, he⟩
