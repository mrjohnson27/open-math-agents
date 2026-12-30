import OMAStatements.S_mo_296908

noncomputable section

open Matrix hiding J
open Set MvPolynomial
open scoped Matrix commutatorElement

namespace OMA.S_mo_296908

private theorem detJ : J.det = -1 := by norm_num [J, Matrix.det_fin_two]

private theorem congrJ (A : M) :
    A * J * A.transpose =
      !![2 * (A 0 0 * A 0 1), A 0 0 * A 1 1 + A 0 1 * A 1 0;
         A 0 0 * A 1 1 + A 0 1 * A 1 0, 2 * (A 1 0 * A 1 1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem orbit :
    Set.range (fun g : G => rho g splitForm) = {A : forms | (A : M).det ≠ 0} := by
  ext A
  constructor
  · rintro ⟨g, rfl⟩
    change ((g : M) * J * (g : M).transpose).det ≠ 0
    rw [det_mul, det_mul, det_transpose, detJ]
    exact mul_ne_zero (mul_ne_zero g.det_ne_zero (by norm_num)) g.det_ne_zero
  · intro h
    let B : M := A
    let a := B 0 0
    let b := B 0 1
    let d := B 1 1
    have hs : B 1 0 = b :=
      congrArg (fun X : M => X 0 1) (show B.transpose = B from A.2)
    have hd : a * d - b * b ≠ 0 := by
      change B.det ≠ 0 at h
      rw [Matrix.det_fin_two, hs] at h
      exact h
    suffices ∃ C : M, C.det ≠ 0 ∧ C * J * C.transpose = B by
      obtain ⟨C, hn, he⟩ := this
      exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero C hn, Subtype.ext he⟩
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro e
        exact hd (by simp [ha, e])
      refine ⟨!![1, 0; d / (2 * b), b], ?_, ?_⟩
      · simpa [Matrix.det_fin_two] using hb
      · rw [congrJ]
        ext i j
        fin_cases i <;> fin_cases j
        · simpa using ha.symm
        · simp [b]
        · simp [hs]
        · change 2 * (d / (2 * b) * b) = d
          field_simp
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (b * b - a * d) (n := 2) (by decide)
      have hr0 : r ≠ 0 := by
        intro h0
        apply hd
        rw [h0] at hr
        linear_combination hr
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      refine ⟨!![1, a / 2; (b + r) / a, (b - r) / 2], ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]
        have he : 1 * ((b - r) / 2) - a / 2 * ((b + r) / a) = -r := by
          field_simp
          ring
        rw [he]
        exact neg_ne_zero.mpr hr0
      · rw [congrJ]
        ext i j
        fin_cases i <;> fin_cases j
        · change 2 * (1 * (a / 2)) = a
          ring
        · change 1 * ((b - r) / 2) + a / 2 * ((b + r) / a) = b
          field_simp
          ring
        · change 1 * ((b - r) / 2) + a / 2 * ((b + r) / a) = B 1 0
          rw [hs]
          field_simp
          ring
        · change 2 * (((b + r) / a) * ((b - r) / 2)) = d
          field_simp
          linear_combination -hr

private def detPoly : MvPolynomial Coords ℂ :=
  X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0)

private theorem eval_detPoly (A : M) :
    eval (fun ij : Coords => A ij.1 ij.2) detPoly = A.det := by
  simp [detPoly, Matrix.det_fin_two]

private theorem principal_open (p : MvPolynomial Coords ℂ) :
    @IsOpen M zariski (principal p) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, rfl⟩

private theorem D_inj : Function.Injective D := by
  intro a b h
  apply Units.ext
  simpa [D, diagU] using congrArg (fun g : G => (g : M) 0 0) h

private theorem D_mem (u : ℂˣ) : (D u : M) ∈ stabilizerMatrices := by
  change (D u : M) * J * (D u : M).transpose = J
  rw [congrJ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, D, diagU]

private theorem stab_det {A : M} (hA : A ∈ stabilizerMatrices) :
    A.det = 1 ∨ A.det = -1 := by
  have h := congrArg Matrix.det (show A * J * A.transpose = J from hA)
  rw [det_mul, det_mul, det_transpose, detJ] at h
  have hf : (A.det - 1) * (A.det + 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

private theorem stab_det_one {A : M} (hA : A ∈ stabilizerMatrices) (hdet : A.det = 1) :
    A ∈ Set.range (fun a : ℂˣ => (D a : M)) := by
  have he : A * J * A.transpose = J := hA
  rw [congrJ] at he
  have h00 := congrArg (fun X : M => X 0 0) he
  have h01 := congrArg (fun X : M => X 0 1) he
  have h11 := congrArg (fun X : M => X 1 1) he
  simp [J] at h00 h01 h11
  rw [Matrix.det_fin_two] at hdet
  have hd : A 0 0 * A 1 1 = 1 := by linear_combination (hdet + h01) / 2
  have ha : A 0 0 ≠ 0 := fun h => by simp [h] at hd
  have he' : A 1 1 ≠ 0 := fun h => by simp [h] at hd
  have hb : A 0 1 = 0 := h00.resolve_left ha
  have hc : A 1 0 = 0 := h11.resolve_right he'
  let u := Units.mk0 (A 0 0) ha
  have hu : A 1 1 = (↑u⁻¹ : ℂ) := Units.eq_inv_of_mul_eq_one_left hd
  refine ⟨u, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, diagU, u, hb, hc, hu]

private def swapU : G :=
  ⟨J, J, by ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two]⟩

private theorem unipotent_diagonal {A : M} (hb : A 0 1 = 0) (hc : A 1 0 = 0)
    (hA : Unipotent2 A) : A = 1 := by
  obtain ⟨ht, hd⟩ := hA
  rw [Matrix.det_fin_two, hb, hc, zero_mul, sub_zero] at hd
  have hp : (A 0 0 - 1) ^ 2 = 0 := by linear_combination A 0 0 * ht - hd
  have h0 : A 0 0 = 1 := sub_eq_zero.mp (by simpa using hp)
  have h1 : A 1 1 = 1 := by linear_combination ht - h0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h1, hb, hc]

private theorem diag_commutator (a : ℂˣ) :
    ⁅diagU a 1, swapU⁆ = D a := by
  apply Units.ext
  change (diagU a 1 : M) * J * (↑(diagU a 1)⁻¹ : M) * J = (D a : M)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, diagU, J, Matrix.mul_apply, Fin.sum_univ_two]

end OMA.S_mo_296908

open OMA.S_mo_296908 in
set_option maxHeartbeats 3600000 in
theorem OMA.solution : type_of% @OMA.S_mo_296908.main := by
  refine ⟨orbit,?_,?_,?_,?_,D_inj,?_,?_,?_⟩
  · let _ : TopologicalSpace M := zariski
    apply isOpen_induced_iff.mpr
    refine ⟨principal detPoly, principal_open _, ?_⟩
    rw [orbit]
    ext A
    simp [principal, eval_detPoly]
  · intro A i j
    refine ⟨∑ q : Fin 2, (∑ r : Fin 2, X (i, r) * C ((A : M) r q)) * X (j, q), ?_⟩
    intro g
    change _ = ((g : M) * (A : M) * (g : M).transpose) i j
    simp only [map_sum, map_mul, eval_X, eval_C, Matrix.mul_apply, transpose_apply]
  · ext A
    constructor
    · intro h
      have hd : A.det ≠ 0 := by rcases stab_det h with e | e <;> rw [e] <;> norm_num
      exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hd, Subtype.ext h, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact congrArg (fun B : forms => (B : M)) hg
  · have hcon : @Continuous ℂˣ M _ zariski (fun a => (D a : M)) := by
      have hc : Continuous (fun a : ℂˣ => fun ij : Coords => (D a : M) ij.1 ij.2) := by
        rw [continuous_pi_iff]
        rintro ⟨i,j⟩
        fin_cases i <;> fin_cases j <;> simp [D, diagU] <;> try exact continuous_const
        · exact Units.continuous_val
        · simpa only [Function.comp_def, Units.val_inv_eq_inv_val] using
            (Units.continuous_val.comp continuous_inv : Continuous (fun u : ℂˣ => (↑u⁻¹ : ℂ)))
      change @Continuous ℂˣ M _ (TopologicalSpace.generateFrom _) _
      rw [continuous_generateFrom_iff]
      rintro _ ⟨p, rfl⟩
      exact isOpen_ne_fun (p.continuous_eval.comp hc) continuous_const
    let _ : TopologicalSpace M := zariski
    have h1r : (1 : M) ∈ Set.range (fun a : ℂˣ => (D a : M)) := ⟨1, by simp⟩
    have hsub : Set.range (fun a : ℂˣ => (D a : M)) ⊆ stabilizerMatrices := by
      rintro _ ⟨a, rfl⟩
      exact D_mem a
    apply le_antisymm ?_ ((isPreconnected_range hcon).subset_connectedComponentIn h1r hsub)
    intro A hA
    apply stab_det_one (connectedComponentIn_subset _ _ hA)
    rcases stab_det (connectedComponentIn_subset _ _ hA) with h | h
    · exact h
    · exfalso
      let P : Set M := {B | B.det = 1}
      let N : Set M := {B | B.det = -1}
      have hP : IsClosed P := by
        apply isOpen_compl_iff.mp
        convert principal_open (detPoly - C 1) using 1
        ext B
        simp [P, principal, eval_detPoly, sub_eq_zero]
      have hN : IsClosed N := by
        apply isOpen_compl_iff.mp
        convert principal_open (detPoly - C (-1)) using 1
        ext B
        simp only [N, mem_compl_iff, mem_ofPred_eq, principal, eval_sub, eval_C, eval_detPoly,
          ne_eq, sub_eq_zero]
      obtain ⟨B, _, hB, hB'⟩ :=
        isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn P N hP hN
          (fun _ hX => stab_det (connectedComponentIn_subset _ _ hX))
          ⟨1, mem_connectedComponentIn (hsub h1r), by simp [P]⟩ ⟨A, hA, h⟩
      change B.det = 1 at hB
      change B.det = -1 at hB'
      have := hB.symm.trans hB'
      norm_num at this
  · intro N _ hnorm hu
    apply le_antisymm _ bot_le
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply Units.ext
    let A : M := g
    let a := A 0 0
    let b := A 0 1
    let c := A 1 0
    let d := A 1 1
    let t : ℂˣ := Units.mk0 2 (by norm_num)
    let k := diagU t 1
    have h₁ : a ^ 2 + d ^ 2 + 2 * (b * c) = 2 := by
      have h := (hu _ (N.mul_mem hg hg)).1
      change (A * A) 0 0 + (A * A) 1 1 = 2 at h
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h
      dsimp [a,b,c,d]
      linear_combination h
    have h₂ : a ^ 2 + d ^ 2 + (5 / 2) * (b * c) = 2 := by
      have h := (hu _ (N.mul_mem hg (hnorm k (Subgroup.mem_top _) g hg))).1
      change (A * ((k : M) * A * (↑k⁻¹ : M))) 0 0 +
        (A * ((k : M) * A * (↑k⁻¹ : M))) 1 1 = 2 at h
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
      simp [k, diagU, t] at h
      dsimp [a,b,c,d]
      linear_combination h
    have hbc : b * c = 0 := by linear_combination 2 * h₂ - 2 * h₁
    have had : a * d = 1 := by
      have h := (hu _ hg).2
      change A.det = 1 at h
      rw [Matrix.det_fin_two] at h
      change a * d - b * c = 1 at h
      simpa [hbc] using h
    have h₃ : 2 * (a * d) + b ^ 2 + c ^ 2 = 2 := by
      have h := (hu _ (N.mul_mem hg (hnorm swapU (Subgroup.mem_top _) g hg))).1
      change (A * (J * A * J)) 0 0 + (A * (J * A * J)) 1 1 = 2 at h
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
      simp [J] at h
      dsimp [a,b,c,d]
      linear_combination h
    have hs : b ^ 2 + c ^ 2 = 0 := by linear_combination h₃ - 2 * had
    have hz : b = 0 ∧ c = 0 := by
      rcases mul_eq_zero.mp hbc with h | h
      · exact ⟨h, by simpa [h] using hs⟩
      · exact ⟨by simpa [h] using hs, h⟩
    exact unipotent_diagonal hz.1 hz.2 (hu _ hg)
  · intro N hN _ h
    apply le_antisymm _ bot_le
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply Units.ext
    obtain ⟨a, rfl⟩ := hN hg
    exact unipotent_diagonal (by simp [D, diagU]) (by simp [D, diagU]) (h _ hg)
  · let e : ℂˣ ≃* Z :=
      MulEquiv.ofBijective D.rangeRestrict
        ⟨fun _ _ h => D_inj (congrArg Subtype.val h), D.rangeRestrict_surjective⟩
    let π : ℂˣ →* Abelianization Z := Abelianization.of.comp e.toMonoidHom
    have hπ : Function.Injective π := by
      intro a b h
      have he := congrArg (Abelianization.lift e.symm.toMonoidHom) h
      simpa [π, MonoidHom.comp_apply, Abelianization.lift_apply_of] using he
    have hker (a : ℂˣ) : π a ∈ (Abelianization.map Z.subtype).ker := by
      rw [MonoidHom.mem_ker]
      change Abelianization.map Z.subtype (Abelianization.of (e a)) = 1
      rw [Abelianization.map_of]
      change D a ∈ (Abelianization.of (G := G)).ker
      rw [Abelianization.ker_of, ← diag_commutator]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    let u (n : ℕ) : ℂˣ := Units.mk0 ((n + 1 : ℕ) : ℂ) (by exact_mod_cast Nat.succ_ne_zero n)
    have hu : Function.Injective u := by
      intro a b h
      have he := congrArg (fun x : ℂˣ => (x : ℂ)) h
      change ((a + 1 : ℕ) : ℂ) = ((b + 1 : ℕ) : ℂ) at he
      exact Nat.add_right_cancel (by exact_mod_cast he)
    exact Infinite.of_injective (fun n => ⟨π (u n), hker (u n)⟩)
      (fun _ _ h => hu (hπ (congrArg Subtype.val h)))
