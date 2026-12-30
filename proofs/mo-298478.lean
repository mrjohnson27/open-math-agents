import OMAStatements.S_mo_298478
import Mathlib

-- Take the pointwise minimum over the compact domain. The same minimizing
-- point gives both comparison with another function and exactness on A.
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_298478.main := by
  intro K _ _ A f L hA hf
  haveI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  by_cases h : Nonempty A
  case neg =>
    exact ⟨fun _ => 0,LipschitzWith.of_dist_le_mul (fun _ _ => by rw [dist_self]; positivity),
      fun a => (h ⟨a⟩).elim⟩
  haveI := h
  let φ (g : C(K,ℝ)) (t : K) (a : A) := (f a : C(K,ℝ)) t + L * dist g (a : C(K,ℝ))
  have hc (g : C(K,ℝ)) : Continuous (fun p : K × A => φ g p.1 p.2) := by
    have := hf.continuous
    unfold φ
    fun_prop
  let F (g : C(K,ℝ)) : C(K,ℝ) := ⟨fun t => sInf (φ g t '' Set.univ),
    IsCompact.continuous_sInf isCompact_univ (hc g)⟩
  have cp (g : C(K,ℝ)) (t : K) : IsCompact (φ g t '' Set.univ) :=
    isCompact_univ.image ((hc g).comp (continuous_const.prodMk continuous_id))
  have upper (g : C(K,ℝ)) t a : F g t ≤ φ g t a :=
    csInf_le (cp g t).bddBelow ⟨a,Set.mem_univ _,rfl⟩
  have att (g : C(K,ℝ)) t : ∃ a, F g t = φ g t a := by
    obtain ⟨a,_,ha⟩ := (cp g t).sInf_mem (Set.univ_nonempty.image _)
    exact ⟨a,ha.symm⟩
  refine ⟨F,LipschitzWith.of_dist_le_mul ?_,?_⟩
  · intro x y
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    have le (g h : C(K,ℝ)) : F g t ≤ F h t + L * dist g h := by
      obtain ⟨a,ha⟩ := att h t
      rw [ha]
      apply (upper g t a).trans
      unfold φ
      linarith [mul_le_mul_of_nonneg_left (dist_triangle g h (a : C(K,ℝ))) L.coe_nonneg]
    have h' := le y x
    rw [dist_comm y x] at h'
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [le x y]
  · intro x
    ext t
    apply le_antisymm
    · simpa [φ] using upper x t x
    obtain ⟨a,ha⟩ := att x t
    rw [ha]
    unfold φ
    have hd := (ContinuousMap.dist_apply_le_dist t (f := (f x : C(K,ℝ)))
      (g := (f a : C(K,ℝ)))).trans (hf.dist_le_mul x a)
    rw [Real.dist_eq] at hd
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hd)
