import OMAReductions.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1_H1_R1
/-
根据 OpenAI 的 openai/math (0364b3e06d1c3b91010358658966a9ae79491f15) 中
OAI/Analysis/CircleDomains 的证明移植，合并模块，重新组织引理并适配 v4.33.1。
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
noncomputable section Work
open Set Function Filter MeasureTheory
open scoped Topology
namespace OMA.S_arxiv_2603_15098
def eV (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → IsConnected U →
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      ∃ γ : Path x y, Function.Injective γ ∧ Set.range γ ⊆ U
section Group
open Metric
lemma aGF
    (X : Type) [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, dist x y < δ →
      ∃ V : Set X, IsConnected V ∧ x ∈ V ∧ y ∈ V ∧
        ∀ a ∈ V, ∀ b ∈ V, dist a b < ε := by
  choose U sS ue hxU Sn using fun x : X =>
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace X) x (ball x (ε / 2))
      (ball_mem_nhds x (by linarith))
  have ay : (univ : Set X) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨δ, hδ, aNH⟩ := lebesgue_number_lemma_of_metric isCompact_univ ue ay
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  obtain ⟨c, hc⟩ := aNH x (mem_univ x)
  refine ⟨U c, Sn c, hc (mem_ball_self hδ), hc ?_, ?_⟩
  · exact mem_ball.mpr (by simpa only [dist_comm] using hxy)
  · intro a ha b hb
    have ha' := mem_ball.mp (sS c ha)
    have hb' := mem_ball.mp (sS c hb)
    have ht := dist_triangle a c b
    rw [dist_comm c b] at ht
    linarith
lemma a5F
    {X : Type} [MetricSpace X] [PreconnectedSpace X] {ε : ℝ} (hε : 0 < ε) (x y : X) :
    Relation.ReflTransGen (fun a b : X => dist a b < ε) x y := by
  let S := {z : X | Relation.ReflTransGen (fun a b : X => dist a b < ε) x z}
  have hS : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    apply Filter.mem_of_superset (ball_mem_nhds z hε)
    intro w hw
    exact hz.tail (by simpa only [mem_ball, dist_comm] using hw)
  have hSc : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    apply Filter.mem_of_superset (ball_mem_nhds z hε)
    intro w hw hwS
    exact hz (hwS.tail (mem_ball.mp hw))
  have au : IsClosed S := by simpa only [compl_compl] using hSc.isClosed_compl
  have hEq : S = univ := (show IsClopen S from ⟨au, hS⟩).eq_univ
    ⟨x, Relation.ReflTransGen.refl⟩
  exact (Set.eq_univ_iff_forall.mp hEq) y
lemma awp
    {X : Type} [MetricSpace X] {S : Set X} (hS : IsConnected S)
    {ε : ℝ} (hε : 0 < ε) (x y : S) :
    Relation.ReflTransGen (fun a b : S => dist (a : X) (b : X) < ε) x y := by
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS
  exact a5F hε x y
end Group
section Group
open Metric
open scoped unitInterval
lemma a5E
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {ε : ℝ} (hε : 0 < ε) {x y : S}
    (h : Relation.ReflTransGen (fun a b : S => dist (a : E) (b : E) < ε) x y) :
    ∃ γ : Path (x : E) (y : E), ∀ t, ∃ c ∈ S, dist (γ t) c < ε := by
  induction h with
  | refl =>
      refine ⟨Path.refl (x : E), fun t => ⟨x, x.property, ?_⟩⟩
      simpa using hε
  | @tail b c s8 hbc ih =>
      obtain ⟨γ, hγ⟩ := ih
      refine ⟨γ.trans (Path.segment (b : E) (c : E)), ?_⟩
      intro t
      have ht : γ.trans (Path.segment (b : E) (c : E)) t ∈
          range γ ∪ range (Path.segment (b : E) (c : E)) := by
        rw [← Path.trans_range]
        exact mem_range_self t
      rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [← hu]
        exact hγ u
      · refine ⟨b, b.property, ?_⟩
        rw [← hu, Path.segment_apply, dist_lineMap_left, Real.norm_eq_abs,
          abs_of_nonneg u.property.1]
        exact (mul_le_mul_of_nonneg_right u.property.2 dist_nonneg).trans_lt (by simpa using hbc)
lemma awq
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsConnected S) {ε : ℝ} (hε : 0 < ε) {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) :
    ∃ γ : Path x y, ∀ t, ∃ c ∈ S, dist (γ t) c < ε := by
  exact a5E hε (awp hS hε ⟨x, hx⟩ ⟨y, hy⟩)
end Group
section Group
open Metric
lemma aqu
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) [LocallyConnectedSpace K]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      ∀ η : ℝ, 0 < η → ∃ γ : Path x y,
        (∀ t, dist (γ t) x < ε) ∧ (∀ t, ∃ c ∈ K, dist (γ t) c < η) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨δ, hδ, cd⟩ := aGF K (show 0 < ε / 3 by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy η hη
  obtain ⟨V, hV, hxV, hyV, eT⟩ := cd ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have hS : IsConnected (Subtype.val '' V) := hV.image _ continuous_subtype_val.continuousOn
  have hxS : x ∈ Subtype.val '' V := ⟨⟨x, hx⟩, hxV, rfl⟩
  have hyS : y ∈ Subtype.val '' V := ⟨⟨y, hy⟩, hyV, rfl⟩
  obtain ⟨γ, hγ⟩ := awq hS (lt_min hη (show 0 < ε / 3 by linarith)) hxS hyS
  refine ⟨γ, ?_, ?_⟩
  · intro t
    obtain ⟨c, ⟨a, ha, rfl⟩, htc⟩ := hγ t
    have hd := eT a ha ⟨x, hx⟩ hxV
    have he := lt_of_lt_of_le htc (min_le_right η (ε / 3))
    have ht := dist_triangle (γ t) (a : E) x
    change dist (a : E) x < ε / 3 at hd
    linarith
  · intro t
    obtain ⟨c, ⟨a, ha, rfl⟩, htc⟩ := hγ t
    exact ⟨a, a.property, htc.trans_le (min_le_left η (ε / 3))⟩
end Group
section Group
open Metric unitInterval
open scoped unitInterval
def p7 (t : I) : I := ⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
def qn (t : I) : I := ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
lemma ay5 (s t : I) : dist (p7 s) (p7 t) = (1 / 2 : ℝ) * dist s t := by
  change |(s : ℝ) / 2 - (t : ℝ) / 2| = (1 / 2 : ℝ) * |(s : ℝ) - (t : ℝ)|
  rw [← sub_div, abs_div]
  norm_num
  ring
lemma ay6 (s t : I) : dist (qn s) (qn t) = (1 / 2 : ℝ) * dist s t := by
  change |((s : ℝ) + 1) / 2 - ((t : ℝ) + 1) / 2| = (1 / 2 : ℝ) * |(s : ℝ) - (t : ℝ)|
  rw [show ((s : ℝ) + 1) / 2 - ((t : ℝ) + 1) / 2 = ((s : ℝ) - t) / 2 by ring, abs_div]
  norm_num
  ring
def Fo {E : Type} [PseudoMetricSpace E] : ℕ → (I → E) → ℝ → Prop
  | 0, f, ε => ∀ s t, dist (f s) (f t) < ε
  | n + 1, f, ε => Fo n (f ∘ p7) ε ∧
      Fo n (f ∘ qn) ε
lemma azl {E : Type} [PseudoMetricSpace E]
    (n : ℕ) (f : I → E) (ε : ℝ)
    (hf : ∀ s t, dist s t ≤ (1 / 2 : ℝ)^n → dist (f s) (f t) < ε) :
    Fo n f ε := by
  induction n generalizing f with
  | zero =>
      intro s t
      apply hf
      simp only [pow_zero]
      change |(s : ℝ) - (t : ℝ)| ≤ 1
      exact abs_le.mpr ⟨by linarith [s.property.1, t.property.2], by linarith [s.property.2, t.property.1]⟩
  | succ n ih =>
      constructor
      · apply ih
        intro s t hst
        apply hf
        rw [ay5, pow_succ']
        exact mul_le_mul_of_nonneg_left hst (by norm_num : (0 : ℝ) ≤ 1 / 2)
      · apply ih
        intro s t hst
        apply hf
        rw [ay6, pow_succ']
        exact mul_le_mul_of_nonneg_left hst (by norm_num : (0 : ℝ) ≤ 1 / 2)
lemma aB9 {E : Type} [PseudoMetricSpace E]
    {f : I → E} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, Fo n f ε := by
  have hu := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨δ, hδ, eY⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  exact ⟨n, azl n f ε (fun s t hst => eY (hst.trans_lt hn))⟩
lemma a77 {E : Type} [MetricSpace E] {a b c : E}
    (γ₀ : Path a b) (γ₁ : Path b c) (f : I → E) {ε : ℝ}
    (h₀ : ∀ t, dist (γ₀ t) (f (p7 t)) < ε)
    (h₁ : ∀ t, dist (γ₁ t) (f (qn t)) < ε) :
    ∀ t, dist ((γ₀.trans γ₁) t) (f t) < ε := by
  intro t
  rw [Path.trans_apply]
  split_ifs with ht
  · let s : I := ⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩
    have hs : p7 s = t := by apply Subtype.ext; dsimp [p7, s]; ring
    simpa only [hs] using h₀ s
  · let s : I := ⟨2 * t - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.mp ht).le, t.property.2⟩⟩
    have hs : qn s = t := by apply Subtype.ext; dsimp [qn, s]; ring
    simpa only [hs] using h₁ s
end Group
section Group
open Metric
open scoped unitInterval
def LF : I := ⟨1 / 2, by constructor <;> norm_num⟩
@[simp] lemma a1C : p7 0 = 0 := by apply Subtype.ext; norm_num [p7]
@[simp] lemma a1B : p7 1 = LF := by apply Subtype.ext; norm_num [p7, LF]
@[simp] lemma bdU : qn 0 = LF := by apply Subtype.ext; norm_num [qn, LF]
@[simp] lemma bdT : qn 1 = 1 := by apply Subtype.ext; norm_num [qn]
set_option maxHeartbeats 480000 in
lemma azm
    {E : Type} [MetricSpace E] {K : Set E} {τ δ r η : ℝ}
    (hδ : 3 * τ ≤ δ)
    (eG : ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      ∃ γ : Path x y, (∀ t, dist (γ t) x < r) ∧
        (∀ t, ∃ c ∈ K, dist (γ t) c < η))
    (n : ℕ) (f k : I → E) (hk : ∀ t, k t ∈ K)
    (g9 : Fo n f τ) (eb : ∀ t, dist (f t) (k t) < τ) :
    ∃ γ : Path (k 0) (k 1), (∀ t, dist (γ t) (f t) < r + 2 * τ) ∧
      (∀ t, ∃ c ∈ K, dist (γ t) c < η) := by
  induction n generalizing f k with
  | zero =>
      have hxy : dist (k 0) (k 1) < δ := by
        have h0 := eb 0
        have h1 := eb 1
        have h01 := g9 0 1
        have ht := dist_triangle (k 0) (f 0) (k 1)
        have ht' := dist_triangle (f 0) (f 1) (k 1)
        rw [dist_comm (k 0) (f 0)] at ht
        linarith
      obtain ⟨γ, hγ, aKG⟩ := eG (k 0) (hk 0) (k 1) (hk 1) hxy
      refine ⟨γ, ?_, aKG⟩
      intro t
      have h0 := eb 0
      have hos := g9 0 t
      have hgt := hγ t
      have ht := dist_triangle (γ t) (k 0) (f t)
      have ht' := dist_triangle (k 0) (f 0) (f t)
      rw [dist_comm (k 0) (f 0)] at ht'
      linarith
  | succ n ih =>
      have cr := ih (f ∘ p7) (k ∘ p7) (fun t => hk (p7 t))
        g9.1 (fun t => eb (p7 t))
      have cS := ih (f ∘ qn) (k ∘ qn) (fun t => hk (qn t))
        g9.2 (fun t => eb (qn t))
      simp only [comp_apply, a1C, a1B] at cr
      simp only [comp_apply, bdU, bdT] at cS
      obtain ⟨γ₀, Tm, aRm⟩ := cr
      obtain ⟨γ₁, sY, aRn⟩ := cS
      refine ⟨γ₀.trans γ₁, a77 γ₀ γ₁ f Tm sY, ?_⟩
      intro t
      have ht : (γ₀.trans γ₁) t ∈ range γ₀ ∪ range γ₁ := by
        rw [← Path.trans_range]
        exact mem_range_self t
      rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [← hs]
        exact aRm s
      · rw [← hs]
        exact aRn s
lemma a76 {E : Type} [MetricSpace E] {K : Set E}
    {x y : E} (γ : Path x y) (hx : x ∈ K) (hy : y ∈ K) {τ : ℝ} (hτ : 0 < τ)
    (eb : ∀ t, ∃ c ∈ K, dist (γ t) c < τ) :
    ∃ k : I → E, (∀ t, k t ∈ K) ∧ k 0 = x ∧ k 1 = y ∧
      ∀ t, dist (γ t) (k t) < τ := by
  classical
  let k : I → E := fun t => if t = 0 then x else if t = 1 then y else (eb t).choose
  refine ⟨k, ?_, by simp [k], by simp [k], ?_⟩
  · intro t
    by_cases h0 : t = 0
    · simp only [k, if_pos h0]
      exact hx
    · by_cases h1 : t = 1
      · simp only [k, if_neg h0, if_pos h1]
        exact hy
      · simp only [k, if_neg h0, if_neg h1]
        exact (eb t).choose_spec.1
  · intro t
    by_cases h0 : t = 0
    · subst t
      simpa [k] using hτ
    · by_cases h1 : t = 1
      · subst t
        simpa [k] using hτ
      · simp only [k, if_neg h0, if_neg h1]
        exact (eb t).choose_spec.2
lemma avI
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) [LocallyConnectedSpace K]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ γ : Path x y,
      (∀ t, ∃ c ∈ K, dist (γ t) c < ρ) →
      ∀ η : ℝ, 0 < η → ∃ β : Path x y,
        (∀ t, dist (β t) (γ t) < ε) ∧ (∀ t, ∃ c ∈ K, dist (β t) c < η) := by
  obtain ⟨δ, hδ, cd⟩ := aqu hK (show 0 < ε / 4 by linarith)
  let ρ := min (δ / 4) (ε / 4)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have Dm : 3 * ρ ≤ δ := by
    have h := min_le_left (δ / 4) (ε / 4)
    dsimp [ρ]
    linarith
  have Dn : ε / 4 + 2 * ρ < ε := by
    have h := min_le_right (δ / 4) (ε / 4)
    dsimp [ρ]
    linarith
  refine ⟨ρ, hρ, ?_⟩
  intro x hx y hy γ eb η hη
  obtain ⟨k, hk, hk0, hk1, aWk⟩ := a76 γ hx hy hρ eb
  obtain ⟨n, g9⟩ := aB9 γ.continuous hρ
  have eG : ∀ a ∈ K, ∀ b ∈ K, dist a b < δ →
      ∃ β : Path a b, (∀ t, dist (β t) a < ε / 4) ∧
        (∀ t, ∃ c ∈ K, dist (β t) c < η) := fun a ha b hb hab =>
    cd a ha b hb hab η hη
  have h := azm Dm eG n γ k hk g9 aWk
  rw [hk0, hk1] at h
  obtain ⟨β, hβ, v9⟩ := h
  exact ⟨β, fun t => (hβ t).trans Dn, v9⟩
set_option maxHeartbeats 480000 in
lemma auz
    {E : Type} [MetricSpace E] [CompleteSpace E] {K : Set E} (hK : IsClosed K)
    {x y : E} (γ : ℕ → Path x y) (d η : ℕ → ℝ) (hd : Summable d) (hd0 : ∀ n, 0 ≤ d n)
    (gn : ∀ n t, dist (γ n t) (γ (n + 1) t) ≤ d n)
    (hη : Tendsto η atTop (𝓝 0)) (eb : ∀ n t, ∃ c ∈ K, dist (γ n t) c < η n) :
    ∃ β : Path x y, (∀ t, β t ∈ K) ∧
      ∀ n t, dist (γ n t) (β t) ≤ ∑' j, d (n + j) := by
  let F : ℕ → C(I, E) := fun n => (γ n).toContinuousMap
  have ff : ∀ n, dist (F n) (F (n + 1)) ≤ d n := fun n =>
    (ContinuousMap.dist_le (hd0 n)).mpr (gn n)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d ff hd)
  have hpt : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (g t)) := fun t =>
    (continuous_eval_const t).continuousAt.tendsto.comp hg
  have h0 : g 0 = x := by
    have h : Tendsto (fun _ : ℕ => x) atTop (𝓝 (g 0)) := by simpa [F] using hpt 0
    exact tendsto_nhds_unique h tendsto_const_nhds
  have h1 : g 1 = y := by
    have h : Tendsto (fun _ : ℕ => y) atTop (𝓝 (g 1)) := by simpa [F] using hpt 1
    exact tendsto_nhds_unique h tendsto_const_nhds
  let β : Path x y := { toContinuousMap := g, source' := h0, target' := h1 }
  refine ⟨β, ?_, ?_⟩
  · intro t
    choose c hc aOd using fun n => eb n t
    have hct : Tendsto c atTop (𝓝 (g t)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hFe := Metric.tendsto_nhds.mp (hpt t) (ε / 2) (by linarith)
      have aWM := hη.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))
      filter_upwards [hFe, aWM] with n hn bkK
      have hd' := aOd n
      have ht := dist_triangle (c n) (F n t) (g t)
      rw [dist_comm (c n) (F n t)] at ht
      change dist (γ n t) (g t) < ε / 2 at hn
      change dist (c n) (g t) ≤ dist (γ n t) (c n) + dist (γ n t) (g t) at ht
      linarith
    exact hK.mem_of_tendsto hct (Eventually.of_forall hc)
  · intro n t
    have ht := dist_le_tsum_of_dist_le_of_tendsto d ff hd hg n
    exact (ContinuousMap.dist_apply_le_dist t).trans ht
lemma a1a
    {E : Type} [MetricSpace E] [CompleteSpace E] {K : Set E} (hK : IsClosed K)
    {x y : E} (d ρ : ℕ → ℝ) (hd : Summable d) (hd0 : ∀ n, 0 ≤ d n)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (γ₀ : Path x y) (wa : ∀ t, ∃ c ∈ K, dist (γ₀ t) c < ρ 0)
    (gn : ∀ n, ∀ γ : Path x y,
      (∀ t, ∃ c ∈ K, dist (γ t) c < ρ n) →
      ∃ β : Path x y, (∀ t, dist (γ t) (β t) ≤ d n) ∧
        (∀ t, ∃ c ∈ K, dist (β t) c < ρ (n + 1))) :
    ∃ β : Path x y, (∀ t, β t ∈ K) ∧ ∀ t, dist (γ₀ t) (β t) ≤ ∑' n, d n := by
  let nG (n : ℕ) := {γ : Path x y // ∀ t, ∃ c ∈ K, dist (γ t) c < ρ n}
  have nh (n : ℕ) (p : nG n) :
      ∃ q : nG (n + 1), ∀ t, dist (p.val t) (q.val t) ≤ d n := by
    obtain ⟨β, he, hn⟩ := gn n p.val p.property
    exact ⟨⟨β, hn⟩, he⟩
  let P : (n : ℕ) → nG n := fun n => Nat.rec ⟨γ₀, wa⟩ (fun j p => (nh j p).choose) n
  have aKS : ∀ n t, dist ((P n).val t) ((P (n + 1)).val t) ≤ d n := by
    intro n t
    exact (nh n (P n)).choose_spec t
  obtain ⟨β, v9, hβ⟩ := auz hK (fun n => (P n).val) d ρ hd hd0 aKS hρ
    (fun n => (P n).property)
  refine ⟨β, v9, ?_⟩
  intro t
  simpa only [P, Nat.rec_zero, Nat.zero_add] using hβ 0 t
set_option maxHeartbeats 480000 in
lemma avP
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) [LocallyConnectedSpace K]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      ∃ β : Path x y, (∀ t, β t ∈ K) ∧ ∀ t, dist (β t) x < ε := by
  obtain ⟨δ, hδ, cd⟩ := aqu hK (show 0 < ε / 2 by linarith)
  let d : ℕ → ℝ := fun n => (ε / 8) * (1 / 2 : ℝ)^n
  have LL : ∀ n, 0 < d n := fun n => by dsimp [d]; positivity
  have aOm : Summable d := summable_geometric_two.mul_left (ε / 8)
  have aOo : (∑' n, d n) = ε / 4 := by
    rw [show d = fun n => (ε / 8) * (1 / 2 : ℝ)^n by rfl, tsum_mul_left, tsum_geometric_two]
    ring
  choose ρ uD aSy using fun n => avI hK (LL n)
  let τ : ℕ → ℝ := fun n => min (ρ n) (1 / (n + 1 : ℝ))
  have wg : ∀ n, 0 < τ n := fun n => lt_min (uD n) (by positivity)
  have aXx : Tendsto τ atTop (𝓝 0) :=
    squeeze_zero (fun n => (wg n).le) (fun n => min_le_right _ _)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  obtain ⟨γ₀, aWo, aWp⟩ := cd x hx y hy hxy (τ 0) (wg 0)
  have gn : ∀ n, ∀ γ : Path x y,
      (∀ t, ∃ c ∈ K, dist (γ t) c < τ n) →
      ∃ β : Path x y, (∀ t, dist (γ t) (β t) ≤ d n) ∧
        (∀ t, ∃ c ∈ K, dist (β t) c < τ (n + 1)) := by
    intro n γ hn
    have hn' : ∀ t, ∃ c ∈ K, dist (γ t) c < ρ n := by
      intro t
      obtain ⟨c, hc, htc⟩ := hn t
      exact ⟨c, hc, htc.trans_le (min_le_left _ _)⟩
    obtain ⟨β, hβ, v9⟩ := aSy n x hx y hy γ hn' (τ (n + 1)) (wg (n + 1))
    exact ⟨β, fun t => by simpa only [dist_comm] using (hβ t).le, v9⟩
  obtain ⟨β, v9, hβ⟩ := a1a hK.isClosed d τ aOm
    (fun n => (LL n).le) aXx γ₀ aWp gn
  refine ⟨β, v9, ?_⟩
  intro t
  have ht := hβ t
  rw [aOo, dist_comm] at ht
  have UW := aWo t
  have Mu := dist_triangle (β t) (γ₀ t) x
  linarith
end Group
section Group
open Metric
lemma avO
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) [LocallyConnectedSpace K] :
    LocallyPathConnectedSpace K := by
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro x U hU hx
  obtain ⟨ε, hε, bV⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  obtain ⟨δ, hδ, aRL⟩ := avP hK hε
  apply mem_of_superset (Metric.ball_mem_nhds x hδ)
  intro y hy
  obtain ⟨β, v9, aWc⟩ := aRL x x.property y y.property (by simpa only [mem_ball, Subtype.dist_eq, dist_comm] using hy)
  let γ : Path x y :=
    { toFun := fun t => ⟨β t, v9 t⟩
      continuous_toFun := β.continuous.subtype_mk _
      source' := Subtype.ext β.source
      target' := Subtype.ext β.target }
  refine ⟨γ, fun t => bV ?_⟩
  exact aWc t
lemma avG
    (X : Type) [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X] :
    LocallyPathConnectedSpace X := by
  let e : X ≃ₜ range (kuratowskiEmbedding X) :=
    (kuratowskiEmbedding.isometry X).isEmbedding.toHomeomorph
  let : LocallyConnectedSpace (range (kuratowskiEmbedding X)) :=
    e.isQuotientMap.isCoinducing.locallyConnectedSpace
  let : LocallyPathConnectedSpace (range (kuratowskiEmbedding X)) :=
    avO
      (isCompact_range (kuratowskiEmbedding.isometry X).continuous)
  exact e.symm.isQuotientMap.locallyPathConnectedSpace
lemma avF
    (X : Type) [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X]
    {U : Set X} (hU : IsOpen U) (a1 : IsConnected U) : IsPathConnected U := by
  let := avG X
  exact hU.isConnected_iff_isPathConnected.mp a1
end Group
section Group
open scoped unitInterval
def rm (k : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  let F : C(unitInterval × unitInterval, ℝ) :=
    ⟨fun p => k (min p.1 p.2), k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖, continuous_norm.comp F.curry.continuous⟩
lemma Ox (k : C(unitInterval, ℝ)) (t : unitInterval) :
    0 ≤ rm k t := by
  dsimp only [rm, ContinuousMap.coe_mk]
  exact norm_nonneg _
lemma Nk (k : C(unitInterval, ℝ)) {s t : unitInterval} (hst : s ≤ t) :
    k s ≤ rm k t := by
  let F : C(unitInterval × unitInterval, ℝ) :=
    ⟨fun p => k (min p.1 p.2), k.continuous.comp (continuous_fst.min continuous_snd)⟩
  have hh := (F.curry t).norm_coe_le_norm s
  change ‖k (min t s)‖ ≤ rm k t at hh
  rw [min_eq_right hst, Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh
lemma Ow (k : C(unitInterval, ℝ)) (hk : ∀ u, 0 ≤ k u)
    {t : unitInterval} {c : ℝ} (hc : 0 ≤ c) (h : ∀ u ≤ t, k u ≤ c) :
    rm k t ≤ c := by
  apply (ContinuousMap.norm_le _ hc).mpr
  intro u
  change ‖k (min t u)‖ ≤ c
  rw [Real.norm_eq_abs, abs_of_nonneg (hk _)]
  exact h _ (min_le_left _ _)
lemma YS (k : C(unitInterval, ℝ)) (hk : ∀ u, 0 ≤ k u) :
    Monotone (rm k) := by
  intro s t hst
  exact Ow k hk (Ox k t)
    (fun u hu => Nk k (hu.trans hst))
lemma bd4 (k : C(unitInterval, ℝ)) (hk : ∀ u, 0 ≤ k u)
    {s t : unitInterval} (hst : s ≤ t) (heq : ∀ u ∈ Icc s t, k u = k s) :
    rm k s = rm k t := by
  apply le_antisymm (YS k hk hst)
  apply Ow k hk (Ox k s)
  intro u hut
  by_cases hus : u ≤ s
  · exact Nk k hus
  · rw [heq u ⟨le_of_not_ge hus, hut⟩]
    exact Nk k le_rfl
end Group
section Group
open Metric
open scoped unitInterval
variable {X : Type} [MetricSpace X]
variable {a b : unitInterval}
def oh (g : C(unitInterval, X)) (a b : unitInterval)
    (hab : a ≤ b) (heq : g a = g b) : C(unitInterval, X) where
  toFun := (Iic b).piecewise (fun t => g (min t a)) g
  continuous_toFun := by
    apply Continuous.piecewise _ (g.continuous.comp (continuous_id.min continuous_const))
      g.continuous
    intro t ht
    have ht' : t = b := by
      have h := frontier_Iic_subset b ht
      simpa only [mem_singleton_iff] using h
    subst t
    change g (min b a) = g b
    simpa only [min_eq_right hab] using heq
lemma QS (g : C(unitInterval, X)) (hab : a ≤ b) (heq : g a = g b)
    {t : unitInterval} (ht : t ≤ a) : oh g a b hab heq t = g t := by
  simp [oh, ht.trans hab, min_eq_left ht]
lemma Cf (g : C(unitInterval, X)) (hab : a ≤ b) (heq : g a = g b)
    {t : unitInterval} (ht : t ∈ Icc a b) : oh g a b hab heq t = g a := by
  simp [oh, ht.2, min_eq_right ht.1]
lemma Fp (g : C(unitInterval, X)) (hab : a ≤ b) (heq : g a = g b)
    {t : unitInterval} (ht : b ≤ t) : oh g a b hab heq t = g t := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa only [Cf g hab heq ⟨hab, le_rfl⟩] using heq
  · simp [oh, ht.not_ge]
lemma ado (g : C(unitInterval, X)) (hab : a ≤ b) (heq : g a = g b)
    {s t : unitInterval} (hst : s ≤ t) :
    oh g a b hab heq s = oh g a b hab heq t ∨
    ∃ u ∈ Icc s t, ∃ v ∈ Icc s t,
      oh g a b hab heq s = g u ∧ oh g a b hab heq t = g v := by
  by_cases hsa : s ≤ a
  · have hs := QS g hab heq hsa
    by_cases hta : t ≤ a
    · exact Or.inr ⟨s, ⟨le_rfl, hst⟩, t, ⟨hst, le_rfl⟩, hs,
        QS g hab heq hta⟩
    by_cases htb : t ≤ b
    · exact Or.inr ⟨s, ⟨le_rfl, hst⟩, a, ⟨hsa, le_of_not_ge hta⟩, hs,
        Cf g hab heq ⟨le_of_not_ge hta, htb⟩⟩
    · exact Or.inr ⟨s, ⟨le_rfl, hst⟩, t, ⟨hst, le_rfl⟩, hs,
        Fp g hab heq (le_of_not_ge htb)⟩
  by_cases hsb : s ≤ b
  · have hs := Cf g hab heq ⟨le_of_not_ge hsa, hsb⟩
    by_cases htb : t ≤ b
    · exact Or.inl (hs.trans (Cf g hab heq
        ⟨(le_of_not_ge hsa).trans hst, htb⟩).symm)
    · exact Or.inr ⟨b, ⟨hsb, le_of_not_ge htb⟩, t, ⟨hst, le_rfl⟩,
        hs.trans heq, Fp g hab heq (le_of_not_ge htb)⟩
  · exact Or.inr ⟨s, ⟨le_rfl, hst⟩, t, ⟨hst, le_rfl⟩,
      Fp g hab heq (le_of_not_ge hsb),
      Fp g hab heq ((le_of_not_ge hsb).trans hst)⟩
lemma bi1 {s t u v : unitInterval}
    (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) : dist u v ≤ dist s t := by
  change |(u : ℝ) - v| ≤ |(s : ℝ) - t|
  have ahU : (s : ℝ) ≤ u := hu.1
  have bkB : (u : ℝ) ≤ t := hu.2
  have ahV : (s : ℝ) ≤ v := hv.1
  have U5 : (v : ℝ) ≤ t := hv.2
  rw [abs_of_nonpos (show (s : ℝ) - t ≤ 0 by linarith)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end Group
section Group
open Topology Metric
open scoped UniformConvergence unitInterval
variable {X : Type} [MetricSpace X]
def wx (f : C(unitInterval, X)) : Set C(unitInterval, X) :=
  {g | g 0 = f 0 ∧ g 1 = f 1 ∧ range g ⊆ range f ∧
    ∀ ε δ : ℝ, (∀ s t : unitInterval, dist s t ≤ δ → dist (f s) (f t) ≤ ε) →
      ∀ s t : unitInterval, dist s t ≤ δ → dist (g s) (g t) ≤ ε}
lemma a5x (f : C(unitInterval, X)) : f ∈ wx f :=
  ⟨rfl, rfl, Subset.rfl, fun _ _ h => h⟩
lemma aZ9 (f : C(unitInterval, X)) : IsClosed (wx f) := by
  have hc : IsClosed {g : C(unitInterval, X) | range g ⊆ range f} := by
    simp only [range_subset_iff]
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => (isCompact_range f.continuous).isClosed.preimage
      (continuous_eval_const t)
  have hm : IsClosed {g : C(unitInterval, X) |
      ∀ ε δ : ℝ, (∀ s t : unitInterval, dist s t ≤ δ → dist (f s) (f t) ≤ ε) →
        ∀ s t : unitInterval, dist s t ≤ δ → dist (g s) (g t) ≤ ε} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun ε => isClosed_iInter fun δ => isClosed_iInter fun _ =>
      isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le ((continuous_eval_const s).dist (continuous_eval_const t)) continuous_const
  exact (isClosed_eq (continuous_eval_const 0) continuous_const).inter
    ((isClosed_eq (continuous_eval_const 1) continuous_const).inter (hc.inter hm))
lemma azH (f : C(unitInterval, X)) :
    Equicontinuous (fun g : wx f => ((g : C(unitInterval, X)) : unitInterval → X)) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, eY⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (by linarith)
  refine ⟨δ / 2, by linarith, ?_⟩
  intro y hy g
  have hh := g.property.2.2.2 (ε / 2) (δ / 2)
    (fun s t hst => (eY (lt_of_le_of_lt hst (by linarith))).le) x y
    (by simpa only [dist_comm] using hy.le)
  exact hh.trans_lt (by linarith)
lemma a0t [CompleteSpace X] (f : C(unitInterval, X)) : IsCompact (wx f) := by
  have ay : ⋃₀ {K : Set unitInterval | IsCompact K} = univ := by
    exact eq_univ_of_forall fun z => mem_sUnion.mpr ⟨{z}, isCompact_singleton, mem_singleton z⟩
  let : T2Space (unitInterval →ᵤ[{K : Set unitInterval | IsCompact K}] X) :=
    UniformOnFun.t2Space_of_covering ay
  have he : IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set unitInterval | IsCompact K} ∘
        (fun g : C(unitInterval, X) => (g : unitInterval → X))) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hc := ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (fun K hK => hK) he (fun K _ => (azH f).equicontinuousOn K)
    (fun _ _ z _ => ⟨range f, isCompact_range f.continuous, fun g hg =>
      hg.2.2.1 (mem_range_self z)⟩)
  rwa [(aZ9 f).closure_eq] at hc
lemma azI (f g : C(unitInterval, X)) (hg : g ∈ wx f)
    {a b : unitInterval} (hab : a ≤ b) (heq : g a = g b) :
    oh g a b hab heq ∈ wx f := by
  refine ⟨(QS g hab heq bot_le).trans hg.1,
    (Fp g hab heq le_top).trans hg.2.1, ?_, ?_⟩
  · rintro z ⟨t, rfl⟩
    by_cases ht : t ≤ b
    · change (Iic b).piecewise (fun t => g (min t a)) g t ∈ range f
      simpa only [Set.piecewise, mem_Iic, ht, ↓reduceIte] using hg.2.2.1 (mem_range_self (min t a))
    · change (Iic b).piecewise (fun t => g (min t a)) g t ∈ range f
      simpa only [Set.piecewise, mem_Iic, ht, ↓reduceIte] using hg.2.2.1 (mem_range_self t)
  · intro ε δ eY s t hst
    have hε : 0 ≤ ε := by
      have hh := eY s s
      by_cases hδ : 0 ≤ δ
      · simpa using hh (by simpa using hδ)
      · exact False.elim (hδ (dist_nonneg.trans hst))
    wlog rP : s ≤ t generalizing s t
    · simpa only [dist_comm] using this t s (by simpa only [dist_comm] using hst) (le_of_not_ge rP)
    rcases ado g hab heq rP with vQ | ⟨u, hu, v, hv, hsu, htv⟩
    · simpa only [vQ, dist_self] using hε
    · rw [hsu, htv]
      exact hg.2.2.2 ε δ eY u v ((bi1 hu hv).trans hst)
end Group
section Group
open Metric Bornology
open scoped unitInterval NNReal
variable {X : Type} [MetricSpace X]
def qg (S : Set unitInterval) (g : C(unitInterval, X)) : ℝ :=
  Metric.diam (g '' S)
lemma XW (S : Set unitInterval) (g : C(unitInterval, X)) :
    IsBounded (g '' S) :=
  (isCompact_range g.continuous).isBounded.subset (image_subset_range g S)
lemma amE (S : Set unitInterval) (g h : C(unitInterval, X)) :
    qg S g ≤ qg S h + 2 * dist g h := by
  apply diam_le_of_forall_dist_le (by unfold qg; positivity)
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have h₁ := ContinuousMap.dist_apply_le_dist (f := g) (g := h) s
  have h₂ := ContinuousMap.dist_apply_le_dist (f := g) (g := h) t
  have h₃ := dist_le_diam_of_mem (XW S h)
    (mem_image_of_mem h hs) (mem_image_of_mem h ht)
  have bkP := dist_triangle (g s) (h s) (g t)
  have aX7 := dist_triangle (h s) (h t) (g t)
  rw [dist_comm (h t) (g t)] at aX7
  dsimp [qg] at *
  linarith
lemma a2A (S : Set unitInterval) :
    LipschitzWith 2 (qg (X := X) S) := by
  apply LipschitzWith.of_dist_le_mul
  intro g h
  rw [Real.dist_eq]
  have h₁ := amE S g h
  have h₂ := amE S h g
  rw [dist_comm h g] at h₂
  change |qg S g - qg S h| ≤ 2 * dist g h
  exact abs_le.mpr ⟨by linarith, by linarith⟩
lemma axd (S : Set unitInterval) :
    Continuous (qg (X := X) S) :=
  (a2A S).continuous
lemma a7Z (g : C(unitInterval, X))
    {a b : unitInterval} (hab : a ≤ b) (heq : g a = g b) (s t : unitInterval) :
    qg (Icc s t) (oh g a b hab heq) ≤ qg (Icc s t) g := by
  apply diam_le_of_forall_dist_le Metric.diam_nonneg
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  wlog huv : u ≤ v generalizing u v
  · simpa only [dist_comm] using this v hv u hu (le_of_not_ge huv)
  rcases ado g hab heq huv with vQ | ⟨p, hp, q, hq, hup, hvq⟩
  · simpa only [vQ, dist_self] using (Metric.diam_nonneg (s := g '' Icc s t))
  · rw [hup, hvq]
    exact dist_le_diam_of_mem (XW (Icc s t) g)
      (mem_image_of_mem g ⟨hu.1.trans hp.1, hp.2.trans hv.2⟩)
      (mem_image_of_mem g ⟨hu.1.trans hq.1, hq.2.trans hv.2⟩)
end Group
section Group
open Metric TopologicalSpace
open scoped unitInterval
variable {X : Type} [MetricSpace X]
def tz (n : ℕ) : Set unitInterval :=
  Icc (denseSeq unitInterval n.unpair.1) (denseSeq unitInterval n.unpair.2)
def uH (n : ℕ) (g : C(unitInterval, X)) : ℝ :=
  (1 / 2 : ℝ)^n * min 1 (qg (tz n) g)
def Il (g : C(unitInterval, X)) : ℝ :=
  ∑' n, uH n g
lemma akt (n : ℕ) (g : C(unitInterval, X)) :
    0 ≤ uH n g :=
  mul_nonneg (by positivity) (le_min zero_le_one Metric.diam_nonneg)
lemma aks (n : ℕ) (g : C(unitInterval, X)) :
    uH n g ≤ (1 / 2 : ℝ)^n := by
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (mul_one _)
lemma apL (g : C(unitInterval, X)) :
    Summable (fun n => uH n g) :=
  Summable.of_nonneg_of_le (fun n => akt n g)
    (fun n => aks n g) summable_geometric_two
lemma axb : Continuous (Il (X := X)) := by
  apply continuous_tsum (fun n => continuous_const.mul
    (continuous_const.min (axd (tz n)))) summable_geometric_two
  intro n g
  change ‖uH n g‖ ≤ (1 / 2 : ℝ)^n
  rw [Real.norm_eq_abs, abs_of_nonneg (akt n g)]
  exact aks n g
lemma a3c (g : C(unitInterval, X))
    {a b : unitInterval} (hab : a ≤ b) (heq : g a = g b)
    (gf : ∃ n, tz n ⊆ Icc a b ∧
      0 < qg (tz n) g) :
    Il (oh g a b hab heq) < Il g := by
  obtain ⟨n, aq, hn⟩ := gf
  have hle : ∀ k, uH k (oh g a b hab heq) ≤
      uH k g := by
    intro k
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact min_le_min_left 1 (a7Z g hab heq _ _)
  have hz : qg (tz n) (oh g a b hab heq) = 0 := by
    apply le_antisymm _ Metric.diam_nonneg
    apply diam_le_of_forall_dist_le le_rfl
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [Cf g hab heq (aq hu),
      Cf g hab heq (aq hv), dist_self]
  have hlt : uH n (oh g a b hab heq) < uH n g := by
    unfold uH
    rw [hz, min_eq_right zero_le_one, mul_zero]
    exact mul_pos (by positivity) (lt_min zero_lt_one hn)
  exact Summable.tsum_lt_tsum hle hlt (apL _) (apL _)
lemma aDd [CompleteSpace X] (f : C(unitInterval, X)) :
    ∃ g ∈ wx f, ∀ h ∈ wx f, Il g ≤ Il h :=
  (a0t f).exists_isMinOn ⟨f, a5x f⟩
    axb.continuousOn
lemma acQ {a b : unitInterval} (hab : a < b) :
    Icc a b ⊆ closure (Ioo a b ∩ range (denseSeq unitInterval)) := by
  have aq : Ioo a b ⊆ closure (Ioo a b ∩ range (denseSeq unitInterval)) := by
    intro t ht
    apply isOpen_Ioo.inter_closure
    exact ⟨ht, (denseRange_denseSeq unitInterval) t⟩
  simpa only [closure_Ioo hab.ne, closure_closure] using closure_mono aq
lemma a6g (g : C(unitInterval, X))
    {a b : unitInterval} (hab : a ≤ b)
    (hnc : ∃ u ∈ Icc a b, g u ≠ g a) :
    ∃ n, tz n ⊆ Icc a b ∧ 0 < qg (tz n) g := by
  have hlt : a < b := hab.lt_of_ne (by
    intro he
    subst b
    obtain ⟨u, hu, hne⟩ := hnc
    exact hne (congrArg g (le_antisymm hu.2 hu.1)))
  let D := Ioo a b ∩ range (denseSeq unitInterval)
  have na : Icc a b ⊆ closure D := acQ hlt
  have hD : D.Nonempty := by
    obtain ⟨t, ht, htr⟩ := (denseRange_denseSeq unitInterval).inter_open_nonempty
      (Ioo a b) isOpen_Ioo (nonempty_Ioo.mpr hlt)
    exact ⟨t, ht, htr⟩
  obtain ⟨c, hc⟩ := hD
  have hne : ∃ s ∈ D, ∃ t ∈ D, g s ≠ g t := by
    by_contra! g5
    have heq : closure D ⊆ {t | g t = g c} := by
      apply closure_minimal _ (isClosed_eq g.continuous continuous_const)
      exact fun t ht => g5 t ht c hc
    obtain ⟨u, hu, hnu⟩ := hnc
    exact hnu ((heq (na hu)).trans (heq (na ⟨le_rfl, hab⟩)).symm)
  obtain ⟨s, hs, t, ht, hst⟩ := hne
  wlog s7 : s ≤ t generalizing s t
  · exact this t ht s hs hst.symm (le_of_not_ge s7)
  obtain ⟨i, rfl⟩ := hs.2
  obtain ⟨j, rfl⟩ := ht.2
  refine ⟨Nat.pair i j, ?_, ?_⟩
  · simp only [tz, Nat.unpair_pair]
    exact Icc_subset_Icc hs.1.1.le ht.1.2.le
  · change 0 < Metric.diam (g '' tz (Nat.pair i j))
    apply Metric.diam_pos _ (XW _ _)
    refine ⟨g (denseSeq unitInterval i), ?_, g (denseSeq unitInterval j), ?_, hst⟩
    · exact mem_image_of_mem g (by simpa only [tz, Nat.unpair_pair, mem_Icc] using And.intro le_rfl s7)
    · exact mem_image_of_mem g (by simpa only [tz, Nat.unpair_pair, mem_Icc] using And.intro s7 le_rfl)
lemma aDe [CompleteSpace X] (f : C(unitInterval, X)) :
    ∃ g ∈ wx f, ∀ a b : unitInterval, a ≤ b → g a = g b →
      ∀ u ∈ Icc a b, g u = g a := by
  obtain ⟨g, hg, lv⟩ := aDd f
  refine ⟨g, hg, ?_⟩
  intro a b hab heq
  by_contra! aI
  have gf := a3c g hab heq (a6g g hab aI)
  exact gf.not_ge (lv _ (azI f g hg hab heq))
def yq (g : C(unitInterval, X)) (a : unitInterval) : C(unitInterval, ℝ) :=
  ⟨fun t => min 1 (infDist (g t) (g '' Iic a)),
    continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
lemma I3 (g : C(unitInterval, X)) (a t : unitInterval) :
    0 ≤ yq g a t := le_min zero_le_one infDist_nonneg
lemma bav (g : C(unitInterval, X)) (a t : unitInterval) :
    yq g a t ≤ 1 := min_le_left _ _
lemma bau (g : C(unitInterval, X)) {a t : unitInterval} (ht : t ≤ a) :
    yq g a t = 0 := by
  change min 1 (infDist (g t) (g '' Iic a)) = 0
  rw [infDist_zero_of_mem (mem_image_of_mem g ht), min_eq_right zero_le_one]
lemma baw (g : C(unitInterval, X))
    (jx : ∀ s t : unitInterval, s ≤ t → g s = g t → ∀ u ∈ Icc s t, g u = g s)
    {a t : unitInterval} (hat : a ≤ t) (hne : g a ≠ g t) :
    0 < yq g a t := by
  apply lt_min zero_lt_one
  have hc : IsClosed (g '' Iic a) := (isClosed_Iic.isCompact.image g.continuous).isClosed
  rw [← infDist_pos_iff_notMem_closure (s := g '' Iic a) ⟨g 0, mem_image_of_mem g (show (0 : unitInterval) ≤ a from bot_le)⟩, hc.closure_eq]
  rintro ⟨u, hu, heq⟩
  exact hne ((jx u t (hu.trans hat) heq a ⟨hu, hat⟩).trans heq)
lemma bay (g : C(unitInterval, X)) {a t : unitInterval} (ht : t ≤ a) :
    rm (yq g a) t = 0 := by
  apply le_antisymm _ (Ox _ _)
  exact Ow _ (I3 g a) le_rfl
    (fun u hu => (bau g (hu.trans ht)).le)
lemma bax (g : C(unitInterval, X))
    (jx : ∀ s t : unitInterval, s ≤ t → g s = g t → ∀ u ∈ Icc s t, g u = g s)
    (a : unitInterval) {s t : unitInterval} (hst : s ≤ t) (heq : g s = g t) :
    rm (yq g a) s = rm (yq g a) t := by
  apply bd4 _ (I3 g a) hst
  intro u hu
  change min 1 (infDist (g u) _) = min 1 (infDist (g s) _)
  rw [jx s t hst heq u hu]
lemma ayo (g : C(unitInterval, X)) {s t : unitInterval}
    (hst : s < t) (hne : g s ≠ g t) :
    ∃ n, s < denseSeq unitInterval n ∧ denseSeq unitInterval n < t ∧
      g (denseSeq unitInterval n) ≠ g t := by
  by_contra! g5
  have hd : Ioo s t ∩ range (denseSeq unitInterval) ⊆ {u | g u = g t} := by
    rintro u ⟨hu, n, rfl⟩
    exact g5 n hu.1 hu.2
  have au : IsClosed {u | g u = g t} := isClosed_eq g.continuous continuous_const
  exact hne (closure_minimal hd au (acQ hst ⟨le_rfl, hst.le⟩))
def wy (g : C(unitInterval, X)) (n : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun t => (1 / 2 : ℝ)^n * rm (yq g (denseSeq unitInterval n)) t,
    continuous_const.mul (rm _).continuous⟩
lemma akv (g : C(unitInterval, X)) (n : ℕ) (t : unitInterval) :
    0 ≤ wy g n t :=
  mul_nonneg (by positivity) (Ox _ _)
lemma aku (g : C(unitInterval, X)) (n : ℕ) (t : unitInterval) :
    wy g n t ≤ (1 / 2 : ℝ)^n := by
  apply (mul_le_mul_of_nonneg_left _ (by positivity)).trans_eq (mul_one _)
  exact Ow _ (I3 _ _) zero_le_one
    (fun u _ => bav _ _ u)
lemma OP (g : C(unitInterval, X)) (t : unitInterval) :
    Summable (fun n => wy g n t) :=
  Summable.of_nonneg_of_le (fun n => akv g n t)
    (fun n => aku g n t) summable_geometric_two
def ye (g : C(unitInterval, X)) : C(unitInterval, ℝ) where
  toFun t := ∑' n, wy g n t
  continuous_toFun := by
    apply continuous_tsum (fun n => (wy g n).continuous) summable_geometric_two
    intro n t
    rw [Real.norm_eq_abs, abs_of_nonneg (akv g n t)]
    exact aku g n t
lemma a3f (g : C(unitInterval, X)) : Monotone (ye g) := by
  intro s t hst
  exact Summable.tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left
      (YS _ (I3 _ _) hst) (by positivity))
    (OP g s) (OP g t)
lemma a3d (g : C(unitInterval, X))
    (jx : ∀ s t : unitInterval, s ≤ t → g s = g t → ∀ u ∈ Icc s t, g u = g s)
    {s t : unitInterval} (heq : g s = g t) : ye g s = ye g t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this heq.symm (le_of_not_ge hst)).symm
  apply tsum_congr
  intro n
  change (1 / 2 : ℝ)^n * _ = (1 / 2 : ℝ)^n * _
  rw [bax g jx _ hst heq]
lemma akw (g : C(unitInterval, X))
    (jx : ∀ s t : unitInterval, s ≤ t → g s = g t → ∀ u ∈ Icc s t, g u = g s)
    {s t : unitInterval} (hst : s ≤ t) (hne : g s ≠ g t) :
    ye g s < ye g t := by
  have hlt : s < t := lt_of_le_of_ne hst (fun h => hne (congrArg g h))
  obtain ⟨n, hsn, hnt, Ao⟩ := ayo g hlt hne
  have hle : ∀ k, wy g k s ≤ wy g k t :=
    fun k => mul_le_mul_of_nonneg_left
      (YS _ (I3 _ _) hst) (by positivity)
  have pZ : wy g n s < wy g n t := by
    change (1 / 2 : ℝ)^n * _ < (1 / 2 : ℝ)^n * _
    apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [bay g hsn.le]
    exact (baw g jx hnt.le Ao).trans_le (Nk _ le_rfl)
  exact Summable.tsum_lt_tsum hle pZ
    (OP g s) (OP g t)
lemma a3e (g : C(unitInterval, X))
    (jx : ∀ s t : unitInterval, s ≤ t → g s = g t → ∀ u ∈ Icc s t, g u = g s)
    (s t : unitInterval) : ye g s = ye g t ↔ g s = g t := by
  constructor
  · intro h
    by_contra hne
    rcases le_total s t with hst | hts
    · exact (akw g jx hst hne).ne h
    · exact (akw g jx hts (Ne.symm hne)).ne h.symm
  · exact a3d g jx
end Group
section Group
open scoped unitInterval
set_option maxHeartbeats 480000 in
lemma beL {X : Type} [TopologicalSpace X]
    (g : C(unitInterval, X)) (q : C(unitInterval, ℝ)) (aSh : Monotone q)
    (qZ : ∀ s t, q s = q t ↔ g s = g t) (hne : g 0 ≠ g 1) :
    ∃ β : Path (g 0) (g 1), Injective β ∧ range β ⊆ range g := by
  let e : unitInterval → range q := fun t => ⟨q t, mem_range_self t⟩
  have he : Continuous e := q.continuous.subtype_mk _
  have hes : Surjective e := by
    rintro ⟨x, t, rfl⟩
    exact ⟨t, rfl⟩
  let r : range q → unitInterval := fun z => Classical.choose z.property
  have hr (z : range q) : q (r z) = z := Classical.choose_spec z.property
  let α : range q → X := fun z => g (r z)
  have aV3 : α ∘ e = g := by
    funext t
    apply (qZ _ _).mp
    exact hr (e t)
  have hα : Continuous α :=
    (Topology.IsQuotientMap.of_surjective_continuous hes he).continuous_iff.mpr
      (aV3 ▸ g.continuous)
  have aV4 : Injective α := by
    intro z w h
    apply Subtype.ext
    exact (hr z).symm.trans (((qZ _ _).mpr h).trans (hr w))
  have hq : q 0 < q 1 := lt_of_le_of_ne (aSh bot_le)
    (fun h => hne ((qZ 0 1).mp h))
  have hqr : Icc (q 0) (q 1) ⊆ range q :=
    (intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from bot_le)
      q.continuous.continuousOn).trans (image_subset_range _ _)
  let p : unitInterval → range q := fun t =>
    ⟨q 0 + (q 1 - q 0) * (t : ℝ), hqr (by
      have UW := t.property.1
      have UX := t.property.2
      constructor <;> nlinarith)⟩
  have hp : Continuous p :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have hp0 : (p 0 : ℝ) = q 0 := by simp [p]
  have hp1 : (p 1 : ℝ) = q 1 := by simp [p]
  have aRV : Injective p := by
    intro s t h
    have hv := congrArg Subtype.val h
    change q 0 + (q 1 - q 0) * (s : ℝ) = q 0 + (q 1 - q 0) * (t : ℝ) at hv
    apply Subtype.ext
    nlinarith
  let β : Path (g 0) (g 1) :=
    { toFun := fun t => α (p t)
      continuous_toFun := hα.comp hp
      source' := (qZ _ _).mp ((hr (p 0)).trans hp0)
      target' := (qZ _ _).mp ((hr (p 1)).trans hp1) }
  refine ⟨β, aV4.comp aRV, ?_⟩
  rintro z ⟨t, rfl⟩
  exact ⟨r (p t), rfl⟩
lemma ad6 {X : Type} [MetricSpace X] [CompleteSpace X]
    {x y : X} (γ : Path x y) (hne : x ≠ y) :
    ∃ β : Path x y, Injective β ∧ range β ⊆ range γ := by
  obtain ⟨g, hg, jx⟩ := aDe γ.toContinuousMap
  have hg0 : g 0 = x := hg.1.trans γ.source
  have hg1 : g 1 = y := hg.2.1.trans γ.target
  have aPw : g 0 ≠ g 1 := fun h => hne (hg0.symm.trans (h.trans hg1))
  obtain ⟨β, AI, Vt⟩ := beL g (ye g)
    (a3f g) (a3e g jx) aPw
  refine ⟨β.cast hg0.symm hg1.symm, AI, ?_⟩
  exact Vt.trans hg.2.2.1
theorem aMw
    (X : Type) [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X] :
    eV X := by
  intro U hU a1 x hx y hy hne
  obtain ⟨γ, hγ⟩ := (avF X hU a1).joinedIn x hx y hy
  obtain ⟨β, AI, Vt⟩ := ad6 γ hne
  exact ⟨β, AI, Vt.trans (range_subset_iff.mpr hγ)⟩
end Group
end OMA.S_arxiv_2603_15098
end Work

open OMA.S_arxiv_2603_15098 in
theorem OMA.solution : OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro C hC hLC
  let e := onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)
  let : MetricSpace Sphere := e.isEmbedding.comapMetricSpace e
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : LocallyConnectedSpace C := hLC
  exact aMw C
