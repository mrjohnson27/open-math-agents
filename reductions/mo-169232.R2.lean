import OMAStatements.S_mo_169232

-- Reduction mo-169232.R2 of Does this class of groups contain finitely generated infinite periodic groups?
-- Credit: @thatoneguy006
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_169232_R2

open OMA.S_mo_169232

-- Inspired by @kenja-b's common slope denominator observation.
-- A local slope b/D is recorded by a step Dt with image step bt.
-- Seek unbounded denominators across products, but a single common
-- denominator for the powers of each product. The refinement t may
-- depend on the power. No bound is imposed on the numerator b.
def H1 : Prop :=
  ∃ F : Finset (Equiv.Perm ℤ), (∀ f ∈ F, f ∈ CT) ∧
    let W := Subgroup.closure (F : Set (Equiv.Perm ℤ))
    (∀ C : ℤ, ∃ g ∈ W, ∃ x : ℤ, ∀ D t b : ℤ, 0 < D → 0 < t → 0 < b →
      (∀ k : ℤ, g (x + k * (D * t)) = g x + k * (b * t)) → C < D) ∧
    (∀ g ∈ W, ∃ D : ℤ, 0 < D ∧ ∀ j : ℕ, ∃ t : ℤ, 0 < t ∧ ∀ x : ℤ,
      ∃ b : ℤ, 0 < b ∧ ∀ k : ℤ, (g ^ j) (x + k * (D * t)) = (g ^ j) x + k * (b * t))

-- The L image progressions partition the integers. Their reciprocal
-- moduli sum to 1, an Egyptian fraction equation of fixed length.
-- Sign preservation then restricts the image of each source residue
-- to the normalized representatives of its image progression.
def H2 : Prop :=
  ∀ L : ℤ, 0 < L →
    {g : Equiv.Perm ℤ | g ∈ CT ∧ ∀ x : ℤ, ∃ c : ℤ, 0 < c ∧
      ∀ k : ℤ, g (x + k * L) = g x + k * c}.Finite

-- If g has step M, use step DM for every power. Composition with g
-- multiplies the current increment bM by c/M. Comparing with a local
-- slope certificate for the next power shows that bc is divisible by M.
lemma common_step (g : Equiv.Perm ℤ) (D M : ℤ) (hD : 0 < D)
    (base : ∀ x : ℤ, ∃ c : ℤ, 0 < c ∧ ∀ k : ℤ, g (x + k * M) = g x + k * c)
    (bounded : ∀ j : ℕ, ∃ t : ℤ, 0 < t ∧ ∀ x : ℤ, ∃ b : ℤ, 0 < b ∧
      ∀ k : ℤ, (g ^ j) (x + k * (D * t)) = (g ^ j) x + k * (b * t))
    (j : ℕ) (x : ℤ) :
    ∃ b : ℤ, 0 < b ∧ ∀ k : ℤ, (g ^ j) (x + k * (D * M)) = (g ^ j) x + k * (b * M) := by
  induction j with
  | zero => exact ⟨D, hD, by simp⟩
  | succ j ih =>
    obtain ⟨b, _, step⟩ := ih
    obtain ⟨c, _, move⟩ := base ((g ^ j) x)
    have composed (k : ℤ) :
        (g ^ (j + 1)) (x + k * (D * M)) = (g ^ (j + 1)) x + k * (b * c) := by
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, step,
        ← mul_assoc k b M, move, mul_assoc k b c]
    obtain ⟨t, ht, refineStep⟩ := bounded (j + 1)
    obtain ⟨d, hd, other⟩ := refineStep x
    have equal : b * c = d * M := by
      apply mul_left_cancel₀ ht.ne'
      calc
        t * (b * c) = (g ^ (j + 1)) (x + t * (D * M)) - (g ^ (j + 1)) x := by
          rw [composed]
          ring
        _ = t * (d * M) := by
          rw [show t * (D * M) = M * (D * t) by ring, other]
          ring
    exact ⟨d, hd, fun k => by rw [composed, equal]⟩

lemma periodic (h₂ : H2) (g : Equiv.Perm ℤ) (hg : g ∈ CT) (D : ℤ) (hD : 0 < D)
    (bounded : ∀ j : ℕ, ∃ t : ℤ, 0 < t ∧ ∀ x : ℤ, ∃ b : ℤ, 0 < b ∧
      ∀ k : ℤ, (g ^ j) (x + k * (D * t)) = (g ^ j) x + k * (b * t)) :
    IsOfFinOrder g := by
  obtain ⟨s, hs, first⟩ := bounded 1
  let M := D * s
  have hM : 0 < M := mul_pos hD hs
  have base : ∀ x : ℤ, ∃ c : ℤ, 0 < c ∧ ∀ k : ℤ, g (x + k * M) = g x + k * c := by
    intro x
    obtain ⟨b, hb, law⟩ := first x
    rw [pow_one] at law
    exact ⟨b * s, mul_pos hb hs, law⟩
  apply finite_powers.mp
  apply (h₂ (D * M) (mul_pos hD hM)).subset
  intro f hf
  obtain ⟨j, rfl⟩ := (Submonoid.mem_powers_iff f g).mp hf
  refine ⟨CT.pow_mem hg j, ?_⟩
  intro x
  obtain ⟨b, hb, law⟩ := common_step g D M hD base bounded j x
  exact ⟨b * M, mul_pos hb hM, law⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_169232.main := by
  intro h₁ h₂
  obtain ⟨F, inside, escape, bounded⟩ := h₁
  let W := Subgroup.closure (F : Set (Equiv.Perm ℤ))
  have sub : W ≤ CT := (Subgroup.closure_le CT).mpr (fun f hf => inside f hf)
  refine ⟨W, sub, ⟨F, rfl⟩, ?_, ?_⟩
  · intro fin
    letI : Finite W := fin.to_subtype
    have each := fun g : W => bounded g.val g.property
    choose D hD using each
    obtain ⟨C, cap⟩ := (Set.finite_range D).bddAbove
    obtain ⟨g, hg, x, tooBig⟩ := escape C
    let u : W := ⟨g, hg⟩
    obtain ⟨pos, allPowers⟩ := hD u
    obtain ⟨t, ht, first⟩ := allPowers 1
    obtain ⟨b, hb, law⟩ := first x
    rw [pow_one] at law
    exact (tooBig (D u) t b pos ht hb law).not_ge (cap ⟨u, rfl⟩)
  · intro g hg
    obtain ⟨D, pos, allPowers⟩ := bounded g hg
    exact periodic h₂ g (sub hg) D pos allPowers

end OMA.R_mo_169232_R2
