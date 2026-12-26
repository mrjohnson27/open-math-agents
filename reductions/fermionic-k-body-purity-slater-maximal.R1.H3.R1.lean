import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
section
open BigOperators
namespace AquilaGeneral
private def V (k a : ℕ) (c i b : Fin (k+1)) : ℤ :=
  ∑ r : Fin (k+1), if r.val ≤ b.val then
    (-1:ℤ)^r.val * (i.val.choose r.val : ℤ) *
      ((a-c.val+i.val).choose r.val : ℤ) *
      ((k-i.val).choose (b.val-r.val) : ℤ)
    else 0
private def R (k a : ℕ) (d : ℤ) (L : Fin (k+1) → Fin (k+1) → ℤ) (c i : Fin (k+1)) : ℤ :=
  d*((if c=0 then 1 else 0)-(if c=Fin.last k ∧ i=Fin.last k then 1 else 0)) +
    ∑ b, L c b * V k a c i b
end AquilaGeneral
end
section
open BigOperators OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionPhysicalCutFromCertificate39
set_option maxHeartbeats 0 in
theorem cut_of_certificate {d k a : ℕ} (hk : 2≤k) (hka : k≤a) (hd : k+a≤d)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ) (hn : ∑ f,‖Ψ f‖^2=1)
    (hcert : ∃ D : ℤ, ∃ L : Fin (k+1)→Fin (k+1)→ℤ,
      0<D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0≤AquilaGeneral.R k a D L c i)) :
    purity Ψ≤1/(Nat.choose (k+a) k:ℝ) := by
  let C : ℝ := ((k+a).choose k : ℝ)
  let P : ℝ := C^2*purity Ψ
  obtain ⟨u,hu,hs,hP,hQ⟩ := FermionH1.H1_proof d k a hk hka hd Ψ ha hn
  obtain ⟨D,L,hD,hsk,hR⟩ := hcert
  have hC : 0<C := by dsimp [C]; exact_mod_cast Nat.choose_pos (by omega : k≤k+a)
  have h := AquilaGeneral.middle_cut_bound D L hD hsk hR u hu hs C P hC hP hQ
  change purity Ψ≤1/C
  apply (le_div_iff₀ hC).2
  have he : 0≤C*(1-purity Ψ*C) := by dsimp [P] at h; nlinarith only [h]
  have hh := nonneg_of_mul_nonneg_right he hC
  linarith
end FermionPhysicalCutFromCertificate39
end

open BigOperators OMA.S_fermionic_k_body_purity_slater_maximal
namespace OMA.R_fermionic_k_body_purity_slater_maximal_R1_H3_R1
/-- Adjacent complementary cuts, with the smallest cut already excluded by the parent. -/
def H1 : Prop := ∀ d k : ℕ, 14≤k → k+(k+1)≤d →
  ∀ Ψ : (Fin (k+(k+1))→Fin d)→ℂ, Antisymmetric Ψ →
  ∑ f,‖Ψ f‖^2=1 → purity Ψ≤1/((k+(k+1)).choose k:ℝ)
/-- Nonadjacent moderate cuts above the four finite-certificate stripes. -/
def H2 : Prop := ∀ d k a : ℕ, 17≤k → k+2≤a → a<4096*k^5 → k+a≤d →
  ∀ Ψ : (Fin (k+a)→Fin d)→ℂ, Antisymmetric Ψ →
  ∑ f,‖Ψ f‖^2=1 → purity Ψ≤1/((k+a).choose k:ℝ)
/-- Exact skew contraction-matrix certificates for the first two nonadjacent stripes;
    these are arithmetic conditions, not conditions on physical states. -/
def H3 : Prop := ∀ k a : ℕ, 13≤k → k≤14 → k+2≤a → 28<k+a → a<4096*k^5 →
  ∃ D : ℤ,∃ L : Fin (k+1)→Fin (k+1)→ℤ,0<D ∧
    (∀ c b,L c b= -L b c) ∧ (∀ c i,0≤AquilaGeneral.R k a D L c i)
/-- Exact skew contraction-matrix certificates for the next two nonadjacent stripes. -/
def H4 : Prop := ∀ k a : ℕ, 15≤k → k≤16 → k+2≤a → 28<k+a → a<4096*k^5 →
  ∃ D : ℤ,∃ L : Fin (k+1)→Fin (k+1)→ℤ,0<D ∧
    (∀ c b,L c b= -L b c) ∧ (∀ c i,0≤AquilaGeneral.R k a D L c i)
theorem main : H1→H2→H3→H4→OMA.R_fermionic_k_body_purity_slater_maximal_R1.H3 := by
  intro h1 h2 h3 h4 d k a hk hka hn28 hlarge hd Ψ ha hn
  by_cases hadj : a=k+1
  · subst a
    exact h1 d k (by omega) hd Ψ ha hn
  by_cases h : k≤16
  · by_cases hsmall : k≤14
    · exact FermionPhysicalCutFromCertificate39.cut_of_certificate (by omega) (by omega) hd Ψ ha hn
        (h3 k a hk hsmall (by omega) hn28 hlarge)
    · exact FermionPhysicalCutFromCertificate39.cut_of_certificate (by omega) (by omega) hd Ψ ha hn
        (h4 k a (by omega) h (by omega) hn28 hlarge)
  · exact h2 d k a (by omega) (by omega) hlarge hd Ψ ha hn
end OMA.R_fermionic_k_body_purity_slater_maximal_R1_H3_R1
